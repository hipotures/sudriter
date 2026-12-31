use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
};
/// CPU affinity pinning policy for portfolio workers.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum PinMode {
    /// Do not set thread CPU affinity.
    #[default]
    Off,
    /// Pin to physical cores on the largest L3-cache CCD (3D V-Cache CCD0 on 7950X3D).
    Ccd0,
    /// Pin across all physical cores (one thread per core before using SMT siblings).
    Physical,
}
fn parse_cpu_list(s: &str) -> Vec<usize> {
    let mut out = Vec::new();
    for part in s.trim().split(',') {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        if let Some((a, b)) = p.split_once('-') {
            if let (Ok(lo), Ok(hi)) = (a.parse::<usize>(), b.parse::<usize>()) {
                for c in lo..=hi {
                    out.push(c);
                }
            }
        } else if let Ok(c) = p.parse::<usize>() {
            out.push(c);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

fn parse_cache_size_kb(s: &str) -> u64 {
    let t = s.trim();
    if let Some(n) = t.strip_suffix('K').or_else(|| t.strip_suffix('k')) {
        n.parse::<u64>().unwrap_or(0)
    } else if let Some(n) = t.strip_suffix('M').or_else(|| t.strip_suffix('m')) {
        n.parse::<u64>().unwrap_or(0) * 1024
    } else {
        t.parse::<u64>().unwrap_or(0) / 1024
    }
}

/// Discover preferred Linux CPU IDs in priority order for `pin`.
pub fn discover_cpus(pin: PinMode) -> Vec<usize> {
    if pin == PinMode::Off {
        return Vec::new();
    }
    let online = fs::read_to_string("/sys/devices/system/cpu/online")
        .map(|s| parse_cpu_list(&s))
        .unwrap_or_default();
    if online.is_empty() {
        return Vec::new();
    }

    // Group logical CPUs into physical cores using `thread_siblings_list`.
    let mut primary_of: BTreeMap<usize, usize> = BTreeMap::new();
    let mut phys_primaries: BTreeSet<usize> = BTreeSet::new();
    for &c in &online {
        let sib_path = format!("/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list");
        let sibs = fs::read_to_string(&sib_path)
            .map(|s| parse_cpu_list(&s))
            .unwrap_or_else(|_| vec![c]);
        let primary = sibs.first().copied().unwrap_or(c);
        primary_of.insert(c, primary);
        phys_primaries.insert(primary);
    }

    let mut all_phys: Vec<usize> = phys_primaries.iter().copied().collect();
    let all_smt: Vec<usize> = online
        .iter()
        .copied()
        .filter(|c| !phys_primaries.contains(c))
        .collect();

    if pin == PinMode::Physical {
        all_phys.extend(all_smt);
        return all_phys;
    }

    // PinMode::Ccd0: find the L3 cache domain with the largest size (3D V-Cache CCD0).
    let mut best_l3_kb = 0u64;
    let mut best_group: Vec<usize> = Vec::new();
    for &c in &all_phys {
        let size_path = format!("/sys/devices/system/cpu/cpu{c}/cache/index3/size");
        let list_path = format!("/sys/devices/system/cpu/cpu{c}/cache/index3/shared_cpu_list");
        let kb = fs::read_to_string(&size_path)
            .map(|s| parse_cache_size_kb(&s))
            .unwrap_or(0);
        if kb > best_l3_kb {
            if let Ok(list_s) = fs::read_to_string(&list_path) {
                let grp = parse_cpu_list(&list_s);
                if !grp.is_empty() {
                    best_l3_kb = kb;
                    best_group = grp;
                }
            }
        }
    }

    if best_group.is_empty() {
        all_phys.extend(all_smt);
        return all_phys;
    }

    let grp_set: BTreeSet<usize> = best_group.into_iter().collect();
    let mut ordered = Vec::with_capacity(online.len());
    for &c in &all_phys {
        if grp_set.contains(&c) {
            ordered.push(c);
        }
    }
    for &c in &all_smt {
        if grp_set.contains(&c) {
            ordered.push(c);
        }
    }
    for &c in &all_phys {
        if !grp_set.contains(&c) {
            ordered.push(c);
        }
    }
    for &c in &all_smt {
        if !grp_set.contains(&c) {
            ordered.push(c);
        }
    }
    ordered
}

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn sched_setaffinity(pid: i32, cpusetsize: usize, mask: *const u64) -> i32;
}

/// Pin the current OS thread to a single logical CPU core (best-effort; ignores failures).
pub fn pin_current_thread(cpu: usize) -> bool {
    #[cfg(target_os = "linux")]
    {
        if cpu >= 1024 {
            return false;
        }
        let mut mask = [0u64; 16];
        mask[cpu / 64] |= 1u64 << (cpu % 64);
        let rc = unsafe { sched_setaffinity(0, std::mem::size_of_val(&mask), mask.as_ptr()) };
        rc == 0
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = cpu;
        false
    }
}
/// Filter the topology order through the actual cpuset of the process.
pub fn allowed(mode: PinMode) -> Vec<usize> {
    let mut ids = discover_cpus(mode);
    #[cfg(target_os = "linux")]
    if let Ok(status) = fs::read_to_string("/proc/self/status")
        && let Some(list) = status
            .lines()
            .find_map(|s| s.strip_prefix("Cpus_allowed_list:"))
    {
        let cpus = parse_cpu_list(list);
        ids.retain(|c| cpus.contains(c));
    }
    ids
}
