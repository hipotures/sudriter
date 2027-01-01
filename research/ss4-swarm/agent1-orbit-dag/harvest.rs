fn harvest(only: &str, n: usize, focus: usize, axis: usize, slice: usize, mode: &str) {
    let states = read_states("reps3.csv");
    let filter = std::fs::read_to_string("rules3-retry.csv").unwrap();
    let mut ids = filter
        .lines()
        .skip(1)
        .filter(|s| s.split(',').nth(6) == Some("Open"))
        .map(|s| s.split(',').next().unwrap().parse::<usize>().unwrap())
        .collect::<Vec<_>>();
    if only != "all" {
        let text = std::fs::read_to_string(only).unwrap();
        let wanted = text
            .lines()
            .skip(1)
            .map(|s| s.split(',').next().unwrap().parse::<usize>().unwrap())
            .collect::<Vec<_>>();
        ids.retain(|i| wanted.contains(i));
    }
    ids.retain(|&id| focus == 0 || states[id - 1].dim(0).min(states[id - 1].dim(1)) == focus);
    ids.truncate(n);
    let mut jobs = vec![];
    for &id in &ids {
        let s = states[id - 1];
        let t = tensor(s);
        let a = axis;
        assert!(a < 2);
        for x in 1u32..1 << t.dims[a] {
            if slice != 0 && x as usize > slice {
                break;
            }
            jobs.push((id, a, x));
        }
    }
    let start = Instant::now();
    let out = jobs
        .par_iter()
        .map(|&(id, a, x)| {
            let s = states[id - 1];
            let t = tensor(s);
            let raw = t.quotient(a, x);
            let mut st = NodeState::new(raw.clone(), 20);
            let limit = if mode == "local" { 32768 } else { 8192 };
            let b = budget(limit, 512);
            let result = if mode == "local" {
                rules::solve(&mut st, &b)
            } else {
                rules::leaf(&mut st, &b)
            };
            let name = outcome(&raw, 20, &result, false);
            let len = match &result {
                RuleOutcome::Excluded(Step::Four(v)) => v.len(),
                RuleOutcome::Excluded(Step::Span(k)) => *k as usize,
                _ => 0,
            };
            (
                id,
                a,
                x,
                name,
                len,
                b.expired(),
                st.ranks(),
                b.stats.visited.load(Relaxed),
            )
        })
        .collect::<Vec<_>>();
    let mut tally = BTreeMap::new();
    let mut timeout = 0;
    let mut f = file(
        &std::env::args().nth(8).unwrap(),
        "id,axis,x,outcome,value,timeout,a,b,c,visited",
    );
    let mut table = BTreeMap::<usize, Vec<u32>>::new();
    for (id, a, x, name, len, tm, [da, db, dc], work) in out {
        *tally.entry(name).or_insert(0usize) += 1;
        if tm {
            timeout += 1;
        }
        if name == "Open" || name == "Model" {
            table.entry(id).or_default().push(x);
        }
        writeln!(
            f,
            "{id},{a},{x},{name},{len},{},{da},{db},{dc},{work}",
            tm as u8
        )
        .unwrap();
    }
    println!(
        "nodes={} axes={} timeouts={} outcomes={tally:?} seconds={:.3}",
        ids.len(),
        jobs.len(),
        timeout,
        start.elapsed().as_secs_f64()
    );
    if slice == 0 {
        for id in ids {
            let t = tensor(states[id - 1]);
            let (z, h) = (1u32..1 << t.dims[axis])
                .map(|h| {
                    (
                        table
                            .entry(id)
                            .or_default()
                            .iter()
                            .filter(|&&x| parity(x, h) == 1)
                            .count(),
                        h,
                    )
                })
                .min()
                .unwrap();
            println!(
                "id={id} axis={axis} open={} min_open={z} h={h}",
                table[&id].len()
            );
        }
    }
}
