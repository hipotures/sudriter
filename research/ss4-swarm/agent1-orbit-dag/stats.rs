mod common;
use common::*;
use std::collections::BTreeMap;
use std::io::Write;
fn main() {
    let mut f = file(
        "rule-counts.csv",
        "run,cases,rule,top_level_entries,all_calls,all_wins,top_level_cuts,timeouts",
    );
    for path in [
        "rules1",
        "rules2",
        "rules3",
        "rules3-retry",
        "rules3-H",
        "rules4",
        "rules4-retry",
    ] {
        let text = std::fs::read_to_string(format!("{path}.csv")).unwrap();
        let mut lines = text.lines();
        let columns = lines.next().unwrap().split(',').collect::<Vec<_>>();
        let mut n = 0;
        let mut count = vec![0usize; columns.len()];
        let mut wins = BTreeMap::new();
        let mut leaf = BTreeMap::new();
        for line in lines {
            n += 1;
            let t = line.split(',').collect::<Vec<_>>();
            *wins.entry(t[6]).or_insert(0usize) += 1;
            *leaf.entry(t[5]).or_insert(0usize) += 1;
            for k in (7..8).chain(12..t.len()) {
                count[k] += t[k].parse::<usize>().unwrap();
            }
        }
        let mut e = vec![];
        for k in 0..18 {
            let name = &columns[12 + k][6..];
            let top = count[48 + k];
            if top > 0 {
                e.push((name, top));
            }
            writeln!(
                f,
                "{path},{n},{name},{top},{},{},{},{}",
                count[12 + k],
                count[30 + k],
                wins.get(name).unwrap_or(&0),
                count[7]
            )
            .unwrap();
        }
        writeln!(
            f,
            "{path},{n},PairPacking,0,0,0,{},{}",
            wins.get("PairPacking").unwrap_or(&0),
            count[7]
        )
        .unwrap();
        println!("run={path} top_entries={e:?} wins={wins:?} leaf={leaf:?}");
    }
}
