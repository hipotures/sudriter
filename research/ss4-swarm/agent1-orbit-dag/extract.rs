// Compact search-free replay plan with the last cover indicated by its mask.
use std::collections::BTreeMap;
use std::io::Write;
fn main() {
    let mut hints = BTreeMap::new();
    for row in std::fs::read_to_string("sdt-parts.csv")
        .unwrap()
        .lines()
        .skip(1)
    {
        let t = row
            .split(',')
            .map(|x| x.parse::<usize>().unwrap())
            .collect::<Vec<_>>();
        hints.insert(1000 + t[8], (t[9], t[10]));
    }
    let mut f = std::io::BufWriter::new(std::fs::File::create("SS4-rank25.plan").unwrap());
    writeln!(f, "SS4_REPLAY_V1").unwrap();
    for line in std::fs::read_to_string("SS4-rank25.dag")
        .unwrap()
        .lines()
        .skip(1)
    {
        let t = line.split_whitespace().collect::<Vec<_>>();
        if t[0] == "S" {
            let id = t[1].parse::<usize>().unwrap();
            if let Some((a, h)) = hints.get(&id) {
                writeln!(f, "Q {} {a} {h}", t[1..10].join(" ")).unwrap();
            } else {
                writeln!(f, "P {}", t[1..10].join(" ")).unwrap();
            }
        } else {
            writeln!(f, "{line}").unwrap();
        }
    }
    println!("last_cover_masks={}", hints.len());
}
