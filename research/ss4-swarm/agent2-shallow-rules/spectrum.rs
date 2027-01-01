fn visit(
    last: usize,
    k: usize,
    weight: &mut [usize; 16],
    record: &mut [[usize; 16]; 4],
    frequencies: &mut [[usize; 16]; 4],
) {
    if k == 0 {
        let min = weight[1..].iter().min().copied().unwrap().min(3);
        if min < 2 {
            return;
        }
        let wt2 = weight[1..].iter().filter(|&&w| w == 2).count();
        let short = weight[1..].iter().filter(|&&w| w <= 4).count();
        record[min][wt2] = record[min][wt2].max(short);
        frequencies[min][wt2] += 1;
        return;
    }
    for i in last..16 {
        for j in 1..16 {
            weight[j] += ((i & j).count_ones() % 2) as usize
        }
        visit(i, k - 1, weight, record, frequencies);
        for j in 1..16 {
            weight[j] -= ((i & j).count_ones() % 2) as usize
        }
    }
}
fn verify_spectra() {
    let mut file = BufWriter::new(File::create("spectra.tsv").unwrap());
    writeln!(
        file,
        "length\tmin_distance\tweight_two_words\tnumber_of_column_multisets\tmax_short_words"
    )
    .unwrap();
    let mut count = 0usize;
    for k in 7..=11 {
        let mut record = [[0; 16]; 4];
        let mut frequencies = record;
        visit(1, k, &mut [0; 16], &mut record, &mut frequencies);
        for d in 2..=3 {
            for w in 0..16 {
                let n = frequencies[d][w];
                if n > 0 {
                    let cap = record[d][w];
                    assert!(cap <= 14);
                    if k >= 8 && w > 0 {
                        assert!(cap <= 12)
                    }
                    if k >= 9 && d == 3 {
                        assert!(cap <= 10)
                    }
                    count += n;
                    writeln!(
                        file,
                        "{k}\t{}\t{w}\t{n}\t{cap}",
                        if d == 3 { "3+" } else { "2" }
                    )
                    .unwrap();
                }
            }
        }
    }
    println!("Dimension-four column multisets with minimum distance at least 2, lengths 7 through 11 = {count}");
    // For L >= 12, 7L / (L-4) is at most 10.
}
