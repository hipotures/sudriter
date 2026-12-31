//! Candidate decompositions have no authority over a tensor or a refutation.
use super::*;

pub fn load(path: &std::path::Path, t: &wide::Tensor, meta: &Value) -> Result<Vec<wide::Term>> {
    let source =
        fs::read_to_string(path).with_context(|| format!("read seed {}", path.display()))?;
    let terms = if source.trim_start().starts_with('[') {
        serde_json::from_str(&source).context("expected a JSON array of triples")?
    } else {
        scheme(&source)?
    };
    validate_witness(t, meta, &terms)
        .context("seed does not reproduce this tensor in its input basis")?;
    Ok(terms)
}

// ATS writes a zero-based list of hexadecimal factor masks. The shape and
// source are descriptive. Neither can replace an entrywise comparison.
fn scheme(source: &str) -> Result<Vec<wide::Term>> {
    let mut terms = Vec::new();
    let mut field = false;
    let mut count = None;
    for (i, line) in source.lines().enumerate() {
        let line = line.trim();
        let number = i + 1;
        if line.is_empty() || line.starts_with("shape=") {
            continue;
        }
        if let Some(header) = line.strip_prefix('#') {
            if let Some((key, value)) = header.split_once('=') {
                match key.trim() {
                    "field" => {
                        ensure!(
                            !field && value.trim().eq_ignore_ascii_case("F2"),
                            "expected a single F2 field tag on line {number}"
                        );
                        field = true;
                    }
                    "rank" => {
                        ensure!(count.is_none(), "duplicate seed length on line {number}");
                        count = Some(
                            value
                                .trim()
                                .parse::<usize>()
                                .context("invalid seed length")?,
                        );
                    }
                    _ => {}
                }
            }
            continue;
        }
        let (index, values) = line
            .split_once(':')
            .with_context(|| format!("missing seed index on line {number}"))?;
        ensure!(
            index.trim().parse::<usize>().ok() == Some(terms.len()),
            "out-of-order seed index on line {number}"
        );
        let mut words = values.split_whitespace();
        let mut term = [0u128; 3];
        for factor in &mut term {
            let word = words
                .next()
                .with_context(|| format!("missing seed factor on line {number}"))?;
            *factor = u128::from_str_radix(word, 16)
                .with_context(|| format!("invalid hexadecimal seed factor on line {number}"))?;
        }
        ensure!(words.next().is_none(), "extra seed factor on line {number}");
        terms.push(term)
    }
    ensure!(
        field,
        "expected a JSON array or a scheme with a # field=F2 header"
    );
    ensure!(
        count.is_none_or(|n| n == terms.len()),
        "declared seed length does not match the term count"
    );
    Ok(terms)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn scheme_format_checks_tags_and_128_bit_words() {
        let header = "# field=F2\n# rank=1\nshape=raw\n";
        let good = format!("{header}0: a 10 {:x}", 1u128 << 127);
        assert_eq!(scheme(&good).unwrap(), [[10, 16, 1u128 << 127]]);
        for bad in [
            good.replace("F2", "F3"),
            good.replace("0:", "1:"),
            good.replace("rank=1", "rank=2"),
            format!("{good} 1"),
            format!("{header}0: f g 1"),
            format!("{header}0: 1 1"),
        ] {
            assert!(scheme(&bad).is_err());
        }
    }
}
