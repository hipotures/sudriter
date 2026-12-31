use super::*;
use generate::{Layout::*, wide_product};
#[derive(Args)]
pub struct Generator {
    #[command(subcommand)]
    source: Source,
    /// Change all three bases with a decimal or hexadecimal SplitMix64 seed.
    #[arg(long, global = true)]
    gl: Option<String>,
    #[arg(long, global = true)]
    out: Option<PathBuf>,
}
#[derive(Subcommand)]
enum Source {
    Mm {
        m: usize,
        n: usize,
        p: usize,
    },
    Ss {
        n: usize,
    },
    Us {
        n: usize,
    },
    Uu {
        n: usize,
    },
    /// Row-major strings of 0 (absent) and 1 (independent).
    Masked {
        m: usize,
        n: usize,
        p: usize,
        left: String,
        right: String,
        output: String,
    },
    Raw {
        file: PathBuf,
    },
}
// A shape is not an identity. Compare every coefficient before naming a product.
pub(super) fn label(t: &wide::Tensor) -> String {
    let [a, b, c] = t.dims;
    for n in 1..=a.min(b) {
        let (m, p) = (a / n, b / n);
        if m * n == a
            && p * n == b
            && m * p == c
            && generate::wide_mm(m, n, p).is_ok_and(|v| v == *t)
        {
            return format!("MM {m}×{n}×{p}");
        }
        if n * (n + 1) / 2 == a && a == b {
            for (name, model) in [
                ("SS", wide_product(n, n, n, Symmetric, Symmetric, Full)),
                ("US", wide_product(n, n, n, Upper, Symmetric, Full)),
                ("UU", wide_product(n, n, n, Upper, Upper, Upper)),
            ] {
                if model.is_ok_and(|v| v == *t) {
                    return format!("{name} {n}×{n}");
                }
            }
        }
    }
    format!("Tensor {a}×{b}×{c}")
}
fn mask(s: &str) -> Result<Vec<bool>> {
    s.bytes()
        .map(|b| match b {
            b'1' => Ok(true),
            b'0' => Ok(false),
            _ => bail!("mask must contain only 0 or 1"),
        })
        .collect()
}
impl Generator {
    pub fn run(self) -> Result<()> {
        let t: wide::Tensor = match self.source {
            Source::Mm { m, n, p } => generate::wide_mm(m, n, p)?,
            Source::Ss { n } => wide_product(n, n, n, Symmetric, Symmetric, Full)?,
            Source::Us { n } => wide_product(n, n, n, Upper, Symmetric, Full)?,
            Source::Uu { n } => wide_product(n, n, n, Upper, Upper, Upper)?,
            Source::Masked {
                m,
                n,
                p,
                left,
                right,
                output,
            } => wide_product(
                m,
                n,
                p,
                Mask(&mask(&left)?),
                Mask(&mask(&right)?),
                Mask(&mask(&output)?),
            )?,
            Source::Raw { file } => serde_json::from_slice(&fs::read(file)?)?,
        };
        let value = if let Some(seed) = self.gl {
            let s = if let Some(hex) = seed.strip_prefix("0x") {
                u64::from_str_radix(hex, 16)?
            } else {
                seed.parse()?
            };
            let (changed, maps, inverse) = generate::wide_dense(t, s)?;
            let mut out = serde_json::to_value(changed)?;
            out["matrix_rows"] = json!(maps);
            out["inverse_rows"] = json!(inverse);
            out["seed"] = json!(format!("0x{s:016x}"));
            out["generator"] = json!("SplitMix64");
            out["basis"] = json!("dense");
            out
        } else {
            serde_json::to_value(t)?
        };
        if let Some(path) = self.out {
            atomic(&path, &serde_json::to_vec_pretty(&value)?, false)?
        } else {
            println!("{value}")
        }
        Ok(())
    }
}
