//! SDT v1. One checksummed zstd frame followed by a skippable frame
//! carrying a SHA-256 transport digest. The inner header binds the input.
use super::*;
use anyhow::{Context, Result, bail, ensure};
use sha2::{Digest, Sha256};
use std::io::{Read, Write};

pub const MAX_BYTES: usize = 16 << 20;
const TRAILER: [u8; 8] = [0x50, 0x2a, 0x4d, 0x18, 32, 0, 0, 0];
fn binding(t: &TensorF2, r: usize) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"SuDriTeR-v1");
    h.update(t.dims.map(|x| x as u8));
    h.update((r as u64).to_le_bytes());
    for x in &t.bits {
        h.update(x.to_le_bytes())
    }
    h.finalize().into()
}
struct Output<W> {
    out: W,
    size: usize,
}
impl<W: Write> Output<W> {
    fn put(&mut self, buf: &[u8]) -> Result<()> {
        self.size += buf.len();
        ensure!(self.size <= MAX_BYTES, "raw proof exceeds policy");
        self.out.write_all(buf)?;
        Ok(())
    }
    fn int(&mut self, mut x: usize) -> Result<()> {
        let mut a = [0u8; 10];
        let mut k = 0;
        while x >= 128 {
            a[k] = x as u8 | 128;
            k += 1;
            x >>= 7
        }
        a[k] = x as u8;
        self.put(&a[..=k])
    }
    fn list(&mut self, xs: &[u8]) -> Result<()> {
        self.int(xs.len())?;
        self.put(xs)
    }
    fn node(&mut self, p: &Step, d: usize) -> Result<()> {
        ensure!(d <= 48, "excessive proof depth");
        match p {
            Step::Flat(a) => self.put(&[1, *a])?,
            Step::Contract(a, h) => {
                self.put(&[2, *a])?;
                self.int(*h as usize)?
            }
            Step::Dual(a, v) => {
                self.put(&[3, *a])?;
                self.int(v.len())?;
                for &(h, w) in v {
                    self.int(h as usize)?;
                    self.int(w as usize)?
                }
            }
            Step::Span(k) => self.put(&[4, *k])?,
            Step::Weight(k) => self.put(&[5, *k])?,
            Step::Labels(v) => {
                self.put(&[6])?;
                self.list(v)?
            }
            Step::Four(v) => {
                self.put(&[7])?;
                self.list(v)?
            }
            Step::Restricted(xs, v) => {
                self.put(&[8])?;
                self.int(xs.len())?;
                for (a, x, child) in xs {
                    self.put(&[*a])?;
                    self.int(*x as usize)?;
                    self.node(child, d + 1)?
                }
                self.list(v)?
            }
            Step::Project(a, map, child) => {
                self.put(&[9, *a])?;
                self.int(map.len())?;
                for &x in map {
                    self.int(x as usize)?
                }
                self.node(child, d + 1)?
            }
            Step::Cover(a, h, v) => {
                self.put(&[10, *a])?;
                self.int(*h as usize)?;
                self.int(v.len())?;
                for child in v {
                    self.node(child, d + 1)?
                }
            }
            Step::Grid(g) => {
                self.put(&[11, g.conflict])?;
                for h in g.masks {
                    self.int(h as usize)?
                }
                self.int(g.cells.len())?;
                for child in &g.cells {
                    if let Some(c) = child {
                        self.node(c, d + 1)?
                    } else {
                        self.put(&[0])?
                    }
                }
                self.int(g.removals.len())?;
                for &(a, i) in &g.removals {
                    self.int((i as usize) * 2 + a as usize)?
                }
            }
        }
        Ok(())
    }
}
/// Emission is intentionally separate from semantic verification.
pub fn encode(t: &TensorF2, r: usize, p: &Step) -> Result<(Vec<u8>, usize)> {
    t.validate()?;
    let mut encoder = zstd::stream::Encoder::new(Vec::new(), 1)?;
    encoder.include_checksum(true)?;
    let mut w = Output {
        out: encoder,
        size: 0,
    };
    w.put(b"SDT\x01")?;
    w.put(&binding(t, r))?;
    w.node(p, 0)?;
    let mut bytes = w.out.finish()?;
    let hash = Sha256::digest(&bytes);
    bytes.extend(TRAILER);
    bytes.extend(hash);
    ensure!(bytes.len() <= MAX_BYTES, "compressed proof exceeds policy");
    Ok((bytes, w.size))
}
struct Input<'a> {
    bytes: &'a [u8],
    objects: usize,
}
impl<'a> Input<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (x, y) = self.bytes.split_at_checked(n).context("truncated proof")?;
        self.bytes = y;
        Ok(x)
    }
    fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }
    fn int(&mut self, limit: u32) -> Result<u32> {
        let mut x = 0u64;
        for i in 0..5 {
            let b = self.byte()?;
            x |= ((b & 127) as u64) << (7 * i);
            if b < 128 {
                ensure!((i == 0 || b != 0) && x <= limit as u64, "bad integer");
                return Ok(x as u32);
            }
        }
        bail!("oversized varint")
    }
    fn list(&mut self) -> Result<Vec<u8>> {
        let n = self.int(MAX_BYTES as u32)?;
        Ok(self.take(n as usize)?.to_vec())
    }
    fn node(&mut self, d: usize) -> Result<Step> {
        self.objects += 1;
        ensure!(d <= 48 && self.objects <= 262144, "proof limit");
        let key = self.byte()?;
        Ok(match key {
            1 => Step::Flat(self.byte()?),
            2 => Step::Contract(self.byte()?, self.int(u32::MAX)?),
            3 => {
                let a = self.byte()?;
                let mut v = vec![];
                for _ in 0..self.int(4095)? {
                    v.push((self.int(4095)?, self.int(65535)? as u16))
                }
                Step::Dual(a, v)
            }
            4 => Step::Span(self.byte()?),
            5 => Step::Weight(self.byte()?),
            6 => Step::Labels(self.list()?),
            7 => Step::Four(self.list()?),
            8 => {
                let mut b = vec![];
                for _ in 0..self.int(65535)? {
                    b.push((self.byte()?, self.int(u32::MAX)?, self.node(d + 1)?))
                }
                Step::Restricted(b, self.list()?)
            }
            9 => {
                let a = self.byte()?;
                let mut m = vec![];
                for _ in 0..self.int(32)? {
                    m.push(self.int(u32::MAX)?)
                }
                Step::Project(a, m, Box::new(self.node(d + 1)?))
            }
            10 => {
                let a = self.byte()?;
                let h = self.int(2047)?;
                let mut v = vec![];
                for _ in 0..self.int(1024)? {
                    v.push(self.node(d + 1)?)
                }
                Step::Cover(a, h, v)
            }
            11 => {
                let conflict = self.byte()?;
                let masks = [self.int(511)?, self.int(511)?];
                let mut cells = vec![];
                for _ in 0..self.int(65536)? {
                    cells.push(if self.bytes.first() == Some(&0) {
                        self.byte()?;
                        None
                    } else {
                        Some(self.node(d + 1)?)
                    })
                }
                let mut removals = vec![];
                for _ in 0..self.int(512)? {
                    let x = self.int(511)?;
                    removals.push(((x & 1) as u8, (x >> 1) as u16))
                }
                Step::Grid(Grid {
                    masks,
                    cells,
                    removals,
                    conflict,
                })
            }
            _ => bail!("unknown proof opcode"),
        })
    }
}
pub fn decode(t: &TensorF2, r: usize, input: &[u8]) -> Result<(Step, usize)> {
    t.validate()?;
    ensure!(
        (41..=MAX_BYTES).contains(&input.len()),
        "invalid proof length"
    );
    let (z, trailer) = input.split_at(input.len() - 40);
    ensure!(
        trailer[..8] == TRAILER && Sha256::digest(z)[..] == trailer[8..],
        "transport digest mismatch"
    );
    let mut decoder = zstd::stream::read::Decoder::with_buffer(z)?.single_frame();
    decoder.window_log_max(24)?;
    let mut buf = vec![];
    decoder
        .by_ref()
        .take(MAX_BYTES as u64 + 1)
        .read_to_end(&mut buf)?;
    ensure!(
        buf.len() <= MAX_BYTES && decoder.finish().is_empty(),
        "extra or oversized frame"
    );
    let mut c = Input {
        bytes: &buf,
        objects: 0,
    };
    ensure!(
        c.take(4)? == b"SDT\x01" && c.take(32)? == binding(t, r),
        "wrong tensor, cap or version"
    );
    let proof = c.node(0)?;
    ensure!(c.bytes.is_empty(), "unconsumed proof steps");
    Ok((proof, buf.len()))
}
pub fn verify_bytes(t: &TensorF2, r: usize, input: &[u8]) -> Result<(Step, usize)> {
    let (p, n) = decode(t, r, input)?;
    verify(t, r, &p)?;
    Ok((p, n))
}
