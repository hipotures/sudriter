//! In-memory size and compatibility test against the unmodified certificate library.
//! The private 0xff byte is only a placeholder in this research experiment.
use super::{contractions, facts, products};
use sudriter_cert::{Step, TensorF2, checkpoint_steps, directions, read_checkpoint_steps, verify};
const MIXED: u8 = 0xff;
const HEADER: [u8; 5] = [10, 0, 40, 128, 4];

fn mixed(child: &TensorF2) -> bool {
    // Only the known fixed shape is supported by this scratch adapter.
    if child.dims != [9, 10, 16] || child.bits.len() != 90 {
        return false;
    }
    let p: Vec<u16> = child
        .bits
        .iter()
        .map(|&x| u16::try_from(x).unwrap())
        .collect();
    facts(&contractions(&p, 9, 10, 16)).is_some_and(|f| f.excludes(23))
}

// This checks only the specific SS4 tree, with its input and cap fixed by probe().
fn replay(t: &TensorF2, body: &[u8]) -> Option<(usize, usize)> {
    if body.len() != 1029
        || body[..5] != HEADER
        || t.dims != [10, 10, 16]
        || sudriter_cert::rank(t.contraction(0, 40)) == 0
    {
        return None;
    }
    let dirs = directions(10, 40);
    if dirs.len() != 512 {
        return None;
    }
    let mut old = 0;
    let mut new = 0;
    for (x, leaf) in dirs.into_iter().zip(body[5..].chunks_exact(2)) {
        let child = t.quotient(0, x);
        match leaf {
            [18, 2] if verify(&child, 23, &Step::PairPacking(2)).is_ok() => old += 1,
            [MIXED, 2] if mixed(&child) => new += 1,
            _ => return None,
        }
    }
    Some((old, new))
}
pub(super) fn probe() {
    let t = TensorF2 {
        dims: [10, 10, 16],
        bits: products().into_iter().map(u32::from).collect(),
    };
    t.validate().unwrap();
    let template = Step::Cover(0, 40, vec![Step::PairPacking(2); 512]);
    let mut body = checkpoint_steps(&template).unwrap();
    assert_eq!(read_checkpoint_steps(&body).unwrap(), template);
    assert_eq!(body[..5], HEADER);
    assert_eq!(body.len(), 1029);
    assert!(replay(&t, &body).is_none());
    // Classify all 512 with the production checker before changing bytes in memory.
    let mut rejected = 0;
    for (x, slot) in directions(10, 40)
        .into_iter()
        .zip(body[5..].chunks_exact_mut(2))
    {
        assert_eq!(slot, [18, 2]);
        if let Err(e) = verify(&t.quotient(0, x), 23, &Step::PairPacking(2)) {
            assert_eq!(e.to_string(), "pair packing distance");
            rejected += 1;
            slot[0] = MIXED;
        }
    }
    assert_eq!(rejected, 60);
    assert!(read_checkpoint_steps(&body).is_err());
    let (old, new) = replay(&t, &body).unwrap();
    assert_eq!((old, new), (452, 60));
    assert!(replay(&t, &body[..body.len() - 1]).is_none());
    let mut invalid = body.clone();
    invalid[2] ^= 1;
    assert!(replay(&t, &invalid).is_none());
    invalid = body.clone();
    invalid[6] = 1;
    assert!(replay(&t, &invalid).is_none());
    println!(
        "Raw body bytes {}. Checkable leaves under production PairPacking {old}. Scratch mixed leaves {new}.",
        body.len()
    );
    println!(
        "Stock decoder rejected the private tag. Scratch replay rejected truncation, wrong cover, wrong axis and all-PairPacking template."
    );
}
