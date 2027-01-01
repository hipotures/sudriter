#!/usr/bin/env bash
# Assemble the standalone review source from the proof routines and both models.
set -euo pipefail
cd "$(dirname "$0")"
{
    cat <<'RUST'
//! Check the finite hypotheses for the SS4 rank-26 proof and two length-32 models.
//! Compile with rustc --edition 2024 -O -C overflow-checks=yes ss4_26.rs -o check
//! See SS4-26-proof-v1.md for the implication from support data to word counts.
#![crate_name = "ss4_26"]
RUST
    sed -n '2,/^type Matrix =/p; /^fn contractions(/,/^#\[derive/{ /^#\[derive/!p; }; /^\/\/ E nonempty/,/^impl Facts/{ /^impl Facts/!p; }' verify_cover.rs
    echo 'mod direct26 {'
    sed '/^pub(super) fn check_bfs/,$d' direct26.rs
    echo '}'
    echo 'const MODELS: [[[u16;3];32];2] = ['
    cat ../../../tests/ss4-model.json
    echo ','
    cat ../../../tests/ss4-model-2.json
    echo '];'
    cat <<'RUST'
fn main() {
    direct26::prove();
    let target = products();
    for model in MODELS {
        let mut table = [0u16; 100];
        for [a,b,c] in model {
            assert!((1..1024).contains(&a) && (1..1024).contains(&b) && c != 0);
            for i in 0..10 {for j in 0..10 {
                if (a>>i)&(b>>j)&1 != 0 {table[10*i+j] ^= c;}
            }}
        }
        assert_eq!(table.as_slice(),target.as_slice());
    }
    println!("Both length-32 models agree on all 100 products. Certified interval [26,32].");
}
RUST
} > ss4_26.rs
rustfmt --edition 2024 ss4_26.rs
