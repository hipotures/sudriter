#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .scratch
export TMPDIR="$PWD/.scratch"
rustc --edition 2024 -O bundle.rs -o .scratch/bundle
../publish orbit 'SS4 bundle standalone Rust verifier with the exact cover plan' .scratch/bundle
rustfmt --edition 2024 ss4_rank25.rs
rustc --edition 2024 -O -C overflow-checks=yes ss4_rank25.rs -o .scratch/standalone
../publish orbit 'SS4 verify the self-contained Rust lower bound with overflow checks enabled' .scratch/standalone
