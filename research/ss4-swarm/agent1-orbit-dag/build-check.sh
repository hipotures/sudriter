#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .scratch
export TMPDIR="$PWD/.scratch"
deps="../../../target/release/deps"
rayon=
for lib in "$deps"/librayon-*.rlib; do
  if [[ -z "$rayon" || "$lib" -nt "$rayon" ]]; then rayon="$lib"; fi
done
rustc --edition 2024 -O -L dependency="$deps" --extern sudriter_cert=.scratch/libsudriter_cert.rlib --extern rayon="$rayon" check.rs -o .scratch/check
