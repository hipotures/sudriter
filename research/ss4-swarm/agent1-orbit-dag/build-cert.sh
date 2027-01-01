#!/usr/bin/env bash
# The solver and the extracted verifier share only the production certificate
# library. Compile it from the workspace source against installed dependencies.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .scratch
export TMPDIR="$PWD/.scratch"
deps="../../../target/release/deps"
args=()
for dep in anyhow rayon serde serde_json sha2 zstd; do
  recent=
  for lib in "$deps"/lib"${dep}"-*.rlib; do
    if [[ -z "$recent" || "$lib" -nt "$recent" ]]; then recent="$lib"; fi
  done
  [[ -f "$recent" ]] || { echo "Missing release dependency $dep" >&2; exit 1; }
  args+=(--extern "$dep=$recent")
done
rustc --edition 2024 -O -L dependency="$deps" "${args[@]}" --crate-type rlib --crate-name sudriter_cert ../../../crates/sudriter-cert/src/lib.rs -o .scratch/libsudriter_cert.rlib
