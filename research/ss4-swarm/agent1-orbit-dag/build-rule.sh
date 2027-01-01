#!/usr/bin/env bash
# Compile the production dispatcher directly from the workspace. Its dependencies
# must already be built with the same compiler, e.g. by a release CLI build.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .scratch
export TMPDIR="$PWD/.scratch"
deps="../../../target/release/deps"
args=()
for dep in anyhow rayon serde; do
  recent=
  for lib in "$deps"/lib"${dep}"-*.rlib; do
    if [[ -z "$recent" || "$lib" -nt "$recent" ]]; then recent="$lib"; fi
  done
  [[ -f "$recent" ]] || { echo "Missing release dependency $dep" >&2; exit 1; }
  args+=(--extern "$dep=$recent")
done
rustc --edition 2024 -O --extern sudriter_cert=.scratch/libsudriter_cert.rlib -L dependency="$deps" "${args[@]}" rules.rs -o .scratch/rules
