#!/usr/bin/env bash
# Run from a checkout containing tests/ss4-model*.json and the Visualis wrapper.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
build=$(mktemp -d "$PWD/.build.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
tag=${build##*.}
run_ss4_check() {
    local src=$1 out=$2 purpose=$3 edition=${4:-2021}
    rustc --edition "$edition" -O "$src.rs" -o "$build/$src"
    ../publish lifting "SS4 $purpose ($tag)" "$build/$src" | tee "$out.txt"
}
run_ss4_check small small 'exact quotient lifts versus small tensor BFS'
run_ss4_check code_bfs code-bfs 'parity counting cuts versus small subspace BFS'
run_ss4_check bound bound 'rank 25 and C-line rank 24 certificates'
run_ss4_check census census 'GL conjugacy orbits, covers and quotient intervals'
run_ss4_check envelope envelope 'closed input flip components and projected minors'
run_ss4_check replay replay 'seed 41 replay with independently checked minor obstructions' 2024
run_ss4_check flips flips 'all C quotient flip and merge closures'
