#!/usr/bin/env bash
# Run one small stage per invocation from this directory. The supplied tables
# permit any stage to be run independently after its build dependencies.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .scratch
export TMPDIR="$PWD/.scratch"
export RAYON_NUM_THREADS=4
compile() { rustc --edition 2024 -O "$1.rs" -o ".scratch/$1"; }
record() { ../publish orbit "SS4 replay $1" "${@:2}"; }
case "${1:-standalone}" in
  standalone)
    rustc --edition 2024 -O -C overflow-checks=yes ss4_rank25.rs -o .scratch/standalone
    record 'single file rank 25 proof with checked integer arithmetic' .scratch/standalone ;;
  check)
    bash build-cert.sh
    bash build-check.sh
    record 'transport DAG and all embedded SDT proofs' .scratch/check SS4-rank25.dag
    record 'seven invalid proof controls' .scratch/check SS4-rank25.dag reject ;;
  census)
    compile census
    record 'group stabilizers and both cover levels' .scratch/census ;;
  build)
    bash build-cert.sh
    bash build-rule.sh ;;
  early)
    record 'root direction orbit representatives' .scratch/rules first 23 5 0 1 512 rules1.csv verify
    record 'all anchored rank 22 representatives' .scratch/rules states2.csv 22 60 0 1 512 rules2.csv verify ;;
  initial)
    record 'rank 21 production first slice' .scratch/rules reps3.csv 21 5233 0 1 128 rules3.csv nocheck ;;
  retry)
    record 'rank 21 production retry' .scratch/rules reps3.csv 21 5233 0 1 512 rules3-retry.csv nocheck ;;
  anchored)
    record 'rank 21 anchored representatives' .scratch/rules states3.csv 21 6295 0 1 512 rules3-H.csv nocheck ;;
  initial-plan)
    compile plans
    record 'first mask families and local closures' .scratch/plans ;;
  harvest-a)
    record 'short-axis open descendants' .scratch/rules harvest all 10000 0 0 0 leaf open4A.csv ;;
  harvest-b7)
    record 'long-axis open descendants from 7 by 10' .scratch/rules harvest all 10000 7 1 0 leaf open4B7.csv ;;
  harvest-b8)
    record 'long-axis open descendants from 8 by 9' .scratch/rules harvest all 10000 8 1 0 leaf open4B8.csv ;;
  sample)
    compile sample
    record 'depth four deterministic edge sample' .scratch/sample
    record 'depth four first local slice' .scratch/rules sample4.csv 20 500 0 1 128 rules4.csv verify
    record 'depth four bounded retry' .scratch/rules sample4.csv 20 500 0 1 512 rules4-retry.csv verify
    compile stats
    record 'local rule entry counts' .scratch/stats ;;
  plans)
    compile plans
    record 'closed-child joint mask selection' .scratch/plans custom
    record 'unrestricted joint minima' .scratch/plans custom unlimited
    record 'joint minima with closed representatives' .scratch/plans custom closed ;;
  spans)
    compile span_census
    record 'SpanCut only diagnostic' .scratch/span_census ;;
  proof)
    record 'serialize graph and 194 SDT subproofs' .scratch/rules proof
    compile extract
    record 'extract arithmetic plan' .scratch/extract
    compile fresh
    record 'recompute leaf rules with a second implementation' .scratch/fresh SS4-rank25.plan q4-decisions.csv ;;
  package) bash package.sh ;;
  counts)
    compile count
    record 'exact expanded, canonical and transport counts' .scratch/count
    record 'compare state normalization to the production solver' .scratch/rules cross ;;
  intrinsic)
    compile intrinsic
    record 'all rank-colored maps at depths two and three' .scratch/intrinsic
    record 'all rank-colored maps on the final leaf set' .scratch/intrinsic leaves ;;
  *) echo "Unknown stage $1" >&2; exit 2 ;;
esac
