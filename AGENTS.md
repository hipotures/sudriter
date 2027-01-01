# Sudriter Agent Guidelines

- Always commit and push to the remote branch (`git push`) after completing a main modification (once the relevant checks/tests pass).
- Stage only files/hunks belonging to the modification; do not scoop up unrelated pre-existing edits or untracked files without asking.
- After modifying CLI or runtime code, rebuild `target/release/sudriter` (preserving `--features cuda` if the existing binary has CUDA, checking `.local/env` and any local nightly device compiler for `SUDRITER_NV_RUSTC`).
