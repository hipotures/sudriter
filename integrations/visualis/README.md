# Bounded Visualis dashboards

`dashboard-history.patch` targets Visualis commit `691db7659dcefc9c7824b26a22c91870a6b86f72`. Apply it in a separate Visualis checkout and rebuild the server. Installing Sudriter alone leaves the running server unchanged.

```sh
patch=/home/user/DEV/sudriter/integrations/visualis/dashboard-history.patch
git apply --check "$patch"
git apply "$patch"
cargo test --locked -p visualis-server web::window::tests::dashboard_history_is_bounded_and_export_is_lossless -- --exact
```

Only `GET /api/v1/archives/{id}?latest_snapshots=true` samples history. The server budgets 10,000 documents and 16 MiB across linked runs. It reserves complete latest snapshot and inventory owners, then favors the first and last append observations, status transitions, step changes after plateaus and chart markers. It thins other whole documents at progressively coarser intervals. Headers include `X-Visualis-Sampled: true` when observations were omitted. The server withholds the incremental cursor near capacity so the next refresh replaces the displayed window. A final delta has reserved room to merge.

This is a display approximation. Dense changes can exceed the available budget. Mandatory documents and definitions must fit by themselves. Ordinary archive requests keep their original response limits. `GET /api/v1/exports/{id}` streams every observation. Storage, producer cadence and checkpoint timing are unchanged.
