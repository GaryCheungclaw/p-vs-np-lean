# VERIFY_RUNS — append-only log of scripts/reproduce.sh

## 2026-12-04 02:29:11 CST — PvsNP.CollapseExactD0Final

| 模块 | 内核 | RC | 条数 | 耗时 | 峰值内存 |
|---|---|---|---|---|---|
| PvsNP.CollapseExactD0Final | lake build | 0 (ok) | - | 2s | 689 MB |
| PvsNP.CollapseExactD0Final | leanexport | 0 (ok) | 0 lines (0B) | 73s | 5818 MB |
| PvsNP.CollapseExactD0Final | con-leche --verified --jobs=2 | 1 (FAIL) | - | 1s | 0 MB |
| PvsNP.CollapseExactD0Final | con-ron --jobs=2 | 3 (FAIL) | - | 1s | 0 MB |
| PvsNP.CollapseExactD0Final | lean4lean (olean replay) | 1 (FAIL) | - | 4s | 690 MB |
| PvsNP.CollapseExactD0Final | leanchecker (olean replay) | 0 (ok) | - | 6s | 2739 MB |


> 上表是一次 invalid 运行：脚本当时把 leanexport 的 stdout 写进了日志文件而不是 ndjson，
> 三个检查器读到空文件故全 FAIL。脚本已修（RUN_STDOUT 重定向），下面为修复后的重跑。

## 2026-12-04 02:37:06 CST — PvsNP.CollapseExactD0Final

| 模块 | 内核 | RC | 条数 | 耗时 | 峰值内存 |
|---|---|---|---|---|---|
| PvsNP.CollapseExactD0Final | lake build | 0 (ok) | - | 2s | 691 MB |
| PvsNP.CollapseExactD0Final | leanexport | 0 (ok) | 43199977 lines (2.3G) | 64s | 6186 MB |
| PvsNP.CollapseExactD0Final | con-leche --verified --jobs=2 | 0 (ok) | 397993 | 134s | 2814 MB |
| PvsNP.CollapseExactD0Final | con-ron --jobs=2 | 0 (ok) | 397993 | 63s | 4967 MB |
| PvsNP.CollapseExactD0Final | lean4lean (olean replay) | 1 (FAIL) | - | 6s | 692 MB |
| PvsNP.CollapseExactD0Final | leanchecker (olean replay) | 0 (ok) | - | 11s | 2930 MB |


> 峰值内存按进程树 RSS 求和，共享 mmap 页重复计入，比单进程 footprint 偏高（如 export 6.2 GB vs 单进程 132 MB）。
