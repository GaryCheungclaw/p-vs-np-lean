# 重复产物（2026-12-04 04:00）

两条子线独立解了同一张卡（restriction_generic + 全随机自校正），产生同名定理：

- 保留：`PvsNP/RestrictionGeneric.lean`（主控验收，编译通过，482 行）
- 移出：`SelfCorrectionRand.lean`（同题另一解，586 行）

两个文件都定义 `selfCorrection_random` 等同名定理，同时 import 会撞。保留一份即可。
追加：RouteWilliams2.lean（同名 E1 另一解，未进 import 图）
- 追加：`SelfCorrectionRand.lean`（再次出现，第二次归档）、`RouteWilliams3.lean`（E1 第三份变体）
- 追加：`LapEq_dup_n38.lean`（与 LapMachine 外部改写版重复；后者已含 `n_scan_run/n_scan2_run/n_back_run` + `lap_run_closed`，两者同名定理冲突）
