# CORE GATE — 6-cube 25 点链（Width3Capacity7*）

`verify_core_width3.sh` 是 `verify_all.sh` 的**子集门**，只覆盖 6-cube 25 点这条链，用于改完这条链后 2~5 分钟自证；全库校验仍以 `verify_all.sh` 为准。

**覆盖（7 条，按 import 依赖排序）**
1. `Width3Capacity7Tables` — 两张 16 点表穷举（全清单最重，限时单独放宽到 600s）
2. `Width3Capacity7Extremal` — 极值核
3. `Width3Capacity7Assembly` — `assembly_25_le_310`
4. `Width3Capacity7Witness310` — 310 见证
5. `Width3Capacity7Exact` — `exact_max_306`
6. `Width3Capacity7Cor158` — 无序对 ≤153 <158 推论
7. `Width3Capacity7Summary` — 链尾摘要（import Cor158）

**不覆盖**：`Width3Capacity7`/`Witness`/`Face`（本链不依赖）、`Width3Capacity{5,6,8,9,10,11}*`、Haken/Resolution 全链、以及其余 100+ 条。

**实测一次**：2026-12-06 22:34 跑，7 passed / 0 failed，**510s**——但当时有另一条 `Width3Capacity9Face` 并发编译 + gateway 高负载，Tables 单条吃了 405s（空载实测 216s）。空载预期约 5 分钟；并发时约 8.5 分钟。`LIMIT` 默认 400s，Tables 单独 600s（注释写明原因）。

**行为**：与 `verify_all.sh` 相同——逐条 `timeout $LIMIT lake env lean`、PASS/FAIL、失败打印前 3 条错误并 `exit 1`、末尾 `N passed, M failed`。

**关系**：子集，不是替代。全库 **152 条**仍跑 `verify_all.sh`（约 25-27 分钟；2026-12-07 00:10 awk 实测）。
