# BREAKPOINT — P33 证明推进断点

## 口径（2026-11-29 21:00 修正，第四条，以本条为准）
**回到 BGS 原形：`PSPACE ⊆ OracleP codeOracle2`（需证，L6）+ 空间版切片机 `SliceGapStrictForO`（只要空间有界）⇒ 坍缩。**
- ✅ **不需要 Savitch**（L7 校正）：空间版只需 `m` 位计数器穷举 `2^m` 个证书，空间 `O(m+S)`，取 `d ≥ deg q` 即可。L7 的 `configCount_lt_certCount` 是算术钉子，不是障碍。
- ❌ 真正不可能的是**多项式时间版** `SliceGapStrictForOP`（= L2b G3 循环，证它是恒等于 BGS 自身）。
- 接口已定死：`CertSearch.lean:154 CertSearchable` + `:166 sliceGapStrictForO_of_certSearch`；L8 在造那台证书枚举机（1500–3000 行）。
- 旧口径保留：`SliceGapStrictFor`（无 oracle）全称为假（G7 `ae7cb00`）；`SliceOAssemble.lean`（单前提）留档不用。

## 当前洞清单（新口径）
- 洞#2 `ComputesBoolInSpace` 组合引理 ✅ `e546d95`
- 洞#3 `finitize` ℕ→Fin 桥 ✅ `79851f7`
- 洞#7 oracle 内联判定 ✅ `ae7cb00`（路线改成 O 版）
- 洞#1 设计判定 ✅ `ac23e85`（W 运行期，k≈64，AnsMachine 一台带相位）
- 洞4 A1 `wRead` ✅ `7c49ea8`（`WReadTM.lean`，375 行，EXIT=0）
- 洞4 A2/B/C ✅ **早已由旧轮次完成，不是缺口**（`UniformStepWire.lean:67 stepRTM`、`PhaseNoHalt`、`PhaseNoHaltD`、`UniformState/UniformStep`）；误派的重复线已全部 kill
- 洞4 D 重述 250–350：**已被 `stepRTM_run_glue`/`stepRTM_run_right` 覆盖，不再单列**
- 洞5 `AnsSpaceH` 算术 + 覆盖式布局 200–300
- 洞6 `LayoutInputTM` 九段 + 表展开 600–900
- 洞8 `AnsMachine` 一台带相位 + `SliceFinal` 收口 300–500

## 硬规矩（本轮新增）
1. 每开新线前先 `grep` 关键引理名，有等价件就复用，不重复造。
2. 验证命令**必须显式** `export PATH="$HOME/.elan/bin:$PATH"`（网关重启会把 elan 从 PATH 里冲掉，2026-11-29 20:0x 踩过）。
3. 每次派线/收线各改一次本文件。

## 待修清单（2026-11-29 20:41 起：红的先记，不阻塞主线）
- `PvsNP/DirDecodeTM.lean`：381 行未提交，17 error（该功能已由 `UniformState`/`UniformStep` 覆盖，可能直接弃用）
- `Audit.lean` / `PvsNP.lean` / `PvsNP/PhaseNoHalt.lean` 脏未提交，oleans 未建（gate 前清）
- 新增条目由各路收线时追加

## 优先级（20:41 Gary 定）：进度优先，完美靠后
- 主线：端到端打通到 `SliceGapStrictForO`；绕不过的列显式前提，不为修洞停线
- 验收：从「完美闭合」降为「能往下接」
- 未碰方向优先排：末端接线（三符号定型→SliceGap）、语义无条件化、终点空间账

_最后更新：2026-11-29 20:41_
