# L231 · `Fin 4` 层整机 `run`：5′ 单步相走通并接 6′ 带形路由

**文件**：`PvsNP/MulVarBlockSim4Run.lean`（新，不改任何已存在 `.lean`）
**namespace**：`PvsNP.BlockSim4Run`
**gate**：`lake env lean PvsNP/MulVarBlockSim4Run.lean` → `EXIT=0`，零 `sorry`。
**公理**：`bs4_stepPhase_run/many/bs4_loop_inv` ⊆ `{propext}`；
`f4_step_to_write_run/f4_many_to_write_run` ⊆ `{propext, Quot.sound}`（路由引 L228 `routeStepWrite_block_nil`）。

## 做了什么（L196 `stepPhase_*` 搬到 `Fin 4`）

| 名字 | 内容 |
|---|---|
| `bs4_stepPhaseIn/Out` | `:= bz M e c`（同一函数；出口即下一轮入口）；`_ph/_q/_left/_head/_right` 全 `rfl` |
| `bs4_stepPhase_run` | **11** 步：入口 → `bs4_stepPhaseOut M e (M.step c)`（底层 L222 `bz_step`） |
| `bs4_stepPhase_run_ph` | `r0 → 11 步 → r0` |
| `bs4_stepPhase_many` | **11*n** 步：入口 → `M.run n c` 出口（底层 L222 `blockSim4_run`） |
| `bs4_loop_inv` | 形状复原 ∧ `ph = r0` ∧ `q = (M.run n c).state` |
| `bandOf` / `bandOf_bz` | 整带 `left.reverse ++ head :: right` 及其 `bz` 逐字展开（`rfl`） |
| `f4_step_to_write_run` | **整条**：`∃ l6, l6.map blockCode = wmL :: pack t ++ [wmR]` ∧ `run 11 entry = out (M.step c)` ∧ `ph=r0` ∧ `q` 一致 ∧ **出口整带逐字展开** |
| `f4_many_to_write_run` | `11*n` 步版 |
| `bs4_stepPhase_steps_const` | `κ = 11` 常数口径 |

## 关键结构

`f4_step_to_write_run` 把三件拼起来：

1. L228 `routeStepWrite_block_nil`（**无条件**）⇒ 6′ 真带 `wmL :: pack t ++ [wmR]` 有 `Fin 4` 源格；
2. L222 `bz_step`（`11` 步 = `M` 一步）⇒ 5′ 入口跑到 6′ 入口形状；
3. `bandOf_bz` ⇒ 出口整带逐字（左块倒序 ++ 新头块四格 ++ 右块），供 6′ 写回机消费。

## 诚实边界

* **只做「内部」模拟**：入口需 `¬ M.halted c` + `Safe M c`（目标块存在）。
  L222 的 `padCfgLR` 是**整块**补白（一次 4 格，`%4` 不破），与 L196 的逐格 `padCfg` 补白账
  不同；本卡因此**不**给补白单调性，只给形状复原。补白账见 L222 `padCfgLR_cells*`。
* 6′ 带内容 `pack t` 随实际配置走，本卡把它参数化（`t` 任意）；不声称 6′ 写回机 `run` 本身。
* 环境坑沿用 L228：`namespace PvsNP` 内非限定 `simCells`/`pack` 可能解析到数值版，
  本文件一律写全限定 `InterpBSeg2c.*`、`InterpBMachineWrite.wmL/wmR`。
* `MulVarBlockSim4Wire.olean` 未预编，先 `lake env lean -o .lake/build/lib/lean/PvsNP/MulVarBlockSim4Wire.olean …`（`EXIT=0`）。
