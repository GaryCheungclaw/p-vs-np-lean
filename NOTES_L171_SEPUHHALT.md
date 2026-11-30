# L171 · 消掉 `hS`（`sepU` 段全程不停机）— 零假设版

**结论**：`sepU_hhalt` 成 ✅；`mulRound_run_uncond` / `sepAdd_run_uncond` /
`sepAdd_no_halt_uncond` / `sepU_last_not_halted` 都在。
文件：`PvsNP/MulVarRoundHalt.lean`（241 行，`lean` 直接编译 EXIT=0，零 sorry/admit；
`#print axioms` 只有 `propext / Quot.sound / Classical.choice`）。

## 1. 走了哪条路

**没走终点法**（`no_halt_of_endpoint`），走的是**逐相状态**（L164 §3 的第 2 条的简化版，
但不是搭 `no_halt_of_phase_inv` 的通用框架，而是直接算三相中途状态）。

原因：终点法要求「第 `sepSteps-1` 步没停机」。要证明这一点必须知道第 `sepSteps-1` 步
的**状态**，而那等于把 `sepU_run` 的分段复跑一遍（`sepU_run_succ` 里的 h1..h6 都是局部
`have`，没导出）。与其重跑一遍再转成终点，不如直接把「每一相的状态都不是 `halt0`/`bad`」
一次证完 —— 三相区间正好盖满 `i < sepSteps`，不需要任何端点假设。

## 2. 交付的引理（全部在 `namespace PvsNP.MulVarRoundHalt`）

| 定理 | 内容 |
|---|---|
| `not_halted_sepU_of_state` | `state ≠ halt0 ∧ state ≠ bad ⇒ ¬ halted` |
| `rep_add` | `hw^{n+m} = hw^n ++ hw^m`（本仓库没有 `List.replicate_add`，自备） |
| `write_phase` | 写相：`run (m+1+k) = cfS (write (c-k)) (hw^k ++ hx :: hw^m ++ hz :: L₁) [hz]`，`k ≤ c` |
| `sweep_nohalt` | 扫回相：吃 `hw`/`hx` 的 `u`（加当前格 `a`）期间状态恒 `sweep`，覆盖 `k ≤ u.length+1` |
| `write0_step` | `write 0` 撞 `hz` → `sweep`（`x0` 变新读头） |
| **`sepU_hhalt`** | `∀ i < sepSteps, ¬ halted (run i (sepStart m L₁))`，**零前提** |
| `sepU_hhalt_cfS` | 同上，显式 `cfS` 形状（`sepStart` 是 abbrev） |
| `sepU_last_not_halted` | 原 `hS` 本身（第 `sepSteps-1` 步不停机），无条件 |
| `sepAdd_run_uncond` / `sepAdd_no_halt_uncond` | 原定理去掉 `hS`（`hS := sepU_hhalt … (sepSteps-1) (… )` 一行） |
| **`mulRound_run_uncond`** | 原 `mulRound_run` 的**完全无条件**版 |

`sepU_hhalt` 的三相划分（`sepSteps = 2m+2c+4`）：

| 指标区间 | 状态 | 用谁 |
|---|---|---|
| `i ≤ m` | `scan` | `walkR_scan`（配 `rep_add` 拆右带） |
| `m < i ≤ m+1+c` | `write (c-k)` | `write_phase`（新证，`k = i-(m+1)`） |
| `m+c+2 ≤ i < sepSteps` | `sweep` | `write0_step` + `sweep_nohalt`（`k = i-(m+c+2) ≤ c+m+1`） |

`c = 0` 与 `c = c'+1` 两支分开：转身那格分别是 `hx` / `hw`（`sweep_nohalt` 的 `(A = hw ∨ A = hx)` 前提）。

## 3. 剩下什么

- **没有剩下**。`hS`（及其在 `sepAdd_run` / `sepAdd_no_halt` / `mulRound_run` 里的出现）
  全部由 `sepU_hhalt` 喂掉，且没改任何已存在 `.lean`。
- 原 `MulVarRound.lean` 里 `sepU_no_halt` / `sepAdd_*` / `mulRound_run` 的 `hS` 形参签名
  保留原样（不动老文件）；下游直接换用本文件的 `*_uncond` 即可。
- 提醒：`sepAdd_run_uncond` 等在**新命名空间** `PvsNP.MulVarRoundHalt` 下，
  落地新块层 `hhalt` 时 import `PvsNP.MulVarRoundHalt` 即可。

## 4. 坑（给下一位）

1. `List.cons_append` 的方向是 `(a :: as) ++ bs = a :: (as ++ bs)`（`::` 比 `++` 紧）。
   想把 `hw :: (l₁ ++ l₂)` 变成 `(hw :: l₁) ++ l₂` 要 `rw [← List.cons_append]`。
2. 本仓库**没有** `List.replicate_add`（`unknown constant`）；`List.replicate 0 x = []` 是 `rfl`。
3. `rw [hR]` 不会展开 `abbrev`；要先用 `show` 把 LHS 写成展开形，再 `rw`。
4. `rw` 收尾时对「`cfS q L []` vs `cfS q L [hz]`」或「`rep 0 hw ++ X` vs `X`」这类
   **可定义相等**不自动关目标，补一行 `rfl`。
5. `omega` 看不见 `[].length` / `(a::as).length`，先 `simp only [List.length_nil]` / `[List.length_cons] at hk`。
