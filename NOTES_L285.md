# L285 · 任务 A：`MvFrontCompactEndRun.lean` 收尾（`driver_costE` + 短行停机端）

**状态：文件 `lake env lean` EXIT=0，零 sorry，公理 ⊆ {propext, Classical.choice, Quot.sound}。**
文件：`PvsNP/MvFrontCompactEndRun.lean`（257 行）。

## 修改前的两条 error 与定性

1. `:161 driver_costE` —— `linarith failed`，目标 `3m²+22m ≤ (3m+2)²`。
   **不是 heartbeat，是这条不等式在 ℚ 上为假**：两式差 `6m²−10m+4`，在 `m = 5/6` 取 `−1/6`。
   任何 `nlinarith/linarith/omega` 单独都证不出（`omega` 也覆盖不了二次项）。
   → 修法：用 ℕ 的离散性分档（见下）。
2. `:174 drvE_halt_short` —— `timeout at whnf`。
   **不是 heartbeat 问题，是陈述错了**：它声称「从 `pre` 相位 5 步内停机」，但 5 步是
   `drvE_end_halt` 从 **`done` 相位**起算的账。从 `pre` 起还要先走 `pre→up0→up…→back→scan…`。
   `#eval` 实测真实步数 = `2L+4`（L=1,2,3 → 6/8/10）。`exact drvE_end_halt …` 相位不匹配，
   elaborator 去 whnf `driverE.run 5` 撞 400 万 heartbeat 上限。
   → 修法：重写为 `drvE_halt_row1/2/3` 三条，从 `pre` 起给完整闭式 + 停机。

## 改动的陈述（逐条）

| 名字 | 改前 | 改后 |
|---|---|---|
| `driver_costE` | `nlinarith [Nat.zero_le m]`（失败） | `rcases m with _\|_\|k`，`m=0,1` 手算，`m≥2` 写 `k+2`，差 `6k²+14k+8 ≥ 0` 用 `nlinarith` |
| `drvE_halt_short`（删） | `run 5 ⟨pre, [], u1, u2::u3::none::P⟩` 停机（**假**） | —— |
| `drvE_halt_row1` | — | `run 6 ⟨pre, [], u1, none::P⟩` 停机（**无**非空白前提：`u1` 被 `pre` 擦掉） |
| `drvE_halt_row2` | — | `run 8 ⟨pre, [], u1, u2::none::P⟩` 停机（需 `u2 ≠ none`） |
| `drvE_halt_row3` | — | `run 10 ⟨pre, [], u1, u2::u3::none::P⟩` 停机（需 `u2,u3 ≠ none`） |

**界从 `5` 改成 `2L+4`**：5 是「done→哨兵」的账，不是「pre→哨兵」的账。原式把两个相位混了。

## 定理清单（全部全绿）

* `drvE_cycle_full` — 一轮闭环无显式三分版（沿用，未改）
* **`driver_runE`** — `m` 轮归纳，`3m²+22m` 步，出口闭式（沿用，未改；本来就是对的）
* `driver_runE_not_halted` — 出口态 ≠ 哨兵（沿用，未改）
* **`driver_costE`** — `3m²+22m ≤ (3m+2)²`（**已修**；注明 ℚ 上假、需 ℕ 分档）
* **`drvE_halt_row1/2/3`** — 行长 1/2/3 从 `pre` 起 6/8/10 步正确停机（**新建，替换假的 `drvE_halt_short`**）

## 步数账核对（确认 `3m²+22m` 本身没错）

`hcount`（在 `driver_runE` 内）`3(m+1)²+22(m+1) = (2|T.reverse|+19) + (3m²+22m)` 由 `ring` 过——
账是对的。**错的只是推论 `driver_costE` 的证法**（不是界；`(3m+2)²` 这个界对 ℕ 确实成立且 m=1 取等）。

## 未覆盖的档位（诚实口径）

* `driver_runE` 只覆盖 `|r| = 3m+4`（`|r| ≡ 1 mod 3`，≥4）。
* `|r| ≡ 2,3,0 (mod 3)` 的三档（残余 1–3 格）**不在本轮覆盖**：语义只保证「正确停机」
  （`drvE_end_halt`），不保证「全压成空白」。`drvE_halt_row1/2/3` 只处理 `L ≤ 3` 的**整行**
  停机端，不处理「长行最后一轮只剩 ≤3 格」的尾——那需要另证 `drvE_end_halt` 与该行的衔接。
