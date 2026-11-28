# S7a 布局与步数：`setStateTM` 的安全引理

> 2026-11-28。承接 `NOTES_S5_LAYOUT.md`（`setState_run` 主规格 `2q+2q'+14` 步）。
> 代码：`PvsNP/ClosedSafe.lean`（通用）、`PvsNP/SetStateTMSafe.lean`（专用）。

## 0. 一句话

七相转移表里**只有** `home` 读 `hs` 会进 `halt`（`dHomeWall`）。所以「第 `j` 步之前没停机」
不用逐相做区间分析：把 `setState_run` 的分段链一直推到**停机前一步** `2q+2q'+13`，
终点格局状态是 `home`（读头已停在 `hs` 上，但还没读），于是那一步没停机；
再用 `TM.not_halted_run_le`（`RunSafe.lean`：`run k` 没停机 ⇒ 所有 `i ≤ k` 都没停机）
倒推出所有 `j < 2q+2q'+14` 都没停机。

## 1. 分段链（照抄 `setState_run`，最后一段缩一格）

令 `n = |BL|`（前提 `BL = hz^n`、`q'+1 ≤ n`），起点 `C₀ = ⟨s0, hz :: (ho^(q+1) ++ hz^n), hs, cells⟩`。

| 段 | 步数 | 累计 `T` | 终点状态 | 终点配置要点 |
|---|---|---|---|---|
| s0 | 1 | 1 | `tail` | 左带 `ho^(q+1) hz^n`，头 `hz` |
| tail | 1 | 2 | `erase` | `ho^q hz^n`，头 `ho` |
| erase | q+2 | q+4 | `back` | `hz^(n-1)`，头 `hz`，右 `hz^(q+2) hs cells` |
| back | q+4 | 2q+8 | `seek 0` | 左 `hz^(q+n+1)`，头 `hz` |
| seek 0 | 1 | 2q+9 | `wr (q'+1)` | 左 `hz^(q+n)` |
| wr | q'+1 | 2q+q'+10 | `wr 0` | 左 `hz^(q+n-q'-1)`，右 `ho^(q'+1) hz hs cells` |
| wr 0 | 1 | 2q+q'+11 | `home` | 头 `ho`，右 `ho^q' hz hs cells` |
| home | **q'+2** | **2q+2q'+13** | **`home`** | 头 `hs`（← 这就是停机前一步） |
| home | 1 | 2q+2q'+14 | `halt` | 与 `setState_run` 终点一致 |

最后两行是关键：`home` 相从「头 `ho`、右带 `ho^q' ++ hz :: hs :: cells`」出发，
走 `q'+1` 步落到 `hz`，再 1 步落到 `hs`（共 `q'+2` 步，状态仍是 `home`），
**再**一步才读 `hs` 变 `halt`。这条由新引理 `walkPrefix`（右行原样写回、`|A|+1` 步停在 `μ` 上）
取 `A₁ = ho^q' ++ [hz]`、`μ = hs` 得到；`walkHit` 是它的「多加一步」版本。

## 2. 三条定理

| 定理 | 桩 | 公理 |
|---|---|---|
| `ClosedSafe.closed_invariant` | 通用闭集归纳：`P` 对 `δ` 封闭、不含 accept/reject ⇒ `run n` 后仍在 `P` | `propext` |
| `SetStateTM.setState_run_prev` | `run (2q+2q'+13) C₀ = ⟨home, hz :: (ho^(q'+1) ++ hz^(n+q-q')), hs, cells⟩` | 白名单三条 |
| `SetStateTM.setState_safe` | `∀ j < 2q+2q'+14`，`(run j C₀).state ≠ halt` | 白名单三条 |

`setState_safe` 的收尾：`halted` 的定义是 `state = accept ∨ state = reject`，两者都是 `halt`；
`setState_run_prev` 给出 `state = home ≠ halt`，所以第 `2q+2q'+13` 步没停机 → `not_halted_run_le`。

## 3. 踩过的 Lean 坑（一句话一条）

* `n + 1` 不是构造子：`replicate (n+1)` / `replicate n ++ [a]` 不能靠 `rfl` 换，得显式 `rw`（`replicate_succ` 是 cons 形、`replicate_succ'` 是 append 形，混用会让等式两边形状不同）。
* `walkPrefix` 里 `[] ++ μ :: A₂` 与 `μ :: A₂`、`a :: (A' ++ _)` 与 `a :: A' ++ _` 不同形，先 `simp only [List.nil_append] / [List.cons_append]` 归一。
* `rw [h]` 里的 `h : replicate (q'+1) ho = ...` 最好显式 `have`（`List.replicate_succ'` 的参数全是隐式的，`(n := q')` 这种写法会报 "Function expected"）。
* `omega` 不管列表等式：最后 `q + n - q'` 与 `n + q - q'` 的差别要单独 `simp only [show ... from by omega]`。
* `if_neg` 有 deprecation 警告（建议 `ite_eq_right`），但 `stepOf` 等既有文件都在用，保持一致。

## 4. 数值抽查（临时 `decide`，已删）

* `q=0, q'=0, BL=[hz]`：`j=13 → home`、`j=14 → halt`（总 14 步）。
* `q=1, q'=1, BL=[hz,hz]`：`j=2,3 → erase`、`j=5 → back`、`j=13 → wr 0`、`j=14 → home`、
  `j=17 → home`、`j=18 → halt`（总 18 步）。
