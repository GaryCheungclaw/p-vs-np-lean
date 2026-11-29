# E31 · `hrest` 三段的**精确计数**（结论：`hrest` 是假命题，`Eiter = a*n + c + n + 2`）

**日期**：2026-11-29 · **仓库**：`frontier/p-vs-np-lean`（HEAD `8fd1be9`） · **新文件**：`PvsNP/HrestProof.lean`
`lake env lean PvsNP/HrestProof.lean` → **EXIT=0**。全部主定理 `#print axioms` = **[propext, Classical.choice, Quot.sound]**。
零 sorry / 零 admit；未改任何已存在 `.lean`（只新增 `PvsNP/HrestProof.lean`、`scratch/probe_e31*.lean`、本 NOTE、`scratch/audit_E.txt`）。

## 0. 一句话结论（重要，路线要改）

`CntFullUncond` 留的那条 `hrest : ∀ c a L, Erest a n c (roundIn a n L) = 0` **是假命题**。
真实值是

```
Erest a n c (roundIn a n L) = c + n + 2
Eiter a n c (roundIn a n L) = a*n + c + n + 2      -- 不是 a*n
```

三段分别：

| 段 | 机器 | 步数 | 危险步数 | 为什么 |
|---|---|---|---|---|
| 1 | `roundMove c` | `2*(a*n+c)+4` | **`c + 1`** | 扫完 `hw^{an}` 后在 `hz` 上右转（右带空）算 1 个；`emit` 相写 `c` 格 `hw`，每步都在带尾右转（`c` 个） |
| 2 | `addU` | `2*(a*n+c)+3` | **`0`** | 所有右移的右带都非空（块尾 `hx :: …` 或 `[hz]`）；`d1_hz`/`d2_hw` 都是左移；最后 `d2_hz` 右转时右带是 `… hw :: hz :: []` 非空 |
| 3 | `tmplReemit n = roundMove n` | 同段 1 | **`n + 1`** | 与段 1 同构（`an := a*n+c`、`c := n`） |

数值探针（`scratch/probe_e31b.lean`，逐段 `cnt` 复算，L = `[]`）：

```
(a,n,c)           (mulU, roundMove, addU, tmpl)   实测和   a*n+c+n+2
(0,3,2)           (0, 3, 0, 4)                     7        7
(1,3,2)           (3, 3, 0, 4)                     10       10
(3,3,2)           (9, 3, 0, 4)                     16       16
(2,4,1)           (8, 2, 0, 5)                     15       15
(2,3,0)           (6, 1, 0, 4)                     11       11
```

## 1. 新文件里的主定理（全绿）

通用件：

* `cnt_zero_of_right_ne : (∀ i < n, (M.run i c).right ≠ []) → cnt M n c = 0`
* `cnt_of_all_danger : (∀ i < n, danger M (M.run i c)) → cnt M n c = n`
* `cnt_walkR_zero`（`ΓH` 侧右行走，尾巴 `R ≠ []`）、`cnt_one_drop0/1`

`roundMove` 四相：

* `cnt_scan (c an P')`：扫 + 右转 = **1**
* `cnt_emit c`：吐 `c` 格 = **`c`**（`cnt_succ` 逐步，每步 `danger`）
* `cnt_walkL_hw` / `cnt_approach*` / `cnt_back*`：全 **0**（全左移，最后一步右移时右带非空）
* **`roundMove_cnt_exact an c P'`**：`cnt (roundMove c) (roundMoveSteps an c) (mulOut 形) = c + 1`

`addU` 相：

* `addU_cnt_A_p1 / A_p0 / B / B0` → **`addU_cnt_zero p q L : cnt addU (addSteps p q) (addIn 形) = 0`**

合成：

* `tmplReemit_cnt_exact a n c L : cnt (tmplReemit n) (roundMoveSteps (a*n+c) n) (roundOut a n c L) = n + 1`
* `addU_out : addU.run (addSteps (a*n) c) (addIn a n c L) = roundOut a n c L`（`hornerRound_full_run` 重读）
* **`Erest_closed a n c L : Erest a n c (roundIn a n L) = c + n + 2`**
* **`Eiter_closed a n c L : Eiter a n c (roundIn a n L) = a*n + c + n + 2`**
* **`Erest_pos`**（≥ `c+1`）· **`hrest_false : ¬ ∀ n c a L, Erest a n c (roundIn a n L) = 0`**

## 2. 关键形状事实（下次别再猜）

1. `cfH q L [] = ⟨q,L,hz,[]⟩` **且** `cfH q L [hz] = ⟨q,L,hz,[]⟩`（`rfl`）——但 `[hz]` **作为右带**（在 `cfH q L (a :: R)` 的 `R` 位）是一个**真实格子**，`R = [hz] ≠ []`。
2. `roundMove`：`accept = 1`、`reject = 2`（`step_cfH` 的 `q ≠ 1 / q ≠ 2`）；`addU`：`accept = 9`、`reject = 99`。
3. 危险步只发生在「右带字面为空 + 右移 + 未停机」。`roundMove` 的**收尾右转**（`d9_hz`、`d_walk_hz`）与 `emit` 相每步都正好踩在带尾 → 必数 `c+1`；`addU` 的右移总发生在非空右带上 → 0。
4. 证明技巧：`change` 比 `rw` 稳（`cfH` 的投影靠 defeq 才算得开）；`omega`/`decide` 对 `(roundMove c).accept` 这种「可归约但非字面」的目标会失败，用 `show (9:ℕ) ≠ 1; omega` 或专门的 `nine_ne_accept`。

## 3. 还没做（下一步，必须改路线）

`CntFullExplicit.cntFKExp` 把每拍形如 `a*n` 的值**烘死**了；既然真值是 `a*n + c + n + 2`，`cntFull_uncond` / `seamThenEval_count_uncond` 不能用现成 `cntFKExp` 收口，需要

1. 新算术骨架 `cntFKExp' n cs a`（每拍 `a*n + c_i + n + 2`）——新文件里定义，别动 `CntFullExplicit`；
2. 把 `Eiter_closed` 代进 `cntFK_roundIn` 那套递推，得到 `cntFull = cntFKExp' + streamEnd 段`；
3. 再谈 `j = k - (…)` 的 seam 式——注意 `c_i + n + 2` 是**线性**附加项，`Σ` 之后仍是多项式，不影响 P vs NP 侧的长度记账，但公式要改。

（另：`Erest_eq_zero_of_parts` / `cnt_eq_zero_of_no_danger` 仍然可用，只是它们服务的义务本身就是假的。）
