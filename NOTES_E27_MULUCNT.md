# E27 · `mulU_cnt` 的解析证明（危险步计数）

**状态：结束。** 文件 `PvsNP/MulUCnt.lean`（1239 行，25 条定理，零 `sorry` / 零 `admit`），
`lake env lean PvsNP/MulUCnt.lean` → **EXIT=0**；
`#print axioms PvsNP.MulUCnt.mulU_cnt` → **[propext, Classical.choice, Quot.sound]**（只有标准三条）。
提交：`6014a07 feat(E27): mulU_cnt 全绿 —— cnt mulU (mulSteps a b) (roundIn a b L) = a*b（含 a=0/b=0）`。

## 1. 结论

```lean
theorem mulU_cnt (a b : ℕ) (L : List ΓH) :
    cnt mulU (mulSteps a b) (HornerPoly.roundIn a b L) = a * b
```

`a`、`b` 任意（含 `a = 0`、`b = 0`）：三条边角路（`zero_a` / `zero_b` / 一般三分）都按
`MulU.mulSteps` 的 `if` 结构分派，和 `mulU_run` 逐字同构。

## 2. 危险步的判据（一切的基础）

`PadCount.drop M c = 1` 当且仅当「这一步是往右走且右带为空」。`MulU` 里只有两处会写成这样：

| 位置 | 转移 | 每轮次数 |
|---|---|---|
| 状态 3 读 `hz`（内层计数收尾） | `δ 3 hz = (4, ho, right)` | 1（`pre_walk`） |
| 状态 6 读 `hz`（内层递减撞空白） | `δ 6 hz = (4, ho, right)` | `a-1`（`inner_step`） |

其余所有往右走都发生在「右带非空」时，往左走 / 停留一律 `drop = 0`。故

```
每轮 = 1（pre_walk） + (a-1)（inner_step） + 0（reset） = a
b 轮 ⇒ a*b；phase0 = 0；finalize = 0 ⇒ mulSteps 全程 = a*b
```

## 3. 引理清单（`namespace PvsNP.MulUCnt`）

**通用件（与具体段无关）**
- `drop_eq_zero_of_right_ne_nil` / `drop_nil_right_of_right` / `drop_eq_zero_of_not_right`
- `cnt_one : cnt M 1 c = drop M c`（一步版；避免 `rw [cnt_succ]` 错配大 index）
- 走路引理的 **cnt 版**：`cnt_rwR_map_cons` / `cnt_rwR_map_nil` / `cnt_rwR_map_gen`（右带任意 `R` 时值 = `if l=[] then 0 else (if R=[] then 1 else 0)`）/ `cnt_rwL_map` / `cnt_walkL_all` / `cnt_walkR_rep_cons` / `cnt_walkR_rep_nil` / `cnt_walkR_rep_map_cons`

**分段**
| 段 | 定理 | 值 |
|---|---|---|
| `phase0`（`a+2` 步） | `cnt_phase0` | 0 |
| `a = 0` 清零路 | `cnt_zero_a` | 0 |
| `b = 0` 清零路 | `cnt_zero_b` | 0 |
| `pre_walk`（轮首） | `cnt_pre_walk` | **1** |
| `inner_step`（11 段） | `cnt_inner_step` | **1** |
| `reset`（`a=1` / `a≥2`） | `cnt_reset_one` / `cnt_reset_ge` / `cnt_reset`（分派） | 0 |
| `finalize`（9 段） | `cnt_finalize` | 0 |

**折叠**
- `cnt_inner_aux : cnt (innerChain a b k j) (E a b k 0 L) = j`（对 `j` 归纳）
- `cnt_round : cnt (roundSteps a b k) (S a b k L) = a`
- `cnt_loop_aux : cnt (loopChain a b k j) (S a b k L) = j * a`
- `mulU_cnt`：`cnt_run_add` 三段拼（`phase0` / `loopChain a b 0 b` / `finSteps`）+ `omega`

## 4. 踩过的坑（下次直接照做，省 2 小时）

1. **`cnt_run_add` 必须写 `n₁ := <确切值>`**：否则 HOL 匹配优先切最外层的加法。
2. **`cnt_rwL_map`（及一切基于 `l.length + 1` 的引理）会把目标里的 index 改写成 `.length + 1` 形**。
   之后想继续按 `a+b` 切/匹配，先 `rw [hL]`（`hL : (...).length + 1 = a + b`）归一化；
   反过来在给它用之前要 `rw [hL.symm]`。**方向搞反就是“pattern not found”**。
3. **`MulU.rwL_map` 的结论是 `(b :: List.map f l.reverse) ++ R`（append 形！）**，
   紧接着用 `step_right` / cons 形引理前必须 `rw [List.cons_append]`。
4. **`List.eq_of_mem_replicate` 只能吃 `∈ List.replicate n x`**；若成员性假设是
   `g ∈ x :: List.replicate n x`，直接 `rw` 会静默产生 metavariable，报
   “pattern to be substituted is a metavariable”。正确写法：
   `rcases List.mem_cons.mp hg with rfl | hg'` 然后 `rw [List.eq_of_mem_replicate hg']`。
   **这个坑会让整条 `rw [某引理 …]` 变成“pattern not found”**（引理实例带 metavar）。
5. **`walkL_gen` 要求左带是 `l ++ b :: L`（真的 cons 头）**；若左带是 `l ++ (replicate m hz ++ …)`，
   先 `rw [rep_succ₀ (by omega : 1 ≤ m) hz]` 把它掰成 `hz :: replicate (m-1) hz`。
6. `rep_succ₀`、`rep_cons_eq` 会留下 `(...).length + 1 - 1` 这类丑陋下标，需要
   `rw [show (...).length + 1 - 1 = k from by simp only [List.length_replicate]; omega]` 清一次。
7. 同名引理（`d4_other`、`d8_hm`、`d10_ho`…）在 `MulU` 与 `HeadTM3` 都有 → 一律加 `MulU.` 前缀。
8. `cnt_finalize` 的 9 段规模：`[1, a+b, 1, a+b, 1, b*a-1, 1, b*a, 1]`
   （`finSteps` 的 `[1, a+b, 1, a+b, 1, b*a-1, 1, b*a+1]` 里最后两段合并计数）。
   期间的映射恒等式：`List.map (fun _ => hz) (hm :: (replicate (b-1) hm ++ hx :: replicate (a-1) hw)).reverse
   = replicate (a+b) hz`（`rw [rev_cons_map, hL]` 一行搞定，别用 `congr 1; omega`）。

## 5. 回填（**需要授权**：要动已存在文件 `PvsNP/PadCountMulU.lean`）

铁律“不改任何已存在 `.lean`”，故本轮**没有**动 `PadCountMulU.lean`。要落地有两条路：

**(a) 不动旧文件（推荐）**：在 `MulUCnt.lean` 末尾加只读回填定理，例如
```lean
theorem cntFK_eq (n cs a L') :
    cntFK n cs a (EvalTail.roundInT a n L' []) = ... -- 三段闭式，用 mulU_cnt 逐段算
```
即把 `EvalTail` / `CoeffPerRound` / `StreamEnd` 各段的 `cnt` 用本文件的 `mulU_cnt` + `cnt_run_add`
写成显式闭式（每轮 `a`，共 `n` 轮 ⇒ `a*n`）。

**(b) 直接改 `cntFull`**：把
```lean
noncomputable def cntFull (n cs a L') :=
  cntFK n cs a (roundInT a n L' []) + cnt StreamEnd.streamEnd (...) (...)
```
里第一项换成显式 `a*n`（零轮之外）。**这会改动 `seamThenEval_count_run` 的依赖**，
需要主 agent 明确批准，并同步 `scratch/audit_E.txt` 的验收行。

## 6. 剩余

`mulU_cnt` 本身：**无**。`a=0` / `b=0`：**已处理**。
`cntFull` 显式化：见 §5，需要授权才能动 `PadCountMulU.lean`。
