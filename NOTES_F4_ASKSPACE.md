# F4 · 自指空间账：三条规则 → Lean 定理

> 起点：`NOTES_F1_ASK.md` §2 三条规则（当时只是规则）、`NOTES_F3_WRITEBACK.md` §4 记账
> 「空间账定理（仍是规则，不是 Lean 定理）」。
> 本棒：`PvsNP/AskSpace.lean`（零 sorry / 零 admit，
> 公理实测 ⊆ `{propext, Quot.sound, Classical.choice}`）。

## 0. 一句话

`NP^PSPACE ⊆ PSPACE` 的核心账 = 「子机与外层**同一条带**，所以总空间是 **max（不叠加）**，
查询长是多项式，所以复合度数仍是**一个**自然数」。本棒把这三条款项做成定理：

| F1 §2 规则 | 本棒定理 |
|---|---|
| 1. 同带不额外占带（不叠两份带子） | `step_cells_le` / `run_cells_le`（除「步数」外不增）+ `restores_cells`（归位时格数**精确等于**）+ `askAnswer_space`（整段出口格数 `= 1+|z|`） |
| 2. 查询块写回后原样留在带上 | `restores_tail`（子机交还 `right = z` 逐字）+ `writeAns_tail`（写回只改头一格）+ `askAnswer_space`（写回段 `right = z`） |
| 3. `d' = max(deg S_out, D + deg k)` | `pow_max` / `pow_pow_compose` / `space_bound` / `askSpace_poly` |

## 1. 带格数：`cells c = |left| + 1 + |right|`

- `step_cells_le`：**任意机任意一步** `cells (step c) ≤ cells c + 1`。
  唯一会「加格」的动作是往带子尽头外走一格（`move .left` 于左带空、`move .right` 于右带空）。
  证明走 `move_cells_le`（对 `Dir` 三支 × `l`/`r` 是否空，逐支算术）。
- `run_cells_le`：`cells (run n c) ≤ cells c + n`（归纳）。
  这就是「除常数（其实除步数）之外不增」的**通用**版。

## 2. 同带精确版：归位 ⇒ 格数一模一样

- `restores_cells`：`Restores S b blank st` ⇒ `cells (S.run b ⟨S.start,[],blank,r'⟩) = 1 + |r'|`。
  **不是 ≤ +常数，是 =**。因为带子是同一份、原样交还——这就是「不能叠加两份带子」。
- `restores_tail`：同一个前提下 `left = []`、`right = r'`（查询块一字不动）。
- `writeAns_cells`：写回机跑完格数 `= |l| + 1 + |r|`（只改头一格，不变）。
- `writeAns_tail`：写回机跑完 `right = r`（右带**逐字**不动）。

## 3. 整段空间账（`askAnswer_space`）

吃 `AskWriteBack.askAnswer_run` 的全部前提（检测 + `hbl` + 子机界内不撞 halt + `Restores` + `ans`），
结论三条并列：

```
∃ r',
  cells (hang.run (t+1+(k+2)+(1+b+1)) (hang.init x)) = 1 + |r'|      -- 挂子机段一条带，格数 1+|z|
  ∧ (writeAns ans blank).run 1 ⟨0,[],blank,r'⟩ |>.right = r'          -- 查询块逐字还在
  ∧ cells ((writeAns ans blank).run 1 ⟨0,[],blank,r'⟩) = 1 + |r'|     -- 写回段不变
```

`z` 就是 `r'`（`Restores` 已保证它逐字交还）。**没有第二份带子** ⇒ 账里没有 `(q(n)+1)` 因子。

## 4. 度账（显式多项式）

- `pow_max`：`1 ≤ n ⇒ n^(max a b) = max (n^a) (n^b)`。
- `pow_pow_compose`：`(n^e)^D = n^(e*D)`（自然数上无系数损耗——这就是「多项式度可合成」）。
- `spaceDeg d e D := max d (e*D)`、`spaceCoef d e D := 1 + d + (e+1)^D + D`。
- `space_bound`（**显式界**，`1 ≤ D`、`1 ≤ n`）：

  ```
  (n^d + d) + ((n^e + e)^D + D) ≤ spaceCoef d e D * n ^ spaceDeg d e D
  ```

  推导：`n^e + e ≤ (e+1)·n^e` ⇒ `(n^e+e)^D ≤ (e+1)^D · n^(e·D) ≤ (e+1)^D · n^deg`；
  再 `n^d ≤ n^deg`、`d ≤ d·n^deg`、`D ≤ D·n^deg`；右端按 `spaceCoef` 分配后 `omega`。
- `askSpace_poly`：`∃ d' c', ∀ n ≥ 1, … ≤ c' * n^d'`，取
  **`d' = max d (e·D)`、`c' = 1 + d + (e+1)^D + D`**（`askSpace_poly_explicit` 写死不用 `∃`）。

**显式多项式**：`P(n) = (1 + d + (e+1)^D + D) · n^(max d (e·D))`。
含义：内层 `n^d + d`、查询长 `n^e + e`、子机 `m^D + D` ⇒ 整台在 `P(n)` 格内。
度数**是一个自然数**（`max d (e*D)`）⇒ `exists_plan_two` 吃得下（F1 §2 规则 3）。

## 5. 小例（decide）

`cells ⟨(),[],(),[]⟩ = 1`；`cells ⟨(),[(),()],[()]⟩` 形状 → 4；
写回机 3 步后 `right = [true]`；`spaceDeg 2 1 1 = 2`；`spaceCoef 2 1 1 = 6`；
数值实例 `(3²+2) + ((3¹+1)¹+1) ≤ 6·3²`。

## 6. 边界 / 诚实记账

- ✅ 三条规则全部成定理；`askSpace_poly` 有显式多项式；零 sorry。
- ⚠️ `askAnswer_space` 的**前提**仍是 `Restores`（「子机归位」）——这是子机设计的义务，
  本棒不构造具体子机（不是空间账的事）。
- ⚠️ `space_bound` 的前提 `1 ≤ D`（子机度数为正；`D = 0` 时查询长不增长但界式需另配，暂未做）。
- ❌ 未碰 `Ctl.after` 加载荷（改 `AskHang.lean` 不许）；未碰 `SliceGap` / `CollapseFinal` 接线。

## 7. 名字清单（给下一棒 grep）

`PvsNP.AskSpace.cells` · `cells_left_nil` · `move_cells_le` · `step_cells_le` · `run_cells_le` ·
`restores_tail` · `restores_cells` · `writeAns_tail` · `writeAns_cells` · `askAnswer_space` ·
`pow_max` · `pow_pow_compose` · `spaceDeg` · `spaceCoef` · `space_bound` · `askSpace_poly` ·
`askSpace_poly_explicit`
