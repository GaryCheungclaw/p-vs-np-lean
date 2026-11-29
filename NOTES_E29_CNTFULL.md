# E29 · `cntFull` 显式重述（不动旧文件）

**日期**：2026-11-29 · **仓库**：`frontier/p-vs-np-lean`（HEAD dec5b69） · **新文件**：`PvsNP/CntFullExplicit.lean`
`lake env lean PvsNP/CntFullExplicit.lean` → **EXIT=0**（一次通过）。
`#print axioms` 三条主定理均 **[propext, Classical.choice, Quot.sound]**。零 sorry/admit，未改任何已存在 `.lean`。

## 1. 做了什么

`PadCountMulU.cntFull = cntFK + (streamEnd 段)` 的 `cntFK` 只有递归定义。按 `NOTES_E27_MULUCNT.md §5(a)`
（不动旧文件的路线）在新命名空间 `PvsNP.CntFullExplicit` 里重述：

```lean
noncomputable def Erest (a n c : ℕ) (X : Cfg ℕ ΓH) : ℕ :=  -- 一拍里 mulU 之外的三段
  cnt (roundMove c) (roundMoveSteps (a*n) c) (mulU.run (mulSteps a n) X) + … + …
theorem Eiter_eq_mulU_add_rest : Eiter a n c X = cnt mulU (mulSteps a n) X + Erest a n c X

noncomputable def cntFKExp (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => a * n + cntFKExp n cs (a * n + c)        -- 「每拍 a*n 之和」

theorem cntFK_explicit (h : ∀ c a X, Eiter a n c X = a*n) :
    cntFK n cs a X = cntFKExp n cs a                     -- 逐拍归纳
theorem cntFull_explicit (h : …) :
    cntFull n cs a L' = cntFKExp n cs a + cnt streamEnd (accFK..+n+3) (runFK..)  -- 两段式 → 显式
theorem seamThenEval_count_explicit (h : …) : ∃ j ≤ k, … ∧ j = k - (显式式)
```

无条件结果（不需要任何假设）：`cntFK_nil`、`cntFull_nil`、`cntFKExp_single : cntFKExp n [c] a = a*n`。

## 2. 剩下的唯一义务（**未解决，明确记账**）

`h : ∀ c a X, Eiter a n c X = a * n`，拆成两件：

1. `cnt MulU.mulU (mulSteps a n) X = a*n` —— `MulUCnt.mulU_cnt` 已证，但前提是 `X = HornerPoly.roundIn a n L`
   形状；`cntFK` 的入口是 `EvalTail.roundInT a n L' []`，`EvalTail.roundInT_nil` 给 `= roundIn a n L`（rfl），
   逐拍后 `iterStep a n c (roundIn …)` 是否仍是 `roundIn (a*n+c) …` 形状需一条形状引理（待证）。
2. `Erest a n c X = 0` —— `roundMove` / `addU` / 模板重发都不是危险步。`roundMove` 有
   `d9_hz : δ 9 hz = (10, hx, right)`（读 `hz` 往右），要证该步右带非空（`drop = 0`），
   需读右带形状；三段都是体力活，未落。

这两件补上后 `cntFK_explicit` 即可无条件实例化，`cntFull` 也随之 = 显式式。

## 3. 为什么条件式是有价值的

它把「`cntFull` 是 `a*n` 之和」这件事的**算术骨架**与**逐拍义务**彻底分离：
骨架已形式化零 sorry，剩下的是两条可独立攻的形状/危险步引理，且都在旧文件之外，不需要授权改 `PadCountMulU.lean`。
