# E30 · 把逐拍义务 `h` 拆成「形状（已解决）+ `Erest = 0`（唯一剩余）」

**日期**：2026-11-29 · **仓库**：`frontier/p-vs-np-lean`（HEAD f12dc6d 之上） · **新文件**：`PvsNP/CntFullUncond.lean`
`lake env lean PvsNP/CntFullUncond.lean` → **EXIT=0**。四条主定理 `#print axioms` 均 **[propext, Classical.choice, Quot.sound]**。
零 sorry/admit，未改任何已存在 `.lean`。

## 1. 已解决：形状引理（不需要新证明）

`E29` 认为要新证一条「`iterStep a n c (roundIn a n L)` 仍是 `roundIn` 形」——
仓库里**已有**：`PvsNP.HornerIter.hornerIterStep_run`

```
iterStep a n c (roundIn a n L) = roundIn (a*n+c) n (hz :: replicate (a+n+1) hz ++ L)
```

配 `MulUCnt.mulU_cnt`（`cnt mulU (mulSteps a b) (roundIn a b L) = a*b`）直接得：

* `mulU_cnt_roundIn : cnt mulU (mulSteps a n) (roundIn a n L) = a*n`（无条件）
* `Eiter_roundIn_eq`：**只要** `hrest : ∀ c a L, Erest a n c (roundIn a n L) = 0`，
  就有 `Eiter a n c (roundIn a n L) = a*n`。

## 2. 「`h` 无条件」被压缩成一条

`hrest`（三段非危险步）⟹ 以下全部成立，**不再需要旧 `h : ∀ c a X, Eiter a n c X = a*n`**：

* `cntFK_roundIn : cntFK n cs a (roundIn a n L) = cntFKExp n cs a`
* `cntFull_uncond : cntFull n cs a L' = cntFKExp n cs a + (streamEnd 段)`（用 `EvalTail.roundInT_nil` 转入口）
* `seamThenEval_count_uncond : ∃ j ≤ k, … ∧ j = k - (显式式)`

另加两个开工工具：

* `Erest_eq_zero_of_parts`：`Erest = 0` ⟸ 三段 `cnt = 0`（各在自己真实入口化形上）；
* `cnt_eq_zero_of_no_danger`：通用引理 `(∀ i < n, ¬ danger M (M.run i c)) → cnt M n c = 0`
  —— 于是三段各只剩「逐段读右带形状，证危险步不存在」。

## 3. 精确剩余（唯一一条，体力活）

`hrest`，即对任意 `a c L`：

1. `cnt (roundMove c) (roundMoveSteps (a*n) c) (mulOut a n L) = 0`
2. `cnt addU (addSteps (a*n) c) (addIn a n c L) = 0`
3. `cnt (tmplReemit n) (roundMoveSteps (a*n+c) n) (roundOut a n c L) = 0`

三个入口形状的右带都是 `… ++ [hz]`，机器转身点在 `hz` 上（如 `AddU.d2_hz : δ 2 hz = (9,hz,right)`、
`RoundMove.d9_hz : δ 9 hz = (10,hx,right)`），所以关键是证：**每次在 `hz` 上向右走之前右带已多出 ≥1 格**
（或该步不是最后一步）。做法：沿 `RoundMove` / `AddU` / `TmplReemit` 的既有 walk 引理
（`walkR_rep`、`phaseA/phaseB`、`roundMove_run` 的中间形态）逐段给「右带非空」不变式，
再接 `cnt_eq_zero_of_no_danger`。预计每台机 100–200 行，无需改旧文件。

## 4. 为什么这仍然推进了

`h` 原来是一个「整拍 `Eiter = a*n`」的黑盒义务；现在它在结构上被劈成
**`mulU` 段（已无条件证完）+ 三段危险步（可独立、可并行、机械地攻）**，
且显式算术骨架 `cntFKExp` / `cntFull` / `j = k - 式` 已无条件可用（在 `hrest` 下）。
