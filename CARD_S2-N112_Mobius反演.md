# CARD S2-N112 · Möbius 反演：把 `mulExt` 的系数账补到一般情形

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`6ef112f`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景

`ALGEBRAIZATION.md` 的「明确的缺口」第 3 条：

> **`mulExt` 系数的一般情形**（`f : cube → R` 非 0/1 值）需要 Möbius 反演，未做；
> 现在只交「0/1 值 + 经 ℤ 因子化」这一档。

这条是代数化地基里唯一剩下的**纯数学**缺口，与求值机无关，可以独立做完。

必读（只读，不改）：
- `PvsNP/AlgModel.lean`：`multilinear_unique`、`multilinear_exists`、`mulExt`、`mulExt_eval`、`mulExt_unique`
- `PvsNP/AlgDegree.lean`：`totalDegree_mulExt_le`、`mulExt_coeff_int`、`not_unique_degree_two`
- `PvsNP/AlgExtFormula.lean`：`extPoly_eval_sum`、`sum_terms_count`

## 2. 任务：新建 `PvsNP/MobiusInversion.lean`（250–400 行）

### ① Möbius 函数与本文件的主恒等式
在 `Fin m → Bool` 的布尔格上定义 Möbius 函数（`μ(x,y) = (-1)^{|y|-|x|}` 当 `x ⊆ y`，否则 0），
并机检布尔格上的反演公式：
```lean
theorem mobius_inversion {R : Type} [CommRing R] (f : (Fin m → Bool) → R) :
    ∀ y, f y = ∑ x ∈ Finset.univ.filter (fun x => x ≤ y), (…系数…) * g x  -- 方向按实际推导
```
**实际方向以能证通为准**，不要硬套我写的形状（我连错十次了）。

### ② 一般系数的显式公式
把 `mulExt` 的系数从「0/1 值」推到任意 `f : (Fin m → Bool) → R`：
```lean
theorem mulExt_coeff_general {R} [CommRing R] (f : (Fin m → Bool) → R) (S : Finset (Fin m)) :
    coeffOf f S = ∑ T ⊆ S, (-1) ^ (S.card - T.card) * f (indicator T)
```
（`coeffOf` 若库里没有就自己定：多线性多项式里 `∏_{i∈S} X_i` 的系数。）

### ③ 与已有 0/1 档对齐（必须做，否则前面白做）
```lean
theorem mulExt_coeff_int_agrees {f : (Fin m → Bool) → Bool} … :
    coeffOf (fun x => (f x : ℤ)) S = (旧定理给的整数表达式)
```
这条是把新的一般公式**接回** `mulExt_coeff_int`，证明它不是另起一套。

### ④ 次数推论（能推就推）
用 ② 推 `totalDegree ≤ m`（对齐 `totalDegree_mulExt_le`），若已有定理已覆盖，就写成 `example` 对照，不要重复造。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/MobiusInversion.lean`；不改任何已存在文件
- 单独一次 commit；只 `git add` 自己那个文件
- 只跑 `~/.elan/bin/lake env lean PvsNP/MobiusInversion.lean`
- 不许 `lake build` / 全库 / `gate.sh`

## 4. 形状别信我（今天第 12 次）

边界必须逐条验：`m = 0`（空立方体，`f : Fin 0 → Bool → R`，只有一个点）、`S = ∅`、`S = univ`。
`(-1)^k` 在 `ℤ` 和 `ZMod p` 上要分别能算；`Nat` 上**没有**负号，别用 `Nat` 当系数环。

## 5. 汇报格式

1. commit + 行数
2. ① 的主恒等式实际签名
3. ② 的显式系数公式实际签名
4. ③ 的对齐定理（证明新公式与旧 `mulExt_coeff_int` 一致）
5. lean 退出码 + 三个边界自检
6. 一句话：这条缺口是「真补上了」还是「只补了一档」
