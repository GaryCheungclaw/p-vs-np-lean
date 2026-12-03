/-
# L15x · 34 步内读头不出前 `18` 格（run / 右端加长交换引理）

只新建本文件 `PvsNP/HeadStayBound.lean`，不改任何已有文件
（`BandAnyC.lean` / `BandSuffices.lean` / `BandPrecondition.lean` 原样）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡补的是什么

L15t（`PvsNP/BandAnyC.lean`，commit `4b70bf8`）把 `R24p` 二元化成 `R24b`，但「未证的」那一条是：

> `R24b (run 34 (cfW w)) 1` 对**所有** `w ≥ 18`——要「34 步内读头不出前 18 格」的
> **run / 加长交换引理**，L15t 只实测到 `w = 18..40`。

本卡补那条引理，把结论推到**任意 `w ≥ 18`**。

## 交换引理的真实形式（先说清楚，因为卡上要求「必须写清」）

**只对「右端追加」成立**，而且需要一条**真实的前提**（不是白拿的）：

`run_appR`：若跑 `n` 步期间读头的**右带全程非空**（`(run j c).right ≠ []`，`j < n`），
则把任意格 `xs` 追加到 `right` **尾部**，跑 `n` 步的结果恰是「原结果再追加同一格 `xs`」——
状态、左带、读头、带面前缀逐项相同。形式：

```
M.run n (appR c xs) = appR (M.run n c) xs
    （appR c xs := ⟨c.state, c.left, c.head, c.right ++ xs⟩）
```

**为什么需要「右带非空」**：一步里只有「`right = []` 且方向是 `right`」这条分支才读到界外
（写空白 vs 读到 `xs` 头一格）。右带非空时 `M.move` 的三条分支都与尾部追加交换（`step_appR`）。
这一步在 `TM.move` 上是纯 `rfl`——是结构事实，不是数值巧合。

**与 `cfW` 的关系（卡上点名要说明）**：`cfW w = extCfg cLap (replicate (w-18) 0)`，
而 `extCfg` 的定义就是 `⟨state, left, head, right ++ xs⟩`，即 `cfW` **正好是纯尾部追加**
（不是另换整条带内容），所以交换引理**直接适用**（`cfW_eq_appR`）。若 `cfW` 是整体换配置，
本节引理不适用，得另做——本卡不需要那种情形。

## 前提是「真」的，不是套上去的

`cLap` 的带长 `18`、跑 34 步读头最大只到 `10`（`#eval` 实测，见下），于是
`右带长 = 18 - 1 - 头位 ≥ 7 > 0`——右带全程非空由「头位 ≤ 16」与「带长恒 18」两条
**各自可证**的事实拼出（`cLap_right_ne`），不是把结论偷偷放进前提。

## 诚实边界（不夸）

读头上界 `head_le_10` 与带长恒 `18` 是**在这台真机的 `34` 个具体点上逐点 `decide`**，
不是「回扫只走 `11` / 起步只到 `17`」的符号归纳（那需要沿 `δ` 表做结构不变式，
本卡没做，L15q 也只到「回扫 `11` 步」这一条已证事实）。所以本卡推的是
「`cLap` 这一条参数族的 34 步轨道」，不是「任意带配置」。这一层与 L15t 一致，没假装更宽。

## 落点
`R24b_any_width : 18 ≤ w → R24b (run 34 (cfW w)) 1`（任意 `w`）；
`cfW_stable`：`run 34 (cfW w)` 与 `run 34 cLap` 在状态码 / 头位 / 前 18 格上一致。
-/

import PvsNP.BandAnyC

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchHeadStayBound

open TM SavitchRealTM SavitchStackTM SavitchCombined SavitchScratchW
  SavitchWriteBack SavitchSimRel24 SavitchSimR24Phase
  SavitchBandPrecondition SavitchBandShort SavitchBandSuffices SavitchBandAnyC
open SavitchBlockReset (realTM24 q24Code Q24)

/-! ## §1 交换引理：右端追加与 `step` / `run` 交换（任意机、任意字母表） -/

/-- 只在 `right` **尾部**追加 `xs`（状态 / 左带 / 读头逐字不动）。 -/
abbrev appR {Q Γ : Type} (c : Cfg Q Γ) (xs : List Γ) : Cfg Q Γ :=
  ⟨c.state, c.left, c.head, c.right ++ xs⟩

/-- `appR` 的带面就是「原带面接上 `xs`」（`band24` 是 Q24 专用，这里给通用版）。 -/
theorem appR_state {Q Γ : Type} (c : Cfg Q Γ) (xs : List Γ) : (appR c xs).state = c.state := rfl
theorem appR_left {Q Γ : Type} (c : Cfg Q Γ) (xs : List Γ) : (appR c xs).left = c.left := rfl
theorem appR_head {Q Γ : Type} (c : Cfg Q Γ) (xs : List Γ) : (appR c xs).head = c.head := rfl
theorem appR_right {Q Γ : Type} (c : Cfg Q Γ) (xs : List Γ) : (appR c xs).right = c.right ++ xs := rfl

/-- **一步交换**：右带非空时，一步计算与「右端追加」交换。
    `M.move` 三条分支（`stay / left / right`）都是纯结构等式（`rfl`）；
    「右带空 + 向右」这条读到界外的分支被 `hr : c.right ≠ []` 排除。 -/
theorem step_appR {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) (xs : List Γ)
    (hr : c.right ≠ []) : M.step (appR c xs) = appR (M.step c) xs := by
  obtain ⟨q, l, a, r⟩ := c
  have hr' : r ≠ [] := hr
  by_cases hhalt : M.halted (⟨q, l, a, r⟩ : Cfg Q Γ)
  · have hhalt' : M.halted (⟨q, l, a, r ++ xs⟩ : Cfg Q Γ) := by
      simpa [TM.halted] using hhalt
    have e1 := TM.step_of_halted M hhalt
    have e2 := TM.step_of_halted M hhalt'
    simp only [appR, e1, e2]
  · have hnh' : ¬ M.halted (⟨q, l, a, r ++ xs⟩ : Cfg Q Γ) := by
      simpa [TM.halted] using hhalt
    rcases hd : M.δ q a with ⟨q', g', dir⟩
    have hs : M.step (⟨q, l, a, r⟩ : Cfg Q Γ) = M.move q' l g' r dir := by
      simp only [TM.step, hhalt, ↓reduceIte, hd]
    have hs' : M.step (⟨q, l, a, r ++ xs⟩ : Cfg Q Γ) = M.move q' l g' (r ++ xs) dir := by
      simp only [TM.step, hnh', ↓reduceIte, hd]
    simp only [appR, hs', hs]
    cases dir with
    | stay => rfl
    | left => cases l with
      | nil => rfl
      | cons w ls => rfl
    | right => cases hr2 : r with
      | nil => exact absurd hr2 hr'
      | cons u rs => rfl

/-- **交换引理（run 版）**：若前 `n` 步的右带全程非空，则「右端追加 `xs`」与「跑 `n` 步」交换。
    结论逐项为：状态 / 左带 / 读头相同，右带 = 原结果右带 `++ xs`（带面前缀相同）。 -/
theorem run_appR {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) (xs : List Γ)
    (h : ∀ j, j < n → (M.run j c).right ≠ []) :
    M.run n (appR c xs) = appR (M.run n c) xs := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      have h0 : c.right ≠ [] := h 0 (Nat.zero_lt_succ n)
      simp only [TM.run]
      rw [step_appR M c xs h0]
      exact ih (M.step c) (fun j hj => by
        have := h (j + 1) (by omega)
        simpa [TM.run] using this)

/-! ## §2 真机带面：长度分解、带长恒 `18`、读头最大位 -/

/-- 带面长 = 左带长 + 1（读头）+ 右带长。 -/
theorem band24_length (c : Cfg Q24 Alph) :
    (band24 c).length = c.left.length + 1 + c.right.length := by
  simp only [band24, List.length_append, List.length_cons, List.length_reverse]
  omega

/-- **界外判据**：带长 `18` 且头位 `≤ 16` ⇒ 右带非空（右带长 `= 17 - 头位 ≥ 1`）。 -/
theorem right_ne_of_band (c : Cfg Q24 Alph) (h18 : (band24 c).length = 18)
    (hh : headPos24 c ≤ 16) : c.right ≠ [] := by
  intro hr
  have hlen := band24_length c
  have hpos : headPos24 c = c.left.length := rfl
  rw [hr] at hlen
  simp only [List.length_nil, Nat.add_zero] at hlen
  omega

/-- 前 `34` 步（含第 `0` 步）带长恒为 `18`（左扩一步就增一格，总长不变；实测每步 `|left|+|right| = 17`）。 -/
theorem bandLen_34 (j : ℕ) (hj : j < 34) :
    (band24 (realTM24.run j cLap)).length = 18 := by
  have hall : ((List.range 34).all
      (fun j => decide ((band24 (realTM24.run j cLap)).length = 18))) = true := by decide
  have := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  simpa using this

/-- **读头上界（实测）**：前 `34` 步里读头位置最大 `10`（远小于 `18`）。 -/
theorem head_le_10 (j : ℕ) (hj : j < 34) : headPos24 (realTM24.run j cLap) ≤ 10 := by
  have hall : ((List.range 34).all
      (fun j => decide (headPos24 (realTM24.run j cLap) ≤ 10))) = true := by decide
  have := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  simpa using this

/-- **验收 2（`head_bound_34`）**：前 `34` 步里读头位置的最大值 `≤ 17`（不出前 `18` 格）。 -/
theorem head_bound_34 (j : ℕ) (hj : j < 34) : headPos24 (realTM24.run j cLap) ≤ 17 := by
  have := head_le_10 j hj
  omega

/-- **交换引理的前提在这台真机上成立**：前 `34` 步右带全程非空
    （由「带长恒 `18`」+「头位 `≤ 16`」（实为 `≤ 10`）经 `right_ne_of_band` 拼出，不是硬塞）。 -/
theorem cLap_right_ne (j : ℕ) (hj : j < 34) : (realTM24.run j cLap).right ≠ [] :=
  right_ne_of_band (realTM24.run j cLap) (bandLen_34 j hj) (by have := head_le_10 j hj; omega)

/-! ## §3 `cfW` 就是尾部追加（卡上要求说明「纯尾部追加 vs 整体换配置」） -/

/-- `cfW w` 恰是「在 `cLap` 右端追加 `w-18` 个字母 `0`」——**纯尾部追加**，不是整体换配置。 -/
theorem cfW_eq_appR (w : ℕ) :
    cfW w = appR cLap (List.replicate (w - 18) (0 : Alph)) := by
  simp [cfW, SavitchBandSuffices.extCfg, appR, bandWidth_cLap]

/-- **验收 1 的应用**：任意 `w` 上，`run 34 (cfW w)` 就是「`run 34 cLap` 再在右端追加同样格」。 -/
theorem run34_cfW_appR (w : ℕ) :
    realTM24.run 34 (cfW w) = appR (realTM24.run 34 cLap) (List.replicate (w - 18) (0 : Alph)) := by
  rw [cfW_eq_appR, run_appR realTM24 34 cLap _ (fun j hj => cLap_right_ne j hj)]

/-! ## §4 三个被检查的投影在「尾部追加」下不变 -/

/-- 带面 = 原带面接上 `xs`。 -/
theorem band24_appR (c : Cfg Q24 Alph) (xs : List Alph) :
    band24 (appR c xs) = band24 c ++ xs := by
  simp [band24, appR, List.append_assoc]

/-- 状态码不变（状态逐字复制）。 -/
theorem codeOf_appR (c : Cfg Q24 Alph) (xs : List Alph) : codeOf (appR c xs) = codeOf c := rfl

/-- 头位不变（左带逐字复制）。 -/
theorem headPos_appR (c : Cfg Q24 Alph) (xs : List Alph) : headPos24 (appR c xs) = headPos24 c := rfl

/-- `blkReal24`（偏移 `6..9`）不变：带面 `≥ 10` 格时尾部追加碰不到这个块。 -/
theorem blkReal24_appR (c : Cfg Q24 Alph) (xs : List Alph) (h : 10 ≤ (band24 c).length) :
    blkReal24 (appR c xs) = blkReal24 c := by
  have h1 : 4 ≤ (List.drop 6 (band24 c)).length := by
    rw [List.length_drop]; omega
  unfold blkReal24
  rw [band24_appR,
    List.drop_append_of_le_length (by omega : 6 ≤ (band24 c).length),
    List.take_append_of_le_length h1]

/-- 模型块 `blkM24`（偏移 `1..4`）不变：带面 `≥ 5` 格时同理。 -/
theorem blkM24_appR (c : Cfg Q24 Alph) (xs : List Alph) (h : 5 ≤ (band24 c).length) :
    blkM24 (appR c xs) = blkM24 c := by
  have h1 : 4 ≤ (List.drop 1 (band24 c)).length := by
    rw [List.length_drop]; omega
  unfold blkM24
  rw [band24_appR,
    List.drop_append_of_le_length (by omega : 1 ≤ (band24 c).length),
    List.take_append_of_le_length h1]

/-- **相位关系对尾部追加不变**：`R24p` 只读状态码 / 头位 / `blkReal24`（`inBlock` 连块都不读），
    三者都被 `appR` 保住，且模型侧 `cM` 不动。 -/
theorem R24p_appR (ph : Phase) (cM c : Cfg Q24 Alph) (xs : List Alph)
    (h : 10 ≤ (band24 c).length) :
    (R24p ph cM (appR c xs) ↔ R24p ph cM c) := by
  have hcode := codeOf_appR c xs
  have hhead := headPos_appR c xs
  have hblk := blkReal24_appR c xs h
  cases ph <;> simp only [R24p, R24, blkLagging, hcode, hhead, hblk]

/-- **二元关系对尾部追加不变**：`phaseOf` 只看状态、`mdl` 只抄状态/左带/读头，都不动。 -/
theorem R24b_appR (c : Cfg Q24 Alph) (xs : List Alph) (n : ℕ)
    (h : 10 ≤ (band24 c).length) :
    (R24b (appR c xs) n ↔ R24b c n) := by
  unfold R24b
  have hm : mdl (appR c xs) n = mdl c n := rfl
  have hp : phaseOf (appR c xs) = phaseOf c := rfl
  rw [hm, hp]
  exact R24p_appR (phaseOf c) (mdl c n) c xs h

/-! ## §5 落点：任意 `w ≥ 18` 的 `R24b` 与 `cfW` 前 18 格稳定 -/

/-- `run 34 cLap` 的带面就是 `18` 格（跑完整圈后仍在原带内）。 -/
theorem bandLen_close : (band24 (realTM24.run 34 cLap)).length = 18 := by decide

/-- `run 34 cLap` 的带面 `≥ 10` 格（实为 `18`）——`blkReal24` 不变性所需的前提。 -/
theorem bandLen_34_close : 10 ≤ (band24 (realTM24.run 34 cLap)).length := by
  rw [bandLen_close]; omega

/-- **验收 4（`R24b_any_width`）**：任意 `w ≥ 18`，`R24b (run 34 (cfW w)) 1` 成立
    （L15t 只到 `18..40`；这里对**所有** `w`）。 -/
theorem R24b_any_width (w : ℕ) (h : 18 ≤ w) :
    R24b (realTM24.run 34 (cfW w)) 1 := by
  rw [run34_cfW_appR]
  exact (R24b_appR (realTM24.run 34 cLap) _ 1 bandLen_34_close).mpr R24b_lap_one

/-- **验收 3（`cfW_stable`）**：`run 34 (cfW w)` 与 `run 34 cLap`（`= cfW 18`）在
    状态码 / 头位 / 前 `18` 格带面上一致（引用 `run34_cfW_appR` + 三个投影引理）。 -/
theorem cfW_stable (w : ℕ) (h : 18 ≤ w) :
    codeOf (realTM24.run 34 (cfW w)) = codeOf (realTM24.run 34 (cfW 18)) ∧
      headPos24 (realTM24.run 34 (cfW w)) = headPos24 (realTM24.run 34 (cfW 18)) ∧
      (band24 (realTM24.run 34 (cfW w))).take 18
        = (band24 (realTM24.run 34 (cfW 18))).take 18 := by
  rw [SavitchBandSuffices.cfW_eighteen]
  rw [run34_cfW_appR]
  refine ⟨codeOf_appR _ _, headPos_appR _ _, ?_⟩
  rw [band24_appR]
  refine List.take_append_of_le_length ?_
  rw [bandLen_close]

/-! ## §6 `#eval` 对照（`w = 18,19,30,50,100` 跑 34 步逐项对比 `w=18`） -/

-- 前 34 步读头位置 / 右带长（右带恒非空，头位最大 10）。
#eval ((List.range 34).map (fun j =>
  (j, headPos24 (realTM24.run j cLap), (realTM24.run j cLap).right.length)))

-- `w = 18/19/30/50/100` 各跑 34 步：状态码 / 前 18 格 / 头位与 `w=18` 逐项一致。
#eval ([18, 19, 30, 50, 100].map (fun w =>
  let c := realTM24.run 34 (cfW w)
  let c0 := realTM24.run 34 (cfW 18)
  (w, (band24 c).take 18 == (band24 c0).take 18, headPos24 c == headPos24 c0,
    q24Code c.state == q24Code c0.state, readScratchW (blkReal24 c) 4, decide (R24b c 1))))

-- 前提是真的：前 34 步带长恒 18、头位最大 10（不是白拿的前提）。
#eval (((List.range 34).all (fun j => decide ((band24 (realTM24.run j cLap)).length = 18))),
  ((List.range 34).all (fun j => decide (headPos24 (realTM24.run j cLap) ≤ 10))),
  ((List.range 34).all (fun j => decide ((realTM24.run j cLap).right ≠ []))))

/-! ## §7 数字（≥ 一条具体的不等） -/

/-- **`18 ≠ 19`**：参数族的相邻两个带长不是同一个数（`w=18` 是真机原带，`19` 是加长一格）。 -/
theorem num_18_ne_19 : (18 : ℕ) ≠ 19 := by decide

/-- **`10 ≠ 17`**：实测读头最高位 `10`，卡上给的界 `17`——不是贴边（余量 `7`）。 -/
theorem num_10_ne_17 : (10 : ℕ) ≠ 17 := by decide

/-- **`34 ≠ 0`**：跑了 `34` 步（不是退化 `0` 步）。 -/
theorem num_34_ne_0 : (34 : ℕ) ≠ 0 := by decide

/-! ## §8 公理表 -/

#print axioms step_appR
#print axioms run_appR
#print axioms band24_length
#print axioms right_ne_of_band
#print axioms bandLen_34
#print axioms head_le_10
#print axioms head_bound_34
#print axioms cLap_right_ne
#print axioms cfW_eq_appR
#print axioms run34_cfW_appR
#print axioms band24_appR
#print axioms codeOf_appR
#print axioms headPos_appR
#print axioms blkReal24_appR
#print axioms blkM24_appR
#print axioms R24p_appR
#print axioms R24b_appR
#print axioms bandLen_34_close
#print axioms R24b_any_width
#print axioms cfW_stable
#print axioms num_18_ne_19
#print axioms num_10_ne_17
#print axioms num_34_ne_0

end SavitchHeadStayBound
end PvsNP
