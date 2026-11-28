import PvsNP.ArithTM

/-!
# G3c：**一致版**复制/膨胀机 `expandTM`（计数器在带上，无参数）

## 为什么（G3b 的诚实结论）

`TabTM.tabTM N` 的 `N` 只进 `start = 2N`：段数在**状态**里 → 非一致，不能进复杂度账本。
`ArithTM.mulTM a = tabTM a` 同理。`unary 0 = [hz]` 与空白不可区分，这是当初必须数段数的原因。

**修法**：输入末尾放终止符 `hm`（`7`，≠ 空白 `hz`）。于是「还剩几段」这个计数器
就由**带子本身**承担：状态 `2` 读到 `hm` 即接受。机器是**固定**的
`TM ℕ ΓH`（`start = 2 / accept = 0 / reject = 3`），**没有任何随输入变化的参数**。

## 输入 / 输出

输入（右带）：`segs tbl ++ hm :: rest`，即 `a = tbl.length` 段 `o^{vᵢ} z`，
也就是一元对 `(a, b)`（取 `tbl = replicate a b`）写在带上。

出口（填充形）：`cfH 0 (pile tbl L) (hm :: rest)`，整条带子
`(pile tbl L).reverse ++ hm :: rest = blocks tbl ++ hm :: rest`；
`nHw` 段的长度 = `tbl.sum`（`tbl = replicate a b` 时 = `a * b`）。

## 机器（4 个状态，读头**单调右移**，不左移）

* `2` 段首：`o ↦ hw`、右移进 `1`；`z ↦ z`、右移留 `2`（空段）；`hm ↦ hm`、`stay` 转 `0`（接受）；
* `1` 段内：`o ↦ hw`、右移留 `1`；`z ↦ z`、右移转 `2`；
* 其它一律 `3`（拒绝，不可达）。

步数：`expandSteps tbl = tbl.sum + tbl.length + 1`（每段 `vᵢ + 1` 步 + 收尾 `hm` 一步）。
判据：零 sorry / 零 admit；公理只用 `propext` / `Quot.sound`。
-/

namespace PvsNP
namespace ExpandTM

open PvsNP
open PvsNP.HeadTM3

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 机器 -/

/-- 一致版膨胀机：把 `a` 段 `o^b z` 读成 `a*b` 个 `hw` 格（`hm` 为终止符）。 -/
def expandTM : TM ℕ ΓH where
  start := 2
  accept := 0
  reject := 3
  blank := hz
  inp := inpB
  δ := fun q g =>
    if q = 1 then
      (if g = ho then (1, hw, Dir.right)
       else if g = hz then (2, hz, Dir.right)
       else (3, g, Dir.stay))
    else if q = 2 then
      (if g = ho then (1, hw, Dir.right)
       else if g = hz then (2, hz, Dir.right)
       else if g = hm then (0, hm, Dir.stay)
       else (3, g, Dir.stay))
    else (q, g, Dir.stay)

theorem expand_start : expandTM.start = 2 := rfl
theorem expand_accept : expandTM.accept = 0 := rfl
theorem expand_reject : expandTM.reject = 3 := rfl
theorem expand_blank : expandTM.blank = hz := rfl

theorem expand_δ_1_ho : expandTM.δ 1 ho = (1, hw, Dir.right) := by decide
theorem expand_δ_1_hz : expandTM.δ 1 hz = (2, hz, Dir.right) := by decide
theorem expand_δ_2_ho : expandTM.δ 2 ho = (1, hw, Dir.right) := by decide
theorem expand_δ_2_hz : expandTM.δ 2 hz = (2, hz, Dir.right) := by decide
theorem expand_δ_2_hm : expandTM.δ 2 hm = (0, hm, Dir.stay) := by decide

/-! ## 2. 不停机（入口状态 `2`）与单步块 -/

theorem not_halted_1 (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ expandTM.halted (⟨1, l, a, r⟩ : Cfg ℕ ΓH) := by
  show ¬ ((1 : ℕ) = 0 ∨ (1 : ℕ) = 3); decide

theorem not_halted_2 (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ expandTM.halted (⟨2, l, a, r⟩ : Cfg ℕ ΓH) := by
  show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 3); decide

/-- 收尾：`hm` 一步接受（`stepGen` 通用件：`M` 是变量，`δ` 不展开）。 -/
theorem step_2_hm (L rest : List ΓH) :
    expandTM.run 1 (⟨2, L, hm, rest⟩ : Cfg ℕ ΓH) = ⟨0, L, hm, rest⟩ := by
  rw [PvsNP.HeadTM3.stepGen expandTM 2 0 hm hm Dir.stay
    (by rw [expand_accept]; decide) (by rw [expand_reject]; decide) expand_δ_2_hm L rest]
  simp [TM.move]

/-- 段首读到 `o`：一步进段内（`X` 非空）。 -/
theorem step_2_ho_cf (L : List ΓH) (X : List ΓH) (hX : X ≠ []) :
    expandTM.run 1 (cfH 2 L (ho :: X)) = cfH 1 (hw :: L) X := by
  cases X with
  | nil => exact absurd rfl hX
  | cons b r =>
    show expandTM.run 1 (⟨2, L, ho, b :: r⟩ : Cfg ℕ ΓH) = ⟨1, hw :: L, b, r⟩
    rw [PvsNP.HeadTM3.stepGen expandTM 2 1 ho hw Dir.right
      (by rw [expand_accept]; decide) (by rw [expand_reject]; decide) expand_δ_2_ho L (b :: r)]
    simp [TM.move]

/-- 空段：一步吃掉 `z`，留在状态 `2`。 -/
theorem step_2_hz (L t : List ΓH) :
    expandTM.run 1 (⟨2, L, hz, t⟩ : Cfg ℕ ΓH) = cfH 2 (hz :: L) t := by
  rw [PvsNP.HeadTM3.stepGen expandTM 2 2 hz hz Dir.right
    (by rw [expand_accept]; decide) (by rw [expand_reject]; decide) expand_δ_2_hz L t]
  cases t with
  | nil => simp [TM.move, cfH, expand_blank]
  | cons b r => simp [TM.move, cfH]

/-! ## 3. 逐段消费：`v + 1` 步 -/

/-- **一段**：从状态 `2` 读 `o^v z`，`v + 1` 步后状态 `2`、左带多出 `hw^v`、读头在 `t` 首格。 -/
theorem seg2_run (v : ℕ) (L t : List ΓH) :
    expandTM.run (v + 1) (cfH 2 L (List.replicate v ho ++ hz :: t))
      = cfH 2 (hz :: (List.replicate v hw ++ L)) t := by
  cases v with
  | zero =>
    exact step_2_hz L t
  | succ k =>
    have hX : List.replicate k ho ++ hz :: t ≠ [] := by
      cases k with
      | zero => simp
      | succ j => simp [List.replicate_succ]
    have h1 : expandTM.run 1 (cfH 2 L (ho :: (List.replicate k ho ++ hz :: t)))
        = cfH 1 (hw :: L) (List.replicate k ho ++ hz :: t) :=
      step_2_ho_cf L _ hX
    have h2 := PvsNP.HeadTM4.scanGenAll expandTM 1 2 hw hz
      (by rw [expand_accept]; decide) (by rw [expand_reject]; decide)
      expand_blank expand_δ_1_ho expand_δ_1_hz k (hw :: L) t
    show expandTM.run (k + 1 + 1) (cfH 2 L (ho :: (List.replicate k ho ++ hz :: t)))
      = cfH 2 (hz :: (List.replicate (k + 1) hw ++ L)) t
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, h1, h2]
    simp [List.replicate_succ', List.append_assoc]

/-! ## 4. 主规格：逐段归纳 -/

/-- 精确步数。 -/
def expandSteps (tbl : List ℕ) : ℕ := tbl.sum + tbl.length + 1

theorem expandSteps_cons (v : ℕ) (vs : List ℕ) :
    expandSteps (v :: vs) = (v + 1) + expandSteps vs := by
  simp [expandSteps]; omega

theorem expandSteps_nil : expandSteps [] = 1 := rfl

/-- **主规格**：输入 `segs tbl ++ hm :: rest`，`expandSteps tbl` 步后接受，
左带 `pile tbl L`，读头在 `hm` 上。 -/
theorem expand_run (tbl : List ℕ) (L rest : List ΓH) :
    expandTM.run (expandSteps tbl) (cfH 2 L (PvsNP.TabTM.segs tbl ++ hm :: rest))
      = cfH 0 (PvsNP.TabTM.pile tbl L) (hm :: rest) := by
  induction tbl generalizing L with
  | nil =>
    simpa [expandSteps, PvsNP.TabTM.segs, PvsNP.TabTM.pile, cfH] using step_2_hm L rest
  | cons v vs ih =>
    have hsegs : PvsNP.TabTM.segs (v :: vs) ++ hm :: rest
        = List.replicate v ho ++ hz :: (PvsNP.TabTM.segs vs ++ hm :: rest) := by
      simp [PvsNP.TabTM.segs]
    rw [expandSteps_cons, TM.run_add, hsegs, seg2_run, ih]
    congr 1

/-! ## 5. 计数器格数（出口 `nHw` 陈述） -/

/-- 非 `hw` 的符号不计入计数器。 -/
theorem nHw_cons_ne (g : ΓH) (hg : g ≠ hw) (l : List ΓH) :
    PvsNP.ArithTM.nHw (g :: l) = PvsNP.ArithTM.nHw l := by
  simp [PvsNP.ArithTM.nHw, hg]

theorem nHw_nil : PvsNP.ArithTM.nHw ([] : List ΓH) = 0 := rfl

theorem nHw_pile (tbl : List ℕ) :
    PvsNP.ArithTM.nHw ((PvsNP.TabTM.pile tbl []).reverse) = tbl.sum := by
  rw [PvsNP.TabTM.pile_rev]
  simpa using PvsNP.ArithTM.nHw_blocks tbl

/-- **计数器格数**：停机带子上 `hw` 格数 = `tbl.sum`（+ `rest` 原有的）。 -/
theorem expand_count (tbl : List ℕ) (rest : List ΓH) :
    PvsNP.ArithTM.nHw (tapeBits
        (expandTM.run (expandSteps tbl) (cfH 2 [] (PvsNP.TabTM.segs tbl ++ hm :: rest))))
      = tbl.sum + PvsNP.ArithTM.nHw rest := by
  rw [expand_run, tapeBits_cons, PvsNP.ArithTM.nHw_append,
    nHw_cons_ne hm (by decide) rest, nHw_pile]

/-- **A 的交付**：`a` 段 `o^b z` 进去，出来 `a * b` 个计数器格。 -/
theorem expand_count_rep (a b : ℕ) (rest : List ΓH) :
    PvsNP.ArithTM.nHw (tapeBits
        (expandTM.run (expandSteps (List.replicate a b))
          (cfH 2 [] (PvsNP.TabTM.segs (List.replicate a b) ++ hm :: rest))))
      = a * b + PvsNP.ArithTM.nHw rest := by
  rw [expand_count]
  have h : (List.replicate a b).sum = a * b := by
    rw [List.sum_replicate, Nat.nsmul_eq_mul]
  rw [h]

theorem expand_count_rep_nil (a b : ℕ) :
    PvsNP.ArithTM.nHw (tapeBits
        (expandTM.run (expandSteps (List.replicate a b))
          (cfH 2 [] (PvsNP.TabTM.segs (List.replicate a b) ++ [hm])))) = a * b := by
  rw [expand_count_rep, nHw_nil, Nat.add_zero]

/-- 出口带子逐字：`blocks tbl ++ hm :: rest`（填充形）。 -/
theorem expand_tape (tbl : List ℕ) (rest : List ΓH) :
    tapeBits (expandTM.run (expandSteps tbl)
        (cfH 2 [] (PvsNP.TabTM.segs tbl ++ hm :: rest)))
      = PvsNP.TabTM.blocks tbl ++ hm :: rest := by
  rw [expand_run, tapeBits_cons, PvsNP.TabTM.pile_rev]
  simp

/-- 解码收口：读回 `tbl` 与终止符 `hm`。 -/
theorem expand_decodes (tbl : List ℕ) (rest : List ΓH) :
    PvsNP.TabTM.decNats tbl.length (tapeBits
        (expandTM.run (expandSteps tbl) (cfH 2 [] (PvsNP.TabTM.segs tbl ++ hm :: rest))))
      = some (tbl, hm :: rest) := by
  rw [expand_tape]
  exact PvsNP.TabTM.decNats_blocks tbl (hm :: rest)

/-! ## 6. 不停机与空间 -/

/-- 入口配置永不停机（状态 `2` 不是停机态）。 -/
theorem expand_noHalt (tbl : List ℕ) (L rest : List ΓH) :
    ¬ expandTM.halted (cfH 2 L (PvsNP.TabTM.segs tbl ++ hm :: rest)) := by
  cases h : PvsNP.TabTM.segs tbl ++ hm :: rest with
  | nil => exact not_halted_2 L hz []
  | cons a r => simpa [cfH, h] using not_halted_2 L a r

/-- 带长（左带 + 右带格数）。 -/
def tapeLen {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + c.right.length

/-- **单步带长**：任何机器一步最多多一格（右移到空白才长）。 -/
theorem step_tapeLen_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    tapeLen (M.step c) ≤ tapeLen c + 1 := by
  obtain ⟨q, l, a, r⟩ := c
  unfold TM.step
  by_cases h : M.halted ⟨q, l, a, r⟩
  · rw [if_pos h]; simp [tapeLen]
  · rw [if_neg h]
    obtain ⟨s, a', d⟩ := M.δ q a
    cases d with
    | stay => simp [TM.move, tapeLen]
    | left =>
      cases l with
      | nil => simp [TM.move, tapeLen]
      | cons b l' => simp [TM.move, tapeLen]; omega
    | right =>
      cases r with
      | nil => simp [TM.move, tapeLen]
      | cons b r' => simp [TM.move, tapeLen]; omega

/-- **`n` 步带长上界**（通用）：`≤ 初带长 + n`。 -/
theorem run_tapeLen_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (n : ℕ) (c : Cfg Q Γ), tapeLen (M.run n c) ≤ tapeLen c + n
  | 0, c => by simp [TM.run, tapeLen]
  | n + 1, c => by
    have h1 := run_tapeLen_le M n (M.step c)
    have h2 := step_tapeLen_le M c
    show tapeLen (M.run n (M.step c)) ≤ tapeLen c + (n + 1)
    omega

theorem cfH_tapeLen_le (q : ℕ) (L x : List ΓH) :
    tapeLen (cfH q L x) ≤ L.length + x.length := by
  cases x with
  | nil => simp [cfH, tapeLen]
  | cons a r => simp [cfH, tapeLen]

/-- **空间**：`expandSteps tbl` 步内带长 ≤ 输入长 + 步数（≈ 2 倍输入）。 -/
theorem expand_space (tbl : List ℕ) (rest : List ΓH) :
    tapeLen (expandTM.run (expandSteps tbl)
        (cfH 2 [] (PvsNP.TabTM.segs tbl ++ hm :: rest)))
      ≤ (PvsNP.TabTM.segs tbl ++ hm :: rest).length + expandSteps tbl := by
  have h := run_tapeLen_le expandTM (expandSteps tbl)
    (cfH 2 [] (PvsNP.TabTM.segs tbl ++ hm :: rest))
  have h0 := cfH_tapeLen_le 2 [] (PvsNP.TabTM.segs tbl ++ hm :: rest)
  simp only [List.length_nil, Nat.zero_add] at h0
  omega

/-! ## 7. 两条 `decide` 实例 -/

/-- 例 1：`(2,4)` 两段 → 8 个计数器格。 -/
example : PvsNP.ArithTM.nHw (tapeBits
    (expandTM.run (expandSteps [3, 5]) (cfH 2 [] (PvsNP.TabTM.segs [3, 5] ++ [hm])))) = 8 := by
  rw [expand_count]; decide

/-- 例 2：`(3,4)` → 12，出口带子逐字可 `decide`。 -/
example : PvsNP.ArithTM.nHw (PvsNP.TabTM.blocks (List.replicate 3 4)) = 12 := by decide

example : tapeBits (expandTM.run (expandSteps (List.replicate 2 3))
    (cfH 2 [] (PvsNP.TabTM.segs (List.replicate 2 3) ++ [hm])))
    = PvsNP.TabTM.blocks (List.replicate 2 3) ++ [hm] := by
  rw [expand_tape]

end ExpandTM
end PvsNP

#print axioms PvsNP.ExpandTM.expand_run
#print axioms PvsNP.ExpandTM.expand_count_rep
#print axioms PvsNP.ExpandTM.expand_decodes
#print axioms PvsNP.ExpandTM.expand_space
