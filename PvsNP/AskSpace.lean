import PvsNP.AskWriteBack

/-!
# F4 · 自指空间账：同带、查询块保留、度合成

`NOTES_F1_ASK.md` §2 把 `NP^PSPACE ⊆ PSPACE` 的空间账写成三条**规则**，
`NOTES_F3_WRITEBACK.md` §4 记账说「空间账定理（仍是规则，不是 Lean 定理）」。
本文件把那三条规则做成定理：

1. **同带不额外占带**（§2 规则 1）
   - 通用上界：任意一步最多多占 1 格（`step_cells_le`），`n` 步最多多占 `n` 格
     （`run_cells_le`）——「除常数（这里是步数）之外不增」。
   - 精确版：子机**归位**（`Restores`）时，整段跑完的格数**恰等于**跑之前的格数
     （`restores_cells`），因为带子是同一份、原样交还。这就是「不能叠加两份带子」。
   - 合成出口（`askAnswer_space`）：整段（检测 ▸ 挂子机 ▸ 写回）跑完，
     左带空、格数 `= 1 + |z|`，`z` 只占一条带。
2. **查询块原样保留**（§2 规则 2）：`restores_tail`（子机交还时 `right = z` 逐字）、
   `writeAns_tail`（写回只改头一格，`right` 不动）、`askAnswer_space`（整段出口 `right = z`）。
3. **度账**（§2 规则 3）：`pow_max`（`n^max = max`）、`pow_pow_compose`（`(n^e)^D = n^(e·D)`）、
   `space_bound`（显式界）、`askSpace_poly`（**一个**自然数度数吃得下：`deg = max d (e·D)`）。

零 sorry / 零 admit，公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/

namespace PvsNP

namespace AskSpace

open TM

/-! ## 1. 带格数：`|左带| + 1 + |右带|` -/

/-- 一条带的格数（含头格）。 -/
def cells {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + 1 + c.right.length

/-- 左带为空时（`pending` / `after` / 写回出口的形状）格数只看右带。 -/
theorem cells_left_nil {Q Γ : Type} (q : Q) (a : Γ) (r : List Γ) :
    cells (⟨q, [], a, r⟩ : Cfg Q Γ) = 1 + r.length := rfl

/-- `move` 最多多占一格。 -/
theorem move_cells_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (s : Q) (l : List Γ)
    (a : Γ) (r : List Γ) (d : Dir) :
    cells (M.move s l a r d) ≤ l.length + 1 + r.length + 1 := by
  cases d with
  | stay => simp [TM.move, cells] <;> omega
  | left => cases l with
    | nil => simp [TM.move, cells] <;> omega
    | cons b l' => simp [TM.move, cells] <;> omega
  | right => cases r with
    | nil => simp [TM.move, cells] <;> omega
    | cons b r' => simp [TM.move, cells] <;> omega

/-- 一步最多多占一格（唯一会「加格」的动作是往带子尽头外走一格）。 -/
theorem step_cells_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    cells (M.step c) ≤ cells c + 1 := by
  obtain ⟨q, l, hd, rt⟩ := c
  by_cases h : M.halted ⟨q, l, hd, rt⟩
  · rw [TM.step, if_pos h]
    simp only [cells]
    omega
  · rw [TM.step, if_neg h]
    cases M.δ q hd with
    | mk s ad =>
      cases ad with
      | mk a d =>
        exact move_cells_le M s l a rt d

/-- `n` 步最多多占 `n` 格。 -/
theorem run_cells_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    cells (M.run n c) ≤ cells c + n := by
  induction n generalizing c with
  | zero => simp [TM.run, cells]
  | succ n ih =>
    have h1 : M.run (n + 1) c = M.run n (M.step c) := rfl
    rw [h1]
    have ih' := ih (M.step c)
    have hstep := step_cells_le M c
    omega

/-! ## 2. 子机归位 ⇒ 格数精确不变、查询块逐字还在 -/

/-- 归位规格的直接推论：跑完 `left = []`、`right = r'`（查询块一字不动）。 -/
theorem restores_tail {Qs Γ : Type} [DecidableEq Qs] {S : TM Qs Γ} {b : ℕ} {blank : Γ} {st : Qs}
    (hrest : AskWriteBack.Restores S b blank st) (r' : List Γ) :
    (S.run b ⟨S.start, [], blank, r'⟩).right = r' ∧
    (S.run b ⟨S.start, [], blank, r'⟩).left = [] := by
  rw [hrest r']
  exact ⟨rfl, rfl⟩

/-- **同带不额外占带（精确版）**：子机整段跑完，格数**等于**跑之前（不是 ≤ +常数）。 -/
theorem restores_cells {Qs Γ : Type} [DecidableEq Qs] {S : TM Qs Γ} {b : ℕ} {blank : Γ} {st : Qs}
    (hrest : AskWriteBack.Restores S b blank st) (r' : List Γ) :
    cells (S.run b ⟨S.start, [], blank, r'⟩) = 1 + r'.length := by
  rw [hrest r']
  exact cells_left_nil st blank r'

/-! ## 3. 写回只改一格：格数与右带都不动 -/

theorem writeAns_tail {Γ : Type} (ans blank a : Γ) (l r : List Γ) (m : ℕ) :
    ((AskWriteBack.writeAns ans blank).run (m + 1) ⟨(0 : Fin 4), l, a, r⟩).right = r := by
  rw [AskWriteBack.writeAns_run]

theorem writeAns_cells {Γ : Type} (ans blank a : Γ) (l r : List Γ) (m : ℕ) :
    cells ((AskWriteBack.writeAns ans blank).run (m + 1) ⟨(0 : Fin 4), l, a, r⟩)
      = l.length + 1 + r.length := by
  rw [AskWriteBack.writeAns_run]
  simp [cells]

/-! ## 4. 整段空间账：检测 ▸ 挂子机 ▸ 写回，一条带、格数 `1 + |z|` -/

section Compose

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (M : TM Q Γ) (ask : Q) (S : TM Qs Γ)

/-- **整段自指空间账**（这是 `NP^PSPACE ⊆ PSPACE` 的核心账）：
F3 的整段合成跑完后，
* 挂子机段的格数 `= 1 + |z|`（`z` 只占一条带，没有第二份带子）；
* 写回段的右带 `= z` 逐字不动；
* 写回段的格数还是 `= 1 + |z|`（只改头一格）。

前提逐字取自 `AskWriteBack.askAnswer_run`（检测假设 + `hbl` + 子机界 + `Restores` + `ans`）。 -/
theorem askAnswer_space (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (st : Qs) (hst : st = S.accept ∨ st = S.reject)
    (hrest : ∀ r' : List Γ, S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨st, [], M.blank, r'⟩)
    (ans : Γ) :
    ∃ r' : List Γ,
      cells ((AskHang.hang M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
          ((AskHang.hang M ask S).init x)) = 1 + r'.length ∧
      ((AskWriteBack.writeAns ans M.blank).run 1 ⟨(0 : Fin 4), [], M.blank, r'⟩).right = r' ∧
      cells ((AskWriteBack.writeAns ans M.blank).run 1
          ⟨(0 : Fin 4), [], M.blank, r'⟩) = 1 + r'.length := by
  obtain ⟨r', hrun, hwb⟩ :=
    AskWriteBack.askAnswer_run (M := M) (ask := ask) (S := S) (x := x) (t := t) (k := k)
      (b := b) (h := h) (hask := hask) (hacc := hacc) (hrej := hrej) (hbuf := hbuf)
      (hlen := hlen) (hhead := hhead) (hbl := hbl) (hb := hb) (st := st) (hst := hst)
      (hrest := hrest) (ans := ans)
  refine ⟨r', ?_, ?_, ?_⟩
  · rw [hrun]; exact cells_left_nil _ _ _
  · rw [hwb]
  · rw [hwb]; exact cells_left_nil _ _ _

end Compose

/-! ## 5. 度账：`n^max = max`、`(n^e)^D = n^(e·D)`、显式界 -/

/-- `n^max a b = max (n^a) (n^b)`（`n ≥ 1`）。max 能吸收度数。 -/
theorem pow_max (n a b : ℕ) (hn : 1 ≤ n) : n ^ max a b = max (n ^ a) (n ^ b) := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, max_eq_right (Nat.pow_le_pow_right hn hab)]
  · rw [max_eq_left hab, max_eq_left (Nat.pow_le_pow_right hn hab)]

/-- 多项式度可以合成：`(n^e)^D = n^(e·D)`（自然数上，无系数损耗）。 -/
theorem pow_pow_compose (n e D : ℕ) : (n ^ e) ^ D = n ^ (e * D) := (Nat.pow_mul n e D).symm

/-- 合成度数 = `max d (e·D)`。 -/
def spaceDeg (d e D : ℕ) : ℕ := max d (e * D)

/-- 合成的显式系数：`1 + d + (e+1)^D + D`。 -/
def spaceCoef (d e D : ℕ) : ℕ := 1 + d + (e + 1) ^ D + D

/-- **空间账（显式多项式）**：
内层机在 `n^d + d` 格、每次查询长 `n^e + e`、子机在 `m^D + D` 格（`m = n^e + e`）⇒
整台在 `spaceCoef · n^spaceDeg` 格内。 -/
theorem space_bound (d e D n : ℕ) (hD : 1 ≤ D) (hn : 1 ≤ n) :
    (n ^ d + d) + ((n ^ e + e) ^ D + D) ≤ spaceCoef d e D * n ^ spaceDeg d e D := by
  have hdeg : d ≤ spaceDeg d e D := le_max_left _ _
  have hdeg2 : e * D ≤ spaceDeg d e D := le_max_right _ _
  have hnd : n ^ d ≤ n ^ spaceDeg d e D := Nat.pow_le_pow_right hn hdeg
  have hneD : n ^ (e * D) ≤ n ^ spaceDeg d e D := Nat.pow_le_pow_right hn hdeg2
  have hpos : 0 < n ^ spaceDeg d e D := Nat.pow_pos (by omega)
  have hpos1 : 1 ≤ n ^ spaceDeg d e D := by omega
  have he : e ≤ e * D := by simpa using Nat.mul_le_mul_left e hD
  have hne : n ^ e ≤ n ^ spaceDeg d e D :=
    le_trans (Nat.pow_le_pow_right hn he) hneD
  -- `n^e + e ≤ (e+1) * n^e`
  have he1 : 1 ≤ n ^ e := by
    have hpe : (0 : ℕ) < n ^ e := Nat.pow_pos (by omega)
    omega
  have hstep : n ^ e + e ≤ (e + 1) * n ^ e := by
    have h1 : e ≤ e * n ^ e := by simpa using Nat.mul_le_mul_left e he1
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hA : (n ^ e + e) ^ D ≤ (e + 1) ^ D * n ^ spaceDeg d e D := by
    calc (n ^ e + e) ^ D ≤ ((e + 1) * n ^ e) ^ D := Nat.pow_le_pow_left hstep D
      _ = (e + 1) ^ D * n ^ (e * D) := by rw [Nat.mul_pow, Nat.pow_mul]
      _ ≤ (e + 1) ^ D * n ^ spaceDeg d e D := Nat.mul_le_mul_left _ hneD
  have hd2 : d ≤ d * n ^ spaceDeg d e D := by simpa using Nat.mul_le_mul_left d hpos1
  have hD2 : D ≤ D * n ^ spaceDeg d e D := by simpa using Nat.mul_le_mul_left D hpos1
  have hexp : spaceCoef d e D * n ^ spaceDeg d e D
      = n ^ spaceDeg d e D + d * n ^ spaceDeg d e D
        + (e + 1) ^ D * n ^ spaceDeg d e D + D * n ^ spaceDeg d e D := by
    unfold spaceCoef; ring
  rw [hexp]
  omega

/-- **`askSpace_poly`**：整台在**一个**显式多项式空间内——
度数 `max d (e·D)`、系数 `1 + d + (e+1)^D + D`。
（`d` 外层度数、`e` 查询长度度数、`D` 子机度数，都固定 ⇒ 度数是一个自然数，
`exists_plan_two` 吃得下。） -/
theorem askSpace_poly (d e D : ℕ) (hD : 1 ≤ D) :
    ∃ d' c' : ℕ, ∀ n : ℕ, 1 ≤ n →
      (n ^ d + d) + ((n ^ e + e) ^ D + D) ≤ c' * n ^ d' :=
  ⟨spaceDeg d e D, spaceCoef d e D, fun n hn => space_bound d e D n hD hn⟩

/-- 度数显式写死版（不用 `∃`）。 -/
theorem askSpace_poly_explicit (d e D : ℕ) (hD : 1 ≤ D) (n : ℕ) (hn : 1 ≤ n) :
    (n ^ d + d) + ((n ^ e + e) ^ D + D)
      ≤ spaceCoef d e D * n ^ max d (e * D) :=
  space_bound d e D n hD hn

/-! ## 6. 小例 -/

example : cells (⟨(), [], (), []⟩ : Cfg Unit Unit) = 1 := rfl
example : cells (⟨(), [(), ()], (), [()]⟩ : Cfg Unit Unit) = 4 := rfl
example : ((AskWriteBack.writeAns true false).run 3 ⟨(0 : Fin 4), [], false, [true]⟩).right
    = [true] := by decide
example : spaceDeg 2 1 1 = 2 := by decide
example : spaceCoef 2 1 1 = 6 := by decide
example : (3 ^ 2 + 2) + ((3 ^ 1 + 1) ^ 1 + 1)
    ≤ spaceCoef 2 1 1 * 3 ^ spaceDeg 2 1 1 := by decide

end AskSpace

end PvsNP
