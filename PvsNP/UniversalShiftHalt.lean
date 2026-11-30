import PvsNP.UniversalStep6Halt
import PvsNP.UniversalShiftSameFrame
import PvsNP.UniversalStep6Budget

/-!
# L166 · 移位段沿途不停机（`asymShift` / `shiftRightSameFrame`，`2|bs|+4` 步）

L148 把 `step6` 的「沿途不停机」化归成三块：回锚 ✅、引擎相 ✅、三段复合胶水 ✅，
**只剩移位段**（`UniversalStep6Halt.lean` 里 `right_no_halt_of` / `left_no_halt_of`
的假设 `hnh1`）。`NOTES_L148_HALT.md` §6 指出缺口在 `asymBack_run` 的 `cons` 分支：
要证「倒数一步态 = `carryA _`（非终止）」，得先做 `u.tailD ++ (mkA :: p0)` 的簿记。

## 本文件交付

* `asymCarry_prev_carryA`：携带相跑 `|cells|+1` 步后态仍是 `carryA _`（形式版，
  比 L148 的 `asymCarry_state_prev_ne` 更强：直接给出 `carryA` 形，故 `≠ accept/reject` 都免费）。
* `asymBack_cons_penult_not_halted`：`asymBack_run` 的 `cons` 分支**倒数一步**不停机
  （簿记完全对齐 `asymBack_run` 的 `s1`/`s2`/`hcarry`）。
* `asymBack_no_halt` / `asymScan_no_halt` ⇒ **`asymShift_no_halt`**（左支，无条件）。
* `shiftRF_no_halt`：右支 `shiftRightSameFrame`（走 `mapTM`/镜像的 `halted` 传递，无条件）。
* `left_no_halt_uncond` / `right_no_halt_uncond`：`LeftNoHalt` / `RightNoHalt` 的
  移位假设 `hnh1` **已消掉**，只剩重编码段自己的两条（`hrec`/`hnh2`/`hacc2`）。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivShiftHalt

open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivShiftAsym
open PvsNP.UnivShiftRight
open PvsNP.UnivShiftSameFrame
open PvsNP.UnivSymRecode
open PvsNP.UnivStep6Halt
open PvsNP.UnivStep6Budget

/-! ## §1 携带相「倒数一步」的形态版 -/

/-- **携带相跑 `|cells|+1` 步后态仍是 `carryA _`**（`asymCarry_run` 截去末拍）。
`carryA v = ⟨2+v⟩ ≤ ⟨7⟩` ⇒ 既非 `accept = ⟨8⟩` 也非 `reject = ⟨9⟩`，故非终止。 -/
theorem asymCarry_prev_carryA (v a : Sym6) (cells l₀ X : List Sym6) (ha : a ≠ mkA)
    (hc : ∀ x ∈ cells, x ≠ mkA) :
    ∃ w : Sym6, ((asymShift).run (cells.length + 1)
      ⟨carryA v, cells ++ (mkA :: l₀), a, X⟩).state = carryA w := by
  induction cells generalizing a v X with
  | nil =>
    refine ⟨a, ?_⟩
    show (asymShift.step ⟨carryA v, mkA :: l₀, a, X⟩).state = carryA a
    rw [asymShift_step_carry_sym (v := v) (a := a) (l := mkA :: l₀) (r := X) ha]
  | cons c cells ih =>
    have hc_sym : c ≠ mkA := hc c (by simp)
    have hc' : ∀ y ∈ cells, y ≠ mkA := fun y hy => hc y (List.mem_cons_of_mem c hy)
    have hstep : asymShift.step ⟨carryA v, c :: (cells ++ (mkA :: l₀)), a, X⟩
        = ⟨carryA a, cells ++ (mkA :: l₀), c, v :: X⟩ := by
      rw [asymShift_step_carry_sym (v := v) (a := a) (l := c :: (cells ++ (mkA :: l₀)))
        (r := X) ha]
      simp only [List.tailD_cons, List.headD_cons]
    show ∃ w, (asymShift.run (cells.length + 1) (asymShift.step
      ⟨carryA v, c :: (cells ++ (mkA :: l₀)), a, X⟩)).state = carryA w
    rw [hstep]
    exact ih (v := a) (a := c) (X := v :: X) hc_sym hc'

/-! ## §2 回搬段（`asymBack_run` 的 `cons` 分支）倒数一步不停机 -/

/-- **`asymBack_run` 的 `cons` 分支倒数一步**：第 `|bs'|+3` 步（总 `|bs'|+4` 步的倒数一拍）
态是 `carryA _`。簿记照抄 `asymBack_run`（`hcfg`/`s1`/`s2`/`hcarry`），
只是把 `asymCarry_run` 换成截一拍的 `asymCarry_prev_carryA`。 -/
theorem asymBack_cons_penult_not_halted (b z : Sym6) (bs' rest p0 : List Sym6)
    (hb : b ≠ mkA) (hbs' : ∀ x ∈ bs', x ≠ mkA) :
    ¬ (asymShift).halted
      ((asymShift).run (bs'.length + 3)
        ⟨⟨0, by omega⟩, (bs' ++ [z]).reverse ++ (b :: (mkA :: p0)), mkB, rest⟩) := by
  set u : List Sym6 := bs'.reverse ++ [b] with hu_def
  have hu_ne : u ≠ [] := by simp [hu_def]
  have hmem : ∀ x ∈ u, x ≠ mkA := by
    intro x hx
    rw [hu_def] at hx
    rcases List.mem_append.mp hx with h | h
    · exact hbs' x (List.mem_reverse.mp h)
    · simp only [List.mem_singleton] at h
      subst h; exact hb
  have hc_u : ∀ x ∈ u.tailD [], x ≠ mkA := by
    intro x hx
    refine hmem x (List.mem_of_mem_tail ?_)
    cases h : u with
    | nil => exact absurd h hu_ne
    | cons y ys => rw [h] at hx; simpa [h] using hx
  have ha_u : u.headD z0 ≠ mkA := by
    cases hu' : u with
    | nil => exact absurd hu' hu_ne
    | cons x xs =>
      simp only [List.headD_cons]
      exact hmem x (by rw [hu']; simp)
  have hcfg : (bs' ++ [z]).reverse ++ (b :: (mkA :: p0)) = z :: (u ++ (mkA :: p0)) := by
    rw [List.reverse_append, List.reverse_singleton, hu_def]
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
  have htail : (u ++ (mkA :: p0)).tailD [] = u.tailD [] ++ (mkA :: p0) := by
    cases hu : u with
    | nil => exact absurd hu hu_ne
    | cons y ys => rfl
  have hhead : (u ++ (mkA :: p0)).headD z0 = u.headD z0 := by
    cases hu : u with
    | nil => exact absurd hu hu_ne
    | cons y ys => rfl
  have s1 : asymShift.step ⟨⟨0, by omega⟩, z :: (u ++ (mkA :: p0)), mkB, rest⟩
      = ⟨⟨1, by omega⟩, u ++ (mkA :: p0), z, mkB :: rest⟩ := by
    rw [asymShift_step0_mark]
    simp only [List.tailD_cons, List.headD_cons]
  have s2 : asymShift.step ⟨⟨1, by omega⟩, u ++ (mkA :: p0), z, mkB :: rest⟩
      = ⟨carryA z, u.tailD [] ++ (mkA :: p0), u.headD z0, z0 :: mkB :: rest⟩ := by
    rw [asymShift_step1, htail, hhead]
  have h2s : asymShift.run 2
      ⟨⟨0, by omega⟩, (bs' ++ [z]).reverse ++ (b :: (mkA :: p0)), mkB, rest⟩
      = ⟨carryA z, u.tailD [] ++ (mkA :: p0), u.headD z0, z0 :: mkB :: rest⟩ := by
    show asymShift.step (asymShift.step
      ⟨⟨0, by omega⟩, (bs' ++ [z]).reverse ++ (b :: (mkA :: p0)), mkB, rest⟩) = _
    rw [hcfg, s1, s2]
  have hlenu : (u.tailD ([] : List Sym6)).length = bs'.length := by
    have htu : (u.tailD ([] : List Sym6)).length = u.length - 1 := by
      obtain ⟨x, xs, hux⟩ : ∃ x xs, u = x :: xs := by
        cases hh : u with
        | nil => exact absurd hh hu_ne
        | cons x xs => exact ⟨x, xs, rfl⟩
      rw [hux]; rfl
    have hu1 : u.length = bs'.length + 1 := by rw [hu_def]; simp
    omega
  have hstep : bs'.length + 3 = 2 + ((u.tailD ([] : List Sym6)).length + 1) := by
    rw [hlenu]; omega
  rw [hstep, TM.run_add, h2s]
  obtain ⟨w, hw⟩ := asymCarry_prev_carryA z (u.headD z0) (u.tailD []) p0
    (z0 :: mkB :: rest) ha_u hc_u
  intro hh
  rw [TM.halted] at hh
  rcases hh with h | h
  · exact carryA_ne_accept w (hw.symm.trans h)
  · exact carryA_ne_reject w (hw.symm.trans h)

/-! ## §3 回搬段全程不停 -/

/-- **回搬段（`|bs|+3` 步）沿途不停**。`bs = []` 分支两拍显式算（态 `carryA b`），
`bs = bs' ++ [z]` 分支交给 §2 的倒数一步 + `TM.not_halted_run_le`。 -/
theorem asymBack_no_halt (b : Sym6) (bs rest p0 : List Sym6) (hb : b ≠ mkA)
    (hbs : ∀ x ∈ bs, x ≠ mkA) :
    ∀ j, j < bs.length + 3 →
      ¬ (asymShift).halted
        ((asymShift).run j ⟨⟨0, by omega⟩, bs.reverse ++ (b :: (mkA :: p0)), mkB, rest⟩) := by
  obtain rfl | ⟨bs', z, rfl⟩ := List.eq_nil_or_concat bs
  · have s1 : asymShift.step ⟨⟨0, by omega⟩, b :: (mkA :: p0), mkB, rest⟩
        = ⟨⟨1, by omega⟩, mkA :: p0, b, mkB :: rest⟩ := by
      rw [asymShift_step0_mark]
      simp only [List.tailD_cons, List.headD_cons]
    have s2 : asymShift.step ⟨⟨1, by omega⟩, mkA :: p0, b, mkB :: rest⟩
        = ⟨carryA b, p0, mkA, z0 :: mkB :: rest⟩ := by
      rw [asymShift_step1]
      simp only [List.tailD_cons, List.headD_cons]
    have h2s : asymShift.run 2
        ⟨⟨0, by omega⟩, ([] : List Sym6).reverse ++ (b :: (mkA :: p0)), mkB, rest⟩
        = ⟨carryA b, p0, mkA, z0 :: mkB :: rest⟩ := by
      show asymShift.step (asymShift.step
        ⟨⟨0, by omega⟩, b :: (mkA :: p0), mkB, rest⟩) = _
      rw [s1, s2]
    have hnh : ¬ (asymShift).halted
        ((asymShift).run 2
          ⟨⟨0, by omega⟩, ([] : List Sym6).reverse ++ (b :: (mkA :: p0)), mkB, rest⟩) := by
      rw [h2s]
      exact asymShift_not_halted (carryA_ne_accept b) (carryA_ne_reject b)
        p0 mkA (z0 :: mkB :: rest)
    intro j hj
    exact fun hh => TM.not_halted_run_le (asymShift) (k := 2)
      (by have h := hj; simp only [List.length_nil] at h; omega) hnh hh
  · rw [List.concat_eq_append]
    have hnh := asymBack_cons_penult_not_halted b z bs' rest p0 hb
      (fun x hx => hbs x (by rw [List.concat_eq_append]; exact List.mem_append_left _ hx))
    intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    exact fun hh => TM.not_halted_run_le (asymShift) (k := bs'.length + 3) (by omega) hnh hh

/-! ## §4 右扫段全程不停 -/

/-- **右扫段（`|bs|+1` 步）沿途不停**：落在态 `⟨0⟩`（读 `mkB` 停扫），非终止。 -/
theorem asymScan_no_halt (b : Sym6) (bs rest p0 : List Sym6) (hbB : b ≠ mkB)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) :
    ∀ j, j ≤ bs.length + 1 →
      ¬ (asymShift).halted
        ((asymShift).run j ⟨⟨0, by omega⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩) := by
  have hsc := asymScan_run bs (mkA :: p0) b rest hbB hbsB
  have hnh : ¬ (asymShift).halted
      ((asymShift).run (bs.length + 1)
        ⟨⟨0, by omega⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩) := by
    rw [hsc]
    exact asymShift_not_halted (by decide) (by decide) _ mkB rest
  intro j hj
  exact fun hh => TM.not_halted_run_le (asymShift) (k := bs.length + 1) hj hnh hh

/-! ## §5 左支：`asymShift` 全程不停（无条件） -/

/-- **★ 非均匀锚左移 `2|bs|+4` 步全程不停**（左支 `lw6` 的移位段义务，无假设地给出）。 -/
theorem asymShift_no_halt (b : Sym6) (bs rest p0 : List Sym6) (hbB : b ≠ mkB)
    (hbA : b ≠ mkA) (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA) :
    ∀ j, j < 2 * bs.length + 4 →
      ¬ (asymShift).halted
        ((asymShift).run j ⟨⟨0, by omega⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩) := by
  intro j hj
  by_cases hj1 : j ≤ bs.length + 1
  · exact asymScan_no_halt b bs rest p0 hbB hbsB j hj1
  · push_neg at hj1
    have hsl := asymScan_run bs (mkA :: p0) b rest hbB hbsB
    have hsplit : j = (bs.length + 1) + (j - (bs.length + 1)) := by omega
    rw [hsplit, TM.run_add, hsl]
    exact asymBack_no_halt b bs rest p0 hbA hbsA (j - (bs.length + 1)) (by omega)

/-! ## §6 右支：`shiftRightSameFrame` 全程不停（无条件） -/

/-- **★ 同框右移 `2|bs|+4` 步全程不停**（右支 `rw6` 的移位段义务）。
`shiftRightSameFrame = mapTM σ σ asymShiftR`、`asymShiftR = asymShift.mirror`：
`cfgSym σ` 与 `mapTM` 都不动 `halted` 的状态判据，镜像由 `TM.mirror_halted` 转回左支。 -/
theorem shiftRF_no_halt (b : Sym6) (bs rest p0 : List Sym6) (hbB : b ≠ mkB)
    (hbA : b ≠ mkA) (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA) :
    ∀ j, j < 2 * bs.length + 4 →
      ¬ (shiftRightSameFrame).halted
        ((shiftRightSameFrame).run j ⟨⟨0, by omega⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩) := by
  have hbsσ : ∀ x ∈ bs, σ x = x := fun x hx => σ_eq_self (hbsA x hx) (hbsB x hx)
  have hbσ : σ b = b := σ_eq_self hbA hbB
  have hin : cfgSym σ (⟨⟨0, by omega⟩, bs ++ (mkB :: rest.map σ), b,
        mkA :: p0.map σ⟩ : Cfg (Fin 10) Sym6)
      = (⟨⟨0, by omega⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩ : Cfg (Fin 10) Sym6) := by
    simp only [cfgSym, List.map_append, List.map_cons, List.map_nil]
    rw [map_σ_eq_self bs hbsσ, σ_mkB, map_σσ rest, hbσ, σ_mkA, map_σσ p0]
  intro j hj
  have hrun : (shiftRightSameFrame).run j
        ⟨⟨0, by omega⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩
      = cfgSym σ (asymShiftR.run j
          ⟨⟨0, by omega⟩, bs ++ (mkB :: rest.map σ), b, mkA :: p0.map σ⟩) := by
    rw [← hin]
    exact shiftRightSameFrame_run_map j _
  intro hh
  rw [hrun] at hh
  have hhR : asymShiftR.halted (asymShiftR.run j
      ⟨⟨0, by omega⟩, bs ++ (mkB :: rest.map σ), b, mkA :: p0.map σ⟩) := hh
  have hmr : asymShiftR.run j
        ⟨⟨0, by omega⟩, bs ++ (mkB :: rest.map σ), b, mkA :: p0.map σ⟩
      = mirrorCfg ((asymShift).run j
          ⟨⟨0, by omega⟩, mkA :: p0.map σ, b, bs ++ (mkB :: rest.map σ)⟩) :=
    TM.mirror_run (asymShift) j
      ⟨⟨0, by omega⟩, mkA :: p0.map σ, b, bs ++ (mkB :: rest.map σ)⟩
  have hL : asymShiftR.halted
      (mirrorCfg ((asymShift).run j
        ⟨⟨0, by omega⟩, mkA :: p0.map σ, b, bs ++ (mkB :: rest.map σ)⟩)) := by
    rw [← hmr]
    exact hhR
  exact (asymShift_no_halt b bs (rest.map σ) (p0.map σ) hbB hbA hbsB hbsA j hj)
    ((TM.mirror_halted (asymShift)
      ((asymShift).run j ⟨⟨0, by omega⟩, mkA :: p0.map σ, b, bs ++ (mkB :: rest.map σ)⟩)).mp hL)

/-! ## §7 消掉 `RightNoHalt` / `LeftNoHalt` 的移位假设 -/

/-- **左支义务（移位假设已消）**：只剩重编码段自己的三条。 -/
theorem left_no_halt_uncond (w m : ℕ) (b : Sym6) (bs rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    LeftNoHalt w m b bs rest p0 :=
  left_no_halt_of w m b bs rest p0
    (asymShift_run b bs rest p0 hbB hbA hbsB hbsA)
    (asymShift_no_halt b bs rest p0 hbB hbA hbsB hbsA) hrec hnh2 hacc2

/-- **右支义务（移位假设已消）**：只剩重编码段自己的三条。 -/
theorem right_no_halt_uncond (w m : ℕ) (b : Sym6) (bs rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    RightNoHalt w m b bs rest p0 :=
  right_no_halt_of w m b bs rest p0
    (shiftRightSameFrame_run b bs rest p0 hbB hbA hbsB hbsA)
    (shiftRF_no_halt b bs rest p0 hbB hbA hbsB hbsA) hrec hnh2 hacc2

end UnivShiftHalt
end PvsNP

#print axioms PvsNP.UnivShiftHalt.asymCarry_prev_carryA
#print axioms PvsNP.UnivShiftHalt.asymBack_cons_penult_not_halted
#print axioms PvsNP.UnivShiftHalt.asymBack_no_halt
#print axioms PvsNP.UnivShiftHalt.asymScan_no_halt
#print axioms PvsNP.UnivShiftHalt.asymShift_no_halt
#print axioms PvsNP.UnivShiftHalt.shiftRF_no_halt
#print axioms PvsNP.UnivShiftHalt.left_no_halt_uncond
#print axioms PvsNP.UnivShiftHalt.right_no_halt_uncond
