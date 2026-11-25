import PvsNP.SegNav

/-!
# 比较两段一元是否相等（`cmpU`）

带子：`left = L`，头在 A 段第一个 `o`；`right = o^a ++ z :: o :: (o^b ++ z :: R)`
（A 段 = `o^(a+1) z`，B 段 = `o^(b+1) z`）。游标 `y` 标 A、`t` 标 B。

判 `a = b`，结束时把 `y`/`t` 都写回 `o`（两段恢复原样）。

状态表见 `NOTES_T3_cmp.md`。状态 0..10 工作态，11 = accept、12 = reject。
-/

set_option autoImplicit false

namespace PvsNP
namespace CmpUnary

open PvsNP Lookup

/-- 比较两段一元：`0` 起步，`11` 接受（相等），`12` 拒绝（不等）。 -/
def cmpU : TM (Fin 13) ΓL where
  start := 0
  accept := 11
  reject := 12
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = o then (1, y, Dir.stay) else (12, g, Dir.stay))
    else if q = 1 then
      (if g = o then (1, o, Dir.right) else if g = z then (2, z, Dir.right) else (1, g, Dir.right))
    else if q = 2 then
      (if g = o then (3, t, Dir.stay) else (12, g, Dir.stay))
    else if q = 3 then
      (if g = y then (4, y, Dir.stay) else (3, g, Dir.left))
    else if q = 4 then
      (if g = y then (4, o, Dir.right) else if g = o then (5, y, Dir.stay)
        else if g = z then (8, z, Dir.stay) else (12, g, Dir.stay))
    else if q = 5 then
      (if g = t then (6, t, Dir.stay) else (5, g, Dir.right))
    else if q = 6 then
      (if g = t then (6, o, Dir.right) else if g = o then (3, t, Dir.stay)
        else if g = z then (7, z, Dir.stay) else (12, g, Dir.stay))
    else if q = 7 then
      (if g = y then (12, o, Dir.stay) else (7, g, Dir.left))
    else if q = 8 then
      (if g = t then (9, t, Dir.stay) else (8, g, Dir.right))
    else if q = 9 then
      (if g = t then (9, o, Dir.right) else if g = o then (12, o, Dir.stay)
        else if g = z then (10, z, Dir.stay) else (12, g, Dir.stay))
    else if q = 10 then
      (if g = z then (11, z, Dir.stay) else (10, g, Dir.stay))
    else (q, g, Dir.stay)

/-! ## 符号互不相同 -/

@[simp] theorem zo : z ≠ o := by decide
@[simp] theorem zy : z ≠ y := by decide
@[simp] theorem zt : z ≠ t := by decide
@[simp] theorem oy : o ≠ y := by decide
@[simp] theorem ot : o ≠ t := by decide
@[simp] theorem yz : y ≠ z := by decide
@[simp] theorem oz : o ≠ z := by decide
@[simp] theorem yo : y ≠ o := by decide
@[simp] theorem yt : y ≠ t := by decide
@[simp] theorem tz : t ≠ z := by decide
@[simp] theorem t_o : t ≠ o := by decide
@[simp] theorem ty : t ≠ y := by decide

/-! ## 单步 -/

theorem step0 (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨0, L, o, Bl⟩ = ⟨1, L, y, Bl⟩ := by
  show (cmpU).step ⟨0, L, o, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step1_o (L : List ΓL) (b : ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨1, L, o, b :: Bl⟩ = ⟨1, o :: L, b, Bl⟩ := by
  show (cmpU).step ⟨1, L, o, b :: Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step1_z (L : List ΓL) (b : ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨1, L, z, b :: Bl⟩ = ⟨2, z :: L, b, Bl⟩ := by
  show (cmpU).step ⟨1, L, z, b :: Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step1_other (L : List ΓL) (c b : ΓL) (Bl : List ΓL) (hc : c ≠ z) (hc2 : c ≠ o) :
    (cmpU).step ⟨1, L, c, b :: Bl⟩ = ⟨1, c :: L, b, Bl⟩ := by
  show (cmpU).step ⟨1, L, c, b :: Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU, hc, hc2]

theorem step2 (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨2, L, o, Bl⟩ = ⟨3, L, t, Bl⟩ := by
  show (cmpU).step ⟨2, L, o, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step3_left (L : List ΓL) (b c : ΓL) (Bl : List ΓL) (hc : c ≠ y) :
    (cmpU).step ⟨3, b :: L, c, Bl⟩ = ⟨3, L, b, c :: Bl⟩ := by
  show (cmpU).step ⟨3, b :: L, c, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU, hc]

theorem step3_stop (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨3, L, y, Bl⟩ = ⟨4, L, y, Bl⟩ := by
  show (cmpU).step ⟨3, L, y, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step4_y (L : List ΓL) (b : ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨4, L, y, b :: Bl⟩ = ⟨4, o :: L, b, Bl⟩ := by
  show (cmpU).step ⟨4, L, y, b :: Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step4_o (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨4, L, o, Bl⟩ = ⟨5, L, y, Bl⟩ := by
  show (cmpU).step ⟨4, L, o, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step4_z (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨4, L, z, Bl⟩ = ⟨8, L, z, Bl⟩ := by
  show (cmpU).step ⟨4, L, z, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step5_right (L : List ΓL) (c b : ΓL) (Bl : List ΓL) (hc : c ≠ t) :
    (cmpU).step ⟨5, L, c, b :: Bl⟩ = ⟨5, c :: L, b, Bl⟩ := by
  show (cmpU).step ⟨5, L, c, b :: Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU, hc]

theorem step5_stop (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨5, L, t, Bl⟩ = ⟨6, L, t, Bl⟩ := by
  show (cmpU).step ⟨5, L, t, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step6_t (L : List ΓL) (b : ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨6, L, t, b :: Bl⟩ = ⟨6, o :: L, b, Bl⟩ := by
  show (cmpU).step ⟨6, L, t, b :: Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step6_o (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨6, L, o, Bl⟩ = ⟨3, L, t, Bl⟩ := by
  show (cmpU).step ⟨6, L, o, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step6_z (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨6, L, z, Bl⟩ = ⟨7, L, z, Bl⟩ := by
  show (cmpU).step ⟨6, L, z, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step7_left (L : List ΓL) (b c : ΓL) (Bl : List ΓL) (hc : c ≠ y) :
    (cmpU).step ⟨7, b :: L, c, Bl⟩ = ⟨7, L, b, c :: Bl⟩ := by
  show (cmpU).step ⟨7, b :: L, c, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU, hc]

theorem step7_stop (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨7, L, y, Bl⟩ = ⟨12, L, o, Bl⟩ := by
  show (cmpU).step ⟨7, L, y, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step8_right (L : List ΓL) (c b : ΓL) (Bl : List ΓL) (hc : c ≠ t) :
    (cmpU).step ⟨8, L, c, b :: Bl⟩ = ⟨8, c :: L, b, Bl⟩ := by
  show (cmpU).step ⟨8, L, c, b :: Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU, hc]

theorem step8_stop (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨8, L, t, Bl⟩ = ⟨9, L, t, Bl⟩ := by
  show (cmpU).step ⟨8, L, t, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step9_t (L : List ΓL) (b : ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨9, L, t, b :: Bl⟩ = ⟨9, o :: L, b, Bl⟩ := by
  show (cmpU).step ⟨9, L, t, b :: Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step9_o (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨9, L, o, Bl⟩ = ⟨12, L, o, Bl⟩ := by
  show (cmpU).step ⟨9, L, o, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step9_z (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨9, L, z, Bl⟩ = ⟨10, L, z, Bl⟩ := by
  show (cmpU).step ⟨9, L, z, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

theorem step10 (L : List ΓL) (Bl : List ΓL) :
    (cmpU).step ⟨10, L, z, Bl⟩ = ⟨11, L, z, Bl⟩ := by
  show (cmpU).step ⟨10, L, z, Bl⟩ = _
  simp [TM.step, TM.halted, TM.move, cmpU]

/-! ## `run 1` 形式（方便串 `TM.run_add`） -/

theorem run1_1 (L : List ΓL) (c b : ΓL) (Bl : List ΓL) (hc : c ≠ z) :
    (cmpU).run 1 ⟨1, L, c, b :: Bl⟩ = ⟨1, c :: L, b, Bl⟩ := by
  rcases eq_or_ne c o with h | h
  · subst h; exact step1_o L b Bl
  · exact step1_other L c b Bl hc h

theorem run1_1z (L : List ΓL) (b : ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨1, L, z, b :: Bl⟩ = ⟨2, z :: L, b, Bl⟩ := step1_z L b Bl

theorem run1_3L (L : List ΓL) (b c : ΓL) (Bl : List ΓL) (hc : c ≠ y) :
    (cmpU).run 1 ⟨3, b :: L, c, Bl⟩ = ⟨3, L, b, c :: Bl⟩ := step3_left L b c Bl hc

theorem run1_3stop (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨3, L, y, Bl⟩ = ⟨4, L, y, Bl⟩ := step3_stop L Bl

theorem run1_4y (L : List ΓL) (b : ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨4, L, y, b :: Bl⟩ = ⟨4, o :: L, b, Bl⟩ := step4_y L b Bl

theorem run1_4o (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨4, L, o, Bl⟩ = ⟨5, L, y, Bl⟩ := step4_o L Bl

theorem run1_4z (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨4, L, z, Bl⟩ = ⟨8, L, z, Bl⟩ := step4_z L Bl

theorem run1_5 (L : List ΓL) (c b : ΓL) (Bl : List ΓL) (hc : c ≠ t) :
    (cmpU).run 1 ⟨5, L, c, b :: Bl⟩ = ⟨5, c :: L, b, Bl⟩ := step5_right L c b Bl hc

theorem run1_5stop (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨5, L, t, Bl⟩ = ⟨6, L, t, Bl⟩ := step5_stop L Bl

theorem run1_6t (L : List ΓL) (b : ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨6, L, t, b :: Bl⟩ = ⟨6, o :: L, b, Bl⟩ := step6_t L b Bl

theorem run1_6o (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨6, L, o, Bl⟩ = ⟨3, L, t, Bl⟩ := step6_o L Bl

theorem run1_6z (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨6, L, z, Bl⟩ = ⟨7, L, z, Bl⟩ := step6_z L Bl

theorem run1_7L (L : List ΓL) (b c : ΓL) (Bl : List ΓL) (hc : c ≠ y) :
    (cmpU).run 1 ⟨7, b :: L, c, Bl⟩ = ⟨7, L, b, c :: Bl⟩ := step7_left L b c Bl hc

theorem run1_7stop (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨7, L, y, Bl⟩ = ⟨12, L, o, Bl⟩ := step7_stop L Bl

theorem run1_8 (L : List ΓL) (c b : ΓL) (Bl : List ΓL) (hc : c ≠ t) :
    (cmpU).run 1 ⟨8, L, c, b :: Bl⟩ = ⟨8, c :: L, b, Bl⟩ := step8_right L c b Bl hc

theorem run1_8stop (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨8, L, t, Bl⟩ = ⟨9, L, t, Bl⟩ := step8_stop L Bl

theorem run1_9t (L : List ΓL) (b : ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨9, L, t, b :: Bl⟩ = ⟨9, o :: L, b, Bl⟩ := step9_t L b Bl

theorem run1_9o (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨9, L, o, Bl⟩ = ⟨12, L, o, Bl⟩ := step9_o L Bl

theorem run1_9z (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨9, L, z, Bl⟩ = ⟨10, L, z, Bl⟩ := step9_z L Bl

theorem run1_10 (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨10, L, z, Bl⟩ = ⟨11, L, z, Bl⟩ := step10 L Bl

/-! ## 扫描（通用：走过一段不含标记的格子） -/

/-- 状态 `1` 往右走过 `m`（不含 `z`），停在 `z` 上。 -/
theorem scan1 (m : List ΓL) (L : List ΓL) (c : ΓL) (B : List ΓL)
    (hm : ∀ g ∈ m, g ≠ z) (hc : c ≠ z) :
    (cmpU).run (m.length + 1) ⟨1, L, c, m ++ z :: B⟩ = ⟨1, m.reverse ++ c :: L, z, B⟩ := by
  induction m generalizing c L with
  | nil => simpa using run1_1 L c z B hc
  | cons b m ih =>
    have hb : b ≠ z := hm b (List.mem_cons_self ..)
    have hm' : ∀ g ∈ m, g ≠ z := fun g hg => hm g (List.mem_cons_of_mem b hg)
    rw [show (b :: m).length + 1 = 1 + (m.length + 1) by simp [List.length_cons]; try omega]
    rw [List.cons_append, TM.run_add, run1_1 L c b (m ++ z :: B) hc,
      ih (c :: L) b hm' hb]
    simp [List.reverse_cons, List.append_assoc]

/-- 状态 `3` 往左走过 `m`（不含 `y`），停在 `y` 上（进 `4`）。 -/
theorem scan3 (m : List ΓL) (rest : List ΓL) (c : ΓL) (D : List ΓL)
    (hm : ∀ g ∈ m, g ≠ y) (hc : c ≠ y) :
    (cmpU).run (m.length + 2) ⟨3, m ++ y :: rest, c, D⟩ = ⟨4, rest, y, m.reverse ++ c :: D⟩ := by
  induction m generalizing c D with
  | nil =>
    rw [show ([].length + 2) = 1 + 1 by simp, List.nil_append, TM.run_add, run1_3L rest y c D hc]
    exact run1_3stop rest (c :: D)
  | cons b m ih =>
    have hb : b ≠ y := hm b (List.mem_cons_self ..)
    have hm' : ∀ g ∈ m, g ≠ y := fun g hg => hm g (List.mem_cons_of_mem b hg)
    rw [show (b :: m).length + 2 = 1 + (m.length + 2) by simp [List.length_cons]; try omega]
    rw [List.cons_append, TM.run_add, run1_3L (m ++ y :: rest) b c D hc,
      ih b (c :: D) hm' hb]
    simp [List.reverse_cons, List.append_assoc]

/-- 状态 `7` 往左走过 `m`（不含 `y`），停在 `y` 上，写回 `o` 并**拒绝**。 -/
theorem scan7 (m : List ΓL) (rest : List ΓL) (c : ΓL) (D : List ΓL)
    (hm : ∀ g ∈ m, g ≠ y) (hc : c ≠ y) :
    (cmpU).run (m.length + 2) ⟨7, m ++ y :: rest, c, D⟩ = ⟨12, rest, o, m.reverse ++ c :: D⟩ := by
  induction m generalizing c D with
  | nil =>
    rw [show ([].length + 2) = 1 + 1 by simp, List.nil_append, TM.run_add, run1_7L rest y c D hc]
    exact run1_7stop rest (c :: D)
  | cons b m ih =>
    have hb : b ≠ y := hm b (List.mem_cons_self ..)
    have hm' : ∀ g ∈ m, g ≠ y := fun g hg => hm g (List.mem_cons_of_mem b hg)
    rw [show (b :: m).length + 2 = 1 + (m.length + 2) by simp [List.length_cons]; try omega]
    rw [List.cons_append, TM.run_add, run1_7L (m ++ y :: rest) b c D hc,
      ih b (c :: D) hm' hb]
    simp [List.reverse_cons, List.append_assoc]

/-- 状态 `5` 往右走过 `m`（不含 `t`），停在 `t` 上（进 `6`）。 -/
theorem scan5 (m : List ΓL) (L : List ΓL) (c : ΓL) (D : List ΓL)
    (hm : ∀ g ∈ m, g ≠ t) (hc : c ≠ t) :
    (cmpU).run (m.length + 2) ⟨5, L, c, m ++ t :: D⟩ = ⟨6, m.reverse ++ c :: L, t, D⟩ := by
  induction m generalizing c L with
  | nil =>
    rw [show ([].length + 2) = 1 + 1 by simp, List.nil_append, TM.run_add, run1_5 L c t D hc]
    exact run1_5stop (c :: L) D
  | cons b m ih =>
    have hb : b ≠ t := hm b (List.mem_cons_self ..)
    have hm' : ∀ g ∈ m, g ≠ t := fun g hg => hm g (List.mem_cons_of_mem b hg)
    rw [show (b :: m).length + 2 = 1 + (m.length + 2) by simp [List.length_cons]; try omega]
    rw [List.cons_append, TM.run_add, run1_5 L c b (m ++ t :: D) hc,
      ih (c :: L) b hm' hb]
    simp [List.reverse_cons, List.append_assoc]

/-- 状态 `8` 往右走过 `m`（不含 `t`），停在 `t` 上（进 `9`）。 -/
theorem scan8 (m : List ΓL) (L : List ΓL) (c : ΓL) (D : List ΓL)
    (hm : ∀ g ∈ m, g ≠ t) (hc : c ≠ t) :
    (cmpU).run (m.length + 2) ⟨8, L, c, m ++ t :: D⟩ = ⟨9, m.reverse ++ c :: L, t, D⟩ := by
  induction m generalizing c L with
  | nil =>
    rw [show ([].length + 2) = 1 + 1 by simp, List.nil_append, TM.run_add, run1_8 L c t D hc]
    exact run1_8stop (c :: L) D
  | cons b m ih =>
    have hb : b ≠ t := hm b (List.mem_cons_self ..)
    have hm' : ∀ g ∈ m, g ≠ t := fun g hg => hm g (List.mem_cons_of_mem b hg)
    rw [show (b :: m).length + 2 = 1 + (m.length + 2) by simp [List.length_cons]; try omega]
    rw [List.cons_append, TM.run_add, run1_8 L c b (m ++ t :: D) hc,
      ih (c :: L) b hm' hb]
    simp [List.reverse_cons, List.append_assoc]

/-! ## `replicate` 小工具 -/

/-- `o^k ++ o :: L = o :: (o^k ++ L)`（借 `SegNav` 的）。 -/
theorem rep_shift (k : ℕ) (L : List ΓL) :
    List.replicate k o ++ o :: L = o :: (List.replicate k o ++ L) :=
  PvsNP.SegNav.rep_shift' k L

/-- `n > 0` 时 `o^n = o :: o^(n-1)`。 -/
theorem rep_split {n : ℕ} (h : 0 < n) :
    List.replicate n o = o :: List.replicate (n - 1) o := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega]
  rw [List.replicate_succ]

/-- 反转：`(o^k ++ z :: o^m).reverse = o^m ++ z :: o^k`。 -/
theorem rev_oz (k m : ℕ) :
    (List.replicate k o ++ z :: List.replicate m o).reverse
      = List.replicate m o ++ z :: List.replicate k o := by
  simp [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc]

/-- `∀ g ∈ o^k, g ≠ c`（`c` 不是 `o`）。 -/
theorem rep_ne {c : ΓL} (hc : c ≠ o) (k : ℕ) : ∀ g ∈ List.replicate k o, g ≠ c := by
  intro g hg
  rw [List.mem_replicate] at hg
  rw [hg.2]
  exact fun h => hc h.symm


/-! ## 一段不含标记的辅助 -/

/-- `o^k ++ z :: o^m` 里没有 `c`（`c` 既不是 `o` 也不是 `z`）。 -/
theorem mem_no {c : ΓL} (hc : c ≠ o) (hz : c ≠ z) (k m : ℕ) :
    ∀ g ∈ (List.replicate k o ++ z :: List.replicate m o), g ≠ c := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact rep_ne hc k g h
  · rw [List.mem_cons] at h
    rcases h with rfl | h'
    · exact fun hh => hz hh.symm
    · exact rep_ne hc m g h'

/-- 轮次起点：状态 `3`，头在 `t` 上；`y` 在 A 段第 `k` 个 `o` 上。 -/
def cfg3 (k a b : ℕ) (L R : List ΓL) : Cfg (Fin 13) ΓL :=
  ⟨3, (List.replicate k o ++ z :: List.replicate (a - k) o) ++ y :: (List.replicate k o ++ L),
   t, List.replicate (b - k) o ++ z :: R⟩

/-! ## 一轮：状态 3 → 状态 3（`y` 与 `t` 各推进一格，`2a+9` 步） -/

theorem round (k a b : ℕ) (L R : List ΓL) (ha : k < a) (hb : k < b) :
    (cmpU).run (2 * a + 9) (cfg3 k a b L R) = cfg3 (k + 1) a b L R := by
  unfold cfg3
  have h1 : (cmpU).run (a + 3)
      ⟨3, (List.replicate k o ++ z :: List.replicate (a - k) o) ++ y :: (List.replicate k o ++ L), t,
        List.replicate (b - k) o ++ z :: R⟩
      = ⟨4, List.replicate k o ++ L, y,
          (List.replicate (a - k) o ++ z :: List.replicate k o) ++ t ::
            (List.replicate (b - k) o ++ z :: R)⟩ := by
    rw [show a + 3 = (List.replicate k o ++ z :: List.replicate (a - k) o).length + 2 by
      simp [List.length_append, List.length_replicate, List.length_cons]; try omega]
    rw [scan3 _ _ t _ (mem_no yo yz k (a - k)) ty, rev_oz k (a - k)]
  have h2 : (cmpU).run 1
      ⟨4, List.replicate k o ++ L, y,
        (List.replicate (a - k) o ++ z :: List.replicate k o) ++ t ::
          (List.replicate (b - k) o ++ z :: R)⟩
      = ⟨4, o :: (List.replicate k o ++ L), o,
          (List.replicate (a - k - 1) o ++ z :: List.replicate k o) ++ t ::
            (List.replicate (b - k) o ++ z :: R)⟩ := by
    rw [show (List.replicate (a - k) o ++ z :: List.replicate k o) ++ t ::
          (List.replicate (b - k) o ++ z :: R)
        = o :: ((List.replicate (a - k - 1) o ++ z :: List.replicate k o) ++ t ::
          (List.replicate (b - k) o ++ z :: R)) by
      rw [rep_split (n := a - k) (by omega)]
      simp only [List.cons_append]]
    exact run1_4y _ o _
  have h3 : (cmpU).run 1
      ⟨4, o :: (List.replicate k o ++ L), o,
        (List.replicate (a - k - 1) o ++ z :: List.replicate k o) ++ t ::
          (List.replicate (b - k) o ++ z :: R)⟩
      = ⟨5, o :: (List.replicate k o ++ L), y,
          (List.replicate (a - k - 1) o ++ z :: List.replicate k o) ++ t ::
            (List.replicate (b - k) o ++ z :: R)⟩ := run1_4o _ _
  have h4 : (cmpU).run (a + 2)
      ⟨5, o :: (List.replicate k o ++ L), y,
        (List.replicate (a - k - 1) o ++ z :: List.replicate k o) ++ t ::
          (List.replicate (b - k) o ++ z :: R)⟩
      = ⟨6, (List.replicate k o ++ z :: List.replicate (a - k - 1) o) ++
            y :: (o :: (List.replicate k o ++ L)), t,
          List.replicate (b - k) o ++ z :: R⟩ := by
    rw [show a + 2 =
        (List.replicate (a - k - 1) o ++ z :: List.replicate k o).length + 2 by
      simp [List.length_append, List.length_replicate, List.length_cons]; try omega]
    rw [scan5 _ _ y _ (mem_no t_o tz (a - k - 1) k) yt, rev_oz (a - k - 1) k]
  have h5 : (cmpU).run 1
      ⟨6, (List.replicate k o ++ z :: List.replicate (a - k - 1) o) ++
            y :: (o :: (List.replicate k o ++ L)), t,
        List.replicate (b - k) o ++ z :: R⟩
      = ⟨6, o :: ((List.replicate k o ++ z :: List.replicate (a - k - 1) o) ++
            y :: (o :: (List.replicate k o ++ L))), o,
          List.replicate (b - k - 1) o ++ z :: R⟩ := by
    rw [show List.replicate (b - k) o ++ z :: R
        = o :: (List.replicate (b - k - 1) o ++ z :: R) by
      rw [rep_split (n := b - k) (by omega)]
      simp only [List.cons_append]]
    exact run1_6t _ o _
  have h6 : (cmpU).run 1
      ⟨6, o :: ((List.replicate k o ++ z :: List.replicate (a - k - 1) o) ++
            y :: (o :: (List.replicate k o ++ L))), o,
        List.replicate (b - k - 1) o ++ z :: R⟩
      = ⟨3, o :: ((List.replicate k o ++ z :: List.replicate (a - k - 1) o) ++
            y :: (o :: (List.replicate k o ++ L))), t,
          List.replicate (b - k - 1) o ++ z :: R⟩ := run1_6o _ _
  rw [show 2 * a + 9 = (a + 3) + (1 + (1 + ((a + 2) + (1 + 1)))) by omega]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4,
    TM.run_add, h5, h6]
  simp only [List.replicate_succ, List.cons_append, List.append_assoc,
    show a - (k + 1) = a - k - 1 by omega, show b - (k + 1) = b - k - 1 by omega]

/-! ## 起步：状态 0 → 轮次起点 `cfg3 0`（`a+4` 步） -/

theorem run1_0 (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨0, L, o, Bl⟩ = ⟨1, L, y, Bl⟩ := step0 L Bl

theorem run1_2 (L : List ΓL) (Bl : List ΓL) :
    (cmpU).run 1 ⟨2, L, o, Bl⟩ = ⟨3, L, t, Bl⟩ := step2 L Bl

theorem prologue (a b : ℕ) (L R : List ΓL) :
    (cmpU).run (a + 4)
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩
      = cfg3 0 a b L R := by
  unfold cfg3
  have hs : (cmpU).run (a + 1)
      ⟨1, L, y, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩
      = ⟨1, List.replicate a o ++ y :: L, z,
          o :: (List.replicate b o ++ z :: R)⟩ := by
    rw [show a + 1 = (List.replicate a o).length + 1 by simp]
    rw [scan1 _ L y _ (rep_ne zo a) (by decide : y ≠ z), List.reverse_replicate]
  rw [show a + 4 = 1 + (a + 1 + (1 + 1)) by omega]
  rw [TM.run_add, run1_0, TM.run_add, hs, TM.run_add, run1_1z, run1_2]
  simp [List.nil_append]

/-! ## 收尾 1：相等（`cfg3 a a a` → 接受，`2a+10` 步） -/

theorem final_eq (a : ℕ) (L R : List ΓL) :
    (cmpU).run (2 * a + 10) (cfg3 a a a L R)
      = ⟨11, List.replicate (a + 1) o ++ z :: (List.replicate (a + 1) o ++ L), z, R⟩ := by
  unfold cfg3
  have h1 : (cmpU).run (a + 3)
      ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++ y :: (List.replicate a o ++ L),
        t, List.replicate (a - a) o ++ z :: R⟩
      = ⟨4, List.replicate a o ++ L, y,
          (List.replicate (a - a) o ++ z :: List.replicate a o) ++ t ::
            (List.replicate (a - a) o ++ z :: R)⟩ := by
    rw [show a + 3 = (List.replicate a o ++ z :: List.replicate (a - a) o).length + 2 by
      simp [List.length_append, List.length_replicate, List.length_cons]; try omega]
    rw [scan3 _ _ t _ (mem_no yo yz a (a - a)) ty]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.nil_append,
      List.append_assoc, List.singleton_append]
  have h2 : (cmpU).run 1
      ⟨4, List.replicate a o ++ L, y,
        (List.replicate (a - a) o ++ z :: List.replicate a o) ++ t ::
          (List.replicate (a - a) o ++ z :: R)⟩
      = ⟨4, o :: (List.replicate a o ++ L), z,
          List.replicate a o ++ t :: (List.replicate (a - a) o ++ z :: R)⟩ := by
    simpa [Nat.sub_self, List.replicate_zero, List.nil_append, List.cons_append] using
      run1_4y (List.replicate a o ++ L) z
        (List.replicate a o ++ t :: (List.replicate (a - a) o ++ z :: R))
  have h3 : (cmpU).run 1
      ⟨4, o :: (List.replicate a o ++ L), z,
        List.replicate a o ++ t :: (List.replicate (a - a) o ++ z :: R)⟩
      = ⟨8, o :: (List.replicate a o ++ L), z,
          List.replicate a o ++ t :: (List.replicate (a - a) o ++ z :: R)⟩ := run1_4z _ _
  have h4 : (cmpU).run (a + 2)
      ⟨8, o :: (List.replicate a o ++ L), z,
        List.replicate a o ++ t :: (List.replicate (a - a) o ++ z :: R)⟩
      = ⟨9, List.replicate a o ++ z :: (o :: (List.replicate a o ++ L)), t,
          List.replicate (a - a) o ++ z :: R⟩ := by
    rw [show a + 2 = (List.replicate a o).length + 2 by simp [List.length_replicate]]
    rw [scan8 _ _ z _ (rep_ne t_o a) (by decide : z ≠ t), List.reverse_replicate]
  have h5 : (cmpU).run 1
      ⟨9, List.replicate a o ++ z :: (o :: (List.replicate a o ++ L)), t,
        List.replicate (a - a) o ++ z :: R⟩
      = ⟨9, o :: (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))), z, R⟩ := by
    simpa [Nat.sub_self, List.replicate_zero, List.nil_append] using
      run1_9t (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))) z R
  have h6 : (cmpU).run 1
      ⟨9, o :: (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))), z, R⟩
      = ⟨10, o :: (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))), z, R⟩ :=
    run1_9z _ _
  have h7 : (cmpU).run 1
      ⟨10, o :: (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))), z, R⟩
      = ⟨11, o :: (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))), z, R⟩ :=
    run1_10 _ _
  rw [show 2 * a + 10 = (a + 3) + (1 + (1 + ((a + 2) + (1 + (1 + 1))))) by omega]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4,
    TM.run_add, h5, TM.run_add, h6, h7]
  simp only [List.cons_append, List.replicate_succ, List.append_assoc]

/-! ## 收尾 2：`a < b`（B 更长 → 拒绝，`2a+9` 步） -/

theorem final_lt (a b : ℕ) (h : a < b) (L R : List ΓL) :
    (cmpU).run (2 * a + 9) (cfg3 a a b L R)
      = ⟨12, List.replicate (a + 1) o ++ z :: (List.replicate (a + 1) o ++ L), o,
          List.replicate (b - a - 1) o ++ z :: R⟩ := by
  unfold cfg3
  have h1 : (cmpU).run (a + 3)
      ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++ y :: (List.replicate a o ++ L),
        t, List.replicate (b - a) o ++ z :: R⟩
      = ⟨4, List.replicate a o ++ L, y,
          (List.replicate (a - a) o ++ z :: List.replicate a o) ++ t ::
            (List.replicate (b - a) o ++ z :: R)⟩ := by
    rw [show a + 3 = (List.replicate a o ++ z :: List.replicate (a - a) o).length + 2 by
      simp [List.length_append, List.length_replicate, List.length_cons]; try omega]
    rw [scan3 _ _ t _ (mem_no yo yz a (a - a)) ty]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.nil_append,
      List.append_assoc, List.singleton_append]
  have h2 : (cmpU).run 1
      ⟨4, List.replicate a o ++ L, y,
        (List.replicate (a - a) o ++ z :: List.replicate a o) ++ t ::
          (List.replicate (b - a) o ++ z :: R)⟩
      = ⟨4, o :: (List.replicate a o ++ L), z,
          List.replicate a o ++ t :: (List.replicate (b - a) o ++ z :: R)⟩ := by
    simpa [Nat.sub_self, List.replicate_zero, List.nil_append, List.cons_append] using
      run1_4y (List.replicate a o ++ L) z
        (List.replicate a o ++ t :: (List.replicate (b - a) o ++ z :: R))
  have h3 : (cmpU).run 1
      ⟨4, o :: (List.replicate a o ++ L), z,
        List.replicate a o ++ t :: (List.replicate (b - a) o ++ z :: R)⟩
      = ⟨8, o :: (List.replicate a o ++ L), z,
          List.replicate a o ++ t :: (List.replicate (b - a) o ++ z :: R)⟩ := run1_4z _ _
  have h4 : (cmpU).run (a + 2)
      ⟨8, o :: (List.replicate a o ++ L), z,
        List.replicate a o ++ t :: (List.replicate (b - a) o ++ z :: R)⟩
      = ⟨9, List.replicate a o ++ z :: (o :: (List.replicate a o ++ L)), t,
          List.replicate (b - a) o ++ z :: R⟩ := by
    rw [show a + 2 = (List.replicate a o).length + 2 by simp [List.length_replicate]]
    rw [scan8 _ _ z _ (rep_ne t_o a) (by decide : z ≠ t), List.reverse_replicate]
  have h5 : (cmpU).run 1
      ⟨9, List.replicate a o ++ z :: (o :: (List.replicate a o ++ L)), t,
        List.replicate (b - a) o ++ z :: R⟩
      = ⟨9, o :: (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))), o,
          List.replicate (b - a - 1) o ++ z :: R⟩ := by
    have hsp := rep_split (n := b - a) (by omega)
    simpa [hsp, List.cons_append] using
      run1_9t (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))) o
        (List.replicate (b - a - 1) o ++ z :: R)
  have h6 : (cmpU).run 1
      ⟨9, o :: (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))), o,
        List.replicate (b - a - 1) o ++ z :: R⟩
      = ⟨12, o :: (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))), o,
          List.replicate (b - a - 1) o ++ z :: R⟩ := run1_9o _ _
  rw [show 2 * a + 9 = (a + 3) + (1 + (1 + ((a + 2) + (1 + 1)))) by omega]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4,
    TM.run_add, h5, h6]
  simp only [List.cons_append, List.replicate_succ, List.append_assoc]

/-! ## 收尾 3：`b < a`（B 先耗尽 → 拒绝，`3a+12` 步） -/

theorem final_gt (a b : ℕ) (h : b < a) (L R : List ΓL) :
    (cmpU).run (3 * a + 12) (cfg3 b a b L R)
      = ⟨12, List.replicate (b + 1) o ++ L, o,
          (List.replicate (a - b - 1) o ++ z :: List.replicate (b + 1) o) ++ z :: R⟩ := by
  unfold cfg3
  have h1 : (cmpU).run (a + 3)
      ⟨3, (List.replicate b o ++ z :: List.replicate (a - b) o) ++ y :: (List.replicate b o ++ L),
        t, List.replicate (b - b) o ++ z :: R⟩
      = ⟨4, List.replicate b o ++ L, y,
          (List.replicate (a - b) o ++ z :: List.replicate b o) ++ t ::
            (List.replicate (b - b) o ++ z :: R)⟩ := by
    rw [show a + 3 = (List.replicate b o ++ z :: List.replicate (a - b) o).length + 2 by
      simp [List.length_append, List.length_replicate, List.length_cons]; try omega]
    rw [scan3 _ _ t _ (mem_no yo yz b (a - b)) ty, rev_oz b (a - b)]
  have h2 : (cmpU).run 1
      ⟨4, List.replicate b o ++ L, y,
        (List.replicate (a - b) o ++ z :: List.replicate b o) ++ t ::
          (List.replicate (b - b) o ++ z :: R)⟩
      = ⟨4, o :: (List.replicate b o ++ L), o,
          (List.replicate (a - b - 1) o ++ z :: List.replicate b o) ++ t ::
            (List.replicate (b - b) o ++ z :: R)⟩ := by
    have hsp := rep_split (n := a - b) (by omega)
    simpa [hsp, List.cons_append] using
      run1_4y (List.replicate b o ++ L) o
        ((List.replicate (a - b - 1) o ++ z :: List.replicate b o) ++ t ::
          (List.replicate (b - b) o ++ z :: R))
  have h3 : (cmpU).run 1
      ⟨4, o :: (List.replicate b o ++ L), o,
        (List.replicate (a - b - 1) o ++ z :: List.replicate b o) ++ t ::
          (List.replicate (b - b) o ++ z :: R)⟩
      = ⟨5, o :: (List.replicate b o ++ L), y,
          (List.replicate (a - b - 1) o ++ z :: List.replicate b o) ++ t ::
            (List.replicate (b - b) o ++ z :: R)⟩ := run1_4o _ _
  have h4 : (cmpU).run (a + 2)
      ⟨5, o :: (List.replicate b o ++ L), y,
        (List.replicate (a - b - 1) o ++ z :: List.replicate b o) ++ t ::
          (List.replicate (b - b) o ++ z :: R)⟩
      = ⟨6, (List.replicate b o ++ z :: List.replicate (a - b - 1) o) ++
            y :: (o :: (List.replicate b o ++ L)), t,
          List.replicate (b - b) o ++ z :: R⟩ := by
    rw [show a + 2 = (List.replicate (a - b - 1) o ++ z :: List.replicate b o).length + 2 by
      simp [List.length_append, List.length_replicate, List.length_cons]; try omega]
    rw [scan5 _ _ y _ (mem_no t_o tz (a - b - 1) b) yt, rev_oz (a - b - 1) b]
  have h5 : (cmpU).run 1
      ⟨6, (List.replicate b o ++ z :: List.replicate (a - b - 1) o) ++
            y :: (o :: (List.replicate b o ++ L)), t,
        List.replicate (b - b) o ++ z :: R⟩
      = ⟨6, o :: ((List.replicate b o ++ z :: List.replicate (a - b - 1) o) ++
            y :: (o :: (List.replicate b o ++ L))), z, R⟩ := by
    simpa [Nat.sub_self, List.replicate_zero, List.nil_append] using
      run1_6t ((List.replicate b o ++ z :: List.replicate (a - b - 1) o) ++
        y :: (o :: (List.replicate b o ++ L))) z R
  have h6 : (cmpU).run 1
      ⟨6, o :: ((List.replicate b o ++ z :: List.replicate (a - b - 1) o) ++
            y :: (o :: (List.replicate b o ++ L))), z, R⟩
      = ⟨7, (List.replicate (b + 1) o ++ z :: List.replicate (a - b - 1) o) ++
            y :: (o :: (List.replicate b o ++ L)), z, R⟩ := by
    simpa [List.replicate_succ, List.cons_append] using
      run1_6z (o :: ((List.replicate b o ++ z :: List.replicate (a - b - 1) o) ++
        y :: (o :: (List.replicate b o ++ L)))) R
  have h7 : (cmpU).run (a + 3)
      ⟨7, (List.replicate (b + 1) o ++ z :: List.replicate (a - b - 1) o) ++
            y :: (o :: (List.replicate b o ++ L)), z, R⟩
      = ⟨12, o :: (List.replicate b o ++ L), o,
          (List.replicate (a - b - 1) o ++ z :: List.replicate (b + 1) o) ++ z :: R⟩ := by
    rw [show a + 3 = (List.replicate (b + 1) o ++ z :: List.replicate (a - b - 1) o).length + 2 by
      simp [List.length_append, List.length_replicate, List.length_cons]; try omega]
    rw [scan7 _ _ z _ (mem_no yo yz (b + 1) (a - b - 1)) (by decide : z ≠ y),
      rev_oz (b + 1) (a - b - 1)]
  rw [show 3 * a + 12 = (a + 3) + (1 + (1 + ((a + 2) + (1 + (1 + (a + 3)))))) by omega]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4,
    TM.run_add, h5, TM.run_add, h6, h7]
  simp only [List.cons_append, List.replicate_succ, List.append_assoc]

/-! ## 迭代：`k` 轮（`k * (2a+9)` 步） -/

theorem rounds (k a b : ℕ) (L R : List ΓL) (ha : k ≤ a) (hb : k ≤ b) :
    (cmpU).run (k * (2 * a + 9)) (cfg3 0 a b L R) = cfg3 k a b L R := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ k ih =>
    rw [Nat.succ_mul, TM.run_add, ih (by omega) (by omega),
      round k a b L R (by omega) (by omega)]

/-! ## 主定理 -/

/-- **相等就接受**：两段都是 `o^(a+1) z`，`cmpU` 在第
`(a+4) + a*(2a+9) + (2a+10)` 步接受，并且 `y`、`t` 都写回 `o`（两段复原）。 -/
theorem cmpU_eq (a : ℕ) (L R : List ΓL) :
    ∃ N, N ≤ 12 * (a + 2) * (a + 2) + 20 ∧
      (cmpU).run N
        ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate a o ++ z :: R)⟩
        = ⟨11, List.replicate (a + 1) o ++ z :: (List.replicate (a + 1) o ++ L), z, R⟩ := by
  refine ⟨(a + 4) + (a * (2 * a + 9) + (2 * a + 10)), ?_, ?_⟩
  · nlinarith
  · rw [TM.run_add, prologue a a L R, TM.run_add, rounds a a a L R le_rfl le_rfl,
      final_eq a L R]

/-- **A 短 B 长就拒绝**（`a < b`）。 -/
theorem cmpU_ne_lt (a b : ℕ) (h : a < b) (L R : List ΓL) :
    ∃ N, N ≤ 12 * (a + b + 2) * (a + b + 2) + 20 ∧
      (cmpU).run N
        ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩
        = ⟨12, List.replicate (a + 1) o ++ z :: (List.replicate (a + 1) o ++ L), o,
            List.replicate (b - a - 1) o ++ z :: R⟩ := by
  refine ⟨(a + 4) + (a * (2 * a + 9) + (2 * a + 9)), ?_, ?_⟩
  · nlinarith
  · rw [TM.run_add, prologue a b L R, TM.run_add, rounds a a b L R (by omega) (by omega),
      final_lt a b h L R]

/-- **B 短 A 长就拒绝**（`b < a`）。 -/
theorem cmpU_ne_gt (a b : ℕ) (h : b < a) (L R : List ΓL) :
    ∃ N, N ≤ 12 * (a + b + 2) * (a + b + 2) + 20 ∧
      (cmpU).run N
        ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩
        = ⟨12, List.replicate (b + 1) o ++ L, o,
            (List.replicate (a - b - 1) o ++ z :: List.replicate (b + 1) o) ++ z :: R⟩ := by
  refine ⟨(a + 4) + (b * (2 * a + 9) + (3 * a + 12)), ?_, ?_⟩
  · nlinarith
  · rw [TM.run_add, prologue a b L R, TM.run_add, rounds b a b L R (by omega) le_rfl,
      final_gt a b h L R]

/-- **不等就拒绝**：`a ≠ b` 时 `cmpU` 进拒绝态 `12`。 -/
theorem cmpU_ne (a b : ℕ) (h : a ≠ b) (L R : List ΓL) :
    ∃ N, N ≤ 12 * (a + b + 2) * (a + b + 2) + 20 ∧
      ((cmpU).run N
        ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩).state = 12 := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · obtain ⟨N, hN, hrun⟩ := cmpU_ne_lt a b h' L R
    exact ⟨N, hN, by rw [hrun]⟩
  · obtain ⟨N, hN, hrun⟩ := cmpU_ne_gt a b h' L R
    exact ⟨N, hN, by rw [hrun]⟩

/-! ## 具体验算 -/

/-- `a = b = 1`：接受（28 步）。 -/
example : (cmpU).run 28 ⟨0, [], o, [o, z, o, o, z]⟩
    = ⟨11, [o, o, z, o, o], z, []⟩ := by decide

/-- `a = 1, b = 2`：拒绝（27 步）。 -/
example : (cmpU).run 27 ⟨0, [], o, [o, z, o, o, o, z]⟩
    = ⟨12, [o, o, z, o, o], o, [z]⟩ := by decide

#print axioms PvsNP.CmpUnary.round
#print axioms PvsNP.CmpUnary.rounds
#print axioms PvsNP.CmpUnary.cmpU_eq
#print axioms PvsNP.CmpUnary.cmpU_ne


end CmpUnary
end PvsNP
