import PvsNP.SplitTable

/-!
# 五段表里「跳到第 3 段开头」的微码

表项是五段一元 `q | g | q' | g' | dir`（`SplitTable.entU5`）。查到匹配项之后，
写格要的是第 4 段（`g'`），写状态要的是第 3 段（`q'`）。

`skip2` 干最基础的一件事：**从表项第一个符号出发，往右跳过两段，停在第三段的第一个符号上**。
只读不改（所有符号原样）。

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace SegNav

open PvsNP Lookup

/-- 跳两段：`0` 在第一段里、`1` 在第二段里、`2` 接受、`3` 拒绝。 -/
def skip2 : TM (Fin 4) ΓL where
  start := 0
  accept := 2
  reject := 3
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = o then (0, o, Dir.right) else if g = z then (1, z, Dir.right) else (3, g, Dir.stay))
    else if q = 1 then
      (if g = o then (1, o, Dir.right) else if g = z then (2, z, Dir.right) else (3, g, Dir.stay))
    else (q, g, Dir.stay)

theorem zo : z ≠ o := by decide

/-- 列表小工具：`o^k ++ o :: L = o :: (o^k ++ L)`。 -/
theorem rep_shift' (k : ℕ) (L : List ΓL) :
    List.replicate k o ++ o :: L = o :: (List.replicate k o ++ L) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    simp [List.cons_append]

/-! ## 1. 四个单步 -/

theorem run1_o0 (L : List ΓL) (c : ΓL) (B : List ΓL) :
    (skip2).run 1 ⟨0, L, o, c :: B⟩ = ⟨0, o :: L, c, B⟩ := by
  show (skip2).step ⟨0, L, o, c :: B⟩ = _
  simp [TM.step, TM.halted, TM.move, skip2, zo]

theorem run1_o1 (L : List ΓL) (c : ΓL) (B : List ΓL) :
    (skip2).run 1 ⟨1, L, o, c :: B⟩ = ⟨1, o :: L, c, B⟩ := by
  show (skip2).step ⟨1, L, o, c :: B⟩ = _
  simp [TM.step, TM.halted, TM.move, skip2, zo]

theorem run1_z01 (L : List ΓL) (c : ΓL) (B : List ΓL) :
    (skip2).run 1 ⟨0, L, z, c :: B⟩ = ⟨1, z :: L, c, B⟩ := by
  show (skip2).step ⟨0, L, z, c :: B⟩ = _
  simp [TM.step, TM.halted, TM.move, skip2, zo]

theorem run1_z12 (L : List ΓL) (c : ΓL) (B : List ΓL) :
    (skip2).run 1 ⟨1, L, z, c :: B⟩ = ⟨2, z :: L, c, B⟩ := by
  show (skip2).step ⟨1, L, z, c :: B⟩ = _
  simp [TM.step, TM.halted, TM.move, skip2, zo]

/-! ## 2. 段内走完：走过 `k+1` 个 `o` -/

/-- 状态 `0` 下往右走过 `k+1` 个 `o`，停在下一段的第一个符号上。 -/
theorem walk_o0 (k : ℕ) (L : List ΓL) (c : ΓL) (B : List ΓL) :
    (skip2).run (k + 1) ⟨0, L, o, List.replicate k o ++ c :: B⟩
      = ⟨0, List.replicate (k + 1) o ++ L, c, B⟩ := by
  induction k generalizing L with
  | zero => simpa using run1_o0 L c B
  | succ k ih =>
    rw [show k + 1 + 1 = 1 + (k + 1) by omega]
    rw [show List.replicate (k + 1) o ++ c :: B = o :: (List.replicate k o ++ c :: B) from by
      simp [List.replicate_succ]]
    rw [TM.run_add, run1_o0, ih (o :: L)]
    rw [show 1 + (k + 1) = (k + 1) + 1 by omega, List.replicate_succ]
    rw [List.cons_append, rep_shift' k L]
    simp [List.replicate_succ]

/-- 状态 `1` 下往右走过 `k+1` 个 `o`。 -/
theorem walk_o1 (k : ℕ) (L : List ΓL) (c : ΓL) (B : List ΓL) :
    (skip2).run (k + 1) ⟨1, L, o, List.replicate k o ++ c :: B⟩
      = ⟨1, List.replicate (k + 1) o ++ L, c, B⟩ := by
  induction k generalizing L with
  | zero => simpa using run1_o1 L c B
  | succ k ih =>
    rw [show k + 1 + 1 = 1 + (k + 1) by omega]
    rw [show List.replicate (k + 1) o ++ c :: B = o :: (List.replicate k o ++ c :: B) from by
      simp [List.replicate_succ]]
    rw [TM.run_add, run1_o1, ih (o :: L)]
    rw [show 1 + (k + 1) = (k + 1) + 1 by omega, List.replicate_succ]
    rw [List.cons_append, rep_shift' k L]
    simp [List.replicate_succ]

/-! ## 3. 主引理 -/

/-- **跳两段**：第一段 `o^(a+1) z`、第二段 `o^(b+1) z`，从第一段第一个 `o` 出发，
走过两段、吃掉两个 `z`，停在第三段的第一个符号上。步数 `a + b + 4`。 -/
theorem skip2_run (a b : ℕ) (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (skip2).run (a + b + 4)
      ⟨0, L, o, List.replicate a o ++ z :: (o :: (List.replicate b o ++ z :: c :: R))⟩
      = ⟨2, z :: (List.replicate (b + 1) o ++ z :: (List.replicate (a + 1) o ++ L)), c, R⟩ := by
  rw [show a + b + 4 = (a + 1) + (1 + ((b + 1) + 1)) by omega]
  rw [TM.run_add, walk_o0 a L z (o :: (List.replicate b o ++ z :: c :: R))]
  rw [TM.run_add, run1_z01]
  rw [TM.run_add, walk_o1 b (z :: (List.replicate (a + 1) o ++ L)) z (c :: R)]
  rw [run1_z12]

#print axioms PvsNP.SegNav.skip2_run

/-! ## 4. 具体验算 -/

/-- 两段各两个 `o`：`o o z | o o z | o` → 停在第三个 `o` 上（`2+2+4 = 8` 步）。 -/
example : (skip2).run 6 ⟨0, [], o, [o, z, o, o, z, o]⟩
    = ⟨2, [z, o, o, z, o, o], o, []⟩ := by decide

end SegNav
end PvsNP
