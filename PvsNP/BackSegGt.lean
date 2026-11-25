import PvsNP.Search5Run

/-!
# T3 · 8c：`backSegGt`（`cmpU_ne_gt` 拒绝落点的镜像适配器）

`cmpU_ne_gt`（`b < a`）的拒绝落点：读头停在**第一段（长段）**中间、左边是第二段的副本：

```
⟨12, o^(b+1) ++ L, o, o^(a-b-1) ++ z :: o^(b+1) ++ z :: R⟩
```

本文件做镜像动作：往**右**走过 `o` 直到段终止符 `z`、再右挪一格，
`a - b + 1` 步后落在 `⟨1, z :: (o^(a+1) ++ L), o, o^b ++ z :: R⟩` —— 逐字就是
`search5_run_miss` 的入口形状（`c = z`、`n = a`）。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace BackSegGt

open PvsNP Lookup SkipK

set_option autoImplicit false

/-! ## 1. 机器 -/

/-- 镜像适配器：状态 `0` 往右走过 `o`，撞到 `z` 就往右挪一格并接受。 -/
def backSegGt : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = o then (0, o, Dir.right)
       else if g = z then (1, z, Dir.right)
       else (2, g, Dir.stay))
    else (q, g, Dir.stay)

/-! ## 2. 单步 -/

/-- 走一步：读头是 `o`，右移。 -/
theorem bsg_step_o (L : List ΓL) (c : ΓL) (R : List ΓL) :
    backSegGt.run 1 ⟨0, L, o, c :: R⟩ = ⟨0, o :: L, c, R⟩ := by
  simp [TM.run, TM.step, TM.halted, backSegGt, TM.move]

/-- 撞到 `z`：右移一格并接受。 -/
theorem bsg_step_z (L : List ΓL) (c : ΓL) (R : List ΓL) :
    backSegGt.run 1 ⟨0, L, z, c :: R⟩ = ⟨1, z :: L, c, R⟩ := by
  have hzo : (z : ΓL) ≠ o := by decide
  simp [TM.run, TM.step, TM.halted, backSegGt, TM.move, hzo]

/-! ## 3. 往右走过一段 `o` -/

/-- 从 `o`（右邻是 `o^n ++ z`）起步往右走 `n` 步：
左边攒到 `o^n ++ L`，读头停在这一串 `o` 的**最后一个**上，右边是 `z :: Z`。 -/
theorem bsg_walk (n : ℕ) (L Z : List ΓL) :
    backSegGt.run n ⟨0, L, o, List.replicate n o ++ z :: Z⟩
      = ⟨0, List.replicate n o ++ L, o, z :: Z⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have hrep : List.replicate (n + 1) o ++ z :: Z = o :: (List.replicate n o ++ z :: Z) := by
      rw [List.replicate_succ, List.cons_append]
    rw [hrep]
    have hrun : backSegGt.run (n + 1) ⟨0, L, o, o :: (List.replicate n o ++ z :: Z)⟩
        = backSegGt.run n ⟨0, o :: L, o, List.replicate n o ++ z :: Z⟩ := by
      rw [Nat.add_comm n 1, TM.run_add, bsg_step_o]
    rw [hrun, ih (o :: L), rep_cons]

/-- 走的过程中状态恒为 `0`（前 `n` 步）。 -/
theorem bsg_walk_state (n : ℕ) (L Z : List ΓL) (i : ℕ) (hi : i ≤ n) :
    (backSegGt.run i ⟨0, L, o, List.replicate n o ++ z :: Z⟩).state = (0 : Fin 3) := by
  induction n generalizing L i with
  | zero =>
    have h0 : i = 0 := by omega
    subst h0
    rfl
  | succ n ih =>
    rcases i with _ | i'
    · rfl
    · rw [show List.replicate (n + 1) o ++ z :: Z = o :: (List.replicate n o ++ z :: Z) from by
        rw [List.replicate_succ, List.cons_append]]
      rw [show i' + 1 = 1 + i' by omega, TM.run_add, bsg_step_o]
      exact ih (o :: L) i' (by omega)

/-! ## 4. 主引理 -/

/-- **两段收尾的通用版**：再走一步（踩到 `z`）、再一步（跨过 `z`）。 -/
theorem bsg_run_aux (n b : ℕ) (L R : List ΓL) :
    backSegGt.run (n + 2)
      ⟨0, List.replicate (b + 1) o ++ L, o,
        List.replicate n o ++ z :: (List.replicate (b + 1) o ++ z :: R)⟩
      = ⟨1, z :: (List.replicate (n + 1) o ++ (List.replicate (b + 1) o ++ L)), o,
          List.replicate b o ++ z :: R⟩ := by
  have hw := bsg_walk n (List.replicate (b + 1) o ++ L)
    (List.replicate (b + 1) o ++ z :: R)
  have ho := bsg_step_o (List.replicate n o ++ (List.replicate (b + 1) o ++ L)) z
    (List.replicate (b + 1) o ++ z :: R)
  have hz := bsg_step_z (o :: (List.replicate n o ++ (List.replicate (b + 1) o ++ L))) o
    (List.replicate b o ++ z :: R)
  show backSegGt.run ((n + 1) + 1)
      ⟨0, List.replicate (b + 1) o ++ L, o,
        List.replicate n o ++ z :: (List.replicate (b + 1) o ++ z :: R)⟩ = _
  rw [TM.run_add (M := backSegGt) (n + 1) 1, TM.run_add (M := backSegGt) n 1, hw, ho]
  rw [show List.replicate (b + 1) o ++ z :: R = o :: (List.replicate b o ++ z :: R) from by
    rw [List.replicate_succ, List.cons_append]]
  rw [hz]
  simp only [List.replicate_succ, List.cons_append]

/-- 走的过程中状态恒为 `0`（前 `n + 1` 步）。 -/
theorem bsg_run_state_aux (n b : ℕ) (L R : List ΓL) (i : ℕ) (hi : i ≤ n + 1) :
    (backSegGt.run i
      ⟨0, List.replicate (b + 1) o ++ L, o,
        List.replicate n o ++ z :: (List.replicate (b + 1) o ++ z :: R)⟩).state
      = (0 : Fin 3) := by
  rcases Nat.lt_or_ge i (n + 1) with h | h
  · exact bsg_walk_state n _ _ i (by omega)
  · have hi1 : i = n + 1 := by omega
    subst hi1
    have hw := bsg_walk n (List.replicate (b + 1) o ++ L)
      (List.replicate (b + 1) o ++ z :: R)
    show (backSegGt.run ((n) + 1)
      ⟨0, List.replicate (b + 1) o ++ L, o,
        List.replicate n o ++ z :: (List.replicate (b + 1) o ++ z :: R)⟩).state = (0 : Fin 3)
    rw [TM.run_add (M := backSegGt) n 1, hw, bsg_step_o (List.replicate n o ++ (List.replicate (b + 1) o ++ L)) z (List.replicate (b + 1) o ++ z :: R)]

/-- **`backSegGt` 主引理**：从 `cmpU` 判「B 短 A 长」的拒绝落点出发，
`a - b + 1` 步后读头站在第二段（副本）**第一个 `o`** 上，
左带子变成 `z :: (o^a ++ L)`（副本的终止符紧贴读头左边，正是 `search5` 的入口形状）。

前提 `b < a`。 -/
theorem backSegGt_run (a b : ℕ) (h : b < a) (L R : List ΓL) :
    backSegGt.run (a - b + 1)
      ⟨0, List.replicate (b + 1) o ++ L, o,
        List.replicate (a - b - 1) o ++ z :: (List.replicate (b + 1) o ++ z :: R)⟩
      = ⟨1, z :: (List.replicate (a + 1) o ++ L), o, List.replicate b o ++ z :: R⟩ := by
  have hb : b + 1 ≤ a := by omega
  have h1 : a - b + 1 = (a - b - 1) + 2 := by omega
  have h2 : a - b - 1 + 1 = a - b := by omega
  have h3 : a - b + (b + 1) = a + 1 := by omega
  rw [h1, bsg_run_aux (a - b - 1) b L R, h2, ← List.append_assoc, ← List.replicate_add, h3]

/-- 主引理的「不停机」版：前 `a - b + 1` 步状态恒为 `0`。 -/
theorem backSegGt_run_state (a b : ℕ) (h : b < a) (L R : List ΓL) (i : ℕ)
    (hi : i < a - b + 1) :
    (backSegGt.run i
      ⟨0, List.replicate (b + 1) o ++ L, o,
        List.replicate (a - b - 1) o ++ z :: (List.replicate (b + 1) o ++ z :: R)⟩).state
      = (0 : Fin 3) := by
  have h1 : a - b - 1 + 1 = a - b := by omega
  exact h1 ▸ bsg_run_state_aux (a - b - 1) b L R i (by omega)

/-- **`backSegGt` 的前缀安全**：到接受态之前（前 `a - b + 1` 步）状态恒为 `0`。 -/
theorem backSegGt_safe (a b : ℕ) (h : b < a) (L R : List ΓL) (i : ℕ) (hi : i < a - b + 1) :
    (backSegGt.run i
      ⟨0, List.replicate (b + 1) o ++ L, o,
        List.replicate (a - b - 1) o ++ z :: (List.replicate (b + 1) o ++ z :: R)⟩).state
        ≠ (1 : Fin 3) ∧
    (backSegGt.run i
      ⟨0, List.replicate (b + 1) o ++ L, o,
        List.replicate (a - b - 1) o ++ z :: (List.replicate (b + 1) o ++ z :: R)⟩).state
        ≠ (2 : Fin 3) := by
  have hst := backSegGt_run_state a b h L R i hi
  rw [hst]
  exact ⟨by decide, by decide⟩

/-! ## 5. 接 `search5` -/

/-- **接 `search5` 的落点**：形状与 `search5_run_miss` 的入口逐字相同
（`c = z`、`n = a`、`L0 ↔ w :: L0`、第二段值 `b0 = b`）。 -/
theorem backSegGt_to_search5 (a b : ℕ) (h : b < a) (L0 R : List ΓL) (t : List ℕ) (G : ℕ) :
    backSegGt.run (a - b + 1)
      ⟨0, List.replicate (b + 1) o ++ (w :: L0), o,
        List.replicate (a - b - 1) o ++ z ::
          (List.replicate (b + 1) o ++ z :: (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩
      = ⟨1, z :: (List.replicate (a + 1) o ++ (w :: L0)), o,
          (groups (b :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩ := by
  rw [backSegGt_run a b h (w :: L0) (groups t ++ (w :: (List.replicate G w ++ o :: R)))]
  rw [← Search5Run.groups_tail_cons b t (w :: (List.replicate G w ++ o :: R))]

/-! ## 6. 验算（`a = 3`、`b = 1`：往右走 3 步） -/

/-- 具体跑一遍：`o o | [o] | z o o z` → `z o o o | [o] | o z`。 -/
example : backSegGt.run 3
    ⟨(0 : Fin 3), [o, o], o, [o, z, o, o, z]⟩
    = ⟨(1 : Fin 3), [z, o, o, o, o], o, [o, z]⟩ := by decide

end BackSegGt
end PvsNP

#print axioms PvsNP.BackSegGt.bsg_walk
#print axioms PvsNP.BackSegGt.backSegGt_run
#print axioms PvsNP.BackSegGt.backSegGt_run_state
#print axioms PvsNP.BackSegGt.backSegGt_safe
#print axioms PvsNP.BackSegGt.backSegGt_to_search5
