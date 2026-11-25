import PvsNP.Search5Run
import PvsNP.CmpUnary
import PvsNP.Branch

/-!
# T3 · 8c：回合级 `branch`（比较 ▸ 命中 / 不等）

```
roundFull k  =  branch  (比较 cmpU)  (命中: hitPath)  (不等: search5 k)
hitPath      =  stepRight ▸ skipZ 1        （命中落点：跳到 q' / g' 段入口）
```

* `hitPath_run`：`stepRight ▸ skipZ 1` 作为**一台机**的 `run` 引理；
* `hitPath_safe`：`hitPath` 到达接受态之前不停机（`branch` 的副条件）；
* `round_full_run_hit` / `round_full_run_miss` / `round_full_run_end`：`roundFull k` 的三条落点结论。

⚠️ 两条已知缺口（见文件末注）：
1. `round_full_run_hit` 需要 `cmpU` 中途不停机（`hM`）——`CmpUnary` 里还没有前缀安全引理；
2. `miss`/`end` 的落点现在是「`search5 k` 从 `cmpU` 拒绝落点跑 `s` 步」的一般形式：
   `cmpU` 的拒绝落点在段中间（`cmpU_ne_lt` 读头在 `seg1` 内部），现有 `search5_run_miss`
   的入口是循环不变式，两者之间差设计 note §4 的 `backToSeg`。

判据：零 sorry、零 axiom。
-/

namespace PvsNP
namespace RoundBranch

open PvsNP Lookup Lookup5 SkipK Search5Run CmpUnary Search5

set_option maxHeartbeats 1000000

/-! ### 小工具：状态号是字面量 -/

theorem stepRight_accept : Lookup5.stepRight.accept = (1 : Fin 3) := rfl
theorem stepRight_reject : Lookup5.stepRight.reject = (2 : Fin 3) := rfl
theorem skipZ_start (k : ℕ) : (SkipK.skipZ k).start = 0 := rfl
theorem skipZ_accept (k : ℕ) : (SkipK.skipZ k).accept = k := rfl
theorem skipZ_reject (k : ℕ) : (SkipK.skipZ k).reject = k + 1 := rfl

/-! ## 1. 命中分支：`stepRight ▸ skipZ 1` 单机 -/

/-- 命中分支机（状态类型 `Fin 3 ⊕ ℕ`）。 -/
def hitPath : TM (Fin 3 ⊕ ℕ) ΓL := Lookup5.stepRight.seq (SkipK.skipZ 1)

theorem hitPath_start : hitPath.start = Sum.inl (0 : Fin 3) := rfl
theorem hitPath_accept : hitPath.accept = Sum.inr (1 : ℕ) := rfl
theorem hitPath_reject : hitPath.reject = Sum.inr (2 : ℕ) := rfl

/-- `hitPath` 从「读头在 `seg1` 终止符 `z` 上」出发，
`1 + 1 + (q1 + 2)` 步后落在 `seg3`（`g'`）段第一个 `o` 上。 -/
theorem hitPath_run (γ q1 : ℕ) (L Rest : List ΓL) :
    hitPath.run (1 + 1 + (q1 + 2))
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩
      = ⟨Sum.inr (1 : ℕ),
          z :: (List.replicate (q1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
            z :: (List.replicate (γ + 1) o ++ L)))), o, Rest⟩ := by
  have h1 := (Search5.hit_landing γ q1 L (o :: Rest)).1
  have h2 := (Search5.hit_landing γ q1 L Rest).2
  have hcfg : (groups [q1]).tail ++ (o :: Rest) = List.replicate q1 o ++ z :: (o :: Rest) := by
    simp [SkipK.groups, encU, List.append_assoc]
  exact (seq_round Lookup5.stepRight (SkipK.skipZ 1) rfl
    ⟨(0 : Fin 3),
      List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
      List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩ 1
    ⟨(1 : Fin 3),
      z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
      List.replicate q1 o ++ z :: (o :: Rest)⟩
    (by simpa using h1)
    (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have hst : (Lookup5.stepRight.run 0 ⟨(0 : Fin 3),
          List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
          List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩).state = (0 : Fin 3) := rfl
      rw [hst, stepRight_accept, stepRight_reject]
      exact ⟨by decide, by decide⟩)
    rfl (q1 + 2)
    ⟨(1 : ℕ),
      z :: (List.replicate (q1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
        z :: (List.replicate (γ + 1) o ++ L)))), o, Rest⟩
    (by simpa [skipZ_start] using h2)
    (by
      intro i hi
      have h := skip_safe 1 [q1] rfl
        (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)))
        (o :: Rest) i (by simpa using hi)
      simpa [hcfg, skipZ_start, skipZ_accept, skipZ_reject, List.append_assoc] using h)).1

/-! ## 2. `hitPath` 的前缀安全 -/

/-- `hitPath` 一步之后的格局（`stepRight` 接受、还没交接）。 -/
theorem hitPath_run_one (γ q1 : ℕ) (L Rest : List ΓL) :
    hitPath.run 1
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩
      = ⟨Sum.inl (1 : Fin 3),
          z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
          List.replicate q1 o ++ z :: (o :: Rest)⟩ := by
  have h1 := (Search5.hit_landing γ q1 L (o :: Rest)).1
  have hrun := TM.seq_run_inl_from (M := Lookup5.stepRight) (N := SkipK.skipZ 1)
    ⟨(0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
      List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩ 1
    (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have hst : (Lookup5.stepRight.run 0 ⟨(0 : Fin 3),
          List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
          List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩).state = (0 : Fin 3) := rfl
      rw [hst, stepRight_accept, stepRight_reject]
      exact ⟨by decide, by decide⟩)
  rw [h1] at hrun
  dsimp only at hrun
  exact hrun

/-- `hitPath` 两步之后的格局（已交接给 `skipZ 1`）。 -/
theorem hitPath_run_two (γ q1 : ℕ) (L Rest : List ΓL) :
    hitPath.run 2
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩
      = ⟨Sum.inr (SkipK.skipZ 1).start,
          z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
          List.replicate q1 o ++ z :: (o :: Rest)⟩ := by
  show hitPath.run (1 + 1)
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩ = _
  rw [TM.run_add, hitPath_run_one]
  exact TM.seq_step_accept (M := Lookup5.stepRight) (N := SkipK.skipZ 1) _ _ _

/-- **`hitPath` 不停机**：到接受态之前状态既不是 `Sum.inr 1` 也不是 `Sum.inr 2`。 -/
theorem hitPath_safe (γ q1 : ℕ) (L Rest : List ΓL) (i : ℕ)
    (hi : i < 1 + 1 + (q1 + 2)) :
    (hitPath.run i
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩).state ≠ Sum.inr (1 : ℕ) ∧
    (hitPath.run i
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩).state ≠ Sum.inr (2 : ℕ) := by
  rcases Nat.lt_or_ge i 1 with h | h
  · have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨fun h => Sum.inl_ne_inr h, fun h => Sum.inl_ne_inr h⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
    rcases j with _ | j'
    · -- i = 1
      rw [show (1 : ℕ) + 0 = 1 from rfl, hitPath_run_one]
      dsimp only
      exact ⟨by decide, by decide⟩
    · -- i = 2 + j'
      rw [show (1 : ℕ) + (j' + 1) = 2 + j' from by omega, TM.run_add, hitPath_run_two]
      have hcfg : (groups [q1]).tail ++ (o :: Rest) = List.replicate q1 o ++ z :: (o :: Rest) := by
        simp [SkipK.groups, encU, List.append_assoc]
      have hskip : ∀ i, i < j' →
          ((SkipK.skipZ 1).run i
            ⟨(SkipK.skipZ 1).start,
              z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
              List.replicate q1 o ++ z :: (o :: Rest)⟩).state ≠ (1 : ℕ) ∧
          ((SkipK.skipZ 1).run i
            ⟨(SkipK.skipZ 1).start,
              z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
              List.replicate q1 o ++ z :: (o :: Rest)⟩).state ≠ (2 : ℕ) := by
        intro i hi'
        have h := skip_safe 1 [q1] rfl
          (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)))
          (o :: Rest) i (by simpa using (by omega : i < q1 + 2))
        simpa [hcfg, skipZ_start, skipZ_accept, skipZ_reject, List.append_assoc] using h
      rw [show hitPath = Lookup5.stepRight.seq (SkipK.skipZ 1) from rfl]
      rw [TM.seq_run_inr (M := Lookup5.stepRight) (N := SkipK.skipZ 1) rfl
        (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L))) o
        (List.replicate q1 o ++ z :: (o :: Rest)) j' (fun i hi' => hskip i hi')]
      dsimp only
      have hsj := skip_safe 1 [q1] rfl
        (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)))
        (o :: Rest) j' (by simpa using (by omega : j' < q1 + 2))
      have hsj' : ((SkipK.skipZ 1).run j'
          ⟨(SkipK.skipZ 1).start,
            z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
            List.replicate q1 o ++ z :: (o :: Rest)⟩).state ≠ (1 : ℕ) ∧
          ((SkipK.skipZ 1).run j'
          ⟨(SkipK.skipZ 1).start,
            z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
            List.replicate q1 o ++ z :: (o :: Rest)⟩).state ≠ (2 : ℕ) := by
        simpa [hcfg, skipZ_start, skipZ_accept, skipZ_reject, List.append_assoc] using hsj
      exact ⟨fun h => hsj'.1 (Sum.inr.inj h), fun h => hsj'.2 (Sum.inr.inj h)⟩

/-! ## 3. 回合机：`branch (cmpU) (hitPath) (search5 k)` -/

/-- **一回合**：比较 `cmpU` → 命中走 `hitPath`，不等走 `search5 k`。 -/
def roundFull (k : ℕ) : TM (Fin 13 ⊕ ((Fin 3 ⊕ ℕ) ⊕ (((Fin 4 ⊕ Fin 3) ⊕ ℕ) ⊕ Fin 3))) ΓL :=
  (CmpUnary.cmpU).branch hitPath (Search5Run.search5 k)

/-- **命中**：`cmpU` 走完比较（接受＝两段相等），交接给 `hitPath`，
落在 `seg3`（`g'`）第一个 `o` 上。`hM` 是 `cmpU` 的中途不停机条件（见文件末注）。 -/
theorem round_full_run_hit (k γ q1 : ℕ) (L Rest : List ΓL) (N : ℕ)
    (hrun : (CmpUnary.cmpU).run N
      ⟨0, L, o, List.replicate γ o ++ z :: o :: (List.replicate γ o ++ z ::
        (List.replicate (q1 + 1) o ++ z :: (o :: Rest)))⟩
      = ⟨11, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
          List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩)
    (hM : ∀ i < N,
      ((CmpUnary.cmpU).run i
        ⟨0, L, o, List.replicate γ o ++ z :: o :: (List.replicate γ o ++ z ::
          (List.replicate (q1 + 1) o ++ z :: (o :: Rest)))⟩).state ≠ CmpUnary.cmpU.accept ∧
      ((CmpUnary.cmpU).run i
        ⟨0, L, o, List.replicate γ o ++ z :: o :: (List.replicate γ o ++ z ::
          (List.replicate (q1 + 1) o ++ z :: (o :: Rest)))⟩).state ≠ CmpUnary.cmpU.reject) :
    (roundFull k).run (N + 1 + (1 + 1 + (q1 + 2)))
        ⟨Sum.inl (0 : Fin 13), L, o,
          List.replicate γ o ++ z :: o :: (List.replicate γ o ++ z ::
            (List.replicate (q1 + 1) o ++ z :: (o :: Rest)))⟩
      = ⟨Sum.inr (Sum.inl (Sum.inr (1 : ℕ))),
          z :: (List.replicate (q1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
            z :: (List.replicate (γ + 1) o ++ L)))), o, Rest⟩ := by
  have hbr := TM.branch_run_ok_from' (M := CmpUnary.cmpU) (Nok := hitPath)
    (Nno := Search5Run.search5 k) rfl _ _ hrun hM rfl (1 + 1 + (q1 + 2))
    (fun i hi => by
      simpa only [hitPath_start, hitPath_accept, hitPath_reject] using
        hitPath_safe γ q1 L Rest i hi)
  refine hbr.trans ?_
  rw [hitPath_start, hitPath_run]

/-- **不等**：`cmpU` 拒绝后交接给 `search5 k`，落点由 `search5` 那一段的运行给出。 -/
theorem round_full_run_miss (k : ℕ) (N s : ℕ) (c c' : Cfg (Fin 13) ΓL)
    (c'' : Cfg (((Fin 4 ⊕ Fin 3) ⊕ ℕ) ⊕ Fin 3) ΓL)
    (hrun : (CmpUnary.cmpU).run N c = c')
    (hM : ∀ i < N,
      ((CmpUnary.cmpU).run i c).state ≠ CmpUnary.cmpU.accept ∧
      ((CmpUnary.cmpU).run i c).state ≠ CmpUnary.cmpU.reject)
    (hrej : c'.state = CmpUnary.cmpU.reject)
    (hrunN : (Search5Run.search5 k).run s
      ⟨(Search5Run.search5 k).start, c'.left, c'.head, c'.right⟩ = c'')
    (hN : ∀ i < s,
      ((Search5Run.search5 k).run i
        ⟨(Search5Run.search5 k).start, c'.left, c'.head, c'.right⟩).state ≠
          (Search5Run.search5 k).accept ∧
      ((Search5Run.search5 k).run i
        ⟨(Search5Run.search5 k).start, c'.left, c'.head, c'.right⟩).state ≠
          (Search5Run.search5 k).reject) :
    (roundFull k).run (N + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inr c''.state), c''.left, c''.head, c''.right⟩ := by
  exact (TM.branch_run_no_from' (M := CmpUnary.cmpU) (Nok := hitPath)
      (Nno := Search5Run.search5 k)
      (by decide : CmpUnary.cmpU.accept ≠ CmpUnary.cmpU.reject) rfl
      c c' hrun hM hrej s hN).trans (by rw [hrunN])

/-- **表尾**：不等分支落到拒绝态。 -/
theorem round_full_run_end (k : ℕ) (N s : ℕ) (c c' : Cfg (Fin 13) ΓL)
    (c'' : Cfg (((Fin 4 ⊕ Fin 3) ⊕ ℕ) ⊕ Fin 3) ΓL)
    (hrun : (CmpUnary.cmpU).run N c = c')
    (hM : ∀ i < N,
      ((CmpUnary.cmpU).run i c).state ≠ CmpUnary.cmpU.accept ∧
      ((CmpUnary.cmpU).run i c).state ≠ CmpUnary.cmpU.reject)
    (hrej : c'.state = CmpUnary.cmpU.reject)
    (hrunN : (Search5Run.search5 k).run s
      ⟨(Search5Run.search5 k).start, c'.left, c'.head, c'.right⟩ = c'')
    (hN : ∀ i < s,
      ((Search5Run.search5 k).run i
        ⟨(Search5Run.search5 k).start, c'.left, c'.head, c'.right⟩).state ≠
          (Search5Run.search5 k).accept ∧
      ((Search5Run.search5 k).run i
        ⟨(Search5Run.search5 k).start, c'.left, c'.head, c'.right⟩).state ≠
          (Search5Run.search5 k).reject)
    (hend : c''.state = (Search5Run.search5 k).reject) :
    ((roundFull k).run (N + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩).state
      = (roundFull k).reject := by
  rw [round_full_run_miss k N s c c' c'' hrun hM hrej hrunN hN, hend]
  rfl

end RoundBranch
end PvsNP

#print axioms PvsNP.RoundBranch.hitPath_run
#print axioms PvsNP.RoundBranch.hitPath_safe
#print axioms PvsNP.RoundBranch.round_full_run_hit
#print axioms PvsNP.RoundBranch.round_full_run_miss
#print axioms PvsNP.RoundBranch.round_full_run_end
