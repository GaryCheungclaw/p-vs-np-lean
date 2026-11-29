/-
# D46：消掉 `singleTM5_run` / `iterStep_single` 的那条前提（相一~五不停机）

D44（`PvsNP/SingleFull5.lean`）整趟端点已是无条件，但 `singleTM5_run`、`iterStep_single`
带着一条前提

  `(1) ∀ i < singleSteps a n c, ((singleTM4 n c).run i (roundIn a n L)).state < 70+c+n`

本文件把它**证掉**：`singleδ4` 在 `[0, 70+c+n]` 上闭合（像 `≤ 70+c+n`，除了
`= 70+c+n` 这个唯一的出块跳跃），而 `singleTM4` 只在最后一步才落到 `70+c+n`
（倒数一步的态恰是 `69+c+n`），故沿途严格 `< 70+c+n`。

## 路线（三步，都不碰已存在文件）

1. **状态界**：`singleδ2/δ3/δ4` 的像都 `≤ 70+c+n`（`lift` 只做两件事：
   块内原样或甩到 `bad = 70+c+n`）；于是 `singleTM4` 的 `run` 全程 `≤ 70+c+n`。
2. **倒数一步**：`run (singleSteps - 1)` 的态恰是 `69+c+n`
   （= `singleTM4_upto_65` + `cross4_run`，与 `singleTM4_run` 的前半段同一本书）。
3. **排掉早停**：若某 `i < singleSteps` 上态 `= 70+c+n`，则 `halted`，之后 `run`
   冻结（`TM.run_of_halted`），`run (singleSteps-1)` 也是 `70+c+n` —— 与 2 冲突。

回填：`singleTM5_run'` / `iterStep_single'`（无条件），另给 `roundSteps5 = roundSteps + 1`。

零 sorry / 零 admit；未改任何已存在 `.lean`；公理 ⊆ {propext, Quot.sound, Classical.choice}。
-/
import PvsNP.SingleFull5

namespace PvsNP
namespace SingleClosed

open PvsNP.HeadTM3

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000

/-! ## 1. 状态界：`δ2 / δ3 / δ4` 的像 `≤ 70+c+n` -/

/-- `lift` 的首分量要么留在块内（`< bnd`）、要么被甩到 `bad`；两者都不超过上界。 -/
theorem lift_fst_le {n c : ℕ} {o bnd bad : ℕ} {r : ℕ × ΓH × Dir}
    (hbnd : bnd ≤ 70 + c + n) (hbad : bad ≤ 70 + c + n) :
    (PvsNP.SinglePhase.lift o bnd bad r).1 ≤ 70 + c + n := by
  unfold PvsNP.SinglePhase.lift
  by_cases h : o + r.1 < bnd
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    exact hbad

/-- `singleδ2` 的像 `≤ 70+c+n`（`if` 链逐支 + `lift` 引理）。 -/
theorem singleδ2_le (n c q : ℕ) (g : ΓH) :
    (PvsNP.SingleFix.singleδ2 n c q g).1 ≤ 70 + c + n := by
  unfold PvsNP.SingleFix.singleδ2
  by_cases h1 : q = 9
  · rw [if_pos h1]; omega
  by_cases h2 : q < 31
  · rw [if_neg h1, if_pos h2]
    exact lift_fst_le (by omega) (by omega)
  by_cases h3 : q = 32
  · rw [if_neg h1, if_neg h2, if_pos h3]; all_goals omega
  by_cases h4 : q = 33
  · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; all_goals omega
  by_cases h5 : q < 43 + c
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    exact lift_fst_le (by omega) (by omega)
  by_cases h6 : q = 52 + c
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]; all_goals omega
  by_cases h7 : q < 53 + c
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
    exact lift_fst_le (by omega) (by omega)
  by_cases h8 : q = 54 + c
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7,
      if_pos h8]; all_goals omega
  by_cases h9 : q = 55 + c
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7,
      if_neg h8, if_pos h9]; all_goals omega
  by_cases h10 : q < 65 + c + n
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7,
      if_neg h8, if_neg h9, if_pos h10]
    exact lift_fst_le (by omega) (by omega)
  by_cases h11 : q < 70 + c + n
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7,
      if_neg h8, if_neg h9, if_neg h10, if_pos h11]
    exact lift_fst_le (by omega) (by omega)
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7,
      if_neg h8, if_neg h9, if_neg h10, if_neg h11]
    all_goals omega

/-- `singleδ3` 的像 `≤ 70+c+n`（两条过路换相 `31→32`、`53+c→54+c` 都在范围内）。 -/
theorem singleδ3_le (n c q : ℕ) (g : ΓH) :
    (PvsNP.SingleFull2.singleδ3 n c q g).1 ≤ 70 + c + n := by
  unfold PvsNP.SingleFull2.singleδ3
  by_cases h1 : q = 31
  · rw [if_pos h1]; omega
  by_cases h2 : q = 53 + c
  · rw [if_neg h1, if_pos h2]; omega
  · rw [if_neg h1, if_neg h2]
    exact singleδ2_le n c q g

/-- `singleδ4` 在三个例外点之外 = `singleδ3`。 -/
theorem singleδ4_else (n c q : ℕ) (g : ΓH) (h1 : ¬ q < 65 + c + n)
    (h2 : q ≠ 65 + c + n) (h3 : q ≠ 69 + c + n) :
    PvsNP.SingleFull4.singleδ4 n c q g = PvsNP.SingleFull2.singleδ3 n c q g := by
  unfold PvsNP.SingleFull4.singleδ4
  rw [if_neg h1, if_neg h2, if_neg h3]

/-- `singleδ4` 的像 `≤ 70+c+n`（唯一的「出块」是 `69+c+n → 70+c+n`）。 -/
theorem singleδ4_le (n c q : ℕ) (g : ΓH) :
    (PvsNP.SingleFull4.singleδ4 n c q g).1 ≤ 70 + c + n := by
  by_cases h1 : q < 65 + c + n
  · rw [PvsNP.SingleFull4.singleδ4_of_lt n c q g h1]
    exact singleδ3_le n c q g
  by_cases h2 : q = 65 + c + n
  · subst h2
    rw [PvsNP.SingleFull4.singleδ4_65]
    by_cases hg : g = hz
    · rw [if_pos hg]; all_goals omega
    · rw [if_neg hg]; all_goals omega
  by_cases h3 : q = 69 + c + n
  · subst h3
    rw [PvsNP.SingleFull4.singleδ4_69]; all_goals omega
  · rw [singleδ4_else n c q g h1 h2 h3]
    exact singleδ3_le n c q g

/-- `singleTM4` 一步不抬出界。 -/
theorem singleTM4_step_le (n c : ℕ) (x : Cfg ℕ ΓH) (hx : x.state ≤ 70 + c + n) :
    ((PvsNP.SingleFull4.singleTM4 n c).step x).state ≤ 70 + c + n := by
  obtain ⟨s, l, a, r⟩ := x
  by_cases hh : (PvsNP.SingleFull4.singleTM4 n c).halted ⟨s, l, a, r⟩
  · rw [TM.step, if_pos hh]; exact hx
  · rw [TM.step, if_neg hh]
    rw [PvsNP.SingleFull.move_state]
    exact singleδ4_le n c s a

/-- **全程状态界**：`singleTM4` 从 `≤ 70+c+n` 出发，任意步数后仍 `≤ 70+c+n`。 -/
theorem singleTM4_run_le (n c : ℕ) :
    ∀ (j : ℕ) (x : Cfg ℕ ΓH), x.state ≤ 70 + c + n →
      ((PvsNP.SingleFull4.singleTM4 n c).run j x).state ≤ 70 + c + n
  | 0, x, h => h
  | j + 1, x, h => by
    rw [show j + 1 = 1 + j from by omega, TM.run_add (m := 1)]
    exact singleTM4_run_le n c j _ (singleTM4_step_le n c x h)

/-- 入口态是 `0`（`roundIn = cfH 0 ...`）。 -/
theorem roundIn_state (a n : ℕ) (L : List ΓH) :
    (PvsNP.HornerPoly.roundIn a n L).state = 0 := by
  have h : ∀ (t : List ΓH), (cfH 0 L t).state = 0 := by
    intro t
    cases t <;> rfl
  rw [PvsNP.HornerPoly.roundIn]
  exact h _

/-! ## 2. 倒数一步：`singleSteps - 1` 上的态恰是 `69+c+n` -/

/-- **倒数一步**：与 `singleTM4_upto_65 + cross4_run` 同一本书（`singleTM4_run` 的前半段），
停在块内 `4`（`69+c+n`），还差一步才到停机 `70+c+n`。 -/
theorem singleTM4_penult (n c a : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    (PvsNP.SingleFull4.singleTM4 n c).run
        (PvsNP.IterPhysical.singleSteps a n c - 1)
        (PvsNP.HornerPoly.roundIn a n L)
      = ⟨69 + c + n, hw :: (List.replicate (n - 1) hw
            ++ hx :: (List.replicate (a*n + c - 1) hw
              ++ hw :: hz :: hz :: (List.replicate (a+n) hz ++ L))),
          hz, []⟩ := by
  have hac : 1 ≤ a*n + c := by
    have h1 : 1 ≤ a*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  rw [PvsNP.IterPhysical.singleSteps, PvsNP.IterPhysical.roundIn_eq_entry]
  rw [show MulU.mulSteps a n + 1 + (PvsNP.RoundMove.roundMoveSteps (a*n) c + 1) + 1
        + AddU.addSteps (a*n) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*n + c) n + 2)
        + ((a*n + c) + n + 2) + 1 - 1
      = (MulU.mulSteps a n + 1 + (PvsNP.RoundMove.roundMoveSteps (a*n) c + 1) + 1
        + AddU.addSteps (a*n) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*n + c) n + 2))
        + ((a*n + c) + n + 2) from by omega]
  rw [TM.run_add (m := MulU.mulSteps a n + 1 + (PvsNP.RoundMove.roundMoveSteps (a*n) c + 1)
      + 1 + AddU.addSteps (a*n) c + 1 + (PvsNP.RoundMove.roundMoveSteps (a*n + c) n + 2)),
    PvsNP.SingleFull4.singleTM4_upto_65 n c a n ha hn hc hn L]
  conv_lhs =>
    rw [PvsNP.SingleFull.rep_succ' (a*n + c) hac, List.cons_append, cfH_cons]
  rw [PvsNP.SingleFull4.cross4_run n c (a*n + c) n hac hn
    (hz :: (List.replicate (a+n) hz ++ L))]

/-- **相一~五不停机**（D44 那条前提，现无条件）：`singleTM4` 整趟在前 `singleSteps` 步里
状态严格 `< 70+c+n`（停机态只在第 `singleSteps` 步才出现）。 -/
theorem singleTM4_run_below (n c a : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    ∀ i, i < PvsNP.IterPhysical.singleSteps a n c →
      ((PvsNP.SingleFull4.singleTM4 n c).run i (PvsNP.HornerPoly.roundIn a n L)).state
        < 70 + c + n := by
  intro i hi
  have hinit : (PvsNP.HornerPoly.roundIn a n L).state ≤ 70 + c + n := by
    rw [roundIn_state]
    omega
  have hle : ((PvsNP.SingleFull4.singleTM4 n c).run i
      (PvsNP.HornerPoly.roundIn a n L)).state ≤ 70 + c + n :=
    singleTM4_run_le n c i (PvsNP.HornerPoly.roundIn a n L) hinit
  have hne : ((PvsNP.SingleFull4.singleTM4 n c).run i
      (PvsNP.HornerPoly.roundIn a n L)).state ≠ 70 + c + n := by
    intro heq
    have hhalt : (PvsNP.SingleFull4.singleTM4 n c).halted
        ((PvsNP.SingleFull4.singleTM4 n c).run i (PvsNP.HornerPoly.roundIn a n L)) :=
      (PvsNP.SingleFull4.halted4_iff n c _).mpr heq
    have hfix : (PvsNP.SingleFull4.singleTM4 n c).run
          (PvsNP.IterPhysical.singleSteps a n c - 1 - i)
          ((PvsNP.SingleFull4.singleTM4 n c).run i (PvsNP.HornerPoly.roundIn a n L))
        = (PvsNP.SingleFull4.singleTM4 n c).run i (PvsNP.HornerPoly.roundIn a n L) :=
      TM.run_of_halted _ hhalt _
    have hpen := singleTM4_penult n c a ha hc hn L
    rw [show PvsNP.IterPhysical.singleSteps a n c - 1
          = i + (PvsNP.IterPhysical.singleSteps a n c - 1 - i) from by omega,
      TM.run_add (m := i)
        (c := PvsNP.HornerPoly.roundIn a n L)] at hpen
    rw [hfix] at hpen
    have h69 : (PvsNP.SingleFull4.singleTM4 n c).run i
        (PvsNP.HornerPoly.roundIn a n L) = ⟨69 + c + n, _, _, _⟩ := hpen
    rw [h69] at heq
    exact absurd heq (by simp)
  omega

/-! ## 3. 回填：无条件的 `singleTM5_run'` / `iterStep_single'` -/

/-- **`singleTM5_run'`**：整趟（相一~五 + 相六合并版）**无条件**端点等式。 -/
theorem singleTM5_run' (n c a : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    (PvsNP.SingleFull5.singleTM5 n c).run
        (PvsNP.IterPhysical.singleSteps a n c + (a*n + c + 1 + n) + 2)
        (PvsNP.HornerPoly.roundIn a n L)
      = cfH 0 (hz :: hz :: (List.replicate (a+n) hz ++ L))
          (List.replicate (a*n + c) hw ++ hx :: (List.replicate n hw ++ [hz])) :=
  PvsNP.SingleFull5.singleTM5_run n c a ha hc hn L
    (singleTM4_run_below n c a ha hc hn L)

/-- **`iterStep_single'`**：物理一拍就是**这一台单机**跑 `roundSteps5` 步（无条件）。 -/
theorem iterStep_single' (n c a : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    PvsNP.SingleFull5.iterStepS a n c (PvsNP.HornerPoly.roundIn a n L)
      = PvsNP.IterPhysical.iterStepP a n c (PvsNP.HornerPoly.roundIn a n L) :=
  PvsNP.SingleFull5.iterStep_single a n c ha hc hn L
    (singleTM4_run_below n c a ha hc hn L)

/-! ## 4. 步数账：`roundSteps5 = roundSteps + 1` -/

/-- 单机一拍的步数比三段两台（`iterStepP`）多 **正好 1 步**（相六合并的代价）。 -/
theorem roundSteps5_eq (a n c : ℕ) :
    PvsNP.SingleFull5.roundSteps5 a n c = PvsNP.IterPhysical.roundSteps a n c + 1 := by
  unfold PvsNP.SingleFull5.roundSteps5 PvsNP.IterPhysical.roundSteps
  omega

end SingleClosed
end PvsNP
