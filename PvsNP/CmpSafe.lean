import PvsNP.CmpUnary

/-!
# T3 · 8b 补：`cmpU` 的前缀安全（到接受 / 拒绝态之前不停机）

`RoundBranch.round_full_run_hit` 的副条件 `hM` 要的是「`cmpU` 跑到接受态之前没停过」。
`CmpUnary` 里原来一条前缀引理都没有，本文件补上：

* 五个扫描阶段的状态不变（走步期间状态恒定）：
  `scan1_state`（恒 `1`）、`scan3_state`（恒 `3`）、`scan5_state`（恒 `5`）、
  `scan7_state`（恒 `7`）、`scan8_state`（恒 `8`）；
* 三个装配层的镜像：`prologue_state` / `round_state` / `rounds_state` / `final_eq_state`
  / `final_lt_state` / `final_gt_state`；
* 主引理三条（`N` 就是 `cmpU_eq` / `cmpU_ne_lt` / `cmpU_ne_gt` 里那个**显式步数**）：
  `cmpU_safe_eq` / `cmpU_safe_lt` / `cmpU_safe_gt`，以及按 `a ≠ b` 分派的 `cmpU_safe_ne`。

判据：零 sorry、零新 axiom（只 propext / Quot.sound）。
-/

namespace PvsNP
namespace CmpSafe

open PvsNP Lookup CmpUnary

set_option autoImplicit false

/-! ## 0. 小工具：字面量格局的状态 -/

/-- 构造子格局的状态就是那个字面量（让 `decide` 只看见数字，看不见带自由变量的项）。 -/
theorem cfg_state_mk (s : Fin 13) (l : List ΓL) (h : ΓL) (r : List ΓL) :
    (⟨s, l, h, r⟩ : Cfg (Fin 13) ΓL).state = s := rfl

/-! ## 1. 扫描阶段：状态不变 -/

/-- 状态 `1` 往右走 `m`（不含 `z`）：前 `m.length + 1` 步状态恒为 `1`。 -/
theorem scan1_state (m : List ΓL) (L : List ΓL) (c : ΓL) (B : List ΓL)
    (hm : ∀ g ∈ m, g ≠ z) (hc : c ≠ z) (i : ℕ) (hi : i ≤ m.length + 1) :
    ((cmpU).run i ⟨1, L, c, m ++ z :: B⟩).state = (1 : Fin 13) := by
  induction m generalizing c L i with
  | nil =>
    have hi1 : i ≤ 1 := by simpa using hi
    rcases i with _ | i'
    · rfl
    · have h0 : i' = 0 := by omega
      subst h0
      show ((cmpU).run 1 ⟨1, L, c, z :: B⟩).state = (1 : Fin 13)
      rw [run1_1 L c z B hc]
  | cons b m ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have hb : b ≠ z := hm b (by simp)
      have hm' : ∀ g ∈ m, g ≠ z := fun g hg => hm g (by simp [hg])
      rw [show i' + 1 = 1 + i' by omega, TM.run_add,
        show (b :: m) ++ z :: B = b :: (m ++ z :: B) from rfl,
        run1_1 L c b (m ++ z :: B) hc]
      refine ih (c :: L) b hm' hb i' ?_
      simp only [List.length_cons] at hi
      omega

/-- 状态 `3` 往左走 `m`（不含 `y`）：前 `m.length + 1` 步状态恒为 `3`。 -/
theorem scan3_state (m : List ΓL) (rest : List ΓL) (c : ΓL) (D : List ΓL)
    (hm : ∀ g ∈ m, g ≠ y) (hc : c ≠ y) (i : ℕ) (hi : i ≤ m.length + 1) :
    ((cmpU).run i ⟨3, m ++ y :: rest, c, D⟩).state = (3 : Fin 13) := by
  induction m generalizing c D i with
  | nil =>
    have hi1 : i ≤ 1 := by simpa using hi
    rcases i with _ | i'
    · rfl
    · have h0 : i' = 0 := by omega
      subst h0
      show ((cmpU).run 1 ⟨3, y :: rest, c, D⟩).state = (3 : Fin 13)
      rw [run1_3L rest y c D hc]
  | cons b m ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have hb : b ≠ y := hm b (by simp)
      have hm' : ∀ g ∈ m, g ≠ y := fun g hg => hm g (by simp [hg])
      rw [show i' + 1 = 1 + i' by omega, TM.run_add,
        show (b :: m) ++ y :: rest = b :: (m ++ y :: rest) from rfl,
        run1_3L (m ++ y :: rest) b c D hc]
      refine ih b (c :: D) hm' hb i' ?_
      simp only [List.length_cons] at hi
      omega

/-- 状态 `5` 往右走 `m`（不含 `t`）：前 `m.length + 1` 步状态恒为 `5`。 -/
theorem scan5_state (m : List ΓL) (L : List ΓL) (c : ΓL) (D : List ΓL)
    (hm : ∀ g ∈ m, g ≠ t) (hc : c ≠ t) (i : ℕ) (hi : i ≤ m.length + 1) :
    ((cmpU).run i ⟨5, L, c, m ++ t :: D⟩).state = (5 : Fin 13) := by
  induction m generalizing c L i with
  | nil =>
    have hi1 : i ≤ 1 := by simpa using hi
    rcases i with _ | i'
    · rfl
    · have h0 : i' = 0 := by omega
      subst h0
      show ((cmpU).run 1 ⟨5, L, c, t :: D⟩).state = (5 : Fin 13)
      rw [run1_5 L c t D hc]
  | cons b m ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have hb : b ≠ t := hm b (by simp)
      have hm' : ∀ g ∈ m, g ≠ t := fun g hg => hm g (by simp [hg])
      rw [show i' + 1 = 1 + i' by omega, TM.run_add,
        show (b :: m) ++ t :: D = b :: (m ++ t :: D) from rfl,
        run1_5 L c b (m ++ t :: D) hc]
      refine ih (c :: L) b hm' hb i' ?_
      simp only [List.length_cons] at hi
      omega

/-- 状态 `7` 往左走 `m`（不含 `y`）：前 `m.length + 1` 步状态恒为 `7`。 -/
theorem scan7_state (m : List ΓL) (rest : List ΓL) (c : ΓL) (D : List ΓL)
    (hm : ∀ g ∈ m, g ≠ y) (hc : c ≠ y) (i : ℕ) (hi : i ≤ m.length + 1) :
    ((cmpU).run i ⟨7, m ++ y :: rest, c, D⟩).state = (7 : Fin 13) := by
  induction m generalizing c D i with
  | nil =>
    have hi1 : i ≤ 1 := by simpa using hi
    rcases i with _ | i'
    · rfl
    · have h0 : i' = 0 := by omega
      subst h0
      show ((cmpU).run 1 ⟨7, y :: rest, c, D⟩).state = (7 : Fin 13)
      rw [run1_7L rest y c D hc]
  | cons b m ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have hb : b ≠ y := hm b (by simp)
      have hm' : ∀ g ∈ m, g ≠ y := fun g hg => hm g (by simp [hg])
      rw [show i' + 1 = 1 + i' by omega, TM.run_add,
        show (b :: m) ++ y :: rest = b :: (m ++ y :: rest) from rfl,
        run1_7L (m ++ y :: rest) b c D hc]
      refine ih b (c :: D) hm' hb i' ?_
      simp only [List.length_cons] at hi
      omega

/-- 状态 `8` 往右走 `m`（不含 `t`）：前 `m.length + 1` 步状态恒为 `8`。 -/
theorem scan8_state (m : List ΓL) (L : List ΓL) (c : ΓL) (D : List ΓL)
    (hm : ∀ g ∈ m, g ≠ t) (hc : c ≠ t) (i : ℕ) (hi : i ≤ m.length + 1) :
    ((cmpU).run i ⟨8, L, c, m ++ t :: D⟩).state = (8 : Fin 13) := by
  induction m generalizing c L i with
  | nil =>
    have hi1 : i ≤ 1 := by simpa using hi
    rcases i with _ | i'
    · rfl
    · have h0 : i' = 0 := by omega
      subst h0
      show ((cmpU).run 1 ⟨8, L, c, t :: D⟩).state = (8 : Fin 13)
      rw [run1_8 L c t D hc]
  | cons b m ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have hb : b ≠ t := hm b (by simp)
      have hm' : ∀ g ∈ m, g ≠ t := fun g hg => hm g (by simp [hg])
      rw [show i' + 1 = 1 + i' by omega, TM.run_add,
        show (b :: m) ++ t :: D = b :: (m ++ t :: D) from rfl,
        run1_8 L c b (m ++ t :: D) hc]
      refine ih (c :: L) b hm' hb i' ?_
      simp only [List.length_cons] at hi
      omega

/-! ## 2. 起步（`prologue`）：前 `a+4` 步只在 `0 → 1 → 2 → 3` -/

/-- `prologue` 跑 `a+4` 步的过程中不停机（状态只经过 `0,1,2,3`）。 -/
theorem prologue_state (a b : ℕ) (L R : List ΓL) (i : ℕ) (hi : i < a + 4) :
    ((cmpU).run i
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩).state
      ≠ (11 : Fin 13) ∧
    ((cmpU).run i
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩).state
      ≠ (12 : Fin 13) := by
  rcases Nat.lt_or_ge i 1 with h | h
  · have h0 : i = 0 := by omega
    subst h0
    have hst : ((cmpU).run 0
        ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩).state
        = (0 : Fin 13) := rfl
    rw [hst]
    exact ⟨by decide, by decide⟩
  · rcases Nat.lt_or_ge i (a + 3) with h2 | h2
    · -- 1 ≤ i ≤ a+2：`run1_0` 之后是 `scan1` 的走步（状态 1）
      obtain ⟨j, hj⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
      subst hj
      rw [TM.run_add, run1_0]
      have hs : ((cmpU).run j
          ⟨1, L, y, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩).state
          = (1 : Fin 13) :=
        scan1_state (List.replicate a o) L y _
          (fun g hg => rep_ne zo a g hg) (by decide : y ≠ z) j (by
            simp [List.length_replicate]; omega)
      rw [hs]
      exact ⟨by decide, by decide⟩
    · -- i = a+3：`run1_1z`
      have hi' : i = a + 3 := by omega
      subst hi'
      have hs : (cmpU).run (a + 1)
          ⟨1, L, y, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩
          = ⟨1, List.replicate a o ++ y :: L, z,
              o :: (List.replicate b o ++ z :: R)⟩ := by
        rw [show a + 1 = (List.replicate a o).length + 1 by simp]
        rw [scan1 _ L y _ (fun g hg => rep_ne zo a g hg) (by decide : y ≠ z),
          List.reverse_replicate]
      rw [show a + 3 = 1 + ((a + 1) + 1) by omega, TM.run_add, run1_0, TM.run_add, hs,
        run1_1z, cfg_state_mk]
      exact ⟨by decide, by decide⟩

/-! ## 3. 一轮（`round`）：前 `2a+9` 步只在 `3,4,5,6` -/

/-- `round` 跑 `2a+9` 步的过程中不停机。 -/
theorem round_state (k a b : ℕ) (ha : k < a) (hb : k < b) (L R : List ΓL) (i : ℕ)
    (hi : i < 2 * a + 9) :
    ((cmpU).run i (cfg3 k a b L R)).state ≠ (11 : Fin 13) ∧
    ((cmpU).run i (cfg3 k a b L R)).state ≠ (12 : Fin 13) := by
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
  -- 阶段拼接（显式步数，逐段剥）
  have e2 : (cmpU).run ((a + 3) + 1)
      ⟨3, (List.replicate k o ++ z :: List.replicate (a - k) o) ++
        y :: (List.replicate k o ++ L), t, List.replicate (b - k) o ++ z :: R⟩
      = ⟨4, o :: (List.replicate k o ++ L), o,
          (List.replicate (a - k - 1) o ++ z :: List.replicate k o) ++ t ::
            (List.replicate (b - k) o ++ z :: R)⟩ := by
    rw [TM.run_add (m := a + 3) (n := 1), h1, h2]
  have e3 : (cmpU).run (((a + 3) + 1) + 1)
      ⟨3, (List.replicate k o ++ z :: List.replicate (a - k) o) ++
        y :: (List.replicate k o ++ L), t, List.replicate (b - k) o ++ z :: R⟩
      = ⟨5, o :: (List.replicate k o ++ L), y,
          (List.replicate (a - k - 1) o ++ z :: List.replicate k o) ++ t ::
            (List.replicate (b - k) o ++ z :: R)⟩ := by
    rw [TM.run_add (m := (a + 3) + 1) (n := 1), e2, h3]
  have e4 : (cmpU).run ((((a + 3) + 1) + 1) + (a + 2))
      ⟨3, (List.replicate k o ++ z :: List.replicate (a - k) o) ++
        y :: (List.replicate k o ++ L), t, List.replicate (b - k) o ++ z :: R⟩
      = ⟨6, (List.replicate k o ++ z :: List.replicate (a - k - 1) o) ++
          y :: (o :: (List.replicate k o ++ L)), t,
          List.replicate (b - k) o ++ z :: R⟩ := by
    rw [TM.run_add (m := ((a + 3) + 1) + 1) (n := a + 2), e3, h4]
  have e5 : (cmpU).run (((((a + 3) + 1) + 1) + (a + 2)) + 1)
      ⟨3, (List.replicate k o ++ z :: List.replicate (a - k) o) ++
        y :: (List.replicate k o ++ L), t, List.replicate (b - k) o ++ z :: R⟩
      = ⟨6, o :: ((List.replicate k o ++ z :: List.replicate (a - k - 1) o) ++
          y :: (o :: (List.replicate k o ++ L))), o,
          List.replicate (b - k - 1) o ++ z :: R⟩ := by
    rw [TM.run_add (m := (((a + 3) + 1) + 1) + (a + 2)) (n := 1), e4, h5]
  -- 分段
  rcases Nat.lt_or_ge i (a + 3) with g1 | g1
  · have hs : ((cmpU).run i
        ⟨3, (List.replicate k o ++ z :: List.replicate (a - k) o) ++
          y :: (List.replicate k o ++ L), t, List.replicate (b - k) o ++ z :: R⟩).state
        = (3 : Fin 13) :=
      scan3_state _ _ t _ (mem_no yo yz k (a - k)) ty i (by
        simp [List.length_append, List.length_replicate, List.length_cons]; omega)
    rw [hs]
    exact ⟨by decide, by decide⟩
  · rcases Nat.lt_or_ge i (a + 4) with g2 | g2
    · have hi' : i = a + 3 := by omega
      subst hi'
      rw [h1, cfg_state_mk]
      exact ⟨by decide, by decide⟩
    · rcases Nat.lt_or_ge i (a + 5) with g3 | g3
      · rw [show i = (a + 3) + 1 by omega, e2, cfg_state_mk]
        exact ⟨by decide, by decide⟩
      · rcases Nat.lt_or_ge i (2 * a + 7) with g4 | g4
        · obtain ⟨j, hj⟩ : ∃ j, i = (((a + 3) + 1) + 1) + j := ⟨i - (a + 5), by omega⟩
          subst hj
          rw [TM.run_add (m := ((a + 3) + 1) + 1) (n := j), e3]
          have hs : ((cmpU).run j
              ⟨5, o :: (List.replicate k o ++ L), y,
                (List.replicate (a - k - 1) o ++ z :: List.replicate k o) ++ t ::
                  (List.replicate (b - k) o ++ z :: R)⟩).state = (5 : Fin 13) :=
            scan5_state _ _ y _ (mem_no t_o tz (a - k - 1) k) yt j (by
              simp [List.length_append, List.length_replicate, List.length_cons]; omega)
          rw [hs]
          exact ⟨by decide, by decide⟩
        · rcases Nat.lt_or_ge i (2 * a + 8) with g5 | g5
          · have hi' : i = 2 * a + 7 := by omega
            subst hi'
            rw [show 2 * a + 7 = ((a + 3) + 1) + 1 + (a + 2) by omega, e4, cfg_state_mk]
            exact ⟨by decide, by decide⟩
          · have hi' : i = 2 * a + 8 := by omega
            subst hi'
            rw [show 2 * a + 8 = (((a + 3) + 1) + 1 + (a + 2)) + 1 by omega, e5,
              cfg_state_mk]
            exact ⟨by decide, by decide⟩

/-! ## 4. `k` 轮（`rounds`）：前 `k*(2a+9)` 步不停机 -/

/-- `rounds` 迭代 `k` 轮的过程（从 `cfg3 k0` 起步）不停机。 -/
theorem rounds_state_aux (a b : ℕ) (L R : List ΓL) (k0 : ℕ) :
    ∀ (k : ℕ), k0 + k ≤ a → k0 + k ≤ b → ∀ (i : ℕ), i < k * (2 * a + 9) →
      ((cmpU).run i (cfg3 k0 a b L R)).state ≠ (11 : Fin 13) ∧
      ((cmpU).run i (cfg3 k0 a b L R)).state ≠ (12 : Fin 13)
  | 0, _, _, i, hi => by simp at hi
  | k + 1, ha, hb, i, hi => by
    rcases Nat.lt_or_ge i (2 * a + 9) with g | g
    · exact round_state k0 a b (by omega) (by omega) L R i g
    · obtain ⟨j, hj⟩ : ∃ j, i = (2 * a + 9) + j := ⟨i - (2 * a + 9), by omega⟩
      subst hj
      rw [TM.run_add, round k0 a b L R (by omega) (by omega)]
      refine rounds_state_aux a b L R (k0 + 1) k (by omega) (by omega) j ?_
      have hexp : (k + 1) * (2 * a + 9) = k * (2 * a + 9) + (2 * a + 9) := by
        simp [Nat.succ_mul]
      rw [hexp] at hi
      omega

/-- `rounds` 迭代 `k` 轮（从 `cfg3 0` 起步）的过程中不停机。 -/
theorem rounds_state (a b : ℕ) (L R : List ΓL) (k : ℕ) (ha : k ≤ a) (hb : k ≤ b) :
    ∀ (i : ℕ), i < k * (2 * a + 9) →
      ((cmpU).run i (cfg3 0 a b L R)).state ≠ (11 : Fin 13) ∧
      ((cmpU).run i (cfg3 0 a b L R)).state ≠ (12 : Fin 13) :=
  rounds_state_aux a b L R 0 k (by omega) (by omega)


/-! ## 5. 三个收尾（`final_eq` / `final_lt` / `final_gt`）：不停机 -/

/-- `final_eq`（两段相等 → 接受）跑 `2a+10` 步的过程中不停机。 -/
theorem final_eq_state (a : ℕ) (L R : List ΓL) (i : ℕ) (hi : i < 2 * a + 10) :
    ((cmpU).run i (cfg3 a a a L R)).state ≠ (11 : Fin 13) ∧
    ((cmpU).run i (cfg3 a a a L R)).state ≠ (12 : Fin 13) := by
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
  -- 阶段拼接（左结合，逐段剥）
  have e2 : (cmpU).run ((a + 3) + 1)
      ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++ y :: (List.replicate a o ++ L),
        t, List.replicate (a - a) o ++ z :: R⟩
      = ⟨4, o :: (List.replicate a o ++ L), z,
          List.replicate a o ++ t :: (List.replicate (a - a) o ++ z :: R)⟩ := by
    rw [TM.run_add (m := a + 3) (n := 1), h1, h2]
  have e3 : (cmpU).run (((a + 3) + 1) + 1)
      ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++ y :: (List.replicate a o ++ L),
        t, List.replicate (a - a) o ++ z :: R⟩
      = ⟨8, o :: (List.replicate a o ++ L), z,
          List.replicate a o ++ t :: (List.replicate (a - a) o ++ z :: R)⟩ := by
    rw [TM.run_add (m := (a + 3) + 1) (n := 1), e2, h3]
  have e4 : (cmpU).run ((((a + 3) + 1) + 1) + (a + 2))
      ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++ y :: (List.replicate a o ++ L),
        t, List.replicate (a - a) o ++ z :: R⟩
      = ⟨9, List.replicate a o ++ z :: (o :: (List.replicate a o ++ L)), t,
          List.replicate (a - a) o ++ z :: R⟩ := by
    rw [TM.run_add (m := ((a + 3) + 1) + 1) (n := a + 2), e3, h4]
  have e5 : (cmpU).run (((((a + 3) + 1) + 1) + (a + 2)) + 1)
      ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++ y :: (List.replicate a o ++ L),
        t, List.replicate (a - a) o ++ z :: R⟩
      = ⟨9, o :: (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))), z, R⟩ := by
    rw [TM.run_add (m := (((a + 3) + 1) + 1) + (a + 2)) (n := 1), e4, h5]
  have e6 : (cmpU).run ((((((a + 3) + 1) + 1) + (a + 2)) + 1) + 1)
      ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++ y :: (List.replicate a o ++ L),
        t, List.replicate (a - a) o ++ z :: R⟩
      = ⟨10, o :: (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))), z, R⟩ := by
    rw [TM.run_add (m := ((((a + 3) + 1) + 1) + (a + 2)) + 1) (n := 1), e5, h6]
  rcases Nat.lt_or_ge i (a + 3) with g1 | g1
  · have hs : ((cmpU).run i
        ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++
          y :: (List.replicate a o ++ L), t, List.replicate (a - a) o ++ z :: R⟩).state
        = (3 : Fin 13) :=
      scan3_state _ _ t _ (mem_no yo yz a (a - a)) ty i (by
        simp [List.length_append, List.length_replicate, List.length_cons]; omega)
    rw [hs]
    exact ⟨by decide, by decide⟩
  · rcases Nat.lt_or_ge i (a + 4) with g2 | g2
    · have hi' : i = a + 3 := by omega
      subst hi'
      rw [h1, cfg_state_mk]
      exact ⟨by decide, by decide⟩
    · rcases Nat.lt_or_ge i (a + 5) with g3 | g3
      · rw [show i = (a + 3) + 1 by omega, e2, cfg_state_mk]
        exact ⟨by decide, by decide⟩
      · rcases Nat.lt_or_ge i (2 * a + 7) with g4 | g4
        · obtain ⟨j, hj⟩ : ∃ j, i = (((a + 3) + 1) + 1) + j := ⟨i - (a + 5), by omega⟩
          subst hj
          rw [TM.run_add (m := ((a + 3) + 1) + 1) (n := j), e3]
          have hs : ((cmpU).run j
              ⟨8, o :: (List.replicate a o ++ L), z,
                List.replicate a o ++ t :: (List.replicate (a - a) o ++ z :: R)⟩).state
              = (8 : Fin 13) :=
            scan8_state _ _ z _ (rep_ne t_o a) (by decide : z ≠ t) j (by
              simp [List.length_replicate]; omega)
          rw [hs]
          exact ⟨by decide, by decide⟩
        · rcases Nat.lt_or_ge i (2 * a + 8) with g5 | g5
          · have hi' : i = 2 * a + 7 := by omega
            subst hi'
            rw [show 2 * a + 7 = (((a + 3) + 1) + 1) + (a + 2) by omega, e4, cfg_state_mk]
            exact ⟨by decide, by decide⟩
          · rcases Nat.lt_or_ge i (2 * a + 9) with g6 | g6
            · have hi' : i = 2 * a + 8 := by omega
              subst hi'
              rw [show 2 * a + 8 = ((((a + 3) + 1) + 1) + (a + 2)) + 1 by omega, e5,
                cfg_state_mk]
              exact ⟨by decide, by decide⟩
            · have hi' : i = 2 * a + 9 := by omega
              subst hi'
              rw [show 2 * a + 9 = (((((a + 3) + 1) + 1) + (a + 2)) + 1) + 1 by omega, e6,
                cfg_state_mk]
              exact ⟨by decide, by decide⟩

/-- `final_lt`（A 短 B 长 → 拒绝）跑 `2a+9` 步的过程中不停机。 -/
theorem final_lt_state (a b : ℕ) (h : a < b) (L R : List ΓL) (i : ℕ) (hi : i < 2 * a + 9) :
    ((cmpU).run i (cfg3 a a b L R)).state ≠ (11 : Fin 13) ∧
    ((cmpU).run i (cfg3 a a b L R)).state ≠ (12 : Fin 13) := by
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
  have e2 : (cmpU).run ((a + 3) + 1)
      ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++ y :: (List.replicate a o ++ L),
        t, List.replicate (b - a) o ++ z :: R⟩
      = ⟨4, o :: (List.replicate a o ++ L), z,
          List.replicate a o ++ t :: (List.replicate (b - a) o ++ z :: R)⟩ := by
    rw [TM.run_add (m := a + 3) (n := 1), h1, h2]
  have e3 : (cmpU).run (((a + 3) + 1) + 1)
      ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++ y :: (List.replicate a o ++ L),
        t, List.replicate (b - a) o ++ z :: R⟩
      = ⟨8, o :: (List.replicate a o ++ L), z,
          List.replicate a o ++ t :: (List.replicate (b - a) o ++ z :: R)⟩ := by
    rw [TM.run_add (m := (a + 3) + 1) (n := 1), e2, h3]
  have e4 : (cmpU).run ((((a + 3) + 1) + 1) + (a + 2))
      ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++ y :: (List.replicate a o ++ L),
        t, List.replicate (b - a) o ++ z :: R⟩
      = ⟨9, List.replicate a o ++ z :: (o :: (List.replicate a o ++ L)), t,
          List.replicate (b - a) o ++ z :: R⟩ := by
    rw [TM.run_add (m := ((a + 3) + 1) + 1) (n := a + 2), e3, h4]
  have e5 : (cmpU).run (((((a + 3) + 1) + 1) + (a + 2)) + 1)
      ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++ y :: (List.replicate a o ++ L),
        t, List.replicate (b - a) o ++ z :: R⟩
      = ⟨9, o :: (List.replicate a o ++ z :: (o :: (List.replicate a o ++ L))), o,
          List.replicate (b - a - 1) o ++ z :: R⟩ := by
    rw [TM.run_add (m := (((a + 3) + 1) + 1) + (a + 2)) (n := 1), e4, h5]
  rcases Nat.lt_or_ge i (a + 3) with g1 | g1
  · have hs : ((cmpU).run i
        ⟨3, (List.replicate a o ++ z :: List.replicate (a - a) o) ++
          y :: (List.replicate a o ++ L), t, List.replicate (b - a) o ++ z :: R⟩).state
        = (3 : Fin 13) :=
      scan3_state _ _ t _ (mem_no yo yz a (a - a)) ty i (by
        simp [List.length_append, List.length_replicate, List.length_cons]; omega)
    rw [hs]
    exact ⟨by decide, by decide⟩
  · rcases Nat.lt_or_ge i (a + 4) with g2 | g2
    · have hi' : i = a + 3 := by omega
      subst hi'
      rw [h1, cfg_state_mk]
      exact ⟨by decide, by decide⟩
    · rcases Nat.lt_or_ge i (a + 5) with g3 | g3
      · rw [show i = (a + 3) + 1 by omega, e2, cfg_state_mk]
        exact ⟨by decide, by decide⟩
      · rcases Nat.lt_or_ge i (2 * a + 7) with g4 | g4
        · obtain ⟨j, hj⟩ : ∃ j, i = (((a + 3) + 1) + 1) + j := ⟨i - (a + 5), by omega⟩
          subst hj
          rw [TM.run_add (m := ((a + 3) + 1) + 1) (n := j), e3]
          have hs : ((cmpU).run j
              ⟨8, o :: (List.replicate a o ++ L), z,
                List.replicate a o ++ t :: (List.replicate (b - a) o ++ z :: R)⟩).state
              = (8 : Fin 13) :=
            scan8_state _ _ z _ (rep_ne t_o a) (by decide : z ≠ t) j (by
              simp [List.length_replicate]; omega)
          rw [hs]
          exact ⟨by decide, by decide⟩
        · rcases Nat.lt_or_ge i (2 * a + 8) with g5 | g5
          · have hi' : i = 2 * a + 7 := by omega
            subst hi'
            rw [show 2 * a + 7 = (((a + 3) + 1) + 1) + (a + 2) by omega, e4, cfg_state_mk]
            exact ⟨by decide, by decide⟩
          · have hi' : i = 2 * a + 8 := by omega
            subst hi'
            rw [show 2 * a + 8 = ((((a + 3) + 1) + 1) + (a + 2)) + 1 by omega, e5,
              cfg_state_mk]
            exact ⟨by decide, by decide⟩

/-- `final_gt`（B 短 A 长 → 拒绝）跑 `3a+12` 步的过程中不停机。 -/
theorem final_gt_state (a b : ℕ) (h : b < a) (L R : List ΓL) (i : ℕ) (hi : i < 3 * a + 12) :
    ((cmpU).run i (cfg3 b a b L R)).state ≠ (11 : Fin 13) ∧
    ((cmpU).run i (cfg3 b a b L R)).state ≠ (12 : Fin 13) := by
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
  have e2 : (cmpU).run ((a + 3) + 1)
      ⟨3, (List.replicate b o ++ z :: List.replicate (a - b) o) ++ y :: (List.replicate b o ++ L),
        t, List.replicate (b - b) o ++ z :: R⟩
      = ⟨4, o :: (List.replicate b o ++ L), o,
          (List.replicate (a - b - 1) o ++ z :: List.replicate b o) ++ t ::
            (List.replicate (b - b) o ++ z :: R)⟩ := by
    rw [TM.run_add (m := a + 3) (n := 1), h1, h2]
  have e3 : (cmpU).run (((a + 3) + 1) + 1)
      ⟨3, (List.replicate b o ++ z :: List.replicate (a - b) o) ++ y :: (List.replicate b o ++ L),
        t, List.replicate (b - b) o ++ z :: R⟩
      = ⟨5, o :: (List.replicate b o ++ L), y,
          (List.replicate (a - b - 1) o ++ z :: List.replicate b o) ++ t ::
            (List.replicate (b - b) o ++ z :: R)⟩ := by
    rw [TM.run_add (m := (a + 3) + 1) (n := 1), e2, h3]
  have e4 : (cmpU).run ((((a + 3) + 1) + 1) + (a + 2))
      ⟨3, (List.replicate b o ++ z :: List.replicate (a - b) o) ++ y :: (List.replicate b o ++ L),
        t, List.replicate (b - b) o ++ z :: R⟩
      = ⟨6, (List.replicate b o ++ z :: List.replicate (a - b - 1) o) ++
          y :: (o :: (List.replicate b o ++ L)), t, List.replicate (b - b) o ++ z :: R⟩ := by
    rw [TM.run_add (m := ((a + 3) + 1) + 1) (n := a + 2), e3, h4]
  have e5 : (cmpU).run (((((a + 3) + 1) + 1) + (a + 2)) + 1)
      ⟨3, (List.replicate b o ++ z :: List.replicate (a - b) o) ++ y :: (List.replicate b o ++ L),
        t, List.replicate (b - b) o ++ z :: R⟩
      = ⟨6, o :: ((List.replicate b o ++ z :: List.replicate (a - b - 1) o) ++
          y :: (o :: (List.replicate b o ++ L))), z, R⟩ := by
    rw [TM.run_add (m := (((a + 3) + 1) + 1) + (a + 2)) (n := 1), e4, h5]
  have e6 : (cmpU).run ((((((a + 3) + 1) + 1) + (a + 2)) + 1) + 1)
      ⟨3, (List.replicate b o ++ z :: List.replicate (a - b) o) ++ y :: (List.replicate b o ++ L),
        t, List.replicate (b - b) o ++ z :: R⟩
      = ⟨7, (List.replicate (b + 1) o ++ z :: List.replicate (a - b - 1) o) ++
          y :: (o :: (List.replicate b o ++ L)), z, R⟩ := by
    rw [TM.run_add (m := ((((a + 3) + 1) + 1) + (a + 2)) + 1) (n := 1), e5, h6]
  rcases Nat.lt_or_ge i (a + 3) with g1 | g1
  · have hs : ((cmpU).run i
        ⟨3, (List.replicate b o ++ z :: List.replicate (a - b) o) ++
          y :: (List.replicate b o ++ L), t, List.replicate (b - b) o ++ z :: R⟩).state
        = (3 : Fin 13) :=
      scan3_state _ _ t _ (mem_no yo yz b (a - b)) ty i (by
        simp [List.length_append, List.length_replicate, List.length_cons]; omega)
    rw [hs]
    exact ⟨by decide, by decide⟩
  · rcases Nat.lt_or_ge i (a + 4) with g2 | g2
    · have hi' : i = a + 3 := by omega
      subst hi'
      rw [h1, cfg_state_mk]
      exact ⟨by decide, by decide⟩
    · rcases Nat.lt_or_ge i (a + 5) with g3 | g3
      · rw [show i = (a + 3) + 1 by omega, e2, cfg_state_mk]
        exact ⟨by decide, by decide⟩
      · rcases Nat.lt_or_ge i (2 * a + 7) with g4 | g4
        · obtain ⟨j, hj⟩ : ∃ j, i = (((a + 3) + 1) + 1) + j := ⟨i - (a + 5), by omega⟩
          subst hj
          rw [TM.run_add (m := ((a + 3) + 1) + 1) (n := j), e3]
          have hs : ((cmpU).run j
              ⟨5, o :: (List.replicate b o ++ L), y,
                (List.replicate (a - b - 1) o ++ z :: List.replicate b o) ++ t ::
                  (List.replicate (b - b) o ++ z :: R)⟩).state = (5 : Fin 13) :=
            scan5_state _ _ y _ (mem_no t_o tz (a - b - 1) b) yt j (by
              simp [List.length_append, List.length_replicate, List.length_cons]; omega)
          rw [hs]
          exact ⟨by decide, by decide⟩
        · rcases Nat.lt_or_ge i (2 * a + 8) with g5 | g5
          · have hi' : i = 2 * a + 7 := by omega
            subst hi'
            rw [show 2 * a + 7 = (((a + 3) + 1) + 1) + (a + 2) by omega, e4, cfg_state_mk]
            exact ⟨by decide, by decide⟩
          · rcases Nat.lt_or_ge i (2 * a + 9) with g6 | g6
            · have hi' : i = 2 * a + 8 := by omega
              subst hi'
              rw [show 2 * a + 8 = ((((a + 3) + 1) + 1) + (a + 2)) + 1 by omega, e5,
                cfg_state_mk]
              exact ⟨by decide, by decide⟩
            · -- 最后一个阶段：`scan7` 走 `a+3` 步（前 `a+2` 步状态 7）
              have hi' : 2 * a + 9 ≤ i := by omega
              obtain ⟨j, hj⟩ : ∃ j, i = ((((((a + 3) + 1) + 1) + (a + 2)) + 1) + 1) + j :=
                ⟨i - (2 * a + 9), by omega⟩
              subst hj
              rw [TM.run_add (m := (((((a + 3) + 1) + 1) + (a + 2)) + 1) + 1) (n := j), e6]
              have hs : ((cmpU).run j
                  ⟨7, (List.replicate (b + 1) o ++ z :: List.replicate (a - b - 1) o) ++
                    y :: (o :: (List.replicate b o ++ L)), z, R⟩).state = (7 : Fin 13) :=
                scan7_state _ _ z _ (mem_no yo yz (b + 1) (a - b - 1))
                  (by decide : z ≠ y) j (by
                    simp [List.length_append, List.length_replicate, List.length_cons]; omega)
              rw [hs]
              exact ⟨by decide, by decide⟩


/-! ## 6. 主引理：`cmpU` 的全程前缀安全 -/

/-- **相等情形**：从 `⟨0, L, o, o^a z o (o^a z R)⟩` 出发，前
`(a+4) + (a*(2a+9) + (2a+10))` 步不停机 —— 这个步数正是 `cmpU_eq` 给出的那个 `N`。 -/
theorem cmpU_safe_eq (a : ℕ) (L R : List ΓL) (i : ℕ)
    (hi : i < (a + 4) + (a * (2 * a + 9) + (2 * a + 10))) :
    ((cmpU).run i
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate a o ++ z :: R)⟩).state
      ≠ (11 : Fin 13) ∧
    ((cmpU).run i
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate a o ++ z :: R)⟩).state
      ≠ (12 : Fin 13) := by
  rcases Nat.lt_or_ge i (a + 4) with g1 | g1
  · exact prologue_state a a L R i g1
  · obtain ⟨j, hj⟩ : ∃ j, i = (a + 4) + j := ⟨i - (a + 4), by omega⟩
    subst hj
    rw [TM.run_add (m := a + 4) (n := j), prologue a a L R]
    rcases Nat.lt_or_ge j (a * (2 * a + 9)) with g2 | g2
    · exact rounds_state a a L R a le_rfl le_rfl j g2
    · obtain ⟨m, hm⟩ : ∃ m, j = a * (2 * a + 9) + m := ⟨j - a * (2 * a + 9), by omega⟩
      subst hm
      rw [TM.run_add (m := a * (2 * a + 9)) (n := m), rounds a a a L R le_rfl le_rfl]
      exact final_eq_state a L R m (by omega)

/-- **A 短 B 长**：从同一入口出发，前 `(a+4) + (a*(2a+9) + (2a+9))` 步不停机
（= `cmpU_ne_lt` 给出的那个 `N`）。 -/
theorem cmpU_safe_lt (a b : ℕ) (h : a < b) (L R : List ΓL) (i : ℕ)
    (hi : i < (a + 4) + (a * (2 * a + 9) + (2 * a + 9))) :
    ((cmpU).run i
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩).state
      ≠ (11 : Fin 13) ∧
    ((cmpU).run i
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩).state
      ≠ (12 : Fin 13) := by
  rcases Nat.lt_or_ge i (a + 4) with g1 | g1
  · exact prologue_state a b L R i g1
  · obtain ⟨j, hj⟩ : ∃ j, i = (a + 4) + j := ⟨i - (a + 4), by omega⟩
    subst hj
    rw [TM.run_add (m := a + 4) (n := j), prologue a b L R]
    rcases Nat.lt_or_ge j (a * (2 * a + 9)) with g2 | g2
    · exact rounds_state a b L R a le_rfl (by omega) j g2
    · obtain ⟨m, hm⟩ : ∃ m, j = a * (2 * a + 9) + m := ⟨j - a * (2 * a + 9), by omega⟩
      subst hm
      rw [TM.run_add (m := a * (2 * a + 9)) (n := m), rounds a a b L R le_rfl (by omega)]
      exact final_lt_state a b h L R m (by omega)

/-- **B 短 A 长**：从同一入口出发，前 `(a+4) + (b*(2a+9) + (3a+12))` 步不停机
（= `cmpU_ne_gt` 给出的那个 `N`）。 -/
theorem cmpU_safe_gt (a b : ℕ) (h : b < a) (L R : List ΓL) (i : ℕ)
    (hi : i < (a + 4) + (b * (2 * a + 9) + (3 * a + 12))) :
    ((cmpU).run i
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩).state
      ≠ (11 : Fin 13) ∧
    ((cmpU).run i
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩).state
      ≠ (12 : Fin 13) := by
  rcases Nat.lt_or_ge i (a + 4) with g1 | g1
  · exact prologue_state a b L R i g1
  · obtain ⟨j, hj⟩ : ∃ j, i = (a + 4) + j := ⟨i - (a + 4), by omega⟩
    subst hj
    rw [TM.run_add (m := a + 4) (n := j), prologue a b L R]
    rcases Nat.lt_or_ge j (b * (2 * a + 9)) with g2 | g2
    · exact rounds_state a b L R b (by omega) le_rfl j g2
    · obtain ⟨m, hm⟩ : ∃ m, j = b * (2 * a + 9) + m := ⟨j - b * (2 * a + 9), by omega⟩
      subst hm
      rw [TM.run_add (m := b * (2 * a + 9)) (n := m), rounds b a b L R (by omega) le_rfl]
      exact final_gt_state a b h L R m (by omega)

/-- **不等就一路不停机**：`a ≠ b` 时存在 `N ≤ 12(a+b+2)² + 20`（与 `cmpU_ne` 同一个界），
前 `N` 步状态既不是接受态 `11` 也不是拒绝态 `12`。 -/
theorem cmpU_safe_ne (a b : ℕ) (h : a ≠ b) (L R : List ΓL) :
    ∃ N, N ≤ 12 * (a + b + 2) * (a + b + 2) + 20 ∧
      ∀ i < N,
        ((cmpU).run i
          ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩).state
          ≠ (11 : Fin 13) ∧
        ((cmpU).run i
          ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩).state
          ≠ (12 : Fin 13) := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact ⟨_, by nlinarith, fun i hi => cmpU_safe_lt a b h' L R i hi⟩
  · exact ⟨_, by nlinarith, fun i hi => cmpU_safe_gt a b h' L R i hi⟩

end CmpSafe
end PvsNP

#print axioms PvsNP.CmpSafe.scan1_state
#print axioms PvsNP.CmpSafe.scan3_state
#print axioms PvsNP.CmpSafe.scan5_state
#print axioms PvsNP.CmpSafe.scan7_state
#print axioms PvsNP.CmpSafe.scan8_state
#print axioms PvsNP.CmpSafe.prologue_state
#print axioms PvsNP.CmpSafe.round_state
#print axioms PvsNP.CmpSafe.rounds_state
#print axioms PvsNP.CmpSafe.final_eq_state
#print axioms PvsNP.CmpSafe.final_lt_state
#print axioms PvsNP.CmpSafe.final_gt_state
#print axioms PvsNP.CmpSafe.cmpU_safe_eq
#print axioms PvsNP.CmpSafe.cmpU_safe_lt
#print axioms PvsNP.CmpSafe.cmpU_safe_gt
#print axioms PvsNP.CmpSafe.cmpU_safe_ne
