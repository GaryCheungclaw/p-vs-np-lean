import PvsNP.RoundFinal
import PvsNP.BackSegGt
import PvsNP.Embed

/-!
# T3 · 8c 收尾：整回合单机 `roundOne`

`roundOne k = branch (cmpU) (hitPath) (missOf A k)`，`missOf A k = A ▸ search5 k`
（`A` = `backSeg`（`cmpU` 判 `a < b` 的拒绝落点）或 `backSegGt`（`b < a` 的落点））。

三条零假设主定理：
* `roundOne_run_hit`：`cmpU_eq` 落点 → 接受 → `stepRight ▸ skipZ 1`，落在 `g'` 段第一个 `o`；
* `roundOne_run_miss` / `roundOne_run_miss_gt`：`cmpU_ne_lt` / `cmpU_ne_gt` 拒绝落点
  → 适配器 → `search5 k`，回到下一项的循环不变式；
* `roundOne_run_end`：表尾哨兵 `s` → 整回合进拒绝态。

状态类型是显式的嵌套和 `Fin 13 ⊕ ((Fin 3 ⊕ ℕ) ⊕ (Fin 3 ⊕ ((Fin 4 ⊕ Fin 3) ⊕ ℕ) ⊕ Fin 3))`
（`skipZ k` 本身的状态类型是 `ℕ`，所以没有把它压成单个 `Fin K`；见文件末注）。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace RoundOne

open PvsNP Lookup CmpUnary CmpSafe Search5Run BackSeg BackSegGt SkipK RoundBranch RoundFinal

set_option maxHeartbeats 8000000

/-! ## 0. 类型别名与机器 -/

/-- `search5 k` 的状态类型。 -/
abbrev Nest : Type := ((Fin 4 ⊕ Fin 3) ⊕ ℕ) ⊕ Fin 3

/-- 整回合的状态类型（`branch` 的三槽位）。 -/
abbrev RoundState : Type := Fin 13 ⊕ ((Fin 3 ⊕ ℕ) ⊕ (Fin 3 ⊕ Nest))

instance : DecidableEq Nest := by unfold Nest; infer_instance
instance : DecidableEq RoundState := by unfold RoundState; infer_instance

/-- 不等分支：适配器 `A`（`Fin 3`）▸ `search5 k`。 -/
def missOf (A : TM (Fin 3) ΓL) (k : ℕ) : TM (Fin 3 ⊕ Nest) ΓL :=
  A.seq (Search5Run.search5 k)

/-- 整回合（`a < b` 的拒绝路径用 `backSeg`）。 -/
def roundOneLt (k : ℕ) : TM RoundState ΓL :=
  (CmpUnary.cmpU).branch RoundBranch.hitPath (missOf BackSeg.backSeg k)

/-- 整回合（`b < a` 的拒绝路径用 `backSegGt`）。 -/
def roundOneGt (k : ℕ) : TM RoundState ΓL :=
  (CmpUnary.cmpU).branch RoundBranch.hitPath (missOf BackSegGt.backSegGt k)

/-! ## 1. `cmpU` 两条拒绝路径的显式步数版 -/

/-- **`a < b` 的显式 `run`**：步数 `(a+4) + (a*(2a+9) + (2a+9))`。 -/
theorem cmpU_ne_lt_explicit (a b : ℕ) (h : a < b) (L R : List ΓL) :
    (cmpU).run ((a + 4) + (a * (2 * a + 9) + (2 * a + 9)))
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩
      = ⟨12, List.replicate (a + 1) o ++ z :: (List.replicate (a + 1) o ++ L), o,
          List.replicate (b - a - 1) o ++ z :: R⟩ := by
  rw [TM.run_add, prologue a b L R, TM.run_add, rounds a a b L R (by omega) (by omega),
    final_lt a b h L R]

/-- **`b < a` 的显式 `run`**：步数 `(a+4) + (b*(2a+9) + (3a+12))`。 -/
theorem cmpU_ne_gt_explicit (a b : ℕ) (h : b < a) (L R : List ΓL) :
    (cmpU).run ((a + 4) + (b * (2 * a + 9) + (3 * a + 12)))
      ⟨0, L, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z :: R)⟩
      = ⟨12, List.replicate (b + 1) o ++ L, o,
          (List.replicate (a - b - 1) o ++ z :: List.replicate (b + 1) o) ++ z :: R⟩ := by
  rw [TM.run_add, prologue a b L R, TM.run_add, rounds b a b L R (by omega) le_rfl,
    final_gt a b h L R]

/-! ## 2. 不等分支：`missOf` 的一次交接 + 与 `branch` 拼 -/

/-- **`missOf A k` 的一次交接**：适配器 `A` 跑 `t` 步接受，`search5 k` 再跑 `s` 步；
拿到落点 + 全程不停机。 -/
theorem missOf_round {A : TM (Fin 3) ΓL} (k : ℕ) (hbl : A.blank = (Search5Run.search5 k).blank)
    (l : List ΓL) (a : ΓL) (r : List ΓL) (t : ℕ) (cA' : Cfg (Fin 3) ΓL)
    (hrun : A.run t ⟨A.start, l, a, r⟩ = cA')
    (hsafe : ∀ i < t, (A.run i ⟨A.start, l, a, r⟩).state ≠ A.accept ∧
      (A.run i ⟨A.start, l, a, r⟩).state ≠ A.reject)
    (hacc : cA'.state = A.accept)
    (s : ℕ) (cS : Cfg Nest ΓL)
    (hrunS : (Search5Run.search5 k).run s
      ⟨(Search5Run.search5 k).start, cA'.left, cA'.head, cA'.right⟩ = cS)
    (hsafeS : ∀ i < s, ((Search5Run.search5 k).run i
      ⟨(Search5Run.search5 k).start, cA'.left, cA'.head, cA'.right⟩).state
        ≠ (Search5Run.search5 k).accept ∧
      ((Search5Run.search5 k).run i
      ⟨(Search5Run.search5 k).start, cA'.left, cA'.head, cA'.right⟩).state
        ≠ (Search5Run.search5 k).reject) :
    ((missOf A k).run (t + 1 + s) ⟨Sum.inl A.start, l, a, r⟩
        = ⟨Sum.inr cS.state, cS.left, cS.head, cS.right⟩)
    ∧ ∀ i < t + 1 + s,
        ((missOf A k).run i ⟨Sum.inl A.start, l, a, r⟩).state ≠ (missOf A k).accept
        ∧ ((missOf A k).run i ⟨Sum.inl A.start, l, a, r⟩).state ≠ (missOf A k).reject :=
  seq_round A (Search5Run.search5 k) hbl ⟨A.start, l, a, r⟩ t cA' hrun hsafe hacc s cS hrunS hsafeS

/-- **整回合的不等路径**：`cmpU` 跑 `N` 步拒绝（落点 `c'`），`missOf A k` 接着跑完。 -/
theorem branch_miss_run {A : TM (Fin 3) ΓL} (k : ℕ)
    (hbl : A.blank = (Search5Run.search5 k).blank)
    (hblC : CmpUnary.cmpU.blank = A.blank)
    (c : Cfg (Fin 13) ΓL) (N : ℕ) (c' : Cfg (Fin 13) ΓL)
    (hrun : (CmpUnary.cmpU).run N c = c')
    (hM : ∀ i < N, ((CmpUnary.cmpU).run i c).state ≠ CmpUnary.cmpU.accept ∧
      ((CmpUnary.cmpU).run i c).state ≠ CmpUnary.cmpU.reject)
    (hrej : c'.state = CmpUnary.cmpU.reject)
    (t : ℕ) (cA' : Cfg (Fin 3) ΓL)
    (hrunA : A.run t ⟨A.start, c'.left, c'.head, c'.right⟩ = cA')
    (hsafeA : ∀ i < t, (A.run i ⟨A.start, c'.left, c'.head, c'.right⟩).state ≠ A.accept ∧
      (A.run i ⟨A.start, c'.left, c'.head, c'.right⟩).state ≠ A.reject)
    (haccA : cA'.state = A.accept)
    (s : ℕ) (cS : Cfg Nest ΓL)
    (hrunS : (Search5Run.search5 k).run s
      ⟨(Search5Run.search5 k).start, cA'.left, cA'.head, cA'.right⟩ = cS)
    (hsafeS : ∀ i < s, ((Search5Run.search5 k).run i
      ⟨(Search5Run.search5 k).start, cA'.left, cA'.head, cA'.right⟩).state
        ≠ (Search5Run.search5 k).accept ∧
      ((Search5Run.search5 k).run i
      ⟨(Search5Run.search5 k).start, cA'.left, cA'.head, cA'.right⟩).state
        ≠ (Search5Run.search5 k).reject) :
    ((CmpUnary.cmpU).branch RoundBranch.hitPath (missOf A k)).run (N + 1 + (t + 1 + s))
      ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr cS.state)), cS.left, cS.head, cS.right⟩ := by
  have hne : CmpUnary.cmpU.accept ≠ CmpUnary.cmpU.reject := by decide
  have hround := missOf_round (A := A) k hbl c'.left c'.head c'.right t cA' hrunA hsafeA haccA
    s cS hrunS hsafeS
  have hbr := TM.branch_run_no_from' (M := CmpUnary.cmpU) (Nok := RoundBranch.hitPath)
    (Nno := missOf A k) hne hblC c c' hrun hM hrej (t + 1 + s) hround.2
  refine hbr.trans ?_
  have hround' : (missOf A k).run (t + 1 + s)
      ⟨(missOf A k).start, c'.left, c'.head, c'.right⟩
      = ⟨Sum.inr cS.state, cS.left, cS.head, cS.right⟩ := hround.1
  rw [hround']

/-! ## 3. 命中 -/

/-- **命中**：`roundOneLt k` 从比较入口出发，`cmpU` 判等（`γ+4 + γ(2γ+9) + 2γ+10` 步）
→ 交接 → `stepRight ▸ skipZ 1`（`1 + (1 + (q1+2))` 步），落在 `seg3`（`g'`）段第一个 `o` 上。 -/
theorem roundOne_run_hit (k γ q1 : ℕ) (L Rest : List ΓL) :
    (roundOneLt k).run
        (((γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 10))) + 1 + (1 + 1 + (q1 + 2)))
      ⟨Sum.inl (0 : Fin 13), L, o,
        List.replicate γ o ++ z :: o :: (List.replicate γ o ++ z ::
          (List.replicate (q1 + 1) o ++ z :: (o :: Rest)))⟩
      = ⟨Sum.inr (Sum.inl (Sum.inr (1 : ℕ))),
          z :: (List.replicate (q1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
            z :: (List.replicate (γ + 1) o ++ L)))), o, Rest⟩ := by
  have hrun := cmpU_eq_explicit γ L (List.replicate (q1 + 1) o ++ z :: (o :: Rest))
  have hM := fun i hi => cmpU_safe_eq γ L (List.replicate (q1 + 1) o ++ z :: (o :: Rest)) i hi
  have hbr := TM.branch_run_ok_from' (M := CmpUnary.cmpU) (Nok := RoundBranch.hitPath)
    (Nno := missOf BackSeg.backSeg k) rfl _ _ hrun hM rfl (1 + 1 + (q1 + 2))
    (fun i hi => by
      simpa only [RoundBranch.hitPath_start, RoundBranch.hitPath_accept,
        RoundBranch.hitPath_reject] using RoundBranch.hitPath_safe γ q1 L Rest i hi)
  refine hbr.trans ?_
  rw [RoundBranch.hitPath_start, RoundBranch.hitPath_run]

/-! ## 4. 不等（`a < b`）：`backSeg ▸ search5 k` -/

/-- **不等（`a < b`）**：`cmpU_ne_lt` 的拒绝落点 → `backSeg`（`γ+3` 步）→ `search5 k`
→ 下一项的循环不变式（停在下一项 `seg0` 第一个 `o` 上，且状态是整回合的接受态）。 -/
theorem roundOne_run_miss (k b0 γ G : ℕ) (h : γ < b0) (t : List ℕ)
    (hglen : (b0 :: t).length = k) (L0 R : List ΓL) :
    (roundOneLt k).run
        (((γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 9))) + 1 +
          ((γ + 3) + 1 + (((γ + 1) + 3) + 1 + (((γ + 1) + 1) + 2) + 1 +
            ((b0 :: t).sum + 2 * k) + 1 + (G + 2))))
      ⟨Sum.inl (0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (1 : Fin 3)))),
          List.replicate (G + 1) w ++
            ((groups (b0 :: t)).reverse ++ List.replicate (γ + 3) w ++ L0), o, R⟩ := by
  have hcmp := cmpU_ne_lt_explicit γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: R)))
  have hMcmp := fun i hi => cmpU_safe_lt γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: R))) i hi
  have hbs := BackSeg.backSeg_to_search5 γ b0 h L0 R t G
  have hsafe := fun i hi => BackSeg.backSeg_safe γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: R))) i (by omega)
  have hS5 := Search5Run.search5_run_miss b0 t k hglen (γ + 1) G L0 R z (Or.inr rfl)
  exact branch_miss_run (A := BackSeg.backSeg) k rfl rfl
    ⟨(0 : Fin 13), w :: L0, o,
      List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
        (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩
    _ _ hcmp hMcmp rfl (γ + 3) _ hbs hsafe rfl _ _ hS5.1 hS5.2

/-! ## 5. 不等（`b < a`）：`backSegGt ▸ search5 k` -/

/-- **不等（`b < a`）**：`cmpU_ne_gt` 的拒绝落点 → `backSegGt`（`a-b+1` 步）→ `search5 k`
→ 下一项的循环不变式。 -/
theorem roundOne_run_miss_gt (k a b G : ℕ) (h : b < a) (t : List ℕ)
    (hglen : (b :: t).length = k) (L0 R : List ΓL) :
    (roundOneGt k).run
        (((a + 4) + (b * (2 * a + 9) + (3 * a + 12))) + 1 +
          ((a - b + 1) + 1 + (((a + 1) + 3) + 1 + (((a + 1) + 1) + 2) + 1 +
            ((b :: t).sum + 2 * k) + 1 + (G + 2))))
      ⟨Sum.inl (0 : Fin 13), w :: L0, o,
        List.replicate a o ++ z :: o :: (List.replicate b o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (1 : Fin 3)))),
          List.replicate (G + 1) w ++
            ((groups (b :: t)).reverse ++ List.replicate (a + 3) w ++ L0), o, R⟩ := by
  have hcmp0 := cmpU_ne_gt_explicit a b h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: R)))
  have hcmp : (CmpUnary.cmpU).run ((a + 4) + (b * (2 * a + 9) + (3 * a + 12)))
      ⟨0, w :: L0, o, List.replicate a o ++ z :: o :: (List.replicate b o ++ z ::
        (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩
      = ⟨12, List.replicate (b + 1) o ++ (w :: L0), o,
          List.replicate (a - b - 1) o ++ z ::
            (List.replicate (b + 1) o ++ z ::
              (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩ := by
    rw [hcmp0]
    simp only [List.append_assoc, List.cons_append]
  have hMcmp := fun i hi => cmpU_safe_gt a b h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: R))) i hi
  have hbs := BackSegGt.backSegGt_to_search5 a b h L0 R t G
  have hsafe := fun i hi => BackSegGt.backSegGt_safe a b h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: R))) i (by omega)
  have hS5 := Search5Run.search5_run_miss b t k hglen (a + 1) G L0 R z (Or.inr rfl)
  exact branch_miss_run (A := BackSegGt.backSegGt) k rfl rfl
    ⟨(0 : Fin 13), w :: L0, o,
      List.replicate a o ++ z :: o :: (List.replicate b o ++ z ::
        (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩
    _ _ hcmp hMcmp rfl (a - b + 1) _ hbs hsafe rfl _ _ hS5.1 hS5.2

/-! ## 6. 表尾：哨兵 `s` → 拒绝态 -/

/-- `search5 k` 走到表尾哨兵 `s` 时前 `steps` 步不停机（与 `search5_run_end` 配套）。 -/
theorem search5_end_safe (a : ℕ) (t : List ℕ) (k : ℕ) (hglen : (a :: t).length = k)
    (n G : ℕ) (L0 R : List ΓL) (c : ΓL) (hc : c = o ∨ c = z) :
    ∀ i < ((n + 3) + 1 + ((n + 1) + 2) + 1 + ((a :: t).sum + 2 * k) + 1 + (G + 2)),
      ((Search5Run.search5 k).run i
        ⟨Sum.inl (Sum.inl (Sum.inl (2 : Fin 4))),
          c :: (List.replicate n o ++ (w :: L0)), o,
          (groups (a :: t)).tail ++ w :: (List.replicate G w ++ s :: R)⟩).state
          ≠ (Search5Run.search5 k).accept
      ∧ ((Search5Run.search5 k).run i
        ⟨Sum.inl (Sum.inl (Sum.inl (2 : Fin 4))),
          c :: (List.replicate n o ++ (w :: L0)), o,
          (groups (a :: t)).tail ++ w :: (List.replicate G w ++ s :: R)⟩).state
          ≠ (Search5Run.search5 k).reject := by
  have hB := Search5Run.search5_to_gap a t k hglen n G L0 R c s hc
  have htg := Lookup5.toGap_run_s G ((groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0) R
  exact (seq_round (Search5Run.search5pre k) Lookup5.toGap rfl
    ⟨Sum.inl (Sum.inl (2 : Fin 4)),
      c :: (List.replicate n o ++ (w :: L0)), o,
      (groups (a :: t)).tail ++ w :: (List.replicate G w ++ s :: R)⟩
    ((n + 3) + 1 + ((n + 1) + 2) + 1 + ((a :: t).sum + 2 * k))
    ⟨Sum.inr k,
      (groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0, w,
      List.replicate G w ++ s :: R⟩ hB.1 hB.2 rfl (G + 2)
    ⟨2, List.replicate (G + 1) w ++
      ((groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0), s, R⟩ htg
    (fun i hi => Search5Run.tg_safe G
      ((groups (a :: t)).reverse ++ List.replicate (n + 2) w ++ L0) R s i hi)).2

/-- **表尾兜底**：`search5 k` 最后一跳落到表尾哨兵 `s`，整回合进**拒绝态**。 -/
theorem roundOne_run_end (k b0 γ G : ℕ) (h : γ < b0) (t : List ℕ)
    (hglen : (b0 :: t).length = k) (L0 R : List ΓL) :
    (roundOneLt k).run
        (((γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 9))) + 1 +
          ((γ + 3) + 1 + (((γ + 1) + 3) + 1 + (((γ + 1) + 1) + 2) + 1 +
            ((b0 :: t).sum + 2 * k) + 1 + (G + 2))))
      ⟨Sum.inl (0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ s :: R))))⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (2 : Fin 3)))),
          List.replicate (G + 1) w ++
            ((groups (b0 :: t)).reverse ++ List.replicate (γ + 3) w ++ L0), s, R⟩ := by
  have hcmp := cmpU_ne_lt_explicit γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ s :: R)))
  have hMcmp := fun i hi => cmpU_safe_lt γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ s :: R))) i hi
  have hbsrun : BackSeg.backSeg.run (γ + 3)
      ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
        List.replicate (b0 - γ - 1) o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ s :: R)))⟩
      = ⟨1, z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
          (groups (b0 :: t)).tail ++ w :: (List.replicate G w ++ s :: R)⟩ := by
    rw [BackSeg.backSeg_run γ b0 h (w :: L0)
      (groups t ++ (w :: (List.replicate G w ++ s :: R)))]
    rw [← Search5Run.groups_tail_cons b0 t (w :: (List.replicate G w ++ s :: R))]
  have hsafe := fun i hi => BackSeg.backSeg_safe γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ s :: R))) i (by omega)
  exact branch_miss_run (A := BackSeg.backSeg) k rfl rfl
    ⟨(0 : Fin 13), w :: L0, o,
      List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
        (groups t ++ (w :: (List.replicate G w ++ s :: R))))⟩
    _ _ hcmp hMcmp rfl (γ + 3) _ hbsrun hsafe rfl _ _
    (Search5Run.search5_run_end b0 t k hglen (γ + 1) G L0 R z (Or.inr rfl))
    (search5_end_safe b0 t k hglen (γ + 1) G L0 R z (Or.inr rfl))

/-- 表尾时整回合的状态确实是**拒绝态**。 -/
theorem roundOne_run_end_reject (k b0 γ G : ℕ) (h : γ < b0) (t : List ℕ)
    (hglen : (b0 :: t).length = k) (L0 R : List ΓL) :
    ((roundOneLt k).run
        (((γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 9))) + 1 +
          ((γ + 3) + 1 + (((γ + 1) + 3) + 1 + (((γ + 1) + 1) + 2) + 1 +
            ((b0 :: t).sum + 2 * k) + 1 + (G + 2))))
      ⟨Sum.inl (0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ s :: R))))⟩).state
      = (roundOneLt k).reject := by
  rw [roundOne_run_end k b0 γ G h t hglen L0 R]
  rfl

/-! ## 7. 验算（`k = 4`、缝 `G = 2`、`γ = 0`、第二段 `b0 = 1`、后三段 `[1,1,1]`） -/

/-- 具体跑一遍不等路径（`a < b`）：回到循环不变式。 -/
example :
    (roundOneLt 4).run
        (((0 + 4) + (0 * (2 * 0 + 9) + (2 * 0 + 9))) + 1 +
          ((0 + 3) + 1 + (((0 + 1) + 3) + 1 + (((0 + 1) + 1) + 2) + 1 +
            (([1, 1, 1, 1].sum) + 2 * 4) + 1 + (2 + 2))))
      ⟨Sum.inl (0 : Fin 13), w :: [], o,
        List.replicate 0 o ++ z :: o :: (List.replicate 1 o ++ z ::
          (groups [1, 1, 1] ++ (w :: (List.replicate 2 w ++ o :: []))))⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (1 : Fin 3)))),
          List.replicate 3 w ++
            ((groups [1, 1, 1, 1]).reverse ++ List.replicate 3 w ++ List.nil), o, []⟩ := by
  exact roundOne_run_miss 4 1 0 2 (by omega) [1, 1, 1] rfl [] []

end RoundOne
end PvsNP

#print axioms PvsNP.RoundOne.cmpU_ne_lt_explicit
#print axioms PvsNP.RoundOne.cmpU_ne_gt_explicit
#print axioms PvsNP.RoundOne.missOf_round
#print axioms PvsNP.RoundOne.branch_miss_run
#print axioms PvsNP.RoundOne.roundOne_run_hit
#print axioms PvsNP.RoundOne.roundOne_run_miss
#print axioms PvsNP.RoundOne.roundOne_run_miss_gt
#print axioms PvsNP.RoundOne.search5_end_safe
#print axioms PvsNP.RoundOne.roundOne_run_end
#print axioms PvsNP.RoundOne.roundOne_run_end_reject
