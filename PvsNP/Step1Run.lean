import PvsNP.Step1

/-!
# T3 · 缺件 C：单机 `step1` 的整回合 / 整表定理

* `step1Lt_run_miss` —— 一项（`q` 比查询长）跑完，回到**同形**的下一项（状态 = `start`）；
* `step1Lt_run_hit` —— `q` 相等，停在 `q'` 段第一个 `o`（下游读 `q'/g'/dir` 的入口）；
* `step1Lt_miss_not_halted` —— 整个 miss 回合不碰接受/拒绝态；
* `step1Lt_loop` —— 连吃 `k` 项（总步数 = 每项 `costLt` 之和）；
* `step1Lt_run_end` / `step1Lt_scan_none` —— 表尾哨兵 → 拒绝（「没有」）；
* `step1LtFin` —— 同一台机重编号到 `Fin 31`，两条主定理原样搬过去。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace Step1Run

open PvsNP Lookup Lookup5 SkipK SkipFin CmpUnary CmpSafe BackSeg BackSegGt RoundBranch Step1
open PvsNP.RoundOne PvsNP.RoundFinal PvsNP.Search5Run
open PvsNP.TM

set_option maxHeartbeats 8000000

/-! ## 0. 步数 -/

/-- 一项（`a < b`）的回合步数。 -/
def costLt (γ G b : ℕ) (t : List ℕ) : ℕ :=
  ((γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 9))) + 1 +
    ((γ + 3) + 1 + (((b :: t).sum + 8) + 1 + (G + 2))) + 1

/-- 命中一回合的步数。 -/
def costHit (γ q1 : ℕ) : ℕ :=
  ((γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 10))) + 1 + (1 + 1 + (q1 + 2))

/-- 表尾一项（撞哨兵进拒绝）的步数。 -/
def costEnd (γ b : ℕ) (t : List ℕ) : ℕ :=
  ((γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 9))) + 1 +
    ((γ + 3) + 1 + (((b :: t).sum + 8) + 1 + 1))

/-! ## 1. 不等（`a < b`）一整回合 -/

/-- **一项跑完、回到同形的下一项**（`γ < b`）：状态回到 `start`，头站在下一项副本第一个 `o` 上，
左边多了「被吃掉的这一项 + 缝」。 -/
theorem step1Lt_run_miss (γ b0 G : ℕ) (h : γ < b0) (t : List ℕ) (hlen : t.length = 3)
    (rest : List (ℕ × List ℕ)) (L0 R : List ΓL) :
    (step1Lt).run (costLt γ G b0 t)
      ⟨Sum.inl (0 : Fin 13), w :: L0, o, entP G γ ((b0, t) :: rest) R⟩
      = ⟨Sum.inl (0 : Fin 13),
          List.replicate (G + 1) w ++ ((groups (b0 :: t)).reverse ++
            z :: (List.replicate (γ + 1) o ++ (w :: L0))), o, entP G γ rest R⟩ := by
  have hcmp := cmpU_ne_lt_explicit γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R)))
  have hMcmp : ∀ i < (γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 9)),
      ((CmpUnary.cmpU).run i ⟨(0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩).state
        ≠ CmpUnary.cmpU.accept
      ∧ ((CmpUnary.cmpU).run i ⟨(0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩).state
        ≠ CmpUnary.cmpU.reject :=
    fun i hi => cmpU_safe_lt γ b0 h (w :: L0)
      (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))) i hi
  have hadv := advLt_run γ b0 G h t hlen L0 (entP G γ rest R)
  have hadvSafe : ∀ i < (γ + 3) + 1 + (((b0 :: t).sum + 8) + 1 + (G + 2)),
      ((advLt).run i ⟨Sum.inl (0 : Fin 3),
        List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
        List.replicate (b0 - γ - 1) o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R)))⟩).state
        ≠ advLt.accept
      ∧ ((advLt).run i ⟨Sum.inl (0 : Fin 3),
        List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
        List.replicate (b0 - γ - 1) o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R)))⟩).state
        ≠ advLt.reject := by
    intro i hi
    have hh := hadv.2 i hi
    exact ⟨fun hc => hh.1 (by rw [advLt_accept] at hc; exact hc),
      fun hc => hh.2 (by rw [advLt_reject] at hc; exact hc)⟩
  refine bl_run_miss (M := CmpUnary.cmpU) (Nok := hitFin) (Nno := advLt) (loopTo := 0)
    (by decide) rfl (by decide)
    ⟨(0 : Fin 13), w :: L0, o, entP G γ ((b0, t) :: rest) R⟩
    ⟨(12 : Fin 13),
      List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
      List.replicate (b0 - γ - 1) o ++ z ::
        (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R)))⟩
    hcmp hMcmp rfl
    ((γ + 3) + 1 + (((b0 :: t).sum + 8) + 1 + (G + 2)))
    ⟨Sum.inr (Sum.inr (1 : Fin 3)),
      List.replicate (G + 1) w ++
        ((groups (b0 :: t)).reverse ++ z :: (List.replicate (γ + 1) o ++ (w :: L0))), o,
      entP G γ rest R⟩
    hadv.1 hadvSafe rfl

/-- **整个 miss 回合不停机**（`advance_loop` 的副条件）。 -/
theorem step1Lt_miss_not_halted (γ b0 G : ℕ) (h : γ < b0) (t : List ℕ) (hlen : t.length = 3)
    (rest : List (ℕ × List ℕ)) (L0 R : List ΓL) :
    ∀ i < costLt γ G b0 t,
      ((step1Lt).run i
        ⟨Sum.inl (0 : Fin 13), w :: L0, o, entP G γ ((b0, t) :: rest) R⟩).state
          ≠ step1Lt.accept
      ∧ ((step1Lt).run i
        ⟨Sum.inl (0 : Fin 13), w :: L0, o, entP G γ ((b0, t) :: rest) R⟩).state
          ≠ step1Lt.reject := by
  have hcmp := cmpU_ne_lt_explicit γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R)))
  have hMcmp : ∀ i < (γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 9)),
      ((CmpUnary.cmpU).run i ⟨(0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩).state
        ≠ CmpUnary.cmpU.accept
      ∧ ((CmpUnary.cmpU).run i ⟨(0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩).state
        ≠ CmpUnary.cmpU.reject :=
    fun i hi => cmpU_safe_lt γ b0 h (w :: L0)
      (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))) i hi
  have hadv := advLt_run γ b0 G h t hlen L0 (entP G γ rest R)
  exact bl_safe_miss (M := CmpUnary.cmpU) (Nok := hitFin) (Nno := advLt) (loopTo := 0)
    (by decide) rfl (by decide)
    ⟨(0 : Fin 13), w :: L0, o, entP G γ ((b0, t) :: rest) R⟩
    ⟨(12 : Fin 13),
      List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
      List.replicate (b0 - γ - 1) o ++ z ::
        (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R)))⟩
    hcmp hMcmp rfl
    ((γ + 3) + 1 + (((b0 :: t).sum + 8) + 1 + (G + 2)))
    ⟨Sum.inr (Sum.inr (1 : Fin 3)),
      List.replicate (G + 1) w ++
        ((groups (b0 :: t)).reverse ++ z :: (List.replicate (γ + 1) o ++ (w :: L0))), o,
      entP G γ rest R⟩
    hadv.1
    (fun i hi => by
      have hh := hadv.2 i hi
      exact ⟨fun hc => hh.1 (by rw [advLt_accept] at hc; exact hc),
        fun hc => hh.2 (by rw [advLt_reject] at hc; exact hc)⟩) rfl

/-! ## 2. 命中 -/

/-- **命中**：`q` 相等（表项 `seg0` = 查询副本），停在 `q'` 段第一个 `o`。 -/
theorem step1Lt_run_hit (γ q1 : ℕ) (L Rest : List ΓL) :
    (step1Lt).run (costHit γ q1)
      ⟨Sum.inl (0 : Fin 13), L, o,
        List.replicate γ o ++ z :: o :: (List.replicate γ o ++ z ::
          (List.replicate (q1 + 1) o ++ z :: (o :: Rest)))⟩
      = ⟨Sum.inr (Sum.inl (Sum.inr (SkipFin.st 1 1))),
          z :: (List.replicate (q1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
            z :: (List.replicate (γ + 1) o ++ L)))), o, Rest⟩ := by
  have hrun := cmpU_eq_explicit γ L (List.replicate (q1 + 1) o ++ z :: (o :: Rest))
  have hM := fun i hi => cmpU_safe_eq γ L
    (List.replicate (q1 + 1) o ++ z :: (o :: Rest)) i hi
  have hbr := bl_run_ok_from' (M := CmpUnary.cmpU) (Nok := hitFin) (Nno := advLt)
    (loopTo := 0) rfl _ _ hrun hM rfl (1 + 1 + (q1 + 2))
    (fun i hi => hitFin_safe γ q1 L Rest i hi)
  refine hbr.trans ?_
  dsimp only
  rw [show hitFin.start = Sum.inl (0 : Fin 3) from rfl, hitFin_run γ q1 L Rest]

/-! ## 3. 表尾：哨兵 `s` → 拒绝态 -/

/-- `advLt` 的「撞哨兵」版：`cmpU` 拒绝 → `backSeg` → `skipF 4` → `toGap` 撞 `s` 进拒绝。 -/
theorem advLt_run_s (γ b0 G : ℕ) (h : γ < b0) (t : List ℕ) (hlen : t.length = 3)
    (L0 R : List ΓL) :
    ((advLt).run ((γ + 3) + 1 + (((b0 :: t).sum + 8) + 1 + 1))
      ⟨Sum.inl (0 : Fin 3),
        List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
        List.replicate (b0 - γ - 1) o ++ z :: (groups t ++ s :: R)⟩
      = ⟨Sum.inr (Sum.inr (2 : Fin 3)),
          (groups (b0 :: t)).reverse ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)),
          s, R⟩)
    ∧ ∀ i < ((γ + 3) + 1 + (((b0 :: t).sum + 8) + 1 + 1)),
        ((advLt).run i
          ⟨Sum.inl (0 : Fin 3),
            List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
            List.replicate (b0 - γ - 1) o ++ z :: (groups t ++ s :: R)⟩).state
            ≠ Sum.inr (Sum.inr (1 : Fin 3))
        ∧ ((advLt).run i
          ⟨Sum.inl (0 : Fin 3),
            List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
            List.replicate (b0 - γ - 1) o ++ z :: (groups t ++ s :: R)⟩).state
            ≠ Sum.inr (Sum.inr (2 : Fin 3)) := by
  have hbs := BackSeg.backSeg_run γ b0 h (w :: L0) (groups t ++ s :: R)
  have hbsSafe := fun i hi => BackSeg.backSeg_safe γ b0 h (w :: L0)
    (groups t ++ s :: R) i hi
  have hadv := adv5_run_s b0 G t hlen
    (z :: (List.replicate (γ + 1) o ++ (w :: L0))) R
  have hbs' : BackSeg.backSeg.run (γ + 3)
      ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
        List.replicate (b0 - γ - 1) o ++ z :: (groups t ++ s :: R)⟩
      = ⟨1, z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
          (groups (b0 :: t)).tail ++ s :: R⟩ := by
    rw [hbs, ← Search5Run.groups_tail_cons b0 t (s :: R)]
  exact seq_round BackSeg.backSeg adv5 rfl
    ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
      List.replicate (b0 - γ - 1) o ++ z :: (groups t ++ s :: R)⟩ (γ + 3)
    ⟨1, z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
      (groups (b0 :: t)).tail ++ s :: R⟩
    hbs' hbsSafe rfl (((b0 :: t).sum + 8) + 1 + 1)
    ⟨Sum.inr (2 : Fin 3),
      (groups (b0 :: t)).reverse ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), s, R⟩
    hadv.1 hadv.2

/-- **表尾**：最后一项后面直接是哨兵 `s`，整回合进**拒绝态**（「没有」）。 -/
theorem step1Lt_run_end (γ b0 G : ℕ) (h : γ < b0) (t : List ℕ) (hlen : t.length = 3)
    (L0 R : List ΓL) :
    (step1Lt).run (costEnd γ b0 t)
      ⟨Sum.inl (0 : Fin 13), w :: L0, o, entE γ b0 t R⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (2 : Fin 3)))),
          (groups (b0 :: t)).reverse ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)),
          s, R⟩ := by
  have hcmp := cmpU_ne_lt_explicit γ b0 h (w :: L0) (groups t ++ s :: R)
  have hMcmp : ∀ i < (γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 9)),
      ((CmpUnary.cmpU).run i ⟨(0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ s :: R))⟩).state ≠ CmpUnary.cmpU.accept
      ∧ ((CmpUnary.cmpU).run i ⟨(0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ s :: R))⟩).state ≠ CmpUnary.cmpU.reject :=
    fun i hi => cmpU_safe_lt γ b0 h (w :: L0) (groups t ++ s :: R) i hi
  have hadv := advLt_run_s γ b0 G h t hlen L0 R
  have hadvSafe : ∀ i < (γ + 3) + 1 + (((b0 :: t).sum + 8) + 1 + 1),
      ((advLt).run i ⟨Sum.inl (0 : Fin 3),
        List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
        List.replicate (b0 - γ - 1) o ++ z :: (groups t ++ s :: R)⟩).state
        ≠ advLt.accept
      ∧ ((advLt).run i ⟨Sum.inl (0 : Fin 3),
        List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
        List.replicate (b0 - γ - 1) o ++ z :: (groups t ++ s :: R)⟩).state
        ≠ advLt.reject := by
    intro i hi
    have hh := hadv.2 i hi
    exact ⟨fun hc => hh.1 (by rw [advLt_accept] at hc; exact hc),
      fun hc => hh.2 (by rw [advLt_reject] at hc; exact hc)⟩
  have hmain := bl_run_no_from' (M := CmpUnary.cmpU) (Nok := hitFin) (Nno := advLt)
    (loopTo := 0) (by decide) rfl
    ⟨(0 : Fin 13), w :: L0, o, entE γ b0 t R⟩
    ⟨(12 : Fin 13),
      List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
      List.replicate (b0 - γ - 1) o ++ z :: (groups t ++ s :: R)⟩
    hcmp hMcmp rfl
    ((γ + 3) + 1 + (((b0 :: t).sum + 8) + 1 + 1)) hadvSafe
  dsimp only at hmain
  rw [show advLt.start = Sum.inl (0 : Fin 3) from rfl, hadv.1] at hmain
  exact hmain

/-! ## 4. 连吃 `k` 项 -/

/-- **逐项循环**：`pre` 里每项都满足 `γ < q`（且 4 段），则 `step1Lt` 连跑
`Σ costLt` 步把它整段吃掉，回到**同形**的不变式（状态 `start`、头在下一项副本第一个 `o`、
左邻一个 `w`）。 -/
theorem step1Lt_loop (γ G : ℕ) :
    ∀ (pre : List (ℕ × List ℕ)) (L R : List ΓL),
      (∀ e ∈ pre, γ < e.1) → (∀ e ∈ pre, e.2.length = 3) →
      ∃ L', (step1Lt).run ((pre.map (fun e => costLt γ G e.1 e.2)).sum)
        ⟨Sum.inl (0 : Fin 13), w :: L, o, entP G γ pre R⟩
        = ⟨Sum.inl (0 : Fin 13), w :: L', o, entP G γ [] R⟩
  | [], L, R, _, _ => ⟨L, rfl⟩
  | (b, t) :: rest, L, R, hq, hl => by
    have hb : γ < b := hq (b, t) (by simp)
    have hlen : t.length = 3 := hl (b, t) (by simp)
    have hrest : ∀ e ∈ rest, γ < e.1 := fun e he => hq e (by simp [he])
    have hrest3 : ∀ e ∈ rest, e.2.length = 3 := fun e he => hl e (by simp [he])
    obtain ⟨L1, h1⟩ := step1Lt_loop γ G rest
      (List.replicate G w ++ ((groups (b :: t)).reverse ++
        z :: (List.replicate (γ + 1) o ++ (w :: L)))) R hrest hrest3
    refine ⟨L1, ?_⟩
    rw [show ((b, t) :: rest).map (fun e => costLt γ G e.1 e.2)
        = costLt γ G b t :: rest.map (fun e => costLt γ G e.1 e.2) from rfl,
      List.sum_cons, TM.run_add,
      step1Lt_run_miss γ b G hb t hlen rest L R, List.replicate_succ]
    exact h1

/-- **扫完整张表（未命中）→ 拒绝**：`pre` 之后还有一项（`q` 更长），它后面是哨兵 `s`；
整表吃完 + 最后一回合撞哨兵，最终状态是**拒绝态**。 -/
theorem step1Lt_scan_none (γ G : ℕ) (pre : List (ℕ × List ℕ)) (b0 : ℕ) (t : List ℕ)
    (L R : List ΓL) (hq : ∀ e ∈ pre, γ < e.1) (hl : ∀ e ∈ pre, e.2.length = 3)
    (hb : γ < b0) (hlen : t.length = 3) :
    ∃ L', (step1Lt).run ((pre.map (fun e => costLt γ G e.1 e.2)).sum + costEnd γ b0 t)
      ⟨Sum.inl (0 : Fin 13), w :: L, o, entP G γ pre (entE γ b0 t R)⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (2 : Fin 3)))), L', s, R⟩ := by
  obtain ⟨L1, h1⟩ := step1Lt_loop γ G pre L (entE γ b0 t R) hq hl
  refine ⟨(groups (b0 :: t)).reverse ++ z :: (List.replicate (γ + 1) o ++ (w :: L1)), ?_⟩
  rw [TM.run_add, h1, entP_nil, step1Lt_run_end γ b0 G hb t hlen L1 R]

/-! ## 5. 重编号到 `Fin 31` -/

/-- `StepQ ≃ Fin 31`（`13 + (6 + (3 + 9))`）。 -/
def eStep : StepQ ≃ Fin 31 :=
  (Equiv.sumCongr (Equiv.refl (Fin 13))
    ((Equiv.sumCongr (PvsNP.sumFinEquiv 3 3)
        ((Equiv.sumCongr (Equiv.refl (Fin 3)) (PvsNP.sumFinEquiv 6 3)).trans
          (PvsNP.sumFinEquiv 3 9))).trans
      (PvsNP.sumFinEquiv 6 12))).trans
    (PvsNP.sumFinEquiv 13 18)

/-- **`Fin 31` 的单机**（与 `step1Lt` 逐步等价）。 -/
def step1LtFin : TM (Fin 31) ΓL := Step1.step1Lt.reindex eStep

theorem step1LtFin_start : step1LtFin.start = ⟨0, by omega⟩ := rfl
theorem eStep_zero : eStep (Sum.inl (0 : Fin 13)) = ⟨0, by omega⟩ := rfl

/-- `Fin 31` 机器同样有「一项跑完回到同形」。 -/
theorem step1LtFin_run_miss (γ b0 G : ℕ) (h : γ < b0) (t : List ℕ) (hlen : t.length = 3)
    (rest : List (ℕ × List ℕ)) (L0 R : List ΓL) :
    (step1LtFin).run (costLt γ G b0 t)
      ⟨⟨0, by omega⟩, w :: L0, o, entP G γ ((b0, t) :: rest) R⟩
      = ⟨⟨0, by omega⟩,
          List.replicate (G + 1) w ++ ((groups (b0 :: t)).reverse ++
            z :: (List.replicate (γ + 1) o ++ (w :: L0))), o, entP G γ rest R⟩ := by
  have hstep := TM.reindex_run eStep Step1.step1Lt (costLt γ G b0 t)
    ⟨Sum.inl (0 : Fin 13), w :: L0, o, entP G γ ((b0, t) :: rest) R⟩
  rw [step1Lt_run_miss γ b0 G h t hlen rest L0 R] at hstep
  simpa [step1LtFin, Cfg.reindex, eStep_zero] using hstep

/-- `Fin 31` 版本的整表循环。 -/
theorem step1LtFin_loop (γ G : ℕ) :
    ∀ (pre : List (ℕ × List ℕ)) (L R : List ΓL),
      (∀ e ∈ pre, γ < e.1) → (∀ e ∈ pre, e.2.length = 3) →
      ∃ L', (step1LtFin).run ((pre.map (fun e => costLt γ G e.1 e.2)).sum)
        ⟨⟨0, by omega⟩, w :: L, o, entP G γ pre R⟩
        = ⟨⟨0, by omega⟩, w :: L', o, entP G γ [] R⟩ := by
  intro pre
  induction pre with
  | nil => intro L R _ _; exact ⟨L, rfl⟩
  | cons e rest ih =>
    intro L R hq hl
    obtain ⟨b, t⟩ := e
    obtain ⟨L1, h1⟩ := ih
      (List.replicate G w ++ ((groups (b :: t)).reverse ++
        z :: (List.replicate (γ + 1) o ++ (w :: L)))) R
      (fun e he => hq e (by simp [he])) (fun e he => hl e (by simp [he]))
    refine ⟨L1, ?_⟩
    rw [show ((b, t) :: rest).map (fun e => costLt γ G e.1 e.2)
        = costLt γ G b t :: rest.map (fun e => costLt γ G e.1 e.2) from rfl,
      List.sum_cons, TM.run_add,
      step1LtFin_run_miss γ b G (hq (b, t) (by simp)) t (hl (b, t) (by simp)) rest L R,
      List.replicate_succ]
    exact h1

/-! ## 6. 具体验算（`γ = 0`、`G = 2`、项 `(1, [1,1,1])`） -/

/-- 一项跑完：`costLt 0 2 1 [1,1,1] = 13 + 1 + (3 + 1 + 12 + 1 + 4) + 1 = 36`。 -/
example :
    (step1Lt).run (costLt 0 2 1 [1, 1, 1])
      ⟨Sum.inl (0 : Fin 13), w :: [], o, entP 2 0 [((1, [1, 1, 1]))] []⟩
      = ⟨Sum.inl (0 : Fin 13),
          List.replicate 3 w ++ ((groups [1, 1, 1, 1]).reverse ++ z :: (List.replicate 1 o ++ [w])),
          o, entP 2 0 [] []⟩ :=
  step1Lt_run_miss 0 1 2 (by omega) [1, 1, 1] rfl [] [] []

/-- 两项跑完（`Fin 31` 机器）：连吃两项，回到同形（存在 `L'`）。 -/
example : ∃ L', (step1LtFin).run ((List.map (fun e => costLt 0 2 e.1 e.2)
      [((1, [1, 1, 1])), ((2, [1, 1, 1]))]).sum)
      ⟨⟨0, by omega⟩, w :: [], o, entP 2 0 [((1, [1, 1, 1])), ((2, [1, 1, 1]))] []⟩
      = ⟨⟨0, by omega⟩, w :: L', o, entP 2 0 [] []⟩ :=
  step1LtFin_loop 0 2 [((1, [1, 1, 1])), ((2, [1, 1, 1]))] [] []
    (by intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> omega)
    (by intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl)

/-! ## 7. `b < a` 分支（`backSegGt`）：同样的「一项跑完回到同形」 -/

/-- `b < a` 一项的回合步数。 -/
def costGt (γ G b : ℕ) (t : List ℕ) : ℕ :=
  ((γ + 4) + (b * (2 * γ + 9) + (3 * γ + 12))) + 1 +
    ((γ - b + 1) + 1 + (((b :: t).sum + 8) + 1 + (G + 2))) + 1

/-- **`b < a` 的整段推进**：`cmpU` 拒绝落点 → `backSegGt` → `skipF 4` → `toGap`。 -/
theorem advGt_run (γ b0 G : ℕ) (h : b0 < γ) (t : List ℕ) (hlen : t.length = 3)
    (L0 R : List ΓL) :
    ((advGt).run ((γ - b0 + 1) + 1 + (((b0 :: t).sum + 8) + 1 + (G + 2)))
      ⟨Sum.inl (0 : Fin 3),
        List.replicate (b0 + 1) o ++ (w :: L0), o,
        List.replicate (γ - b0 - 1) o ++ z ::
          (List.replicate (b0 + 1) o ++ z ::
            (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 3)),
          List.replicate (G + 1) w ++
            ((groups (b0 :: t)).reverse ++ z :: (List.replicate (γ + 1) o ++ (w :: L0))), o, R⟩)
    ∧ ∀ i < ((γ - b0 + 1) + 1 + (((b0 :: t).sum + 8) + 1 + (G + 2))),
        ((advGt).run i
          ⟨Sum.inl (0 : Fin 3),
            List.replicate (b0 + 1) o ++ (w :: L0), o,
            List.replicate (γ - b0 - 1) o ++ z ::
              (List.replicate (b0 + 1) o ++ z ::
                (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩).state
            ≠ Sum.inr (Sum.inr (1 : Fin 3))
        ∧ ((advGt).run i
          ⟨Sum.inl (0 : Fin 3),
            List.replicate (b0 + 1) o ++ (w :: L0), o,
            List.replicate (γ - b0 - 1) o ++ z ::
              (List.replicate (b0 + 1) o ++ z ::
                (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩).state
            ≠ Sum.inr (Sum.inr (2 : Fin 3)) := by
  have hbs := BackSegGt.backSegGt_run γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: R)))
  have hbsSafe := fun i hi => BackSegGt.backSegGt_safe γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: R))) i hi
  have hadv := adv5_run b0 G t hlen
    (z :: (List.replicate (γ + 1) o ++ (w :: L0))) R
  have hbs' : BackSegGt.backSegGt.run (γ - b0 + 1)
      ⟨0, List.replicate (b0 + 1) o ++ (w :: L0), o,
        List.replicate (γ - b0 - 1) o ++ z ::
          (List.replicate (b0 + 1) o ++ z ::
            (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩
      = ⟨1, z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
          (groups (b0 :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩ := by
    rw [hbs, ← Search5Run.groups_tail_cons b0 t (w :: (List.replicate G w ++ o :: R))]
  exact seq_round BackSegGt.backSegGt adv5 rfl
    ⟨0, List.replicate (b0 + 1) o ++ (w :: L0), o,
      List.replicate (γ - b0 - 1) o ++ z ::
        (List.replicate (b0 + 1) o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: R))))⟩ (γ - b0 + 1)
    ⟨1, z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
      (groups (b0 :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩
    hbs' hbsSafe rfl (((b0 :: t).sum + 8) + 1 + (G + 2))
    ⟨Sum.inr (1 : Fin 3),
      List.replicate (G + 1) w ++
        ((groups (b0 :: t)).reverse ++ z :: (List.replicate (γ + 1) o ++ (w :: L0))), o, R⟩
    hadv.1 hadv.2

theorem advGt_start : advGt.start = Sum.inl (0 : Fin 3) := rfl
theorem advGt_accept : advGt.accept = Sum.inr (Sum.inr (1 : Fin 3)) := rfl
theorem advGt_reject : advGt.reject = Sum.inr (Sum.inr (2 : Fin 3)) := rfl
theorem step1Gt_accept :
    step1Gt.accept = Sum.inr (Sum.inl (Sum.inr (SkipFin.st 1 1))) := rfl

/-- **`b < a` 的一项跑完、回到同形的下一项**。 -/
theorem step1Gt_run_miss (γ b0 G : ℕ) (h : b0 < γ) (t : List ℕ) (hlen : t.length = 3)
    (rest : List (ℕ × List ℕ)) (L0 R : List ΓL) :
    (step1Gt).run (costGt γ G b0 t)
      ⟨Sum.inl (0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩
      = ⟨Sum.inl (0 : Fin 13),
          List.replicate (G + 1) w ++ ((groups (b0 :: t)).reverse ++
            z :: (List.replicate (γ + 1) o ++ (w :: L0))), o, entP G γ rest R⟩ := by
  have hcmp0 := cmpU_ne_gt_explicit γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R)))
  have hcmp : (CmpUnary.cmpU).run ((γ + 4) + (b0 * (2 * γ + 9) + (3 * γ + 12)))
      ⟨(0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩
      = ⟨(12 : Fin 13), List.replicate (b0 + 1) o ++ (w :: L0), o,
          List.replicate (γ - b0 - 1) o ++ z ::
            (List.replicate (b0 + 1) o ++ z ::
              (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩ := by
    rw [hcmp0]
    simp only [List.append_assoc, List.cons_append]
  have hMcmp : ∀ i < (γ + 4) + (b0 * (2 * γ + 9) + (3 * γ + 12)),
      ((CmpUnary.cmpU).run i ⟨(0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩).state
        ≠ CmpUnary.cmpU.accept
      ∧ ((CmpUnary.cmpU).run i ⟨(0 : Fin 13), w :: L0, o,
        List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩).state
        ≠ CmpUnary.cmpU.reject :=
    fun i hi => cmpU_safe_gt γ b0 h (w :: L0)
      (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))) i hi
  have hadv := advGt_run γ b0 G h t hlen L0 (entP G γ rest R)
  have hadvSafe : ∀ i < (γ - b0 + 1) + 1 + (((b0 :: t).sum + 8) + 1 + (G + 2)),
      ((advGt).run i ⟨Sum.inl (0 : Fin 3),
        List.replicate (b0 + 1) o ++ (w :: L0), o,
        List.replicate (γ - b0 - 1) o ++ z ::
          (List.replicate (b0 + 1) o ++ z ::
            (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩).state
        ≠ advGt.accept
      ∧ ((advGt).run i ⟨Sum.inl (0 : Fin 3),
        List.replicate (b0 + 1) o ++ (w :: L0), o,
        List.replicate (γ - b0 - 1) o ++ z ::
          (List.replicate (b0 + 1) o ++ z ::
            (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩).state
        ≠ advGt.reject := by
    intro i hi
    have hh := hadv.2 i hi
    exact ⟨fun hc => hh.1 (by rw [advGt_accept] at hc; exact hc),
      fun hc => hh.2 (by rw [advGt_reject] at hc; exact hc)⟩
  refine bl_run_miss (M := CmpUnary.cmpU) (Nok := hitFin) (Nno := advGt) (loopTo := 0)
    (by decide) rfl (by decide)
    ⟨(0 : Fin 13), w :: L0, o,
      List.replicate γ o ++ z :: o :: (List.replicate b0 o ++ z ::
        (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩
    ⟨(12 : Fin 13), List.replicate (b0 + 1) o ++ (w :: L0), o,
      List.replicate (γ - b0 - 1) o ++ z ::
        (List.replicate (b0 + 1) o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))⟩
    hcmp hMcmp rfl
    ((γ - b0 + 1) + 1 + (((b0 :: t).sum + 8) + 1 + (G + 2)))
    ⟨Sum.inr (Sum.inr (1 : Fin 3)),
      List.replicate (G + 1) w ++
        ((groups (b0 :: t)).reverse ++ z :: (List.replicate (γ + 1) o ++ (w :: L0))), o,
      entP G γ rest R⟩
    hadv.1 hadvSafe rfl

end Step1Run
end PvsNP

#print axioms PvsNP.Step1Run.step1Lt_run_miss
#print axioms PvsNP.Step1Run.step1Lt_miss_not_halted
#print axioms PvsNP.Step1Run.step1Lt_run_hit
#print axioms PvsNP.Step1Run.advLt_run_s
#print axioms PvsNP.Step1Run.step1Lt_run_end
#print axioms PvsNP.Step1Run.step1Lt_loop
#print axioms PvsNP.Step1Run.step1Lt_scan_none
#print axioms PvsNP.Step1Run.step1LtFin_run_miss
#print axioms PvsNP.Step1Run.step1LtFin_loop
#print axioms PvsNP.Step1Run.step1Gt_run_miss
#print axioms PvsNP.Step1Run.advGt_run
