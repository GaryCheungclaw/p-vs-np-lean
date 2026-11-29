import PvsNP.EnumLoop
import PvsNP.SpaceBoundTM
import PvsNP.OracleVerifiers
import PvsNP.OCat

/-!
# L28 · oracle 版枚举循环 `loopOTM`

`EnumLoop.loopTM : TM Qb (Option Bool)` 是**纯** `TM`：内层机 `B` 判一个候选时不能问 oracle。
可真实用法里内层验证器是 `OTM`（判 `y ∈ W` 要问 `A`）。本文件补这台机器：

* `loopOTM B : OTM (Qb ⊕ Fin 6) (Option Bool)` —— 状态空间与 `loopTM` 逐字相同，
  `toTM` 就是 `loopTM B.toTM`，只把 `ask/yes/no/wr` 接到内层机 `B` 的那三个态上；
* 语义：内层机问 `A` 时由 `ostep` 的 `ask` 分支答；计数器、交接这些环节全是 `inr _` 态，
  不可能等于 `ask = inl B.ask`，所以**从不问 oracle**。

## 交付

1. `loopOTM`；
2. `loopOTM_run_prefix`：前缀版可达（只假设 `k < K₀` 的候选上内层机干净接受）；
3. `loopOTM_run_found` / `loopOTM_run_exhausted`；
4. `loopOTM_accepts_iff`：接受 ⟺ 存在长度 `m` 的被拒候选；
5. `loopOTM_halts_space`：两出口停机、全程空间 `≤ m + 2`。

## 内核技术点

* `loopOTM_ostep_wrap`：内层那半边的单步 = `B` 自己的 `ostep` 再套 `Sum.inl`
  （靠 `EnumLoop.loop_step_wrap`，因为 `loopTM` 在内层态上就是 `B.toTM`）；
* `loopOTM_orun_wrap`：内层整段 `orun` 的对应（缓冲也逐字跟上，因为 `wr` 逐字继承）；
* 计数器那半边：只有 `inr _` 态、`wr = none`、`≠ ask` ⇒ 与 `loopTM` 的 `run` 逐步相同；
* 计数器沿途态全是 `inr 0/1/3`（`loop_counter_states`），故**不可能**撞上 `ask`。

零 sorry / 零新公理。
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace EnumLoopOracle

open PvsNP.EnumLoop
open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. 机器 -/

/-- oracle 版枚举循环机：`toTM` 就是 `loopTM B.toTM`，询问态接到内层机的 `ask` 上。 -/
def loopOTM (B : OTM Qb (Option Bool)) : OTM (Qb ⊕ Fin 6) (Option Bool) where
  toTM := EnumLoop.loopTM B.toTM
  ask := Sum.inl B.ask
  yes := Sum.inl B.yes
  no := Sum.inl B.no
  wr := fun q g =>
    match q with
    | Sum.inl qb => B.wr qb g
    | Sum.inr _ => none

@[simp] theorem loopOTM_toTM (B : OTM Qb (Option Bool)) :
    (loopOTM B).toTM = EnumLoop.loopTM B.toTM := rfl

@[simp] theorem loopOTM_ask (B : OTM Qb (Option Bool)) :
    (loopOTM B).ask = Sum.inl B.ask := rfl

@[simp] theorem loopOTM_yes (B : OTM Qb (Option Bool)) :
    (loopOTM B).yes = Sum.inl B.yes := rfl

@[simp] theorem loopOTM_no (B : OTM Qb (Option Bool)) :
    (loopOTM B).no = Sum.inl B.no := rfl

@[simp] theorem loopOTM_start (B : OTM Qb (Option Bool)) :
    (loopOTM B).start = Sum.inl B.start := rfl

@[simp] theorem loopOTM_accept (B : OTM Qb (Option Bool)) :
    (loopOTM B).accept = (Sum.inr 4 : Qb ⊕ Fin 6) := rfl

@[simp] theorem loopOTM_reject (B : OTM Qb (Option Bool)) :
    (loopOTM B).reject = (Sum.inr 2 : Qb ⊕ Fin 6) := rfl

@[simp] theorem loopOTM_blank (B : OTM Qb (Option Bool)) : (loopOTM B).blank = none := rfl

@[simp] theorem loopOTM_inp (B : OTM Qb (Option Bool)) : (loopOTM B).inp = some := rfl

/-- 内层那半边的 `wr`：逐字继承 `B`。 -/
theorem loopOTM_wr_inl (B : OTM Qb (Option Bool)) (qb : Qb) (g : Option Bool) :
    (loopOTM B).wr (Sum.inl qb) g = B.wr qb g := rfl

/-- 计数器那半边的 `wr`：恒 `none`（不问 oracle、也不往缓冲里写）。 -/
theorem loopOTM_wr_inr (B : OTM Qb (Option Bool)) (qc : Fin 6) (g : Option Bool) :
    (loopOTM B).wr (Sum.inr qc) g = none := rfl

/-- 把内层机的 `OCfg` 抬进 `Qb ⊕ Fin 6` 的左半边。 -/
def wrapOCfg {Q : Type} (c : OCfg Q (Option Bool)) : OCfg (Q ⊕ Fin 6) (Option Bool) :=
  ⟨EnumLoop.wrapInl c.cfg, c.buf⟩

@[simp] theorem wrapOCfg_cfg {Q : Type} (c : OCfg Q (Option Bool)) :
    (wrapOCfg c).cfg = EnumLoop.wrapInl c.cfg := rfl

@[simp] theorem wrapOCfg_buf {Q : Type} (c : OCfg Q (Option Bool)) :
    (wrapOCfg c).buf = c.buf := rfl

/-- 「在家」的 `OCfg`：内层机的「在家」带子 + 缓冲。 -/
def ohomeAt {Q : Type} (q : Q) (bs : List Bool) (buf : List Bool) :
    OCfg Q (Option Bool) :=
  ⟨homeAt q bs, buf⟩

@[simp] theorem ohomeAt_cfg {Q : Type} (q : Q) (bs : List Bool) (buf : List Bool) :
    (ohomeAt q bs buf).cfg = homeAt q bs := rfl

@[simp] theorem ohomeAt_buf {Q : Type} (q : Q) (bs : List Bool) (buf : List Bool) :
    (ohomeAt q bs buf).buf = buf := rfl

/-- 「在家」的 `OCfg` 包装后 = 抬高一层状态空间的「在家」`OCfg`（逐字，靠 `cases bs`）。 -/
theorem wrapOCfg_ohomeAt {Q : Type} (q : Q) (bs : List Bool) (buf : List Bool) :
    wrapOCfg (ohomeAt q bs buf)
      = (ohomeAt (Sum.inl q) bs buf : OCfg (Q ⊕ Fin 6) (Option Bool)) := by
  cases bs <;> rfl

/-- 「在家」的 OCfg 与包装形（空缓冲）相等。 -/
theorem home_OCfg_eq_wrap {Q : Type} (q : Q) (bs : List Bool) :
    (⟨homeAt (Sum.inl q) bs, []⟩ : OCfg (Q ⊕ Fin 6) (Option Bool))
      = wrapOCfg (ohomeAt q bs []) := by
  rw [wrapOCfg_ohomeAt]
  rfl

/-! ## 2. 内层那半边：单步对应 -/

/-- 内层机没停机（不在接受/拒绝态）时，`loopOTM` 的单步 = 内层机自己的 `ostep` 再套 `Sum.inl`。 -/
theorem loopOTM_ostep_wrap (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (O : List Bool → Bool) (c : OCfg Qb (Option Bool))
    (hA : c.cfg.state ≠ B.accept) (hR : c.cfg.state ≠ B.reject) :
    (loopOTM B).ostep O (wrapOCfg c) = wrapOCfg (B.ostep O c) := by
  obtain ⟨⟨q, l, a, r⟩, buf⟩ := c
  have hwc : wrapOCfg (⟨⟨q, l, a, r⟩, buf⟩ : OCfg Qb (Option Bool))
      = (⟨⟨Sum.inl q, l, a, r⟩, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool)) := rfl
  have hnh : ¬(loopOTM B).toTM.halted
      (⟨Sum.inl q, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  have hnhB : ¬B.toTM.halted (⟨q, l, a, r⟩ : Cfg Qb (Option Bool)) := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [hwc]
  by_cases hq : q = B.ask
  · have hask : (⟨Sum.inl q, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)).state
        = (loopOTM B).ask := by rw [loopOTM_ask, hq]
    rw [OTM.ostep, if_neg hnh, if_pos hask, OTM.ostep, if_neg hnhB, if_pos hq,
      OTM.answer, OTM.answer]
    simp only [loopOTM_yes, loopOTM_no, wrapOCfg, EnumLoop.wrapInl]
    by_cases hb : O buf = true <;> simp [hb]
  · have hns : ¬((⟨Sum.inl q, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)).state
        = (loopOTM B).ask) := by
      rw [loopOTM_ask]
      exact fun h => hq (Sum.inl.inj h)
    rw [OTM.ostep, if_neg hnh, if_neg hns, OTM.plain, OTM.ostep, if_neg hnhB, if_neg hq,
      OTM.plain, loopOTM_wr_inl, loopOTM_toTM]
    rw [show (loopTM B.toTM).step
        (⟨Sum.inl q, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool))
        = EnumLoop.wrapInl (B.toTM.step (⟨q, l, a, r⟩ : Cfg Qb (Option Bool))) from
      EnumLoop.loop_step_wrap (B := B.toTM) hblank
        (c := (⟨q, l, a, r⟩ : Cfg Qb (Option Bool))) hA hR]
    rfl

/-! ## 3. 内层那半边：整段 `orun` 对应 -/

/-- 内层机全程没停机 ⇒ `loopOTM` 的 `orun` 逐字套 `Sum.inl`（缓冲也一样）。 -/
theorem loopOTM_orun_wrap (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (O : List Bool → Bool) (c : OCfg Qb (Option Bool)) (t : ℕ)
    (hsafe : ∀ i < t, (B.orun O i c).cfg.state ≠ B.accept ∧
      (B.orun O i c).cfg.state ≠ B.reject) :
    ∀ i ≤ t, (loopOTM B).orun O i (wrapOCfg c) = wrapOCfg (B.orun O i c) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hs := hsafe i (by omega)
    rw [OTM.orun_succ (M := loopOTM B) O i (wrapOCfg c), hprev,
      loopOTM_ostep_wrap B hblank O _ hs.1 hs.2, OTM.orun_succ (M := B) O i c]

/-! ## 4. 计数器那半边：不问 oracle，与 `loopTM` 逐步相同 -/

/-- `inr` 态（且不是本机两个停机态）的单步：`ostep` 就是 `loopTM` 的 `step`，缓冲原样。 -/
theorem loopOTM_ostep_inr (B : OTM Qb (Option Bool)) (O : List Bool → Bool)
    (qc : Fin 6) (h4 : qc ≠ 4) (h2 : qc ≠ 2)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) (buf : List Bool) :
    (loopOTM B).ostep O (⟨⟨Sum.inr qc, l, a, r⟩, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
      = ⟨(loopTM B.toTM).step (⟨Sum.inr qc, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)), buf⟩ := by
  have hnh : ¬(loopOTM B).toTM.halted (⟨Sum.inr qc, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
    rintro (h | h)
    · exact h4 (Sum.inr.inj h)
    · exact h2 (Sum.inr.inj h)
  have hns : ¬((⟨Sum.inr qc, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)).state
      = (loopOTM B).ask) := by
    rw [loopOTM_ask]
    exact fun h => Sum.inr_ne_inl h
  rw [OTM.ostep, if_neg hnh, if_neg hns, OTM.plain, loopOTM_toTM]
  simp only [loopOTM_wr_inr, Option.toList, List.append_nil]

/-- 计数器那半边整段：沿途都是 `inr` 态（且不是 4/2）⇒ 与 `loopTM` 的 `run` 逐字相同。 -/
theorem loopOTM_orun_inr (B : OTM Qb (Option Bool)) (O : List Bool → Bool)
    (c : Cfg (Qb ⊕ Fin 6) (Option Bool)) (buf : List Bool) :
    ∀ j : ℕ,
      (∀ i < j, ∃ qc : Fin 6, qc ≠ 4 ∧ qc ≠ 2 ∧
        ((loopTM B.toTM).run i c).state = Sum.inr qc) →
      (loopOTM B).orun O j (⟨c, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
        = ⟨(loopTM B.toTM).run j c, buf⟩
  | 0, _ => rfl
  | j + 1, h => by
    obtain ⟨qc, h4, h2, hst⟩ := h j (by omega)
    have hprev := loopOTM_orun_inr B O c buf j (fun i hi => h i (by omega))
    rw [OTM.orun_succ, hprev]
    cases hcj : (loopTM B.toTM).run j c with
    | mk q' l' a' r' =>
      rw [hcj] at hst
      have hq' : q' = (Sum.inr qc : Qb ⊕ Fin 6) := hst
      subst hq'
      rw [TM.run_succ (loopTM B.toTM) j c, hcj]
      exact loopOTM_ostep_inr B O qc h4 h2 l' a' r' buf

/-! ## 5. 计数器沿途状态：只有 `inr 0/1/3` -/

/-- 进位主链沿途状态是 `inr 1` 或 `inr 3`（故不是本机停机态，也不是 `ask`）。 -/
theorem loop_carry_states (B : TM Qb (Option Bool)) (L R : List (Option Bool)) :
    ∀ (j i : ℕ), i < j + 2 →
      ∃ qc : Fin 6, qc ≠ 4 ∧ qc ≠ 2 ∧
        ((loopTM B).run i ⟨Sum.inr 1, L, some true,
          List.replicate j (some true) ++ some false :: R⟩).state = Sum.inr qc
  | 0, i, hi => by
    rw [Nat.zero_add] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact ⟨1, by decide, by decide, rfl⟩
    · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      subst hi'
      have hi2 : i' = 0 := by omega
      subst hi2
      have hstep : (loopTM B).run 1 ⟨Sum.inr 1, L, some true,
          List.replicate 0 (some true) ++ some false :: R⟩
          = ⟨Sum.inr 1, some false :: L, some false, R⟩ := by
        simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
      rw [hstep]
      exact ⟨1, by decide, by decide, rfl⟩
  | j + 1, i, hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact ⟨1, by decide, by decide, rfl⟩
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      have hstep : (loopTM B).run 1 ⟨Sum.inr 1, L, some true,
          List.replicate (j + 1) (some true) ++ some false :: R⟩
          = ⟨Sum.inr 1, some false :: L, some true,
            List.replicate j (some true) ++ some false :: R⟩ := by
        rw [List.replicate_succ, List.cons_append]
        simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
      rw [show i'.succ = 1 + i' by omega, TM.run_add, hstep]
      exact loop_carry_states B (some false :: L) R j i' (by omega)

/-- 回最低位沿途状态恒为 `inr 0`（`|L|+2` 步，最后一步才交回内层机）。 -/
theorem loop_home_left_states (B : TM Qb (Option Bool)) :
    ∀ (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)),
      (∀ x ∈ L, x ≠ none) → g ≠ none → ∀ i < L.length + 2,
        ((loopTM B).run i ⟨Sum.inr 0, L ++ [none], g, R⟩).state = (Sum.inr 0 : Qb ⊕ Fin 6)
  | [], g, R, _, hg, i, hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rfl
    · have h1 : i = 1 := by simp at hi; omega
      subst h1
      have hstep : (loopTM B).run 1 ⟨Sum.inr 0, ([] : List (Option Bool)) ++ [none], g, R⟩
          = ⟨Sum.inr 0, [], none, g :: R⟩ := by
        cases g with
        | none => exact absurd rfl hg
        | some v => simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
      rw [hstep]
  | c :: L, g, R, hL, hg, i, hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rfl
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      have hc : c ≠ none := hL c (by simp)
      have hstep : (loopTM B).run 1 ⟨Sum.inr 0, (c :: L) ++ [none], g, R⟩
          = ⟨Sum.inr 0, L ++ [none], c, g :: R⟩ := by
        rw [List.cons_append]
        exact EnumLoop.loop_seek_step B (L ++ [none]) R c g hg
      rw [show i'.succ = 1 + i' by omega, TM.run_add, hstep]
      exact loop_home_left_states B L c (g :: R) (fun x hx => hL x (by simp [hx])) hc i'
        (by simp only [List.length_cons] at hi ⊢; omega)

/-- 计数器一轮沿途状态：`k₁` 步里前 `k₁` 个格局都是 `inr 0/1/3`。 -/
theorem loop_counter_states (B : TM Qb (Option Bool)) (bs s : List Bool)
    (hinc : inc bs = some s) :
    ∃ k₁, k₁ ≤ 2 * bs.length + 6 ∧ 0 < k₁ ∧
      (loopTM B).run k₁ (homeAt (Sum.inr 1) bs) = homeAt (Sum.inl B.start) s ∧
      ∀ i < k₁, ∃ qc : Fin 6, qc ≠ 4 ∧ qc ≠ 2 ∧
        ((loopTM B).run i (homeAt (Sum.inr 1) bs)).state = Sum.inr qc := by
  cases bs with
  | nil => simp [inc] at hinc
  | cons w rest =>
    cases w with
    | false =>
      simp only [inc, Option.some.injEq] at hinc
      subst hinc
      refine ⟨4, by simp only [List.length_cons]; omega, by omega, ?_, ?_⟩
      · simpa [homeAt, homeT, pack, List.map] using EnumLoop.loop_cycle_zero B (pack rest)
      · intro i hi
        have hcfg : homeAt (Sum.inr 1) (false :: rest)
            = (⟨Sum.inr 1, [none], some false, pack rest⟩ :
                Cfg (Qb ⊕ Fin 6) (Option Bool)) := rfl
        rw [hcfg]
        interval_cases i <;>
          simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
    | true =>
      obtain ⟨j, R', hR, hs⟩ := inc_true_split rest s hinc
      refine ⟨2 * j + 6, ?_, by omega, ?_, ?_⟩
      · rw [hR]; simp [List.length_append, List.length_replicate]; omega
      · rw [hR, hs]
        simpa [homeAt, homeT, pack, List.map, pack_append, pack_replicate, List.replicate_succ,
          List.cons_append] using EnumLoop.loop_cycle_carry B j (pack R')
      · intro i hi
        rw [hR]
        have hcfg : homeAt (Sum.inr 1) (true :: (List.replicate j true ++ false :: R'))
            = (⟨Sum.inr 1, [none], some true,
                List.replicate j (some true) ++ some false :: pack R'⟩ :
                Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
          simp [homeAt, homeT, pack, List.map]
        rw [hcfg]
        rcases lt_trichotomy i (j + 2) with hlt | heq | hgt
        · exact loop_carry_states B [none] (pack R') j i hlt
        · subst heq
          refine ⟨3, by decide, by decide, ?_⟩
          rw [show j + 2 = (j + 2) + 0 by omega]
          rw [EnumLoop.loop_carry_chain B [none] (pack R') j]
        · -- `i > j+2`：`i = (j+2) + 1 + i''`，走找边界
          obtain ⟨i'', rfl⟩ := Nat.exists_eq_add_of_lt hgt
          refine ⟨0, by decide, by decide, ?_⟩
          have hbase : (loopTM B).run (j + 3) ⟨Sum.inr 1, [none], some true,
              List.replicate j (some true) ++ some false :: pack R'⟩
              = ⟨Sum.inr 0, List.replicate (j + 1) (some false) ++ [none], some true, pack R'⟩ := by
            have h1 : (loopTM B).run 1 ⟨Sum.inr 3,
                List.replicate (j + 1) (some false) ++ [none], some true, pack R'⟩
                = ⟨Sum.inr 0, List.replicate (j + 1) (some false) ++ [none], some true, pack R'⟩ := by
              simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
            rw [show j + 3 = (j + 2) + 1 by omega, TM.run_add,
              EnumLoop.loop_carry_chain B [none] (pack R') j, h1]
          rw [show j + 2 + i'' + 1 = (j + 3) + i'' by omega, TM.run_add, hbase]
          exact loop_home_left_states B (List.replicate (j + 1) (some false)) (some true) (pack R')
            (by intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_replicate.mp hx; simp) (by simp)
            i'' (by simp only [List.length_replicate] at hi ⊢; omega)

/-- 计数器段的 `orun`：`loopOTM` 在这段上就是 `loopTM`（缓冲不变、不问 oracle）。 -/
theorem loopOTM_orun_counter (B : OTM Qb (Option Bool)) (O : List Bool → Bool)
    (bs s : List Bool) (hinc : inc bs = some s) (buf : List Bool) :
    ∃ k₁, k₁ ≤ 2 * bs.length + 6 ∧
      (loopOTM B).orun O k₁ (⟨homeAt (Sum.inr 1) bs, buf⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))
        = ⟨homeAt (Sum.inl B.start) s, buf⟩ := by
  obtain ⟨k₁, hk₁, _, hrun, hstates⟩ := loop_counter_states B.toTM bs s hinc
  refine ⟨k₁, hk₁, ?_⟩
  have := loopOTM_orun_inr B O (homeAt (Sum.inr 1) bs) buf k₁ (fun i hi => by
    obtain ⟨qc, h4, h2, hst⟩ := hstates i hi
    exact ⟨qc, h4, h2, hst⟩)
  rw [this, hrun]

/-! ## 6. 内层机那一段 + 两个交接 -/

/-- 内层机那一段（接受版）：`B` 从「在家」走 `t` 步干净停在接受态（缓冲回 `buf`），
则 `loopOTM` 同步走到 `inl B.accept`。 -/
theorem loopOTM_inner_to (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (O : List Bool → Bool) (bs : List Bool) (t : ℕ) (buf : List Bool)
    (hbody : B.orun O t (ohomeAt B.start bs buf) = ohomeAt B.accept bs buf)
    (hsafe : ∀ i < t, (B.orun O i (ohomeAt B.start bs buf)).cfg.state ≠ B.accept ∧
      (B.orun O i (ohomeAt B.start bs buf)).cfg.state ≠ B.reject) :
    (loopOTM B).orun O t
        (⟨homeAt (Sum.inl B.start) bs, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
      = ⟨homeAt (Sum.inl B.accept) bs, buf⟩ := by
  have h := loopOTM_orun_wrap B hblank O (ohomeAt B.start bs buf) t hsafe t le_rfl
  rw [hbody] at h
  have hw := wrapOCfg_ohomeAt B.start bs buf
  have hw2 := wrapOCfg_ohomeAt B.accept bs buf
  rw [hw, hw2] at h
  exact h

/-- 内层机那一段（拒绝版）。 -/
theorem loopOTM_inner_to_reject (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (O : List Bool → Bool) (bs : List Bool) (t : ℕ) (buf : List Bool)
    (hbody : B.orun O t (ohomeAt B.start bs buf) = ohomeAt B.reject bs buf)
    (hsafe : ∀ i < t, (B.orun O i (ohomeAt B.start bs buf)).cfg.state ≠ B.accept ∧
      (B.orun O i (ohomeAt B.start bs buf)).cfg.state ≠ B.reject) :
    (loopOTM B).orun O t
        (⟨homeAt (Sum.inl B.start) bs, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
      = ⟨homeAt (Sum.inl B.reject) bs, buf⟩ := by
  have h := loopOTM_orun_wrap B hblank O (ohomeAt B.start bs buf) t hsafe t le_rfl
  rw [hbody] at h
  have hw := wrapOCfg_ohomeAt B.start bs buf
  have hw2 := wrapOCfg_ohomeAt B.reject bs buf
  rw [hw, hw2] at h
  exact h

/-- 交接（接受）：`inl B.accept` 一格 → 计数器态 1（缓冲原样，`wr accept = none`）。 -/
theorem loopOTM_ostep_accept_gen (B : OTM Qb (Option Bool)) (O : List Bool → Bool)
    (haskA : B.ask ≠ B.accept) (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) (buf : List Bool) :
    (loopOTM B).ostep O
        (⟨⟨Sum.inl B.accept, l, a, r⟩, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
      = ⟨⟨Sum.inr 1, l, a, r⟩, buf⟩ := by
  have hnh : ¬(loopOTM B).toTM.halted
      (⟨Sum.inl B.accept, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  have hns : ¬((⟨Sum.inl B.accept, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)).state
      = (loopOTM B).ask) := by
    rw [loopOTM_ask]
    exact fun h => haskA (Sum.inl.inj h).symm
  rw [OTM.ostep, if_neg hnh, if_neg hns, OTM.plain, loopOTM_toTM,
    show (loopTM B.toTM).step (⟨Sum.inl B.accept, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool))
        = (⟨Sum.inr 1, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) from
      EnumLoop.loop_step_accept B.toTM l a r,
    loopOTM_wr_inl, hwrA]
  simp

/-- 交接（接受），「在家」形状。 -/
theorem loopOTM_ostep_accept (B : OTM Qb (Option Bool)) (O : List Bool → Bool)
    (haskA : B.ask ≠ B.accept) (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (bs : List Bool) (buf : List Bool) :
    (loopOTM B).ostep O
        (⟨homeAt (Sum.inl B.accept) bs, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
      = ⟨homeAt (Sum.inr 1) bs, buf⟩ := by
  cases bs with
  | nil => exact loopOTM_ostep_accept_gen B O haskA hwrA [none] none [] buf
  | cons b rest => exact loopOTM_ostep_accept_gen B O haskA hwrA [none] (some b) (pack rest) buf

/-- 交接（拒绝）：`inl B.reject` 一格 → 本机接受态 4（找到见证）。 -/
theorem loopOTM_ostep_reject_gen (B : OTM Qb (Option Bool)) (O : List Bool → Bool)
    (hne : B.reject ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) (buf : List Bool) :
    (loopOTM B).ostep O
        (⟨⟨Sum.inl B.reject, l, a, r⟩, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
      = ⟨⟨Sum.inr 4, l, a, r⟩, buf⟩ := by
  have hnh : ¬(loopOTM B).toTM.halted
      (⟨Sum.inl B.reject, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  have hns : ¬((⟨Sum.inl B.reject, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)).state
      = (loopOTM B).ask) := by
    rw [loopOTM_ask]
    exact fun h => haskR (Sum.inl.inj h).symm
  rw [OTM.ostep, if_neg hnh, if_neg hns, OTM.plain, loopOTM_toTM,
    show (loopTM B.toTM).step (⟨Sum.inl B.reject, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool))
        = (⟨Sum.inr 4, l, a, r⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) from
      EnumLoop.loop_step_reject B.toTM hne l a r,
    loopOTM_wr_inl, hwrR]
  simp

/-- 交接（拒绝），「在家」形状。 -/
theorem loopOTM_ostep_reject (B : OTM Qb (Option Bool)) (O : List Bool → Bool)
    (hne : B.reject ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (bs : List Bool) (buf : List Bool) :
    (loopOTM B).ostep O
        (⟨homeAt (Sum.inl B.reject) bs, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
      = ⟨homeAt (Sum.inr 4) bs, buf⟩ := by
  cases bs with
  | nil => exact loopOTM_ostep_reject_gen B O hne haskR hwrR [none] none [] buf
  | cons b rest => exact loopOTM_ostep_reject_gen B O hne haskR hwrR [none] (some b) (pack rest) buf

/-! ## 7. 一整轮：内层机接受 → 交接 → 自增 -/

/-- **一整轮（接受版）**：内层 `t` 步干净接受 → 交接 1 步 → 自增 `k₁` 步。 -/
theorem loopOTM_round_full (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (O : List Bool → Bool) (haskA : B.ask ≠ B.accept)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (bs s : List Bool) (t k₁ : ℕ) (buf : List Bool)
    (hbody : B.orun O t (ohomeAt B.start bs buf) = ohomeAt B.accept bs buf)
    (hsafe : ∀ i < t, (B.orun O i (ohomeAt B.start bs buf)).cfg.state ≠ B.accept ∧
      (B.orun O i (ohomeAt B.start bs buf)).cfg.state ≠ B.reject)
    (hround : (loopOTM B).orun O k₁
        (⟨homeAt (Sum.inr 1) bs, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
      = ⟨homeAt (Sum.inl B.start) s, buf⟩) :
    (loopOTM B).orun O (t + 1 + k₁)
        (⟨homeAt (Sum.inl B.start) bs, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
      = ⟨homeAt (Sum.inl B.start) s, buf⟩ := by
  have hinner := loopOTM_inner_to B hblank O bs t buf hbody hsafe
  rw [show t + 1 + k₁ = t + (1 + k₁) by omega, OTM.orun_add, hinner, OTM.orun_add,
    show (loopOTM B).orun O 1
        (⟨homeAt (Sum.inl B.accept) bs, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
        = ⟨homeAt (Sum.inr 1) bs, buf⟩ from loopOTM_ostep_accept B O haskA hwrA bs buf,
    hround]

/-- **一整轮（拒绝版）**：内层 `t` 步干净拒绝 → 交接 1 步 → 本机接受。 -/
theorem loopOTM_round_full_reject (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (O : List Bool → Bool) (hne : B.reject ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (bs : List Bool) (t : ℕ) (buf : List Bool)
    (hbody : B.orun O t (ohomeAt B.start bs buf) = ohomeAt B.reject bs buf)
    (hsafe : ∀ i < t, (B.orun O i (ohomeAt B.start bs buf)).cfg.state ≠ B.accept ∧
      (B.orun O i (ohomeAt B.start bs buf)).cfg.state ≠ B.reject) :
    (loopOTM B).orun O (t + 1)
        (⟨homeAt (Sum.inl B.start) bs, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
      = ⟨homeAt (Sum.inr 4) bs, buf⟩ := by
  have hinner := loopOTM_inner_to_reject B hblank O bs t buf hbody hsafe
  rw [show t + 1 = t + 1 by rfl, OTM.orun_add, hinner,
    show (loopOTM B).orun O 1
        (⟨homeAt (Sum.inl B.reject) bs, buf⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))
        = ⟨homeAt (Sum.inr 4) bs, buf⟩ from loopOTM_ostep_reject B O hne haskR hwrR bs buf]

/-! ## 8. 前缀版可达 -/

/-- 内层机预算接口（前缀形，带 oracle）：第 `k` 个候选（`k < K₀`）上 `B` 在 `≤ b` 步
干净**接受**（带子回原位、缓冲清空、之前不碰停机态）。 -/
def InnerAcceptPrefixO (B : OTM Qb (Option Bool)) (A : List Bool → Bool)
    (b m K₀ : ℕ) : Prop :=
  ∀ (k : ℕ), k < K₀ → ∀ s : List Bool, s.length = m →
    incN k (List.replicate m false) = some s →
      ∃ t, t ≤ b ∧ B.orun A t (ohomeAt B.start s []) = ohomeAt B.accept s [] ∧
        ∀ i < t, (B.orun A i (ohomeAt B.start s [])).cfg.state ≠ B.accept ∧
          (B.orun A i (ohomeAt B.start s [])).cfg.state ≠ B.reject

/-- **前缀可达性（OTM 版）**：只假设前 `K₀` 个候选都干净接受，就能把第 `k ≤ K₀` 个候选走到，
步数 `≤ k(b+2m+7)`。 -/
theorem loopOTM_run_prefix (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (haskA : B.ask ≠ B.accept) (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (A : List Bool → Bool) (b m K₀ : ℕ) (hacc : InnerAcceptPrefixO B A b m K₀) :
    ∀ k ≤ K₀, ∀ s : List Bool, incN k (List.replicate m false) = some s →
      ∃ K, K ≤ k * (b + 2 * m + 7) ∧
        (loopOTM B).orun A K
            (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
              OCfg (Qb ⊕ Fin 6) (Option Bool))
          = ⟨homeAt (Sum.inl B.start) s, []⟩ := by
  intro k
  induction k with
  | zero =>
    intro _ s hs
    have hs' : s = List.replicate m false := by simpa [incN] using hs.symm
    subst hs'
    exact ⟨0, by simp, rfl⟩
  | succ k ih =>
    intro hk s hs
    simp only [incN] at hs
    cases h' : incN k (List.replicate m false) with
    | none => simp [h'] at hs
    | some mid =>
      simp only [h', Option.bind_some] at hs
      obtain ⟨K1, hK1, hrun1⟩ := ih (by omega) mid h'
      have hlen : mid.length = m := by
        have := incN_length k (List.replicate m false) mid h'
        simpa using this
      obtain ⟨t, ht, hbody, hsafe⟩ := hacc k (by omega) mid hlen h'
      obtain ⟨k₁, hk₁, hround⟩ := loopOTM_orun_counter B A mid s hs []
      refine ⟨K1 + (t + 1 + k₁), ?_, ?_⟩
      · rw [hlen] at hk₁
        have hb : t + 1 + k₁ ≤ b + 2 * m + 7 := by omega
        calc K1 + (t + 1 + k₁) ≤ k * (b + 2 * m + 7) + (b + 2 * m + 7) := by omega
          _ = (k + 1) * (b + 2 * m + 7) := by ring
      · rw [show K1 + (t + 1 + k₁) = K1 + (t + 1 + k₁) from rfl, OTM.orun_add, hrun1]
        exact loopOTM_round_full B hblank A haskA hwrA mid s t k₁ [] hbody hsafe hround


/-! ## 9. 穷尽出口：溢出段的沿途状态 + `orun` -/

/-- 溢出段沿途状态都是 `inr 1`（写满后最后一步才落 `inr 2`）。 -/
theorem loop_overflow_states (B : TM Qb (Option Bool)) (L : List (Option Bool)) :
    ∀ (j i : ℕ), i < j + 2 →
      ∃ qc : Fin 6, qc ≠ 4 ∧ qc ≠ 2 ∧
        ((loopTM B).run i ⟨Sum.inr 1, L, some true,
          List.replicate j (some true)⟩).state = Sum.inr qc
  | 0, i, hi => by
    rw [Nat.zero_add] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact ⟨1, by decide, by decide, rfl⟩
    · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      subst hi'
      have hi2 : i' = 0 := by omega
      subst hi2
      have hstep : (loopTM B).run 1 ⟨Sum.inr 1, L, some true,
          List.replicate 0 (some true)⟩
          = ⟨Sum.inr 1, some false :: L, none, []⟩ := by
        simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
      rw [hstep]
      exact ⟨1, by decide, by decide, rfl⟩
  | j + 1, i, hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact ⟨1, by decide, by decide, rfl⟩
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      have hstep : (loopTM B).run 1 ⟨Sum.inr 1, L, some true,
          List.replicate (j + 1) (some true)⟩
          = ⟨Sum.inr 1, some false :: L, some true, List.replicate j (some true)⟩ := by
        rw [List.replicate_succ]
        simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
      rw [show i'.succ = 1 + i' by omega, TM.run_add, hstep]
      exact loop_overflow_states B (some false :: L) j i' (by omega)

/-- **溢出段（OTM 版）**：`homeAt (inr 1) (1^m)` 跑 `m+1` 步落到本机拒绝态，缓冲原样。 -/
theorem loopOTM_orun_overflow (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m : ℕ)
    (buf : List Bool) :
    (loopOTM B).orun A (m + 1)
        (⟨homeAt (Sum.inr 1) (List.replicate m true), buf⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))
      = (⟨⟨Sum.inr 2, List.replicate m (some false) ++ [none], none, []⟩, buf⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
  cases m with
  | zero =>
    have hst : ∀ i < 0 + 1, ∃ qc : Fin 6, qc ≠ 4 ∧ qc ≠ 2 ∧
        ((loopTM B.toTM).run i (homeAt (Sum.inr 1) (List.replicate 0 true))).state = Sum.inr qc := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨1, by decide, by decide, rfl⟩
    rw [loopOTM_orun_inr B A (homeAt (Sum.inr 1) (List.replicate 0 true)) buf 1 hst,
      EnumLoop.loop_overflow B.toTM 0]
  | succ k =>
    have hst : ∀ i < k + 1 + 1, ∃ qc : Fin 6, qc ≠ 4 ∧ qc ≠ 2 ∧
        ((loopTM B.toTM).run i (homeAt (Sum.inr 1) (List.replicate (k + 1) true))).state
          = Sum.inr qc := by
      intro i hi
      have hcfg : homeAt (Sum.inr 1) (List.replicate (k + 1) true)
          = (⟨Sum.inr 1, [none], some true, List.replicate k (some true)⟩ :
              Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
        rw [List.replicate_succ]
        simp [homeAt, homeT, pack, List.map]
      rw [hcfg]
      exact loop_overflow_states B.toTM [none] k i (by omega)
    rw [loopOTM_orun_inr B A (homeAt (Sum.inr 1) (List.replicate (k + 1) true)) buf
        (k + 1 + 1) hst, EnumLoop.loop_overflow B.toTM (k + 1)]

/-- **穷尽出口的整轮**：最后一个候选上内层机接受，则交接后计数器溢出。 -/
theorem loopOTM_round_overflow (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (A : List Bool → Bool) (haskA : B.ask ≠ B.accept)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (m t : ℕ) (buf : List Bool)
    (hbody : B.orun A t (ohomeAt B.start (List.replicate m true) buf)
      = ohomeAt B.accept (List.replicate m true) buf)
    (hsafe : ∀ i < t,
      (B.orun A i (ohomeAt B.start (List.replicate m true) buf)).cfg.state ≠ B.accept ∧
      (B.orun A i (ohomeAt B.start (List.replicate m true) buf)).cfg.state ≠ B.reject) :
    (loopOTM B).orun A (t + 1 + (m + 1))
        (⟨homeAt (Sum.inl B.start) (List.replicate m true), buf⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))
      = (⟨⟨Sum.inr 2, List.replicate m (some false) ++ [none], none, []⟩, buf⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
  have hinner := loopOTM_inner_to B hblank A (List.replicate m true) t buf hbody hsafe
  rw [show t + 1 + (m + 1) = t + (1 + (m + 1)) by omega, OTM.orun_add, hinner,
    OTM.orun_add,
    show (loopOTM B).orun A 1
        (⟨homeAt (Sum.inl B.accept) (List.replicate m true), buf⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))
        = ⟨homeAt (Sum.inr 1) (List.replicate m true), buf⟩ from
      loopOTM_ostep_accept B A haskA hwrA (List.replicate m true) buf,
    loopOTM_orun_overflow B A m buf]

/-- **找到见证（OTM 版）**：前缀版（只假设 `k < K₀` 的候选接受）。 -/
theorem loopOTM_run_found (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (b m K₀ : ℕ) (hacc : InnerAcceptPrefixO B A b m K₀)
    {k₀ : ℕ} (hk₀ : k₀ < K₀) {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.orun A t (ohomeAt B.start s₀ []) = ohomeAt B.reject s₀ [])
    (hsafe : ∀ i < t, (B.orun A i (ohomeAt B.start s₀ [])).cfg.state ≠ B.accept ∧
      (B.orun A i (ohomeAt B.start s₀ [])).cfg.state ≠ B.reject) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (loopOTM B).orun A K
          (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool))
        = ⟨homeAt (Sum.inr 4) s₀, []⟩ := by
  obtain ⟨K1, hK1, hrun1⟩ := loopOTM_run_prefix B hblank haskA hwrA A b m K₀ hacc
    k₀ (le_of_lt hk₀) s₀ hs₀
  refine ⟨K1 + (t + 1), by omega, ?_⟩
  rw [OTM.orun_add, hrun1]
  exact loopOTM_round_full_reject B hblank A hne haskR hwrR s₀ t [] hbody hsafe

/-- **全部试完（OTM 版）**：`2^m` 个候选上内层机都干净接受则计数器溢出、本机拒绝。 -/
theorem loopOTM_run_exhausted (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (haskA : B.ask ≠ B.accept) (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (A : List Bool → Bool) (b m : ℕ)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.orun A t (ohomeAt B.start bs []) = ohomeAt B.accept bs [] ∧
        ∀ i < t, (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.accept ∧
          (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.reject) :
    ∃ K, K ≤ (2 ^ m - 1) * (b + 2 * m + 7) + b + 1 + (m + 1) ∧
      (loopOTM B).orun A K
          (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool))
        = (⟨⟨Sum.inr 2, List.replicate m (some false) ++ [none], none, []⟩, []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
  have hlt : 2 ^ m - 1 < 2 ^ m := by
    have : 0 < 2 ^ m := pow_pos (by decide) m
    omega
  obtain ⟨s, hinc, hval, hlen⟩ := enum_candidates m (2 ^ m - 1) hlt
  have hs : s = List.replicate m true := by
    apply b2n_inj s (List.replicate m true)
    · rw [hlen]; simp
    · rw [hval, b2n_true]
  rw [hs] at hinc
  have hpre : InnerAcceptPrefixO B A b m (2 ^ m - 1) := by
    intro k _ bs hblen _
    exact hacc bs hblen
  obtain ⟨K1, hK1, hrun1⟩ := loopOTM_run_prefix B hblank haskA hwrA A b m (2 ^ m - 1) hpre
    (2 ^ m - 1) le_rfl (List.replicate m true) hinc
  obtain ⟨t, _ht, hbody, hsafe⟩ := hacc (List.replicate m true) (by simp)
  refine ⟨K1 + (t + 1 + (m + 1)), by omega, ?_⟩
  rw [OTM.orun_add, hrun1]
  exact loopOTM_round_overflow B hblank A haskA hwrA m t [] hbody hsafe

/-! ## 10. 空间：`ospc` 单调 + 两出口 `≤ m+2` -/

/-- `OCfg` 的空间 = 带子那部分的空间（缓冲不算，`OCfg` 里缓冲是只写的）。 -/
def ospc {Q Γ : Type} (c : OCfg Q Γ) : ℕ := c.cfg.space

/-- 单步空间最多涨一格（`ask` 那步一步都不涨）。 -/
theorem ospc_ostep_le_succ {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (O : List Bool → Bool) (c : OCfg Q Γ) : ospc (M.ostep O c) ≤ ospc c + 1 := by
  obtain ⟨cfg, buf⟩ := c
  rw [OTM.ostep]
  by_cases h : M.toTM.halted cfg
  · rw [if_pos h]; exact Nat.le_succ _
  · rw [if_neg h]
    by_cases ha : cfg.state = M.ask
    · rw [if_pos ha]; simp [ospc, OTM.answer, Cfg.space]
    · rw [if_neg ha, ospc, ospc, OTM.plain]
      exact step_space_le_succ M.toTM cfg

/-- 单步空间不降（单调）。 -/
theorem ospc_le_ostep_ospc {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (O : List Bool → Bool) (c : OCfg Q Γ) : ospc c ≤ ospc (M.ostep O c) := by
  obtain ⟨cfg, buf⟩ := c
  rw [OTM.ostep]
  by_cases h : M.toTM.halted cfg
  · rw [if_pos h]
  · rw [if_neg h]
    by_cases ha : cfg.state = M.ask
    · rw [if_pos ha]; simp [ospc, OTM.answer, Cfg.space]
    · rw [if_neg ha, ospc, ospc, OTM.plain]
      exact space_le_step_space M.toTM cfg

/-- `orun` 的 `ospc` 沿时间单调不降。 -/
theorem orun_ospc_le {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (c : OCfg Q Γ) : ∀ {i t : ℕ}, i ≤ t → ospc (M.orun O i c) ≤ ospc (M.orun O t c) := by
  intro i t h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine le_trans ih ?_
    rw [show i + (d + 1) = (i + d) + 1 by omega, OTM.orun_succ]
    exact ospc_le_ostep_ospc M O _

/-- **终点装得下 ⇒ 全程装得下**。 -/
theorem orun_ospc_le_of_final {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (O : List Bool → Bool) (c : OCfg Q Γ) {Bv t : ℕ}
    (hfin : ospc (M.orun O t c) ≤ Bv) : ∀ i ≤ t, ospc (M.orun O i c) ≤ Bv :=
  fun i hi => le_trans (orun_ospc_le M O c hi) hfin

/-- **两出口停机 + 全程空间 `≤ m+2`**：跑 `K` 步落在某个出口格局 `e`（接受出口带长度 `m`
的候选，或穷尽出口），则已停机且 `0..K` 每步空间都 `≤ m+2`。 -/
theorem loopOTM_halts_space (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m K : ℕ)
    {e : Cfg (Qb ⊕ Fin 6) (Option Bool)}
    (hK : (loopOTM B).orun A K
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨e, []⟩)
    (hexit : (∃ s : List Bool, e = homeAt (Sum.inr 4) s ∧ s.length = m) ∨
      e = ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none, []⟩) :
    (loopOTM B).toTM.halted e ∧
      ∀ i ≤ K, ospc ((loopOTM B).orun A i
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))) ≤ m + 2 := by
  refine ⟨?_, ?_⟩
  · rcases hexit with ⟨s, rfl, _⟩ | rfl
    · exact Or.inl (EnumLoop.homeAt_state_self (Sum.inr 4) s)
    · exact Or.inr rfl
  · have hfin : ospc ((loopOTM B).orun A K
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))) ≤ m + 2 := by
      rw [hK]
      rcases hexit with ⟨s, rfl, hslen⟩ | rfl
      · simp only [ospc]
        have h2 := homeAt_space_le (Sum.inr 4 : Qb ⊕ Fin 6) s
        omega
      · simp only [ospc]
        rw [loopRejectCfg_space m]
    exact orun_ospc_le_of_final (loopOTM B) A _ hfin

/-! ## 11. 反向：接受 ⟹ 某一轮内层机拒绝 -/

/-- 内层机接口（OTM 版）：每个长度 `m` 的候选从「在家」+空缓冲出发，`b` 步内首次停在
接受/拒绝态、带子回原位、**缓冲清空**。 -/
def CleanHaltsB_O (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m b : ℕ) : Prop :=
  ∀ (bs : List Bool), bs.length = m →
    ∃ t, t ≤ b ∧ (B.orun A t (ohomeAt B.start bs []) = ohomeAt B.accept bs [] ∨
          B.orun A t (ohomeAt B.start bs []) = ohomeAt B.reject bs []) ∧
      ∀ i < t, (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.accept ∧
               (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.reject

/-- 停机格的单步恒等（`ostep` 的第一分支）。 -/
theorem ostep_of_halted {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    {c : OCfg Q Γ} (h : M.toTM.halted c.cfg) : M.ostep O c = c := by
  rw [OTM.ostep, if_pos h]

/-- 只换状态那一格的格局还原（`Cfg` 的 eta）。 -/
theorem cfg_eta_of_state {Q Γ : Type} (c : Cfg Q Γ) {q : Q} (h : c.state = q) :
    c = ⟨q, c.left, c.head, c.right⟩ := by
  obtain ⟨q', l, a, r⟩ := c
  subst h
  rfl

/-- 反向不变量（OTM 版，四种形态）：

1. 内层机那半边正在跑某个候选（`wrapOCfg (B.orun i …)`，`i ≤ t`，`t` 是首次停机时刻，
   接受或拒绝都可能）；
2. 计数器那半边正在自增（`run j (homeAt (inr 1) bs)`，`j < k₁`，沿途状态都是 `inr 0/1/3`）；
3. 本机已接受（`homeAt (inr 4) bs`，且**带着见证**：内层机在这个候选上拒绝）；
4. 本机已拒绝（`inr 2`，溢出）。 -/
def oreInv (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m : ℕ)
    (c : OCfg (Qb ⊕ Fin 6) (Option Bool)) : Prop :=
  (∃ (bs : List Bool) (t i : ℕ), bs.length = m ∧ i ≤ t ∧
      (B.orun A t (ohomeAt B.start bs []) = ohomeAt B.accept bs [] ∨
       B.orun A t (ohomeAt B.start bs []) = ohomeAt B.reject bs []) ∧
      (∀ j < t, (B.orun A j (ohomeAt B.start bs [])).cfg.state ≠ B.accept ∧
                (B.orun A j (ohomeAt B.start bs [])).cfg.state ≠ B.reject) ∧
      c = wrapOCfg (B.orun A i (ohomeAt B.start bs [])))
  ∨ (∃ (bs : List Bool) (j k₁ : ℕ), bs.length = m ∧ j < k₁ ∧
      c = (⟨(loopTM B.toTM).run j (homeAt (Sum.inr 1) bs), []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool)) ∧
      (∀ i < k₁, ∃ qc : Fin 6, qc ≠ 4 ∧ qc ≠ 2 ∧
        ((loopTM B.toTM).run i (homeAt (Sum.inr 1) bs)).state = Sum.inr qc) ∧
      ((∃ bs', bs'.length = m ∧
          (loopTM B.toTM).run k₁ (homeAt (Sum.inr 1) bs) = homeAt (Sum.inl B.start) bs')
       ∨ ((loopTM B.toTM).run k₁ (homeAt (Sum.inr 1) bs)).state = Sum.inr 2))
  ∨ (∃ (bs : List Bool) (t : ℕ), bs.length = m ∧ c.cfg = homeAt (Sum.inr 4) bs ∧
      B.orun A t (ohomeAt B.start bs []) = ohomeAt B.reject bs [])
  ∨ c.cfg.state = (Sum.inr 2 : Qb ⊕ Fin 6)

/-- 起点满足不变量。 -/
theorem oreInv_zero (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m b : ℕ)
    (hc : CleanHaltsB_O B A m b) :
    oreInv B A m (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
      OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
  obtain ⟨t, _, hstop, hsafe⟩ := hc (List.replicate m false) (by simp)
  refine Or.inl ⟨List.replicate m false, t, 0, by simp, Nat.zero_le t, hstop, hsafe, ?_⟩
  rw [show B.orun A 0 (ohomeAt B.start (List.replicate m false) [])
      = ohomeAt B.start (List.replicate m false) [] from rfl, wrapOCfg_ohomeAt]
  rfl

/-- 不变量一步保持。 -/
theorem oreInv_step (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b)
    {c : OCfg (Qb ⊕ Fin 6) (Option Bool)} (hinv : oreInv B A m c) :
    oreInv B A m ((loopOTM B).ostep A c) := by
  rcases hinv with ⟨bs, t, i, hlen, hit, hstop, hsafe, heq⟩
    | ⟨bs, j, k₁, hlen, hjk, heq, hshape, hend⟩
    | ⟨bs, t, hlen, heq, hbody⟩
    | hstate
  · -- 形态 1：内层机那半边
    by_cases hlt : i < t
    · have hA := (hsafe i hlt).1
      have hR := (hsafe i hlt).2
      refine Or.inl ⟨bs, t, i + 1, hlen, by omega, hstop, hsafe, ?_⟩
      rw [heq, loopOTM_ostep_wrap B hblank A _ hA hR,
        OTM.orun_succ (M := B) A i (ohomeAt B.start bs [])]
    · have hit' : i = t := by omega
      subst hit'
      rcases hstop with hacc | hrej
      · -- 内层接受 ⇒ 进计数器
        have hc_eq : c = (⟨homeAt (Sum.inl B.accept) bs, []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
          rw [heq, hacc, wrapOCfg_ohomeAt]
          rfl
        rcases hinc : inc bs with _ | bs'
        · -- 全 1：溢出
          have hrep : bs = List.replicate m true := inc_none_eq_replicate hlen hinc
          subst hrep
          have hst1 : ∀ i < m + 1, ∃ qc : Fin 6, qc ≠ 4 ∧ qc ≠ 2 ∧
              ((loopTM B.toTM).run i (homeAt (Sum.inr 1) (List.replicate m true))).state
                = Sum.inr qc := by
            intro i hi
            cases m with
            | zero =>
              have hi0 : i = 0 := by omega
              subst hi0
              exact ⟨1, by decide, by decide, rfl⟩
            | succ k =>
              have hcfg : homeAt (Sum.inr 1) (List.replicate (k + 1) true)
                  = (⟨Sum.inr 1, [none], some true, List.replicate k (some true)⟩ :
                      Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
                rw [List.replicate_succ]
                simp [homeAt, homeT, pack, List.map]
              rw [hcfg]
              exact loop_overflow_states B.toTM [none] k i (by omega)
          have hk₁pos : 0 < m + 1 := by omega
          refine Or.inr (Or.inl ⟨List.replicate m true, 0, m + 1, by simp, hk₁pos, ?_, hst1,
            Or.inr ?_⟩)
          · rw [hc_eq, loopOTM_ostep_accept B A haskA hwrA (List.replicate m true) []]
            rfl
          · rw [EnumLoop.loop_overflow B.toTM m]
        · -- 进位：交回下一轮起点
          obtain ⟨k₁, hk₁, hkpos, hrun, hshape'⟩ := loop_counter_states B.toTM bs bs' hinc
          have hlen' : bs'.length = m := by
            rw [← hlen]; exact inc_length bs bs' hinc
          refine Or.inr (Or.inl ⟨bs, 0, k₁, hlen, hkpos, ?_, hshape',
            Or.inl ⟨bs', hlen', by simpa using hrun⟩⟩)
          rw [hc_eq, loopOTM_ostep_accept B A haskA hwrA bs []]
          rfl
      · -- 内层拒绝 ⇒ 本机接受（带见证）
        refine Or.inr (Or.inr (Or.inl ⟨bs, i, hlen, ?_, hrej⟩))
        rw [heq, hrej, wrapOCfg_ohomeAt]
        simp only [ohomeAt]
        rw [loopOTM_ostep_reject B A hne haskR hwrR bs []]
  · -- 形态 2：计数器那半边
    obtain ⟨qc, h4, h2, hst⟩ := hshape j hjk
    have heta := cfg_eta_of_state ((loopTM B.toTM).run j (homeAt (Sum.inr 1) bs)) hst
    have hstepc : (loopOTM B).ostep A c
        = (⟨(loopTM B.toTM).run (j + 1) (homeAt (Sum.inr 1) bs), []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
      rw [heq, heta,
        loopOTM_ostep_inr B A qc h4 h2 ((loopTM B.toTM).run j (homeAt (Sum.inr 1) bs)).left
          ((loopTM B.toTM).run j (homeAt (Sum.inr 1) bs)).head
          ((loopTM B.toTM).run j (homeAt (Sum.inr 1) bs)).right [],
        TM.run_succ (loopTM B.toTM) j (homeAt (Sum.inr 1) bs)]
      rw [← heta]
    by_cases hlt : j + 1 < k₁
    · refine Or.inr (Or.inl ⟨bs, j + 1, k₁, hlen, hlt, hstepc, hshape, hend⟩)
    · have hjeq : j + 1 = k₁ := by omega
      subst hjeq
      rcases hend with ⟨bs', hlen', hk₁⟩ | hst2
      · -- 终点是下一轮起点 ⇒ 转入形态 1（`i = 0`）
        obtain ⟨t', _, hstop', hsafe'⟩ := hc bs' hlen'
        refine Or.inl ⟨bs', t', 0, hlen', Nat.zero_le _, hstop', hsafe', ?_⟩
        rw [hstepc, hk₁, home_OCfg_eq_wrap]
        rfl
      · -- 终点是溢出 ⇒ 形态 4
        refine Or.inr (Or.inr (Or.inr ?_))
        rw [hstepc]
        exact hst2
  · -- 形态 3：已接受，永驻
    have hhalt : (loopOTM B).toTM.halted c.cfg := by
      rw [heq]
      exact Or.inl (EnumLoop.homeAt_state_self (Sum.inr 4) bs)
    refine Or.inr (Or.inr (Or.inl ⟨bs, t, hlen, ?_, hbody⟩))
    rw [ostep_of_halted (loopOTM B) A hhalt]
    exact heq
  · -- 形态 4：已拒绝（溢出），永驻
    have hhalt : (loopOTM B).toTM.halted c.cfg := Or.inr hstate
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [ostep_of_halted (loopOTM B) A hhalt]
    exact hstate

/-- 不变量沿轨迹不变。 -/
theorem oreInv_all (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b) (K : ℕ) :
    oreInv B A m ((loopOTM B).orun A K
      (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
        OCfg (Qb ⊕ Fin 6) (Option Bool))) := by
  induction K with
  | zero => exact oreInv_zero B A m b hc
  | succ K ih =>
    rw [OTM.orun_succ]
    exact oreInv_step B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc ih

/-- **反向定理：本机停在接受态 ⇒ 某个长度 `m` 的候选上内层机拒绝**。 -/
theorem loopOTM_accepts_only_on_reject (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b)
    {K : ℕ} {s : List Bool}
    (hK : (loopOTM B).orun A K
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨homeAt (Sum.inr 4) s, []⟩) :
    ∃ (k t : ℕ), k < 2 ^ m ∧ incN k (List.replicate m false) = some s ∧
      B.orun A t (ohomeAt B.start s []) = ohomeAt B.reject s [] := by
  have hinv := oreInv_all B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc K
  rw [hK] at hinv
  rcases hinv with ⟨bs, t, i, hlen, hit, hstop, hsafe, heq⟩
    | ⟨bs, j, k₁, hlen, hjk, heq, hshape, hend⟩
    | ⟨bs, t, hlen, heq, hbody⟩
    | hstate
  · -- 形态 1：状态在 `inl` 半边，与终点 `inr 4` 冲突
    have h := congrArg (fun x => x.cfg.state) heq
    simp [wrapOCfg, EnumLoop.wrapInl, EnumLoop.homeAt_state_self] at h
  · -- 形态 2：计数器段的状态是 `inr qc`（`qc ≠ 4`），与 `inr 4` 冲突
    exfalso
    obtain ⟨qc, h4, h2, hst⟩ := hshape j hjk
    have hcong := congrArg (fun x => x.cfg.state) heq
    simp only [EnumLoop.homeAt_state_self] at hcong
    rw [hst] at hcong
    exact h4 (Sum.inr.inj hcong).symm
  · -- 形态 3：见证就在手边
    have hs : s = bs := (EnumLoop.homeAt_inj heq).2
    have hlt : b2n bs < 2 ^ m := by
      have := b2n_lt bs
      rwa [hlen] at this
    obtain ⟨s', hinc', hval', hlen'⟩ := enum_candidates m (b2n bs) hlt
    have hs' : s' = bs := b2n_inj s' bs (by rw [hlen', hlen]) hval'
    have hinc'' : incN (b2n bs) (List.replicate m false) = some bs := by
      rw [hs'] at hinc'; exact hinc'
    refine ⟨b2n bs, t, hlt, ?_, ?_⟩
    · rw [hs]; exact hinc''
    · rw [hs]; exact hbody
  · -- 形态 4：状态是 `inr 2`，与 `inr 4` 冲突
    exfalso
    have h1 : ({ cfg := homeAt (Sum.inr 4) s, buf := [] } :
        OCfg (Qb ⊕ Fin 6) (Option Bool)).cfg.state = (Sum.inr 4 : Qb ⊕ Fin 6) :=
      EnumLoop.homeAt_state_self (Sum.inr 4) s
    have hbad : (Sum.inr 4 : Qb ⊕ Fin 6) = Sum.inr 2 := h1.symm.trans hstate
    exact absurd (Sum.inr.inj hbad) (by decide)


/-! ## 12. 判定定理 + 两出口的空间账 -/

/-- 内层机在某个时刻拒绝 ⇒ 它的**首次停机**就是拒绝（接受/拒绝互为永驻点，不会换）。 -/
theorem clean_reject_of_orun_reject (B : OTM Qb (Option Bool)) (A : List Bool → Bool)
    (hne : B.accept ≠ B.reject) (m b : ℕ) (hc : CleanHaltsB_O B A m b)
    {s : List Bool} (hlen : s.length = m) {t : ℕ}
    (hbody : B.orun A t (ohomeAt B.start s []) = ohomeAt B.reject s []) :
    ∃ t', t' ≤ b ∧ B.orun A t' (ohomeAt B.start s []) = ohomeAt B.reject s [] ∧
      ∀ i < t', (B.orun A i (ohomeAt B.start s [])).cfg.state ≠ B.accept ∧
                 (B.orun A i (ohomeAt B.start s [])).cfg.state ≠ B.reject := by
  obtain ⟨t', ht', hdisj, hsafe⟩ := hc s hlen
  rcases hdisj with hacc | hrej
  · exfalso
    have hst' : (B.orun A t' (ohomeAt B.start s [])).cfg.state = B.accept := by
      rw [hacc]; exact EnumLoop.homeAt_state_self B.accept s
    have hst : (B.orun A t (ohomeAt B.start s [])).cfg.state = B.reject := by
      rw [hbody]; exact EnumLoop.homeAt_state_self B.reject s
    rcases le_total t' t with hle | hle
    · have hf : B.orun A t (ohomeAt B.start s []) = B.orun A t' (ohomeAt B.start s []) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, OTM.orun_add]
        exact OTM.orun_of_halted (M := B) A (Or.inl hst') d
      rw [hf, hst'] at hst
      exact hne hst
    · have hf : B.orun A t' (ohomeAt B.start s []) = B.orun A t (ohomeAt B.start s []) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, OTM.orun_add]
        exact OTM.orun_of_halted (M := B) A (Or.inr hst) d
      rw [hf, hst] at hst'
      exact hne hst'.symm
  · exact ⟨t', ht', hrej, hsafe⟩

/-- **走 `k` 轮：要么回到第 `k` 个候选的起点，要么早就接受了**（带步数上界）。 -/
theorem loopOTM_walk (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b) :
    ∀ (k : ℕ) (s : List Bool), incN k (List.replicate m false) = some s →
      ∃ (K : ℕ) (s' : List Bool), K ≤ k * (b + 2 * m + 7) ∧
        (((loopOTM B).orun A K
            (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
              OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨homeAt (Sum.inl B.start) s', []⟩ ∧ s' = s) ∨
         ((loopOTM B).orun A K
            (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
              OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨homeAt (Sum.inr 4) s', []⟩))
  | 0, s, h => by
    have hs : s = List.replicate m false := by simpa [incN] using h.symm
    subst hs
    exact ⟨0, List.replicate m false, by simp, Or.inl ⟨rfl, rfl⟩⟩
  | k + 1, s, h => by
    simp only [incN] at h
    cases h' : incN k (List.replicate m false) with
    | none => simp [h'] at h
    | some mid =>
      simp only [h', Option.bind_some] at h
      obtain ⟨K₁, s', hK₁, hres⟩ := loopOTM_walk B hblank hne haskA haskR hwrA hwrR A m b hc
        k mid h'
      have hstep : k * (b + 2 * m + 7) + (b + 2 * m + 7)
          = (k + 1) * (b + 2 * m + 7) := by ring
      rcases hres with ⟨hrun, hs'⟩ | hacc
      · have hrun' : (loopOTM B).orun A K₁
            (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
              OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨homeAt (Sum.inl B.start) mid, []⟩ := by
          rw [hrun, hs']
        have hlen : mid.length = m := by
          have := incN_length k (List.replicate m false) mid h'
          simpa using this
        obtain ⟨t, ht, hdisj, hsafe⟩ := hc mid hlen
        rcases hdisj with haccmid | hrejmid
        · obtain ⟨k₁, hk₁, hround⟩ := loopOTM_orun_counter B A mid s h []
          refine ⟨K₁ + (t + 1 + k₁), s, ?_, Or.inl ⟨?_, rfl⟩⟩
          · have h4 : k₁ ≤ 2 * m + 6 := by rw [hlen] at hk₁; exact hk₁
            omega
          · rw [OTM.orun_add, hrun']
            exact loopOTM_round_full B hblank A haskA hwrA mid s t k₁ [] haccmid hsafe hround
        · refine ⟨K₁ + (t + 1), mid, ?_, Or.inr ?_⟩
          · omega
          · rw [OTM.orun_add, hrun']
            exact loopOTM_round_full_reject B hblank A hne haskR hwrR mid t [] hrejmid hsafe
      · exact ⟨K₁, s', by omega, Or.inr hacc⟩

/-- **存在被拒候选 ⇒ 本机接受**（无前缀前提，只靠「每个候选都干净停机」）。 -/
theorem loopOTM_some_reject_accepts (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b)
    {k₀ : ℕ} {s : List Bool} (hinc : incN k₀ (List.replicate m false) = some s)
    {t : ℕ} (hbody : B.orun A t (ohomeAt B.start s []) = ohomeAt B.reject s []) :
    ∃ (K : ℕ) (s' : List Bool), (loopOTM B).orun A K
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨homeAt (Sum.inr 4) s', []⟩ := by
  obtain ⟨K₁, s', _, hres⟩ := loopOTM_walk B hblank hne haskA haskR hwrA hwrR A m b hc k₀ s hinc
  rcases hres with ⟨hrun, hs'⟩ | hacc
  · have hrun' : (loopOTM B).orun A K₁
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨homeAt (Sum.inl B.start) s, []⟩ := by
      rw [hrun, hs']
    have hlen : s.length = m := by
      have := incN_length k₀ (List.replicate m false) s hinc
      simpa using this
    obtain ⟨t', _, hrej, hsafe⟩ := clean_reject_of_orun_reject B A hne.symm m b hc hlen hbody
    refine ⟨K₁ + (t' + 1), s, ?_⟩
    rw [OTM.orun_add, hrun']
    exact loopOTM_round_full_reject B hblank A hne haskR hwrR s t' [] hrej hsafe
  · exact ⟨K₁, s', hacc⟩

/-- **判定定理**：在内层机接口下，本机接受 ⟺ 存在长度 `m` 的被拒候选。 -/
theorem loopOTM_accepts_iff (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b) :
    (∃ (K : ℕ) (s : List Bool), (loopOTM B).orun A K
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨homeAt (Sum.inr 4) s, []⟩)
    ↔ (∃ (k t : ℕ) (s : List Bool), k < 2 ^ m ∧
        incN k (List.replicate m false) = some s ∧
        B.orun A t (ohomeAt B.start s []) = ohomeAt B.reject s []) := by
  constructor
  · rintro ⟨K, s, hK⟩
    obtain ⟨k, t, hk, hinc, hbody⟩ :=
      loopOTM_accepts_only_on_reject B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc hK
    exact ⟨k, t, s, hk, hinc, hbody⟩
  · rintro ⟨k₀, t, s, hk₀, hinc, hbody⟩
    exact loopOTM_some_reject_accepts B hblank hne haskA haskR hwrA hwrR A m b hc hinc hbody

/-! ## 13. 两出口的空间半句（非空，出自 §8/§9） -/

/-- **找到见证出口：停机 + 全程空间 `≤ m+2`**。 -/
theorem loopOTM_found_halt_space (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (b m K₀ : ℕ) (hacc : InnerAcceptPrefixO B A b m K₀)
    {k₀ : ℕ} (hk₀ : k₀ < K₀) {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.orun A t (ohomeAt B.start s₀ []) = ohomeAt B.reject s₀ [])
    (hsafe : ∀ i < t, (B.orun A i (ohomeAt B.start s₀ [])).cfg.state ≠ B.accept ∧
      (B.orun A i (ohomeAt B.start s₀ [])).cfg.state ≠ B.reject) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (loopOTM B).toTM.halted ((loopOTM B).orun A K
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))).cfg ∧
      ∀ i ≤ K, ospc ((loopOTM B).orun A i
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))) ≤ m + 2 := by
  obtain ⟨K, hK, hrun⟩ := loopOTM_run_found B hblank hne haskA haskR hwrA hwrR A b m K₀ hacc
    hk₀ hs₀ ht hbody hsafe
  have hlen : s₀.length = m := by
    have := incN_length k₀ (List.replicate m false) s₀ hs₀
    simpa using this
  refine ⟨K, hK, ?_, ?_⟩
  · rw [hrun]
    exact Or.inl (EnumLoop.homeAt_state_self (Sum.inr 4) s₀)
  · refine orun_ospc_le_of_final (loopOTM B) A _ ?_
    rw [hrun]
    simp only [ospc]
    have h2 := homeAt_space_le (Sum.inr 4 : Qb ⊕ Fin 6) s₀
    omega

/-- **全部试完出口：停机 + 全程空间 `≤ m+2`**。 -/
theorem loopOTM_exhausted_halt_space (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (haskA : B.ask ≠ B.accept) (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (A : List Bool → Bool) (b m : ℕ)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.orun A t (ohomeAt B.start bs []) = ohomeAt B.accept bs [] ∧
        ∀ i < t, (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.accept ∧
          (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.reject) :
    ∃ K, K ≤ (2 ^ m - 1) * (b + 2 * m + 7) + b + 1 + (m + 1) ∧
      (loopOTM B).toTM.halted ((loopOTM B).orun A K
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))).cfg ∧
      ∀ i ≤ K, ospc ((loopOTM B).orun A i
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))) ≤ m + 2 := by
  obtain ⟨K, hK, hrun⟩ := loopOTM_run_exhausted B hblank haskA hwrA A b m hacc
  refine ⟨K, hK, ?_, ?_⟩
  · rw [hrun]
    exact Or.inr rfl
  · refine orun_ospc_le_of_final (loopOTM B) A _ ?_
    rw [hrun]
    simp only [ospc]
    rw [loopRejectCfg_space m]

end EnumLoopOracle
end PvsNP
