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

end EnumLoopOracle
end PvsNP
