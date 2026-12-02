/-
# L7cs · 通用 k 第二、三组 leg：`rew2–rew5` 一条 + `readS`

交接卡：`CARD_L7cs_rew与readS通用.md`。只新增，不改已有文件。

**组一** `legs_rew_general`：`rew2/rew3/rew4/rew5` 四段回首页机**完全同构**
（`Mph k v s'` 在这四个相位上都定义为 `rewindV3TM`，`Qph k` 也全是 `RewindV3TM.St`），
故一条定义同时交出四个 `Leg`。`m = xs.length + 1`，**不随 k 变**（带面长类，非块宽类）。

**组二** `legS_general`：照 `legH_general` 同构照抄，前提换 `s' < 2^k`。
`preVal k [] v [] s'` 宽 `1 + (1 + k + 1) + 1 + (k + 1) = 2k + 5`，
读状态机收尾 `m = (2k+5) + 1 + (k+1) + 1 - 1 = 3k + 7`（k=1 退化 10）。

## 关于「沿途恒 go」

`RewindV3TM.rewindV3_not_halted_before` 本身就是那条引理（`∀ i ≤ xs.length+1, state = go`），
且**对任意 `Γ` 成立**，与 k 无关——这正是四段能共用的原因。下面 `rew_general_hne`
只是把它翻成 `Leg.hne` 需要的 `≠ accept ∧ ≠ reject` 形状，一次证、五处（含 rew1）可用。
-/

import PvsNP.StepTMV2General
import PvsNP.StepTMV2Run
import PvsNP.StepBridges
import PvsNP.ReadNotHalted
import PvsNP.RewindNotHalted

namespace PvsNP
namespace LegGeneral2

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2 (Ph Leg)

set_option autoImplicit false

/-! ## 1. 组一：一条「沿途恒 go」，四段共用 -/

/-- **组一共享引理（hne 形状）**：`xs.length+1` 步内恒 `.go`，故不撞 accept/reject。 -/
theorem rew_general_hne (xs : List (Option V3Sym)) (a : Option V3Sym)
    (M R : List (Option V3Sym))
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    ∀ i, i ≤ xs.length + 1 →
      (RewindV3TM.rewindV3TM.run i
          (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
            Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.accept ∧
      (RewindV3TM.rewindV3TM.run i
          (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
            Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.reject := by
  intro i hi
  rw [RewindV3TM.rewindV3_not_halted_before xs a M R hxs ha han i hi]
  exact ⟨(by intro hh; cases hh), (by intro hh; cases hh)⟩

/-- **组一共享引理（hacc 形状）**：`xs.length+2` 步恰 accept。 -/
theorem rew_general_hacc (xs : List (Option V3Sym)) (a : Option V3Sym)
    (M R : List (Option V3Sym))
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    (RewindV3TM.rewindV3TM.run (xs.length + 1 + 1)
        (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
          Cfg RewindV3TM.St (Option V3Sym))).state = RewindV3TM.rewindV3TM.accept := by
  rw [show xs.length + 1 + 1 = xs.length + 2 from by omega,
    RewindV3TM.rewindV3_run xs a M R hxs ha han]
  rfl

/-- **组一**：`rew2/rew3/rew4/rew5` 四段，一条证明同时交出（四者同构）。
`m = xs.length + 1`，与 `k` 无关。 -/
def legs_rew_general (k v s' : ℕ) (xs : List (Option V3Sym)) (a : Option V3Sym)
    (M R : List (Option V3Sym))
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    Leg (StepTMV2General.stepV2 k v s') Ph.rew2
        ⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ ×
      Leg (StepTMV2General.stepV2 k v s') Ph.rew3
        ⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ ×
      Leg (StepTMV2General.stepV2 k v s') Ph.rew4
        ⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ ×
      Leg (StepTMV2General.stepV2 k v s') Ph.rew5
        ⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :=
  ⟨⟨xs.length + 1, rew_general_hne xs a M R hxs ha han,
      rew_general_hacc xs a M R hxs ha han⟩,
   ⟨xs.length + 1, rew_general_hne xs a M R hxs ha han,
      rew_general_hacc xs a M R hxs ha han⟩,
   ⟨xs.length + 1, rew_general_hne xs a M R hxs ha han,
      rew_general_hacc xs a M R hxs ha han⟩,
   ⟨xs.length + 1, rew_general_hne xs a M R hxs ha han,
      rew_general_hacc xs a M R hxs ha han⟩⟩

/-- **组一步数闭式**：四段 `m` 全等于 `xs.length + 1`（k 无关）。 -/
theorem legs_rew_general_m (k v s' : ℕ) (xs : List (Option V3Sym)) (a : Option V3Sym)
    (M R : List (Option V3Sym))
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    (legs_rew_general k v s' xs a M R hxs ha han).1.m = xs.length + 1 ∧
    (legs_rew_general k v s' xs a M R hxs ha han).2.1.m = xs.length + 1 ∧
    (legs_rew_general k v s' xs a M R hxs ha han).2.2.1.m = xs.length + 1 ∧
    (legs_rew_general k v s' xs a M R hxs ha han).2.2.2.m = xs.length + 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. 组二：`readS` 段 `∀ k`（与 `legH_general` 同构） -/

/-- `preVal k [] v [] s'` 宽 `2k+5`（`start / hd / sep` 三桩 + 两段 k 位 + 两 `sep`）。 -/
theorem preVal_nil_length (k v s' : ℕ) :
    (ReadStateV3TM.preVal k [] v [] s').length = 2 * k + 5 := by
  simp [ReadStateV3TM.preVal, ReadStateV3TM.preList, TapeV3.cells,
    TapeV3.bits_length, TapeV3.cell_length]
  all_goals omega

/-- 通用 `readS` 段：`m = 3k+7`，第 `3k+8` 步恰 accept（k=1 时 10 / 11）。 -/
def legS_general (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hs : s' < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.readS
      (ReadStateV3TM.initCfg k [] v [] s' []) where
  m := 3 * k + 7
  hne := by
    have _hk := hk
    intro i hi
    have hlen : (ReadStateV3TM.preVal k [] v [] s').length = 2 * k + 5 :=
      preVal_nil_length k v s'
    have hi' : i ≤ (ReadStateV3TM.preVal k [] v [] s').length + 1
        + (TapeV3.cell k s').length := by
      rw [hlen, TapeV3.cell_length]
      omega
    have h := ReadNotHalted.readStateV3_not_halted_before k [] v [] s' [] i hi'
    change ((ReadStateV3TM.readStateV3TM k).run i
        (ReadStateV3TM.initCfg k [] v [] s' [])).state
        ≠ (ReadStateV3TM.readStateV3TM k).accept ∧
      ((ReadStateV3TM.readStateV3TM k).run i
        (ReadStateV3TM.initCfg k [] v [] s' [])).state
        ≠ (ReadStateV3TM.readStateV3TM k).reject
    exact ⟨fun hacc => h (Or.inl hacc), fun hrej => h (Or.inr hrej)⟩
  hacc := by
    have hlen : (ReadStateV3TM.preVal k [] v [] s').length = 2 * k + 5 :=
      preVal_nil_length k v s'
    have h := StepBridges.readStateV3_run_cfg k [] v [] s' [] hs
    rw [show (ReadStateV3TM.preVal k [] v [] s').length + 1
        + (TapeV3.cell k s').length + 1 = (3 * k + 7) + 1 from by
      rw [hlen, TapeV3.cell_length]
      omega] at h
    change ((ReadStateV3TM.readStateV3TM k).run (3 * k + 7 + 1)
        (ReadStateV3TM.initCfg k [] v [] s' [])).state
      = (ReadStateV3TM.readStateV3TM k).accept
    exact congrArg Cfg.state h

/-- 段长就是 `3k+7`（k=1 给 10）。 -/
theorem legS_general_m (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hs : s' < 2 ^ k) :
    (legS_general k hk v s' hs).m = 3 * k + 7 := rfl

/-! ## 3. 公理表 -/

#print axioms rew_general_hne
#print axioms rew_general_hacc
#print axioms legs_rew_general
#print axioms legs_rew_general_m
#print axioms preVal_nil_length
#print axioms legS_general
#print axioms legS_general_m

end LegGeneral2
end PvsNP
