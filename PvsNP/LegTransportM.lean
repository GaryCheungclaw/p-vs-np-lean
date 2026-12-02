/-
# L7dj · 直接构造八条 `Leg`，收口 `stepV2_run_general_fully_closed`

交接卡：`CARD_L7dj_transport_m.md`。只新增，不改已有文件。

`card` 原计划走路线 ①（`leg_transport_m`），但 `Leg.transport` 的 by-block 在
dependent elimination 后 `.m` 不透明（`subst` 产生的 cast 不 ι-归约），故转**路线 ②**：
不用 `Leg.transport`，直接对每个相位的流水线入口 `c2g…c9g` 用 `Leg.mk` 现造一条
`Leg`，`m` 逐条显式给（`2k+5 / 1 / 3k+7 / k+3 / k+1 / k+2 / 2k+4 / 2k+4`），
`hne / hacc` 借助 L7cx2 的 `c2g_eq … c9g_eq` 搬回 frozen 模板的 `initCfg`，
再用 `legH_general / legS_general / leg_writeH_general / leg_writeS_general`
与 `rew_general_hne / rew_general_hacc` 收口。入口写**字面**步数（`2*k+5` 等），
故每条 `.m` 都是 `rfl`，`stepV2_run_general_closed` 的八条 `m` 前提全部 `rfl` 关闭。

## 结果

`stepV2_run_general_fully_closed k hk v s' hv hs`：**不带任何 `c*_eq` 前提**
（`c*_eq` 是本文件内引用的已证定理，不是假设），总步数 `12k+36`。
-/

import PvsNP.StepV2RunGeneralBridge
import PvsNP.LegGeneral2
import PvsNP.LegGeneral3

namespace PvsNP
namespace StepV2RunGeneral

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2 (Ph Leg Chain SameTape nextCfg phaseTM runSt)
open PvsNP.StepV2RunGeneralBridge

set_option autoImplicit false

/-! ## 1. 回首页三段的带面记法（与 `c5g_eq / c7g_eq / c9g_eq` 的右端逐字一致） -/

/-- `rew3` 入口左段：`sep :: (bits v).reverse ++ [hd]`，长 `k+2`。 -/
def xs3 (k v : ℕ) : List (Option V3Sym) :=
  some V3Sym.sep ::
    ((TapeV3.bits k v).reverse.map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd])

/-- `rew4` 入口左段：`(bits v).reverse ++ [hd]`，长 `k+1`。 -/
def xs4 (k v : ℕ) : List (Option V3Sym) :=
  (TapeV3.bits k v).reverse.map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]

/-- `rew5` 入口左段：`(bits s').reverse ++ endCfg :: sep :: ((bits v).reverse ++ [hd])`，长 `2k+3`。 -/
def xs5 (k v s' : ℕ) : List (Option V3Sym) :=
  (TapeV3.bits k s').reverse.map (fun b => some (V3Sym.b b))
    ++ (some V3Sym.endCfg :: some V3Sym.sep :: xs4 k v)

theorem xs3_length (k v : ℕ) : (xs3 k v).length = k + 2 := by
  simp [xs3, TapeV3.bits_length]

theorem xs4_length (k v : ℕ) : (xs4 k v).length = k + 1 := by
  simp [xs4, TapeV3.bits_length]

theorem xs5_length (k v s' : ℕ) : (xs5 k v s').length = 2 * k + 3 := by
  simp [xs5, xs4, TapeV3.bits_length]
  omega

/-! ## 2. 八条 `Leg`（入口字面、`m` 字面） -/

/-- `readH`：入口 `c2g` → 读头机 `initCfg`，`m = 2k+5`。 -/
def L2 (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.readH (c2g k v s') where
  m := 2 * k + 5
  hne := by
    intro i hi
    rw [c2g_eq k v s']
    exact (LegGeneral.legH_general k hk v s' hv).hne i hi
  hacc := by
    rw [c2g_eq k v s']
    exact (LegGeneral.legH_general k hk v s' hv).hacc

/-- `rew2`：入口 `c3g k v s' (2k+5)`，`m = 1`。 -/
def L3 (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.rew2 (c3g k v s' (2 * k + 5)) where
  m := 1
  hne := by
    intro i hi
    rw [c3g_eq k hk v s' hv]
    refine LegGeneral2.rew_general_hne ([] : List (Option V3Sym)) (some V3Sym.hd) []
      (ReadHeadV3TM.seen k v [] s' []) (by simp) (by intro hh; cases hh)
      (by simp) i ?_
    simpa using hi
  hacc := by
    rw [c3g_eq k hk v s' hv]
    exact LegGeneral2.rew_general_hacc ([] : List (Option V3Sym)) (some V3Sym.hd) []
      (ReadHeadV3TM.seen k v [] s' []) (by simp) (by intro hh; cases hh) (by simp)

/-- `readS`：入口 `c4g k v s' (2k+5) 1`，`m = 3k+7`。 -/
def L4 (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.readS (c4g k v s' (2 * k + 5) 1) where
  m := 3 * k + 7
  hne := by
    intro i hi
    rw [c4g_eq k hk v s' hv]
    exact (LegGeneral2.legS_general k hk v s' hs).hne i hi
  hacc := by
    rw [c4g_eq k hk v s' hv]
    exact (LegGeneral2.legS_general k hk v s' hs).hacc

/-- `rew3`：入口 `c5g k v s' (2k+5) 1 (3k+7)`，`m = k+3`。 -/
def L5 (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.rew3
      (c5g k v s' (2 * k + 5) 1 (3 * k + 7)) where
  m := k + 3
  hne := by
    intro i hi
    rw [c5g_eq k hk v s' hv hs]
    refine LegGeneral2.rew_general_hne (xs3 k v) (some V3Sym.endCfg) []
      ((TapeV3.bits k s').map (fun b => some (V3Sym.b b))
        ++ (some V3Sym.sep :: (some V3Sym.endSt :: [])))
      (xs3g_ok k v) (by intro hh; cases hh) (by simp) i ?_
    rw [xs3_length k v]
    exact hi
  hacc := by
    rw [c5g_eq k hk v s' hv hs]
    have h := LegGeneral2.rew_general_hacc (xs3 k v) (some V3Sym.endCfg) []
      ((TapeV3.bits k s').map (fun b => some (V3Sym.b b))
        ++ (some V3Sym.sep :: (some V3Sym.endSt :: [])))
      (xs3g_ok k v) (by intro hh; cases hh) (by simp)
    rw [show (xs3 k v).length + 1 + 1 = k + 3 + 1 from by
      rw [xs3_length]] at h
    exact h

/-- `writeH`：入口 `c6g … (k+3)`，`m = k+1`。 -/
def L6 (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.writeH
      (c6g k v s' (2 * k + 5) 1 (3 * k + 7) (k + 3)) where
  m := k + 1
  hne := by
    intro i hi
    rw [c6g_eq k hk v s' hv hs]
    exact (LegGeneral3.leg_writeH_general k hk v s' hv).hne i hi
  hacc := by
    rw [c6g_eq k hk v s' hv hs]
    exact (LegGeneral3.leg_writeH_general k hk v s' hv).hacc

/-- `rew4`：入口 `c7g … (k+1)`，`m = k+2`。 -/
def L7 (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.rew4
      (c7g k v s' (2 * k + 5) 1 (3 * k + 7) (k + 3) (k + 1)) where
  m := k + 2
  hne := by
    intro i hi
    rw [c7g_eq k hk v s' hv hs]
    refine LegGeneral2.rew_general_hne (xs4 k v) (some V3Sym.sep) []
      (WriteHeadV3TM.restAfter k [] s' []) (xs4g_ok k v) (by intro hh; cases hh)
      (by simp) i ?_
    rw [xs4_length k v]
    exact hi
  hacc := by
    rw [c7g_eq k hk v s' hv hs]
    have h := LegGeneral2.rew_general_hacc (xs4 k v) (some V3Sym.sep) []
      (WriteHeadV3TM.restAfter k [] s' []) (xs4g_ok k v) (by intro hh; cases hh)
      (by simp)
    rw [show (xs4 k v).length + 1 + 1 = k + 2 + 1 from by
      rw [xs4_length]] at h
    exact h

/-- `writeS`：入口 `c8g … (k+2)`，`m = 2k+4`。 -/
def L8 (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.writeS
      (c8g k v s' (2 * k + 5) 1 (3 * k + 7) (k + 3) (k + 1) (k + 2)) where
  m := 2 * k + 4
  hne := by
    intro i hi
    rw [c8g_eq k hk v s' hv hs]
    exact (LegGeneral3.leg_writeS_general k hk v s' hs).hne i hi
  hacc := by
    rw [c8g_eq k hk v s' hv hs]
    exact (LegGeneral3.leg_writeS_general k hk v s' hs).hacc

/-- `rew5`：入口 `c9g … (2k+4)`，`m = 2k+4`。 -/
def L9 (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    Leg (StepTMV2General.stepV2 k v s') Ph.rew5
      (c9g k v s' (2 * k + 5) 1 (3 * k + 7) (k + 3) (k + 1) (k + 2) (2 * k + 4)) where
  m := 2 * k + 4
  hne := by
    intro i hi
    rw [c9g_eq k hk v s' hv hs]
    refine LegGeneral2.rew_general_hne (xs5 k v s') (some V3Sym.sep) []
      [some V3Sym.endSt] (xs5g_ok k v s') (by intro hh; cases hh) (by simp) i ?_
    rw [xs5_length k v s']
    exact hi
  hacc := by
    rw [c9g_eq k hk v s' hv hs]
    have h := LegGeneral2.rew_general_hacc (xs5 k v s') (some V3Sym.sep) []
      [some V3Sym.endSt] (xs5g_ok k v s') (by intro hh; cases hh) (by simp)
    rw [show (xs5 k v s').length + 1 + 1 = 2 * k + 4 + 1 from by
      rw [xs5_length]] at h
    exact h

/-! ## 3. 八条 `m` 闭式（全 `rfl`） -/

theorem L2_m (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) :
    (L2 k hk v s' hv).m = 2 * k + 5 := rfl

theorem L3_m (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) :
    (L3 k hk v s' hv).m = 1 := rfl

theorem L4_m (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    (L4 k hk v s' hv hs).m = 3 * k + 7 := rfl

theorem L5_m (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    (L5 k hk v s' hv hs).m = k + 3 := rfl

theorem L6_m (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    (L6 k hk v s' hv hs).m = k + 1 := rfl

theorem L7_m (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    (L7 k hk v s' hv hs).m = k + 2 := rfl

theorem L8_m (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    (L8 k hk v s' hv hs).m = 2 * k + 4 := rfl

theorem L9_m (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    (L9 k hk v s' hv hs).m = 2 * k + 4 := rfl

/-! ## 4. 收口：`stepV2_run_general_fully_closed` -/

/-- **收口定理**：给定 `0 < k`、`v < 2^k`、`s' < 2^k`，九段全链
（`rew1 → readH → rew2 → readS → rew3 → writeH → rew4 → writeS → rew5`）
跑 **恰好 `12k + 36`** 步落在 `rew5` 起点，带面 = `rew5` 终局带面。
**无任何 `c*_eq` / `Leg` 前提**——八条 `Leg` 由本节 `L2 … L9` 现造。 -/
theorem stepV2_run_general_fully_closed (k : ℕ) (hk : 0 < k) (v s' : ℕ)
    (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    (phaseTM (StepTMV2General.stepV2 k v s')).run (12 * k + 36)
        ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start, R0 k v s'⟩
      = ⟨runSt Ph.rew5 RewindV3TM.rewindV3TM.start,
          (RewindV3TM.rewindV3TM.run
            ((L9 k hk v s' hv hs).m + 1)
            (c9g k v s' (L2 k hk v s' hv).m (L3 k hk v s' hv).m
              (L4 k hk v s' hv hs).m (L5 k hk v s' hv hs).m
              (L6 k hk v s' hv hs).m (L7 k hk v s' hv hs).m
              (L8 k hk v s' hv hs).m)).left,
          (RewindV3TM.rewindV3TM.run
            ((L9 k hk v s' hv hs).m + 1)
            (c9g k v s' (L2 k hk v s' hv).m (L3 k hk v s' hv).m
              (L4 k hk v s' hv hs).m (L5 k hk v s' hv hs).m
              (L6 k hk v s' hv hs).m (L7 k hk v s' hv hs).m
              (L8 k hk v s' hv hs).m)).head,
          (RewindV3TM.rewindV3TM.run
            ((L9 k hk v s' hv hs).m + 1)
            (c9g k v s' (L2 k hk v s' hv).m (L3 k hk v s' hv).m
              (L4 k hk v s' hv hs).m (L5 k hk v s' hv hs).m
              (L6 k hk v s' hv hs).m (L7 k hk v s' hv hs).m
              (L8 k hk v s' hv hs).m)).right⟩ := by
  exact stepV2_run_general_closed k hk v s' hv
    (L2 k hk v s' hv) (L3 k hk v s' hv)
    (L4 k hk v s' hv hs) (L5 k hk v s' hv hs)
    (L6 k hk v s' hv hs) (L7 k hk v s' hv hs)
    (L8 k hk v s' hv hs) (L9 k hk v s' hv hs)
    (L2_m k hk v s' hv) (L3_m k hk v s' hv)
    (L4_m k hk v s' hv hs) (L5_m k hk v s' hv hs)
    (L6_m k hk v s' hv hs) (L7_m k hk v s' hv hs)
    (L8_m k hk v s' hv hs) (L9_m k hk v s' hv hs)

/-! ## 5. 公理表 -/

#print axioms xs3_length
#print axioms xs4_length
#print axioms xs5_length
#print axioms L2
#print axioms L3
#print axioms L4
#print axioms L5
#print axioms L6
#print axioms L7
#print axioms L8
#print axioms L9
#print axioms stepV2_run_general_fully_closed

end StepV2RunGeneral
end PvsNP
