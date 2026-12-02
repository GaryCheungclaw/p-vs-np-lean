/-
# L7ah · 收口：`stepV2_run` 无假设化（第一段落地）

交接卡：`CARD_L7ah_收口stepV2.md`。本文件只新增，不改任何已有文件。

范围：`k = 1`、单项表（`L = R = []`）、`d = 0`。

入口带面固定为 `R0 v s' = (encodeV3 1 ⟨[],v,[],s'⟩).tail.map some`：
头在 `start` 上、右侧是整条单表项编码带子的尾部（`d = 0`）。

## 已消掉的假设

`StepTMV2Run.stepV2_run` 的八个 `Leg` 假设里，**第二段 `readH` 已消掉**：
`leg_readH` 是真正构造出来的 `Leg`（`m = 7`，8 步 accept，前 7 步不停），
无 `sorry`、无新公理（见文件末 `#print axioms`）。

## 其余七段的配方（都只差同一种东西）

- `rew2 / rew3 / rew4 / rew5`：直接套 `RewindV3TM.rewindV3_run`
  （`xs.length + 2` 步、`hacc` 免费），**只缺**一个
  「回首页机在 accept 之前不撞停机态」的引理：需要
  `∀ i ≤ xs.length + 1, (rewindV3TM.run i c).state = .go`（对所有中间位置都是
  `go`，因为沿途符号全是 `some`）。`RewindV3TM.lean` 目前只有
  `rewindV3_reach`（只给终点）与 `rewindV3_not_accept`（只给 `xs.length+1` 那一步）。
- `readS`：`ReadNotHalted.readStateV3_not_halted_before` + `StepBridges.readStateV3_run_cfg`
  都在，形状与 `readH` 完全同构，照抄 `leg_readH`（`m = 10`，11 步）。
- `writeH`：`StepBridges.writeHeadV3_not_halted_before` + `writeHeadV3_run_cfg` 都在
  （`m = 2`，3 步），同样照抄。
- `writeS`：`StepBridges.writeStateV3_not_halted_before` + `writeStateV3_run_cfg` 都在
  （`m = 6`，7 步），只需 `pre = preList 1 [] v []`、`old = bits 1 s'`。

## 步数（`k=1, d=0` 全链）

`1 (rew1) + 8 (readH) + 2 (rew2) + 11 (readS) + 5 (rew3) + 3 (writeH)`
`+ 4 (rew4) + 7 (writeS) + 7 (rew5) = 48`。
-/
import PvsNP.StepBridges
import PvsNP.ReadNotHalted

namespace PvsNP
namespace StepFinal

open PvsNP.TapeV3 (V3Sym encodeV3)
open PvsNP.StepTMV2

set_option autoImplicit false

/-- `d = 0` 入口：头在 `start` 上，右侧为单表项编码带子的尾部。 -/
def R0 (v s' : ℕ) : List (Option V3Sym) :=
  (encodeV3 1 ⟨[], v, [], s'⟩).tail.map some

/-! ## 1. `rew1` 一步后的入口（与 `readHeadV3` 标准入口对齐） -/

theorem hstep0 (v s' : ℕ) : RewindV3TM.rewindV3TM.run (0 + 1)
      (⟨RewindV3TM.St.go, [], some V3Sym.start, R0 v s'⟩ :
        Cfg RewindV3TM.St (Option V3Sym))
      = ⟨RewindV3TM.St.done, [], some V3Sym.start, R0 v s'⟩ :=
  RewindV3TM.step_go_start [] (R0 v s')

theorem c2_left (v s' : ℕ) : (c2 v s' (R0 v s')).left = [] := by
  show (RewindV3TM.rewindV3TM.run (0 + 1)
    ⟨RewindV3TM.St.go, [], some V3Sym.start, R0 v s'⟩).left = []
  simp only [hstep0]

theorem c2_head (v s' : ℕ) : (c2 v s' (R0 v s')).head = some V3Sym.start := by
  show (RewindV3TM.rewindV3TM.run (0 + 1)
    ⟨RewindV3TM.St.go, [], some V3Sym.start, R0 v s'⟩).head = some V3Sym.start
  simp only [hstep0]

theorem c2_right (v s' : ℕ) : (c2 v s' (R0 v s')).right = R0 v s' := by
  show (RewindV3TM.rewindV3TM.run (0 + 1)
    ⟨RewindV3TM.St.go, [], some V3Sym.start, R0 v s'⟩).right = R0 v s'
  simp only [hstep0]

theorem init_left (v s' : ℕ) : (ReadHeadV3TM.initCfg 1 [] v [] s' []).left = [] := by
  simp [ReadHeadV3TM.initCfg, ReadHeadV3TM.zc]

theorem init_head (v s' : ℕ) : (ReadHeadV3TM.initCfg 1 [] v [] s' []).head = some V3Sym.start := by
  simp [ReadHeadV3TM.initCfg, ReadHeadV3TM.zc, encodeV3, ReadHeadV3TM.headOpt]

theorem init_right (v s' : ℕ) :
    (ReadHeadV3TM.initCfg 1 [] v [] s' []).right = R0 v s' := by
  simp [ReadHeadV3TM.initCfg, ReadHeadV3TM.zc, R0]

/-! ## 2. `readH` 段：无假设证明 -/

/-- 在标准入口上的 `readH` 段（`m = 7`，8 步 accept）。 -/
def legH (v s' : ℕ) (hv : v < 2) :
    Leg (stepV2 v s') Ph.readH (ReadHeadV3TM.initCfg 1 [] v [] s' []) where
  m := 7
  hne := by
    intro i hi
    have hlen : (ReadHeadV3TM.preList 1 [] v []).length = 4 := by
      simp [ReadHeadV3TM.preList, TapeV3.cells, TapeV3.bits]
    have h := ReadNotHalted.readHeadV3_not_halted_before 1 [] v [] s' [] (by simp) i (by omega)
    change ((ReadHeadV3TM.readHeadV3TM 1).run i
        (ReadHeadV3TM.initCfg 1 [] v [] s' [])).state ≠ (ReadHeadV3TM.readHeadV3TM 1).accept ∧
      ((ReadHeadV3TM.readHeadV3TM 1).run i
        (ReadHeadV3TM.initCfg 1 [] v [] s' [])).state ≠ (ReadHeadV3TM.readHeadV3TM 1).reject
    exact ⟨fun hacc => h (Or.inl hacc), fun hrej => h (Or.inr hrej)⟩
  hacc := by
    have hlen : (ReadHeadV3TM.preList 1 [] v []).length = 4 := by
      simp [ReadHeadV3TM.preList, TapeV3.cells, TapeV3.bits]
    have h := StepBridges.readHeadV3_run_cfg 1 v [] [] s' [] hv (by simp)
    rw [show (ReadHeadV3TM.preList 1 [] v []).length + ([] : List ℕ).length * (1 + 1)
          + 1 + 3 = 7 + 1 from by rw [hlen]; rfl] at h
    change ((ReadHeadV3TM.readHeadV3TM 1).run 8
        (ReadHeadV3TM.initCfg 1 [] v [] s' [])).state = (ReadHeadV3TM.readHeadV3TM 1).accept
    exact congrArg Cfg.state h

/-- **第二段无假设**：`stepV2_run` 的 `L₂` 假设被构造性消掉。 -/
def leg_readH (v s' : ℕ) (hv : v < 2) :
    Leg (stepV2 v s') Ph.readH (c2 v s' (R0 v s')) :=
  Leg.transport (S := stepV2 v s') (p := Ph.readH) (c := c2 v s' (R0 v s'))
    (c' := ReadHeadV3TM.initCfg 1 [] v [] s' []) rfl
    ⟨(c2_left v s').trans (init_left v s').symm,
     (c2_head v s').trans (init_head v s').symm,
     (c2_right v s').trans (init_right v s').symm⟩
    (legH v s' hv)

/-! ## 3. 公理表 -/

#print axioms hstep0
#print axioms c2_left
#print axioms c2_head
#print axioms c2_right
#print axioms init_left
#print axioms init_head
#print axioms init_right
#print axioms legH
#print axioms leg_readH

end StepFinal
end PvsNP
