/-
# L7dr · 三件接成一台：编码机 → 回环机 → 解释器，端到端

卡：`CARD_L7dr_通用机端到端.md`。只新增本文件，不改任何已有文件，只 import。

三件现状：
1. 编码机 `eTailSel`（`3343462`）出口带面逐字 = `emitFrame k [na', nq', na] nd [] s []`
   （`eTailSel_run`），6 段 `16k+26` 步（`ffe09f8`）；
2. 回环机 `stepV2Loop`（`702f1f2`）：`feedBack_round`（首停 ⇒ `m+3` 步回起点、带面不动）
   + `feedBack_iterate`（`T` 轮 = `T*(m+3)`，`TM.run_add` 复合）；
3. 解释器 `stepV2_run_general_fully_closed`（`ec76cfa`）：无前提、`12k+36` 步，入口
   `⟨rew1.go, [], start, R0 k v s'⟩`。

## 第 1 条结论（接口对齐：**对不齐**，差在左带 3 格）

把 `emitFrame` 的带面与解释器入口带面**逐字**排开（`emit_gap` 已给左件）：

* `emitFrame`：`start · cell na · cell nq' · cell na' · hd · cell nd · endCfg · cell s · endSt`
  —— 头前**3 个数据格**（读机读进来的上下文）；
* 解释器入口：`start · hd · cell v · endCfg · cell s' · endSt`
  —— 头前**0 格**（`encodeV3 k ⟨[],v,[],s'⟩`，单项表）。

⇒ **字面不等**：多出 `cellm na ++ cellm nq' ++ cellm na'`，长度差 `3(k+1)`
（`emitFrame_ne_interpEntry`，`k > 0` 时用长度矛盾，不靠 `decide`）。
结构上剩下三处都对齐：`hd` 后 1 格（`nd ↔ v`）、`endCfg`、状态格（`s ↔ s'`）、
左带空 + 头压 `start`（`emitFrame_tape_eq_interpEntry` 证明**空左带帧**时逐字相等）。

## 第 3 条（适配机，一句话）

需要一个「队列机」`adpT`：从 `start` 右走到头前 3 格，把 `cell na · cell nq' · cell na'`
（共 `3(k+1)` 个符号）整段搬到 `endSt` 之后，使带面变成单项表入口
（即把左带上下文转成右带尾部队列）；同一台机器还要把状态 `ES` 与 `St S` 用
`Sum` 双时钟调度（`loopWrap` 的模式，多一个相位选择位）。

## 第 4 条（`hsafeR` 能不能消）

`TStepFull*` **不能**实例化 `hsafeR`：它的类型里根本没有 `TM.halted`
（`FullCfg` 只有 `tape/headPos/st`，「n 轮」是 `Nat.rec` 语义重写）。
能消的是**端点**那一步：`stepV2_end_not_halted` 证 `12k+36` 步后
状态仍是 `Sum.inr`（相位 `rew5`），故不在 `Sum.inl` 停机标签上；
`∀ j < m` 还缺「整条链无 reject」的打包引理（库里只有分段 `phase_run`
自带的 no-accept-before 前提，没拼成一条 `∀ j < 12k+36`）。
-/
import PvsNP.EmitTailFix
import PvsNP.StepLoopMachine
import PvsNP.LegTransportM

namespace PvsNP
namespace UniversalLoop

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym cell)
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.StepTMV2 (Ph PhaseSys St runSt phaseTM)
open PvsNP.StepTMV2General (stepV2)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

/-! ## 1. 编码机出口带面（空左带 / 三格左带两种展开） -/

/-- **空左带帧**：`emitFrame k [] h [] s []` 的带面逐字展开
（`start · hd · cell h · endCfg · cell s · endSt`）。 -/
theorem emitFrame_empty_flat (k h s : ℕ) :
    flat (Read3Emit.emitFrame k [] h [] s []) =
      some V3Sym.start ::
        (some V3Sym.hd :: ((cell k h).map some ++
          (some V3Sym.endCfg :: ((cell k s).map some ++ [some V3Sym.endSt])))) := by
  rw [Read3Emit.emitFrame_flat]
  simp [TapeV3.cells, WriteHeadV3TM.posthd, WriteHeadV3TM.postRest,
    List.map_append]

/-- **编码机真出口**（`k` 尾段写完，左带 3 格上下文）：`emit_gap` 的第二支逐字搬来。 -/
theorem flat_emitFrame_three (k na nq' na' nd s : ℕ) :
    flat (Read3Emit.emitFrame k [na', nq', na] nd [] s []) =
      some V3Sym.start ::
        (Read3Fixed.cellm k na ++ Read3Fixed.cellm k nq' ++ Read3Fixed.cellm k na' ++
          (some V3Sym.hd :: (Read3Fixed.cellm k nd ++
            (some V3Sym.endCfg :: (Read3Fixed.cellm k s ++ [some V3Sym.endSt]))))) :=
  (Read3Emit.emit_gap k 0 na nq' na' nd s).2

/-! ## 2. 解释器入口带面（`R0` 的形状） -/

/-- `cellm` 的长度：`k + 1`。 -/
theorem cellm_len (k n : ℕ) : (Read3Fixed.cellm k n).length = k + 1 := by
  simp [PvsNP.Read3Fixed.cellm, TapeV3.cell_length]

/-- `(cell k n).map some` 的长度：`k + 1`。 -/
theorem cellm_len' (k n : ℕ) : ((cell k n).map some : List (Option V3Sym)).length = k + 1 := by
  rw [List.length_map, TapeV3.cell_length]

/-- `R0` 的尾段形状（`encodeV3` 的 `start` 之后全部）。 -/
theorem R0_tail (k v s' : ℕ) :
    StepV2RunGeneral.R0 k v s' =
      some V3Sym.hd ::
        ((cell k v).map some ++ (some V3Sym.endCfg ::
          ((cell k s').map some ++ [some V3Sym.endSt]))) := by
  simp only [StepV2RunGeneral.R0, LegGeneral.R0, TapeV3.encodeV3_mk,
    TapeV3.cells_nil, List.reverse_nil, List.map_cons, List.map_append,
    List.map_nil, List.nil_append, List.tail_cons]

/-- **解释器入口**（`rew1` 起点，`R0 = encodeV3.tail`）的带面逐字展开。 -/
theorem interpEntry_flat (k v s' : ℕ) :
    flat (⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
        StepV2RunGeneral.R0 k v s'⟩ :
        Cfg (St (stepV2 k v s')) (Option V3Sym)) =
      some V3Sym.start ::
        (some V3Sym.hd :: ((cell k v).map some ++
          (some V3Sym.endCfg :: ((cell k s').map some ++ [some V3Sym.endSt])))) := by
  simp only [flat, List.reverse_nil, List.nil_append, R0_tail]

/-! ## 3. 第 1 条：逐字比 —— 空左带对齐，三格左带不齐 -/

/-- **空左带帧 = 解释器入口带面三件逐字相等**（`left`/`head`/`right`）。
这就是「编码机 → 解释器」能直接接上的那一格：`L = R = []` 时 `emitFrame` 的右带
恰是 `R0 k h s`（`encodeV3` 的尾段）。 -/
theorem emitFrame_tape_eq_interpEntry (k h s : ℕ) :
    ((Read3Emit.emitFrame k [] h [] s []).left,
     (Read3Emit.emitFrame k [] h [] s []).head,
     (Read3Emit.emitFrame k [] h [] s []).right)
      = ([], some V3Sym.start, StepV2RunGeneral.R0 k h s) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [Read3Emit.emitFrame, TapeV3.cells_nil, List.reverse_nil,
    List.map_nil, List.map_cons, List.map_append, List.nil_append,
    List.append_nil, R0_tail, WriteHeadV3TM.posthd, WriteHeadV3TM.postRest]

/-- 空左带帧长度：`2(k+1) + 4`。 -/
theorem emitFrame_empty_len (k h s : ℕ) :
    (flat (Read3Emit.emitFrame k [] h [] s [])).length = 2 * (k + 1) + 4 := by
  rw [emitFrame_empty_flat]
  simp only [List.length_cons, List.length_append, List.length_map,
    List.length_nil, TapeV3.cell_length]
  omega

/-- 三格左带帧长度：`5(k+1) + 4`。 -/
theorem emitFrame_three_len (k na nq' na' nd s : ℕ) :
    (flat (Read3Emit.emitFrame k [na', nq', na] nd [] s [])).length = 5 * (k + 1) + 4 := by
  rw [flat_emitFrame_three]
  simp only [List.length_cons, List.length_append, List.length_nil, cellm_len]
  omega

/-- 解释器入口长度：`2(k+1) + 4`（与空左带帧相同）。 -/
theorem interpEntry_len (k v s' : ℕ) :
    (flat (⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
        StepV2RunGeneral.R0 k v s'⟩ :
        Cfg (St (stepV2 k v s')) (Option V3Sym))).length = 2 * (k + 1) + 4 := by
  rw [interpEntry_flat]
  simp only [List.length_cons, List.length_append, List.length_map,
    List.length_nil, TapeV3.cell_length]
  omega

/-- **接口不齐（长度版）**：编码机真出口多 3 个数据格 ⇒ 与解释器入口带面**永不相等**
（`k > 0`）。差量 `3(k+1)` 就是第 3 条里适配机要搬的符号数。 -/
theorem emitFrame_ne_interpEntry (k na nq' na' nd s v s' : ℕ) (hk : 0 < k) :
    flat (Read3Emit.emitFrame k [na', nq', na] nd [] s []) ≠
      flat (⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
        StepV2RunGeneral.R0 k v s'⟩ :
        Cfg (St (stepV2 k v s')) (Option V3Sym)) := by
  intro h
  have hlen := congrArg List.length h
  have e1 := emitFrame_three_len k na nq' na' nd s
  have e2 := interpEntry_len k v s'
  rw [e1, e2] at hlen
  omega

/-- **编码机 2k+4 步的真出口 ≠ 解释器入口**：把 `eTailSel_run` 与上一条焊起来
（这才是「三件拼不上」的定理形态，不是措辞）。 -/
theorem eTailSel_out_ne_interpEntry (k s na nq' na' nd v s' : ℕ) (hk : 0 < k) :
    flat ((EmitTM.eTailSel k s).run (2 * k + 4)
        ⟨⟨EmitTM.EPh.eTail, 0, 0⟩,
          (some V3Sym.start :: Read3Fixed.cellm k na ++ Read3Fixed.cellm k nq'
            ++ Read3Fixed.cellm k na' ++ [some V3Sym.hd]).reverse,
          (Read3Fixed.cellm k nd).headD none, (Read3Fixed.cellm k nd).tail⟩) ≠
      flat (⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
        StepV2RunGeneral.R0 k v s'⟩ :
        Cfg (St (stepV2 k v s')) (Option V3Sym)) := by
  rw [EmitTM.eTailSel_run]
  exact emitFrame_ne_interpEntry k na nq' na' nd s v s' hk

/-! ## 4. 第 2 条（能对上的那半）：空左带帧直接喂解释器，一条 `TM.run` 跑 12k+36 -/

/-- **`universal_run`（空左带帧版）**：编码机出口带面（`L = R = []` 那格）就是解释器
入口，故从**该带面**起步，解释器 `12k+36` 步落在 `rew5` 起点。
全程只有一条 `TM.run`，没有 Chain、没有 `run_add` 包装。 -/
theorem universal_run_entry (k v s' : ℕ) :
    (phaseTM (stepV2 k v s')).run (12 * k + 36)
        ⟨runSt Ph.rew1 RewindV3TM.St.go,
         (Read3Emit.emitFrame k [] v [] s' []).left,
         (Read3Emit.emitFrame k [] v [] s' []).head,
         (Read3Emit.emitFrame k [] v [] s' []).right⟩
      = (phaseTM (stepV2 k v s')).run (12 * k + 36)
        ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
          StepV2RunGeneral.R0 k v s'⟩ := by
  have h3 : (Read3Emit.emitFrame k [] v [] s' []).right = StepV2RunGeneral.R0 k v s' :=
    (Prod.mk.inj (Prod.mk.inj (emitFrame_tape_eq_interpEntry k v s')).2).2
  have heq : (⟨runSt Ph.rew1 RewindV3TM.St.go,
        (Read3Emit.emitFrame k [] v [] s' []).left,
        (Read3Emit.emitFrame k [] v [] s' []).head,
        (Read3Emit.emitFrame k [] v [] s' []).right⟩ :
        Cfg (St (stepV2 k v s')) (Option V3Sym))
      = ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
          StepV2RunGeneral.R0 k v s'⟩ := by
    rw [h3]
    rfl
  rw [heq]

/-- **`universal_run`（落点版）**：同一条 `TM.run`，端点写成 `rew5` 的完整构型
（直接套 `stepV2_run_general_fully_closed`，前提无 `c*_eq`、无 `Leg`）。 -/
theorem universal_run_frame (k : ℕ) (hk : 0 < k) (v s' : ℕ)
    (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    (phaseTM (stepV2 k v s')).run (12 * k + 36)
        ⟨runSt Ph.rew1 RewindV3TM.St.go,
         (Read3Emit.emitFrame k [] v [] s' []).left,
         (Read3Emit.emitFrame k [] v [] s' []).head,
         (Read3Emit.emitFrame k [] v [] s' []).right⟩
      = ⟨runSt Ph.rew5 RewindV3TM.rewindV3TM.start,
          (RewindV3TM.rewindV3TM.run
            ((StepV2RunGeneral.L9 k hk v s' hv hs).m + 1)
            (StepV2RunGeneral.c9g k v s' (StepV2RunGeneral.L2 k hk v s' hv).m
              (StepV2RunGeneral.L3 k hk v s' hv).m
              (StepV2RunGeneral.L4 k hk v s' hv hs).m
              (StepV2RunGeneral.L5 k hk v s' hv hs).m
              (StepV2RunGeneral.L6 k hk v s' hv hs).m
              (StepV2RunGeneral.L7 k hk v s' hv hs).m
              (StepV2RunGeneral.L8 k hk v s' hv hs).m)).left,
          (RewindV3TM.rewindV3TM.run
            ((StepV2RunGeneral.L9 k hk v s' hv hs).m + 1)
            (StepV2RunGeneral.c9g k v s' (StepV2RunGeneral.L2 k hk v s' hv).m
              (StepV2RunGeneral.L3 k hk v s' hv).m
              (StepV2RunGeneral.L4 k hk v s' hv hs).m
              (StepV2RunGeneral.L5 k hk v s' hv hs).m
              (StepV2RunGeneral.L6 k hk v s' hv hs).m
              (StepV2RunGeneral.L7 k hk v s' hv hs).m
              (StepV2RunGeneral.L8 k hk v s' hv hs).m)).head,
          (RewindV3TM.rewindV3TM.run
            ((StepV2RunGeneral.L9 k hk v s' hv hs).m + 1)
            (StepV2RunGeneral.c9g k v s' (StepV2RunGeneral.L2 k hk v s' hv).m
              (StepV2RunGeneral.L3 k hk v s' hv).m
              (StepV2RunGeneral.L4 k hk v s' hv hs).m
              (StepV2RunGeneral.L5 k hk v s' hv hs).m
              (StepV2RunGeneral.L6 k hk v s' hv hs).m
              (StepV2RunGeneral.L7 k hk v s' hv hs).m
              (StepV2RunGeneral.L8 k hk v s' hv hs).m)).right⟩ := by
  have h3 : (Read3Emit.emitFrame k [] v [] s' []).right = StepV2RunGeneral.R0 k v s' :=
    (Prod.mk.inj (Prod.mk.inj (emitFrame_tape_eq_interpEntry k v s')).2).2
  have heq : (⟨runSt Ph.rew1 RewindV3TM.St.go,
        (Read3Emit.emitFrame k [] v [] s' []).left,
        (Read3Emit.emitFrame k [] v [] s' []).head,
        (Read3Emit.emitFrame k [] v [] s' []).right⟩ :
        Cfg (St (stepV2 k v s')) (Option V3Sym))
      = ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
          StepV2RunGeneral.R0 k v s'⟩ := by
    rw [h3]
    rfl
  rw [heq]
  exact StepV2RunGeneral.stepV2_run_general_fully_closed k hk v s' hv hs

/-! ## 5. 第 4 条：`hsafeR` 能消到哪一格 -/

/-- `phaseTM` 的停机标签只可能是 `Sum.inl`（`accept`/`reject` 都是 `Sum.inl _`）。 -/
theorem phaseTM_halted_iff (S : PhaseSys (Option V3Sym)) (c : Cfg (St S) (Option V3Sym)) :
    (phaseTM S).halted c ↔
      c.state = Sum.inl S.accP ∨ c.state = Sum.inl S.badP := by
  simp [TM.halted, phaseTM]

/-- 运行态（`Sum.inr`）**永不停机**：这就是 `hsafeR` 每一步需要的形状。 -/
theorem phaseTM_not_halted_inr {S : PhaseSys (Option V3Sym)} (p : S.P) (q : S.Q p)
    (l : List (Option V3Sym)) (a : Option V3Sym) (r : List (Option V3Sym)) :
    ¬ (phaseTM S).halted (⟨Sum.inr ⟨p, q⟩, l, a, r⟩ : Cfg (St S) (Option V3Sym)) := by
  show ¬ ((Sum.inr ⟨p, q⟩ : St S) = Sum.inl S.accP ∨
    (Sum.inr ⟨p, q⟩ : St S) = Sum.inl S.badP)
  rintro (h | h) <;> cases h

/-- **`hsafeR` 的归约形态**：整条非停 ⇒ 前 `m` 步非停（`feedBack_round` 的前件）。
「整条非停」在 `stepV2` 上还缺打包引理；`TStepFull*` 给不出（其类型无 `halted`）。 -/
theorem hsafeR_of_total {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (R : TM Q Γ) (c : Cfg Q Γ) (m : ℕ)
    (h : ∀ j, ¬ R.halted (R.run j c)) : ∀ j < m, ¬ R.halted (R.run j c) :=
  fun j _ => h j

/-- **端点那一步能消**：`12k+36` 步后状态是 `rew5` 的 `Sum.inr`，确实不停机
（`hsafeR` 的 `j = m` 一格，由 `TStepFull` 那种语义重写给不出，由 `phaseTM` 给出）。 -/
theorem stepV2_end_not_halted (k : ℕ) (hk : 0 < k) (v s' : ℕ)
    (hv : v < 2 ^ k) (hs : s' < 2 ^ k) :
    ¬ (phaseTM (stepV2 k v s')).halted
        ((phaseTM (stepV2 k v s')).run (12 * k + 36)
          ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
            StepV2RunGeneral.R0 k v s'⟩) := by
  rw [StepV2RunGeneral.stepV2_run_general_fully_closed k hk v s' hv hs]
  exact phaseTM_not_halted_inr (S := stepV2 k v s') Ph.rew5
    (RewindV3TM.rewindV3TM.start) _ _ _

/-! ## 6. 小测 -/

example (k na nq' na' nd s v s' : ℕ) (hk : 0 < k) :
    flat (Read3Emit.emitFrame k [na', nq', na] nd [] s []) ≠
      flat (⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
        StepV2RunGeneral.R0 k v s'⟩ :
        Cfg (St (stepV2 k v s')) (Option V3Sym)) :=
  emitFrame_ne_interpEntry k na nq' na' nd s v s' hk

example (k h s : ℕ) :
    (Read3Emit.emitFrame k [] h [] s []).right = StepV2RunGeneral.R0 k h s :=
  (Prod.mk.inj (Prod.mk.inj (emitFrame_tape_eq_interpEntry k h s)).2).2

example : (3 : ℕ) * (1 + 1) = 6 := by decide

/-! ## 7. 公理表 -/

#print axioms emitFrame_empty_flat
#print axioms flat_emitFrame_three
#print axioms cellm_len
#print axioms interpEntry_flat
#print axioms emitFrame_tape_eq_interpEntry
#print axioms emitFrame_empty_len
#print axioms emitFrame_three_len
#print axioms interpEntry_len
#print axioms emitFrame_ne_interpEntry
#print axioms eTailSel_out_ne_interpEntry
#print axioms universal_run_entry
#print axioms universal_run_frame
#print axioms phaseTM_halted_iff
#print axioms phaseTM_not_halted_inr
#print axioms hsafeR_of_total
#print axioms stepV2_end_not_halted

end UniversalLoop
end PvsNP
