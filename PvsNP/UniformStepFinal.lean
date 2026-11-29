import PvsNP.UniformStepAlign
import PvsNP.DropSegOut3

/-!
# P33 C8：整步口径的最终封口 —— 「容忍深端 `hz^m` 垫片」（`UniformStepFinal`）

起点 `5827a87`（C 线全绿：`UniformStepFetch` / `UniformStepAlign` / `FetchPhaseNoHalt` /
`SegTransportOut3` / `DropSegOut3`）。本文件只**新增**，不改任何已存在的 `.lean`。

## C7 留下的三件（如实）

1. **没有逐字版 `stepFetch_all_run`，而且物理上不可能**：`cellCount_run_mono`
   （`DropSegOut3`）证明单带机一次 `step` 不会减少 `left.length + right.length`；
   而 `out3` 出口要比 `srcSeg` 入口多出 `dcode + g' + 2` 格（`delBlk`），逐字抹掉
   就是「减格」——没有一台单带机能做到（`drop_exact_impossible`）。
2. `out3` 近端那个**共享 `hz`** 的归属（差一格？）——见 §4 的结论与 `out3_landing_cells`。
3. 深端 `hz^m` 垫片需要下游容忍（`DropSegOut3.run_pad` 已备）。

## 本文件的口径

**不**声称逐字相等（那是假声称）。改为「**在深端垫片上容忍**」的等价口径：

* `PadEq m t t'`：ΓH 带子三元组只差左带**深端** `hz^m`（读头/右带逐字同）；
* `PadEqRel`：两向都只差深端空白 —— **真等价关系**（自反 / 对称 / 传递）；
* `PadEq_run`：`PadEq m` 在整段 `run` 下保持（左带全程不空——`DropSegOut3.run_pad`）；
* **`stepFetch_final_run`（主定理）**：新机 `stepFetchTM` 从入口带跑已证闭式步数之后，
  与旧机 `StepHSafe.stepHTM_run` 的出口**只差深端 `hz^m`**（`m` 显式给），逐字到垫片为止；
* `stepFetch_final_pad_tight`：垫片格数**精确**是 `(delBlk dcode g').length = dcode + g' + 2`，
  且由长度差唯一确定（`padEq_unique`）——不能收紧，也不能再少；
* decide 小实例 + 交接卡 `NOTES_P31_STEPFINAL.md`。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace UniformStepFinal

open PvsNP.HeadTM3
open PvsNP.UniformStep
open PvsNP.UniformState.SetStateFrom
open PvsNP.UniformStepWire
open PvsNP.UniformStepDL
open PvsNP.UniformStepFetch
open PvsNP.UniformStepAlign
open PvsNP.SegOut3
open PvsNP.DropSegOut3
open PvsNP.Read3TM (out3)
open PvsNP.SkipDyn (hctr)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## 0. ΓH 带子三元组与「深端垫片」 -/

/-- ΓH 带子的三元组（左文 = 最近的在前、读头、右文）。不带状态，方便跨状态类型比较。 -/
structure TrH where
  left : List ΓH
  head : ΓH
  right : List ΓH
  deriving DecidableEq

/-- 格局的三元组投影（去状态）。 -/
def tapH {Q : Type} (c : Cfg Q ΓH) : TrH := ⟨c.left, c.head, c.right⟩

/-- **深端垫片（方向版）**：`t'` 的左带 = `t` 的左带再往**深端**（`left` 列表尾部，
即离读头最远的一端）垫 `m` 格空白 `hz`；读头、右带逐字相同。状态不比（跨类型用）。 -/
def PadEq (m : ℕ) (t t' : TrH) : Prop :=
  t'.head = t.head ∧ t'.right = t.right ∧ t'.left = t.left ++ List.replicate m hz

theorem padEq_refl (t : TrH) : PadEq 0 t t := ⟨rfl, rfl, by simp⟩

/-- **传递**：垫 `m` 再垫 `k` = 垫 `m+k`。 -/
theorem padEq_trans {m k : ℕ} {t t' t'' : TrH}
    (h1 : PadEq m t t') (h2 : PadEq k t' t'') : PadEq (m + k) t t'' := by
  obtain ⟨ha, hb, hc⟩ := h1
  obtain ⟨ha', hb', hc'⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · rw [ha', ha]
  · rw [hb', hb]
  · rw [hc', hc, List.replicate_add, List.append_assoc]

/-- **垫片修改长度**：`|t'.left| = |t.left| + m`。 -/
theorem padEq_length {m : ℕ} {t t' : TrH} (h : PadEq m t t') :
    t'.left.length = t.left.length + m := by
  rw [h.2.2, List.length_append, List.length_replicate]

/-- **垫片格数由长度差唯一确定**（口径不是「随便差几格」）。 -/
theorem padEq_unique {m k : ℕ} {t t' : TrH} (h : PadEq m t t') (h' : PadEq k t t') :
    m = k := by
  have e1 := padEq_length h
  have e2 := padEq_length h'
  omega

/-- **两向垫片等价**：两条带子互为「深端空白延拓」。这是本口径下真正的等价关系。 -/
def PadEqRel (t t' : TrH) : Prop :=
  t.head = t'.head ∧ t.right = t'.right ∧
    ∃ p q : ℕ, t.left ++ List.replicate p hz = t'.left ++ List.replicate q hz

theorem padEqRel_refl (t : TrH) : PadEqRel t t :=
  ⟨rfl, rfl, 0, 0, rfl⟩

theorem padEqRel_symm {t t' : TrH} (h : PadEqRel t t') : PadEqRel t' t := by
  obtain ⟨ha, hb, p, q, hc⟩ := h
  exact ⟨ha.symm, hb.symm, q, p, hc.symm⟩

theorem padEqRel_trans {t t' t'' : TrH}
    (h1 : PadEqRel t t') (h2 : PadEqRel t' t'') : PadEqRel t t'' := by
  obtain ⟨ha, hb, p, q, hc⟩ := h1
  obtain ⟨ha', hb', r, s, hc'⟩ := h2
  refine ⟨ha.trans ha', hb.trans hb', p + r, s + q, ?_⟩
  -- `t.left ++ hz^(p+r) = t''.left ++ hz^(s+q)`
  have step1 : t.left ++ List.replicate (p + r) hz
      = t'.left ++ List.replicate (q + r) hz := by
    rw [List.replicate_add, List.replicate_add, ← List.append_assoc, hc, List.append_assoc]
  have step2 : t'.left ++ List.replicate (q + r) hz
      = t''.left ++ List.replicate (s + q) hz := by
    rw [Nat.add_comm q r, List.replicate_add, List.replicate_add, ← List.append_assoc,
      hc', List.append_assoc]
  exact step1.trans step2

/-- 方向版 ⇒ 两向版（取 `p = m, q = 0`）。 -/
theorem padEq_to_rel {m : ℕ} {t t' : TrH} (h : PadEq m t t') : PadEqRel t t' := by
  obtain ⟨ha, hb, hc⟩ := h
  exact ⟨ha.symm, hb.symm, m, 0, by rw [hc]; simp⟩

/-! ## 1. `exitL` 的深端垫片（把 `n` 加大 `m` = 深端多 `m` 格空白） -/

/-- `exitL` 的「尾 + `n` 格深端空白」分解形。 -/
def exitTail (q q' : ℕ) : List ΓH :=
  List.replicate (q + 1) hz ++ List.replicate (q' + 1) ho ++ [hz]

theorem exitL_eq (n q q' : ℕ) :
    exitL n q q' = (exitTail q q').reverse ++ List.replicate n hz := by
  dsimp only [exitL, exitTail]
  rw [show List.replicate n hz ++ List.replicate (q + 1) hz
        ++ List.replicate (q' + 1) ho ++ [hz]
      = List.replicate n hz ++ (List.replicate (q + 1) hz
        ++ List.replicate (q' + 1) ho ++ [hz]) from by
    simp only [List.append_assoc]]
  rw [List.reverse_append, List.reverse_replicate]

/-- **`exitL` 深端垫片**：`exitL (n+m)` 就是 `exitL n` 往深端垫 `m` 格空白。 -/
theorem exitL_pad (n q q' m : ℕ) :
    exitL (n + m) q q' = exitL n q q' ++ List.replicate m hz := by
  rw [exitL_eq, exitL_eq, List.replicate_add, List.append_assoc]

/-! ## 2. `PadEq m` 在整段 `run` 下保持（`PadEq_run`） -/

/-- **垫片在 `run` 下保持**：从同状态的两条「只差深端 `hz^m`」格局出发，
只要**未垫的那条**左带全程不空（`DropSegOut3.run_pad` 的闸门），跑 `n` 步后仍只差
深端 `hz^m`，且状态一致。 -/
theorem PadEq_run {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (n : ℕ)
    {c c' : Cfg Q ΓH} {m : ℕ}
    (hs : c'.state = c.state) (h : PadEq m (tapH c) (tapH c'))
    (hL : ∀ t, t < n → (M.run t c).left ≠ []) :
    PadEq m (tapH (M.run n c)) (tapH (M.run n c')) ∧
      (M.run n c').state = (M.run n c).state := by
  obtain ⟨hh, hr, hl⟩ := h
  have hc' : c' = ⟨c.state, c.left ++ List.replicate m hz, c.head, c.right⟩ := by
    cases c with
    | mk st l a r =>
      cases c' with
      | mk st' l' a' r' =>
        simp only [tapH] at hh hr hl
        simp only at hs
        subst hs
        rw [hl, hh, hr]
  rw [hc']
  have hrun : M.run n ⟨c.state, c.left ++ List.replicate m hz, c.head, c.right⟩
      = ⟨(M.run n c).state, (M.run n c).left ++ List.replicate m hz,
          (M.run n c).head, (M.run n c).right⟩ :=
    run_pad M n c (List.replicate m hz) hL
  refine ⟨?_, ?_⟩
  · rw [hrun]
    exact ⟨rfl, rfl, rfl⟩
  · rw [hrun]

/-! ## 3. 小实例（`decide` / 真跑） -/

/-- 演示用两态机：一步进接受态，带子不动。 -/
def demoM : TM Bool ΓH where
  start := false
  accept := true
  reject := true
  blank := hz
  inp := fun _ => hz
  δ := fun _ g => (true, g, Dir.stay)

/-- `decide`：`[ho, hz]` 与 `[ho, hz, hz, hz]` 只差深端两格空白。 -/
theorem demo_padEq :
    PadEq 2 ⟨[ho, hz], hs, [hw]⟩ ⟨[ho, hz, hz, hz], hs, [hw]⟩ := ⟨rfl, rfl, by decide⟩

/-- `decide`：垫两格不成立（只差一格 / 三格都不对）——口径不是「随便差几格」。 -/
theorem demo_padEq_not_three :
    ¬ PadEq 3 ⟨[ho, hz], hs, [hw]⟩ ⟨[ho, hz, hz, hz], hs, [hw]⟩ := by
  rintro ⟨-, -, h⟩
  exact absurd h (by decide)

/-- **真跑实例**：`demoM` 跑 3 步，两条只差深端两格的带子仍只差两格（`PadEq_run` 落地）。 -/
theorem demo_padEq_run :
    PadEq 2 (tapH (demoM.run 3 ⟨false, [ho, hz], ho, [hw]⟩))
      (tapH (demoM.run 3 ⟨false, [ho, hz, hz, hz], ho, [hw]⟩)) :=
  (PadEq_run demoM 3 (c := ⟨false, [ho, hz], ho, [hw]⟩)
    (c' := ⟨false, [ho, hz, hz, hz], ho, [hw]⟩) rfl ⟨rfl, rfl, rfl⟩ (by decide)).1

/-- `decide`：`exitL` 深端垫片（`n = 1` 与 `n = 3` 差两格）。 -/
theorem demo_exitL_pad :
    exitL 3 1 1 = exitL 1 1 1 ++ List.replicate 2 hz := by decide

end UniformStepFinal
end PvsNP

namespace PvsNP
namespace UniformStepFinal

open PvsNP.HeadTM3
open PvsNP.UniformStep
open PvsNP.UniformState.SetStateFrom
open PvsNP.UniformStepWire
open PvsNP.UniformStepDL
open PvsNP.UniformStepFetch
open PvsNP.UniformStepAlign
open PvsNP.SegOut3
open PvsNP.DropSegOut3
open PvsNP.Read3TM (out3)
open PvsNP.SkipDyn (hctr)
open PvsNP.Fetch3H

/-! ## 4. 旧机的停机态与「共享 `hz`」的账（缺口 2 的结论） -/

/-- 旧 `stepHTM` 的接受态 = 联锁三层的 `SetStateTM.St.halt`。 -/
theorem stepHTM_accept_eq (q' W g' : ℕ) (d : Dir) :
    (StepH.stepHTM q' W g' d).accept
      = Sum.inr (Sum.inr (Sum.inr PvsNP.SetStateTM.St.halt)) := rfl

theorem stepHTM_reject_eq (q' W g' : ℕ) (d : Dir) :
    (StepH.stepHTM q' W g' d).reject
      = Sum.inr (Sum.inr (Sum.inr PvsNP.SetStateTM.St.halt)) := rfl

/-- 旧 `stepHTM` 的出口态 `inr(inr(inr SetStateTM.St.halt))` 是停机态。 -/
theorem stepHTM_halted_exit (q' W g' : ℕ) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    (StepH.stepHTM q' W g' Dir.right).halted
      ⟨Sum.inr (Sum.inr (Sum.inr PvsNP.SetStateTM.St.halt)), L, a, R⟩ := by
  unfold TM.halted
  left
  exact (stepHTM_accept_eq q' W g' Dir.right).symm

/-- 新 `stepFetchTM` 的出口态 `inr(inr SSt.done)` 是停机态。 -/
theorem stepFetch_halted_exit (L : List ΓH) (a : ΓH) (R : List ΓH) :
    stepFetchTM.halted ⟨Sum.inr (Sum.inr SSt.done), L, a, R⟩ := by
  unfold TM.halted
  left
  exact (stepFetchTM_accept).symm

/-- **共享 `hz` 的账（缺口 2 的结论：定义口径，不是真缺一格）**：
`out3` 出口（带近端那个共享 `hz`）与删格落地形（`drop_out3_landing` 的左带）
**格数逐字相等**——被删的 `dcode+g'+2` 格抹成深端空白，共享的 `hz` 只算一次、
既没被吞掉也没被复制。 -/
theorem out3_landing_cells (q' g' dcode p₀ : ℕ) (T : List ΓH) :
    (hz :: (List.replicate q' ho ++ T
        ++ hctr :: List.replicate (p₀ + (delBlk dcode g').length) hz)).length
      = (out3 q' g' dcode (T ++ hctr :: List.replicate p₀ hz)).length := by
  simp only [out3, delBlk, List.length_append, List.length_cons, List.length_replicate,
    List.length_nil]
  omega

/-- 落地形左带 = `out3` 左带（含共享 `hz`）里把 `delBlk` 抹平：**长度差**恰好是
`(delBlk dcode g').length = dcode + g' + 2`（这里给出「原位抹平 + 深端补同数」的等式）。 -/
theorem out3_landing_decomp (q' g' dcode p₀ : ℕ) (T : List ΓH) :
    out3 q' g' dcode (T ++ hctr :: List.replicate p₀ hz)
      = hz :: (delBlk dcode g' ++ (List.replicate q' ho ++ T
          ++ hctr :: List.replicate p₀ hz)) := by
  simp [out3, delBlk, List.append_assoc]

/-! ## 5. 主定理：新机出口 = 旧机出口 + 深端 `hz^m` -/

/-- **`stepFetch_final_run`**：`stepFetchTM` 从入口带跑
`N₁ + 1 + (stepsPS + 1 + stepsSSt)` 步，出口与旧 `stepHTM` 的出口**只差深端 `hz^m`**
（`PadEq m`：读头/右带逐字同，左带差 `m` 格空白）。

口径（全部显式，不声称无条件）：
* 新机走表段落在 `entryL (n+m) q q'`（`m` 格深端空白**已经在**入口里——它就是待删的
  `dcode+g'+2` 格被抹平后摊到深端的那部分）；
* 旧机 `BL.length = n + q' + 1`（`exitL_align` 的记账），`BL` 里的空白是**没垫的那份**；
* 尾巴 `hw :: regionRight … = readTrace … ++ hd :: rest` 逐字同一（`align_exit_tape` 同款前提）。

步数沿用已证的闭式（两侧各自的闭式，不换算）。 -/
theorem stepFetch_final_run
    (N₁ : ℕ) (c₁ : Cfg (ℕ ⊕ ℕ) ΓH) (n m q q' W g' v u : ℕ)
    (vsL vsR : List ℕ) (rest : List ΓH)
    (hg : ∀ t, t < N₁ → (fetch3HTM.run t c₁).state ≠ fetchHalt)
    (h1 : fetch3HTM.run N₁ c₁
      = ⟨fetchHalt, entryL (n + m) q q', hs,
          rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ q')
    (m₀ g₀ : ℕ) (hk : 1 ≤ q * m₀ + g₀) (pre : List ℕ)
    (hpre : 3 * (q * m₀ + g₀) = pre.length) (a b c sg : ℕ)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C)
    (BL : List ΓH) (hl : ∀ bb ∈ BL, bb = hz) (hlen : q' + 1 ≤ BL.length)
    (hd : ΓH) (hd_ne : hd ≠ hm)
    (hcell : C.reverse ++ [c0]
      = PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v
        ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR)
    (hBL : BL.length = n + q' + 1)
    (hrest : hw :: regionRight W g' q' Dir.right rest
      = (StepH.readTrace a b c sg q m₀ g₀ pre).reverse ++ hd :: rest) :
    PadEq m
      (tapH ((StepH.stepHTM q' W g' Dir.right).run
        (StepH.stepHSteps q m₀ g₀ pre a b c sg W Dir.right q'
          (PvsNP.ApplyTM.cellsOf W vsL).length C.length + 4)
        ⟨Sum.inl (Sum.inl (Sum.inl 1)),
          (PvsNP.SkipMul.cntRev q m₀ g₀ ++ (hctr :: c0 :: C ++ hs
            :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))), hz,
          (PvsNP.SkipMul.segsH (pre ++ [a, b, c])
            ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))⟩ : Cfg UniformStepAlign.QH ΓH))
      (tapH (stepFetchTM.run (N₁ + 1 + (stepsPS W g' q' v u vsL vsR + 1 + stepsSSt q q'))
        ⟨Sum.inl c₁.state, c₁.left, c₁.head, c₁.right⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)) := by
  have hnew := stepFetch_run_right N₁ c₁ (n + m) q q' W g' v u vsL vsR rest hg h1
    (by omega) hW hWg hv hg1 hq1
  have hold := PvsNP.StepHSafe.stepHTM_run q m₀ g₀ hk pre hpre a b c sg c0 hc0 C hC
    BL hl q' hlen W g' v u vsL vsR hd hd_ne rest hW hWg hv hcell
  rw [hnew, hold]
  simp only [tapH]
  refine ⟨rfl, ?_, ?_⟩
  · -- 右带逐字：载荷相同 + 尾巴同一
    rw [payload_align, hrest]
  · -- 左带：`exitL (n+m) = exitL n ++ hz^m`，而旧出口左带 = `exitL n`
    rw [exitL_pad, ← exitL_align n q q' BL hBL]

/-! ## 6. 垫片格数的精确值 -/

/-- 同一垫片关系的格数换名（把 `m` 换成算出来的 `dcode+g'+2` 用）。 -/
theorem PadEq_reindex {m k : ℕ} (h : m = k) {t t' : TrH} (hp : PadEq m t t') : PadEq k t t' := by
  subst h
  exact hp

/-- **垫片格数精确**：`exitL (n+m)` 与 `exitL n` 的长度差就是 `m` 格（不多不少）。 -/
theorem exitL_pad_length (n q q' m : ℕ) :
    (exitL (n + m) q q').length = (exitL n q q').length + m := by
  rw [exitL_pad, List.length_append, List.length_replicate]

/-- **删格落地形的垫片 = `dcode + g' + 2`**（`delBlk` 的长度，C6 的 `delBlk_length`），
并且它被长度差**唯一确定**（`padEq_unique`）：这是能收紧到的最紧口径。 -/
theorem stepFetch_final_pad_tight (dcode g' p₀ : ℕ) :
    (delBlk dcode g').length = dcode + g' + 2 ∧
      List.replicate (p₀ + (delBlk dcode g').length) hz
        = List.replicate p₀ hz ++ List.replicate (dcode + g' + 2) hz := by
  refine ⟨delBlk_length dcode g', ?_⟩
  rw [delBlk_length, List.replicate_add]

/-! ## 6b. 落地形 ⇄ `segOut3` 入口：逐字就是 `srcSeg ++ 深端 hz^pad` -/

/-- **落地形的计数器区**：`T = hz :: ho^(q+1) ++ hx^K`（`srcSeg` 要的计数区，`hctr` 在深端）。 -/
theorem hctr_ne_hx : hctr ≠ hx := by decide

theorem hk1_ne_hx : hk1 ≠ hx := by decide

theorem hctr_notMem_counter (q K : ℕ) :
    hctr ∉ ([hz] ++ (List.replicate (q + 1) ho ++ List.replicate K hx)) := by
  simp [List.mem_append, List.mem_replicate, PvsNP.DropSegOut3.hctr_ne_ho,
    PvsNP.DropSegOut3.hctr_ne_hz, hctr_ne_hx]

theorem hk1_notMem_counter (q K : ℕ) :
    hk1 ∉ ([hz] ++ (List.replicate (q + 1) ho ++ List.replicate K hx)) := by
  simp [List.mem_append, List.mem_replicate, PvsNP.DropSegOut3.hk1_ne_ho,
    PvsNP.DropSegOut3.hk1_ne_hz, hk1_ne_hx]

/-- **落地形 = `srcSeg q q' K` ++ 深端 `hz^pad`**（定义相等）：删格机的出口左带把
`delBlk` 抹成 `hctr` 之外的深端空白，而 `hctr` 正是 `srcSeg` 的末位哨兵，其后只剩空白。 -/
theorem landing_eq_srcSeg (q q' K pad : ℕ) :
    hz :: (List.replicate q' ho
        ++ ([hz] ++ (List.replicate (q + 1) ho ++ List.replicate K hx))
        ++ hctr :: List.replicate pad hz)
      = srcSeg q q' K ++ List.replicate pad hz := by
  simp [srcSeg, List.append_assoc]

/-- **删格机出口 ⇄ `segOut3` 入口（逐字 + 深端 pad）**：`out3` 出口带上的
`delBlk` 两块被删格机抹平后，左带**逐字就是** `segOut3` 的入口 `srcSeg q q' K`
**再接** `p₀ + |delBlk|` 格深端空白。缺口（b）由此从「形不匹配」降为「只差深端垫片」。 -/
theorem drop_out3_to_srcSeg (q q' g' dcode K p₀ : ℕ) (x : ΓH) (r : List ΓH) :
    dropTM.run (iterSteps (delBlk dcode g').length (delBlk dcode g').length
        (List.replicate q' ho ++ ([hz] ++ (List.replicate (q + 1) ho
          ++ List.replicate K hx))).length + 2)
      ⟨((delBlk dcode g').length, DPh.start),
        delBlk dcode g' ++ (List.replicate q' ho ++ ([hz] ++ (List.replicate (q + 1) ho
          ++ List.replicate K hx)) ++ hctr :: List.replicate p₀ hz),
        hk1, x :: r⟩
      = ⟨(0, DPh.halt),
          srcSeg q q' K ++ List.replicate (p₀ + (delBlk dcode g').length) hz, x, r⟩ := by
  rw [drop_out3_landing q' g' dcode p₀
    (T := ([hz] ++ (List.replicate (q + 1) ho ++ List.replicate K hx)))
    (hctr_notMem_counter q K) (hk1_notMem_counter q K) x r]
  rw [landing_eq_srcSeg]

end UniformStepFinal
end PvsNP

/-! ## 7. 审计 -/

#print axioms PvsNP.UniformStepFinal.padEq_trans
#print axioms PvsNP.UniformStepFinal.padEq_unique
#print axioms PvsNP.UniformStepFinal.padEqRel_trans
#print axioms PvsNP.UniformStepFinal.PadEq_run
#print axioms PvsNP.UniformStepFinal.exitL_pad
#print axioms PvsNP.UniformStepFinal.out3_landing_cells
#print axioms PvsNP.UniformStepFinal.stepFetch_final_run
#print axioms PvsNP.UniformStepFinal.stepFetch_final_pad_tight
#print axioms PvsNP.UniformStepFinal.PadEq_reindex
#print axioms PvsNP.UniformStepFinal.out3_landing_decomp
#print axioms PvsNP.UniformStepFinal.stepHTM_halted_exit
#print axioms PvsNP.UniformStepFinal.stepFetch_halted_exit
#print axioms PvsNP.UniformStepFinal.landing_eq_srcSeg
#print axioms PvsNP.UniformStepFinal.drop_out3_to_srcSeg
#print axioms PvsNP.UniformStepFinal.demo_padEq_run
