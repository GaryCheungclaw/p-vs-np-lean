import PvsNP.InterpBSeg1Counter
import PvsNP.InterpBSeg456Sketch

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-!
# L194 · 统一修正版接口：把「待消 Prop」全换成带前提的修正版

**不改任何已存在的 `.lean`。** 清单见 `NOTES_L194_PENDINGFIX.md`。

## 本卡要解决的事

L189/L191 留下的「pending」命题里，有一条是**假**的（`Seg1CounterLandPending`），
而 L190 判为「过度规定」的 `Seg3ContentRelocateSpec` 其实是**恒真空洞命题**
（`∀ s` 且无任何关于 `s` 的假设 ⇒ `n = 0` 即真）。若后续装配直接拿它们当目标，
就会一头撞假命题、或白证一个恒真式。

本文件：
1. 把假的换成 L191 的修正版（re-export，不重证）；
2. 给两条「真但弱」的（`Seg1InitPending` / `Seg3WritebackPending`）各一条**可证的加强版**
   （步数 ≥ 1、一台机管所有 `c`、非退化 `start ≠ accept`）；
3. 把空洞的内容层 spec 换成**非空洞、可证**的 `Seg3ContentFix`；
4. 另立 `Residual'`（不动原 `Residual`），并证明
   `Residual ↔ Residual' ↔ Seg2MachinePending` —— 剩余义务**只剩整机一条**。

## 诚实边界

* `Seg1CounterLandPending'` 仍**不**要求在真机上「落带后再左扫回原位」——那是整机内部记账，
  接口只需 `s.M`（L190 判定），本卡不接进 `Residual'`（见 NOTES §5.3）。
* 加强版初始化**仍允许 `s` 依赖相位 `p`**：`encCfg p` 的状态寄存器随 `p` 变
  （`outerState p q = q + k·p`），这是编码的固有性质，不是缺陷。本卡不写假定理。
-/

namespace PvsNP
namespace InterpBPendingFix

open PvsNP.InterpBSeg2
open PvsNP.InterpBSeg2c
open PvsNP.InterpBSeg1Init
open PvsNP.InterpBSeg1Counter
open PvsNP.InterpBSeg3

/-! ## §1 假命题 → L191 修正版（re-export，不重证） -/

/-- **判定卡**：原 `Seg1CounterLandPending` **假**，修正版（加 `1 < stateCount`）**真**。 -/
theorem seg1_counter_verdict :
    ¬ PvsNP.InterpBSeg1Init.Seg1CounterLandPending
      ∧ PvsNP.InterpBSeg1Counter.Seg1CounterLandPending' :=
  ⟨PvsNP.InterpBSeg1Counter.seg1CounterLandPending_false,
   PvsNP.InterpBSeg1Counter.seg1CounterLandPending'_holds⟩

/-! ## §2 `Seg1InitPending` 的加强版（真证）

原命题弱在：`steps` 可为 `0`（`TM.init` 白送初态）、`s` 可已是停机态。
加强版要求：**至少走 1 步**，且当内层机初态非终止态时 `s.start ≠ s.accept`。
机器取 `initTM`（`δ := stay` ⇒ `run n = id`，故 `n := 1` 即落地）。 -/

/-- **加强版初始化落带**：≥ 1 步、非退化状态（`M.start ≠ M.accept ⇒ s.start ≠ s.accept`）。 -/
def Seg1InitPendingFix : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (M : OTM (Fin k) (Fin m)) (p : Fin P),
    M.toTM.start ≠ M.toTM.accept →
    ∃ s : TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)),
      s.start ≠ s.accept
        ∧ ∀ x : List Bool, ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4 * (x.length + 1)
            ∧ s.run n (s.init x)
                = encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p (M.oinit x).cfg

/-- **加强版初始化落带的兑现**：`initTM` + `steps := 1`。 -/
theorem seg1InitPendingFix_holds : Seg1InitPendingFix := by
  intro k m P ki ctrl B M p hne
  let acc := outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.accept
  let rej := outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.reject
  refine ⟨initTM (B := B) p M acc rej, ?_, ?_⟩
  · -- `start ≠ accept`：`outerState` 固定 `p` 时对状态单射
    show (initTM (B := B) p M acc rej).start ≠ (initTM (B := B) p M acc rej).accept
    simp only [initTM]
    intro h
    exact hne (PvsNP.InterpBSeg3.outerState_fixed_injective
      (k := k) (P := P) (ki := ki) (ctrl := ctrl) p h)
  · intro x
    refine ⟨1, by omega, by omega, ?_⟩
    calc (initTM (B := B) p M acc rej).run 1 ((initTM (B := B) p M acc rej).init x)
        = (initTM (B := B) p M acc rej).init x := initTM_run p M acc rej 1 _
      _ = encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p (M.oinit x).cfg :=
            initTM_init (B := B) p M acc rej x

/-! ## §3 `Seg3WritebackPending` 的加强版（真证）

原命题弱在：`steps ≤ 8` 允许 `0`；`∃ s` 在 `∀ c` **之内**（`s` 可逐 `c` 定制）。
加强版：`1 ≤ steps ≤ 8`；一台 `s` 管**所有** `c`；内层初态非终止时 `s.start ≠ s.accept`。 -/

/-- **加强版写回状态层**：单机管所有 `c`、`1 ≤ steps ≤ 8`、非退化状态。 -/
def Seg3WritebackFix : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (M : OTM (Fin k) (Fin m)) (p : Fin P),
    ∃ s : TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)),
      (M.toTM.start ≠ M.toTM.accept → s.start ≠ s.accept)
        ∧ ∃ steps : ℕ, 1 ≤ steps ∧ steps ≤ 8
            ∧ ∀ c : Cfg (Fin k) (Fin m),
                ((s.run steps
                      (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c)).state
                    = s.accept
                  ↔ c.state = M.accept)

/-- **加强版写回状态层的兑现**：`initTM` + `steps := 1` + `outerState` 单射。 -/
theorem seg3WritebackFix_holds : Seg3WritebackFix := by
  intro k m P ki ctrl B M p
  let acc := outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.accept
  let rej := outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.reject
  refine ⟨initTM (B := B) p M acc rej, ?_, 1, le_rfl, by norm_num, ?_⟩
  · intro hne h
    exact hne (PvsNP.InterpBSeg3.outerState_fixed_injective
      (k := k) (P := P) (ki := ki) (ctrl := ctrl) p h)
  · intro c
    have hr : (initTM (B := B) p M acc rej).run 1
          (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c)
        = encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c :=
      initTM_run p M acc rej 1 _
    rw [hr]
    change (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p c.state = acc)
      ↔ c.state = M.toTM.accept
    constructor
    · intro h
      exact PvsNP.InterpBSeg3.outerState_fixed_injective
        (k := k) (P := P) (ki := ki) (ctrl := ctrl) p h
    · intro h
      rw [h]

/-- **加强版 ⇒ 原版**（证明加强是真加强，不是绕路）。 -/
theorem seg3WritebackFix_imp_pending :
    Seg3WritebackFix → PvsNP.InterpBSeg2Assemble.Seg3WritebackPending := by
  intro h k m P ki ctrl B M p c
  obtain ⟨s, _hne, steps, _h1, h2, hall⟩ := h k m P ki ctrl B M p
  exact ⟨s, steps, h2, hall c⟩

/-! ## §4 `Seg3ContentRelocateSpec` 是恒真空洞命题 ⇒ 换成非空洞的 `Seg3ContentFix`

原 spec 对 `s` **零假设**：取 `n = 0`，`wbIn` 的右带 `pack t ++ markRb :: tl` 里
`pack t` 全是位格、`markRb` 是标记格（值 `m+3 > m+1`），故读出 `pack t`、解回 `t`。 -/

/-- 位格 ≠ 标记格（`bitEmbed b` 的值是 `m`/`m+1`，`markEmbed j` 的值是 `m+2+j`）。 -/
theorem bitEmbed_ne_markEmbed (b : Bool) (j : Fin B) :
    bitEmbed (m := m) (B := B) b ≠ markEmbed (m := m) (B := B) j := by
  intro h
  have hv := congrArg Fin.val h
  cases b <;> simp [bitEmbed, markEmbed] at hv <;> omega

/-- `pack t` 里没有任何标记格。 -/
theorem pack_cells_ne_mark (t : List G10) (j : Fin B) :
    ∀ c ∈ pack (m := m) (B := B) t, c ≠ markEmbed (m := m) (B := B) j := by
  induction t with
  | nil => intro c hc; simp [pack] at hc
  | cons g gs ih =>
      intro c hc
      simp only [pack, List.mem_append] at hc
      rcases hc with hc | hc
      · obtain ⟨b, hb⟩ := PvsNP.InterpBSeg2c.simCells_cells_are_bits
          (m := m) (B := B) g c hc
        rw [hb]
        exact bitEmbed_ne_markEmbed b j
      · exact ih c hc

/-- **原 spec 恒真**：不动原文件，仅在此证明它（`n := 0`，与 `s` 无关）。 -/
theorem seg3ContentRelocateSpec_vacuous (m B : ℕ) :
    PvsNP.InterpBSeg3.Seg3ContentRelocateSpec m B := by
  intro h4 s t tl
  refine ⟨0, Nat.zero_le _, ?_⟩
  change unpack (m := m) (B := B)
      (readRegion (markRb (m := m) (B := B) (by omega))
        ((wbIn (m := m) (B := B) (by omega) t tl).right)) = some t
  simp only [wbIn]
  rw [readRegion_append (markR := markRb (m := m) (B := B) (by omega))
    (seg := pack (m := m) (B := B) t) (tl := tl)
    (h := fun c hc => pack_cells_ne_mark (m := m) (B := B) t ⟨1, by omega⟩ c hc)]
  exact unpack_pack (m := m) (B := B) t

/-- **`Seg3AssemblePending` 是真的**（`accept=2`/`start=0` 是 `rfl`，内容那件恒真）。 -/
theorem seg3AssemblePending_holds : PvsNP.InterpBSeg3.Seg3AssemblePending := by
  intro m B B2
  exact ⟨rfl, rfl, seg3ContentRelocateSpec_vacuous m B⟩

/-- **非空洞的内容层义务**：**具体**写回机在任意 `t` 上线性步数内达 `accept` 且区域解码 `= t`。
（这是 L187 的 `writeBack_run`/`steps_le`/`decode` 三件拼成的一条，`s` 不随 `t` 定制。） -/
def Seg3ContentFix (m B : ℕ) : Prop :=
  ∀ (B2 : 2 ≤ B),
    ∃ s : TM (Fin 4) (Fin (altCount m B)),
      s.accept = (2 : Fin 4)
        ∧ ∀ (t : List G10) (tl : List (Fin (altCount m B))),
            ∃ n : ℕ, n ≤ 4 * ((pack (m := m) (B := B) t).length + 1)
              ∧ (s.run n (wbIn (m := m) (B := B) B2 t tl)).state = s.accept
              ∧ unpack (m := m) (B := B)
                  (readRegion (markRb (m := m) (B := B) (by omega))
                    (s.run n (wbIn (m := m) (B := B) B2 t tl)).right) = some t

/-- **非空洞内容层义务的兑现**：取 `s := wbTM`、`n := 2·|pack t| + 3`。 -/
theorem seg3ContentFix_holds : ∀ m B, Seg3ContentFix m B := by
  intro m B B2
  refine ⟨wbTM (m := m) (B := B) B2, rfl, ?_⟩
  intro t tl
  refine ⟨2 * (pack (m := m) (B := B) t).length + 3,
    writeBack_steps_le (m := m) (B := B) t, ?_, ?_⟩
  · rw [writeBack_run]; rfl
  · exact writeBack_decode (m := m) (B := B) B2 t tl

/-! ## §5 `Residual` 的真实形状：`Residual ↔ Seg2MachinePending` -/

/-- **`Residual` 只等价于整机义务**（另两件已分别真证）。 -/
theorem residual_iff_machine :
    PvsNP.InterpBSeg456.Residual ↔ PvsNP.InterpBSeg2Assemble.Seg2MachinePending := by
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, PvsNP.InterpBSeg1Init.seg1InitPending_holds, seg3AssemblePending_holds⟩

/-! ## §6 修正版 Residual（`Residual'`，不动原文件） -/

/-- **修正版剩余义务**：整机 + 加强版初始化 + 加强版写回 + 非空洞内容层。 -/
def Residual' : Prop :=
  PvsNP.InterpBSeg2Assemble.Seg2MachinePending
    ∧ Seg1InitPendingFix
    ∧ Seg3WritebackFix
    ∧ (∀ m B, Seg3ContentFix m B)

/-- **`Residual'` 也只等价于整机义务**。 -/
theorem residual'_iff_machine :
    Residual' ↔ PvsNP.InterpBSeg2Assemble.Seg2MachinePending := by
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, seg1InitPendingFix_holds, seg3WritebackFix_holds, seg3ContentFix_holds⟩

/-- **修正版与原 `Residual` 等价**（两者都只剩整机一条）。 -/
theorem residual_iff_residual' : PvsNP.InterpBSeg456.Residual ↔ Residual' := by
  rw [residual_iff_machine, residual'_iff_machine]

/-- 修正版 Residual ⇒ 接口（丢分解辅助，只用整机）。 -/
theorem inlineWeak_of_residual' (h : Residual') : InlineSimSpecB_weak :=
  PvsNP.InterpBSeg2Assemble.inlineWeak_of_pending (residual'_iff_machine.mp h)

/-- 修正版 Residual ⇒ `SpaceInterpB`（下游消费）。 -/
theorem spaceInterpB_of_residual' {A : List Bool → Bool} (hA : oracleLang A ∈ PSPACE)
    (h : Residual') : SpaceInterpB A :=
  spaceInterpB_of_memPSPACE_weak hA (inlineWeak_of_residual' h)

/-! ## §7 一处拿全 -/

/-- **L194 总交付**：假命题已换成修正版；两条弱命题已加强并证；空洞 spec 已换非空洞；
`Residual ↔ Residual' ↔ Seg2MachinePending`。 -/
theorem l194_summary :
    (¬ PvsNP.InterpBSeg1Init.Seg1CounterLandPending
        ∧ PvsNP.InterpBSeg1Counter.Seg1CounterLandPending')
      ∧ Seg1InitPendingFix
      ∧ Seg3WritebackFix
      ∧ (∀ m B, Seg3ContentFix m B)
      ∧ PvsNP.InterpBSeg3.Seg3AssemblePending
      ∧ (PvsNP.InterpBSeg456.Residual ↔ PvsNP.InterpBSeg2Assemble.Seg2MachinePending)
      ∧ (PvsNP.InterpBSeg456.Residual ↔ Residual') :=
  ⟨seg1_counter_verdict, seg1InitPendingFix_holds, seg3WritebackFix_holds,
   seg3ContentFix_holds, seg3AssemblePending_holds, residual_iff_machine,
   residual_iff_residual'⟩

end InterpBPendingFix
end PvsNP

#print axioms PvsNP.InterpBPendingFix.seg1_counter_verdict
#print axioms PvsNP.InterpBPendingFix.seg1InitPendingFix_holds
#print axioms PvsNP.InterpBPendingFix.seg3WritebackFix_holds
#print axioms PvsNP.InterpBPendingFix.seg3WritebackFix_imp_pending
#print axioms PvsNP.InterpBPendingFix.bitEmbed_ne_markEmbed
#print axioms PvsNP.InterpBPendingFix.pack_cells_ne_mark
#print axioms PvsNP.InterpBPendingFix.seg3ContentRelocateSpec_vacuous
#print axioms PvsNP.InterpBPendingFix.seg3AssemblePending_holds
#print axioms PvsNP.InterpBPendingFix.seg3ContentFix_holds
#print axioms PvsNP.InterpBPendingFix.residual_iff_machine
#print axioms PvsNP.InterpBPendingFix.residual'_iff_machine
#print axioms PvsNP.InterpBPendingFix.residual_iff_residual'
#print axioms PvsNP.InterpBPendingFix.inlineWeak_of_residual'
#print axioms PvsNP.InterpBPendingFix.spaceInterpB_of_residual'
#print axioms PvsNP.InterpBPendingFix.l194_summary
