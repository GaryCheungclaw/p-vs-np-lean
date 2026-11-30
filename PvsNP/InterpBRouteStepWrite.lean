import PvsNP.InterpBMachineDispatch
import PvsNP.InterpBMachineWrite
import PvsNP.MulVarBlankNorm
import PvsNP.InterpBMachineStep

/-!
# L209 · 5′ → 6′ 路由：`bz` 右带分解 + `RouteStepWrite` 的真假判定

**不改任何已存在的 `.lean`。** 详见 `NOTES_L209_ROUTESTEPWRITE.md`。

L208（`InterpBMachineDispatch.lean`，`56da256`）把总装义务收成两条路由：
`RouteInitTranscribe`（4′→4.5′，L206）与 `RouteStepWrite`（5′→6′，本卡）。
L208 的 NOTES §5 点出 5′→6′ 缺的是 **`bz` 右带分解**。本文件做三件事：

| § | 内容 | 结论 |
|---|---|---|
| §1 | `bz`（经 `padCfg` 补白后）的左/右带**逐字分解** | **真证**（`encList4_append` / `encLeft4_append` / `bz_padCfg_decomp`） |
| §2 | L208 那条 `RouteStepWrite` **按原样是假命题** | **证否**（反例：状态分量 `qc` 与 6′ 入口态 `q3` 冲突） |
| §3 | 修正版：`qc` 钉死在 `⟨3⟩` + 右带真的能切成 `pack t · wmR · tl` | **真证**（`routeStepWrite_pinned_of_band`） |
| §4 | 4.5′ 槽位用一个**空桥**填上 `Dispatcher.complete`（诚实标注为 vacuous） | **真证** + 明确说明它不解决 `TranscribeSpec` |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 一句话结论

`RouteStepWrite` 的**形式**有两个隐藏假设没写出来：
1. **状态**：`lift5 ι qc` 的 `qc` 必须**恰好**是 6′ 入口控制态 `q3 = ctrlState ⟨3⟩`；
   L208 版本对 `qc` 全称量化，取 `qc = ⟨0⟩` 立即破。
2. **右带**：`ι` 必须把**头块第一格**映到 `wmL`、并把余下带子的某处映到 `wmR` 之后
   还能被 4-格对齐的 `pack` 覆盖；L208 版本对 `ι` 全称量化，无任何约束。

这两条都不是「还没证」，而是「陈述本身欠约束」。§3 给出**把这批约束写出来之后**的真证定理。
-/

namespace PvsNP
namespace InterpBRouteStepWrite

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.BlankNorm
open PvsNP.InterpBSeg2
open PvsNP.InterpBSeg2c

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## §1 `bz` 补白后的带形分解（真证，PaddedTape 级）

`bz M e c` 的右带是「头块余 3 格 ++ 右块编码」；`padCfg` 在两端补 `i`/`j` 格空白，
补白**只落在右块编码的尾部**（以及左带的头部）。把 `encList4` / `encLeft4` 对 `++`
分配，就把 5′ 出口的带子逐字拆成「块编码部分 ++ 补白部分」。 -/

section Decomp

/-- 正向块编码对 `++` 分配。 -/
theorem encList4_append {Γ : Type} (e : Γ → Blk4) (l₁ l₂ : List Γ) :
    BlockSim.encList4 e (l₁ ++ l₂)
      = BlockSim.encList4 e l₁ ++ BlockSim.encList4 e l₂ := by
  induction l₁ with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, BlockSim.encList4_cons, ih, List.cons_append]

/-- 反向块编码（左带）对 `++` 分配。 -/
theorem encLeft4_append {Γ : Type} (e : Γ → Blk4) (l₁ l₂ : List Γ) :
    BlockSim.encLeft4 e (l₁ ++ l₂)
      = BlockSim.encLeft4 e l₁ ++ BlockSim.encLeft4 e l₂ := by
  induction l₁ with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, BlockSim.encLeft4_cons, ih, List.cons_append]

/-- **`bz` 补白后的右带分解**：5′ 出口（`stepPhaseOut = bz ∘ padCfg`）的右带
逐字等于「头块第 1/2/3 格 ++ 右块编码 ++ `j` 格补白」。
这就是 L208 NOTES §5 要的 `bz` 右带分解引理。 -/
theorem bz_padCfg_right {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (BlockSim.bz M e (BlankNorm.padCfg M c i j)).right
      = (e c.head).c1 :: (e c.head).c2 :: (e c.head).c3
          :: (BlockSim.encList4 e c.right
              ++ BlockSim.encList4 e (List.replicate j M.blank)) := by
  obtain ⟨q, l, a, r⟩ := c
  simp [BlockSim.bz, BlankNorm.padCfg, encList4_append]

/-- **`bz` 补白后的左带分解**：左带逐字等于「左块编码 ++ `i` 格补白」。 -/
theorem bz_padCfg_left {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (BlockSim.bz M e (BlankNorm.padCfg M c i j)).left
      = BlockSim.encLeft4 e c.left
          ++ BlockSim.encLeft4 e (List.replicate i M.blank) := by
  obtain ⟨q, l, a, r⟩ := c
  simp [BlockSim.bz, BlankNorm.padCfg, encLeft4_append]

/-- **整配置级分解**（4 个字段全写出）：补白只进左带尾 / 右带尾，块编码原样。 -/
theorem bz_padCfg_decomp {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    BlockSim.bz M e (BlankNorm.padCfg M c i j)
      = ⟨BlockSim.st0 M (BlankNorm.padCfg M c i j),
         BlockSim.encLeft4 e c.left
           ++ BlockSim.encLeft4 e (List.replicate i M.blank),
         (e c.head).c0,
         (e c.head).c1 :: (e c.head).c2 :: (e c.head).c3
           :: (BlockSim.encList4 e c.right
               ++ BlockSim.encList4 e (List.replicate j M.blank))⟩ := by
  obtain ⟨q, l, a, r⟩ := c
  simp [BlockSim.bz, BlankNorm.padCfg, encLeft4_append, encList4_append]

end Decomp

/-! ## §2 L208 的 `RouteStepWrite` 按原样是**假命题**（证否）

反例构件取最小的情形：`k = m = P = ki = 1`、`ctrl = 4`、`B = 2`，
`qc = ⟨0, ·⟩`（而 6′ 入口态是 `q3 = ctrlState ⟨3, ·⟩`）。

`lift5 ι qc (…)` 的状态分量**恒为** `ctrlState qc`，与 `γ` 无关；
`writePhaseIn` 的状态分量**恒为** `q3 = ctrlState ⟨3, ·⟩`。
`ctrlState` 单射 ⇒ 等式迫使 `qc = ⟨3⟩`。但 `RouteStepWrite` 对 `qc : Fin ctrl`
全称量化，取 `qc = ⟨0⟩`（`0 ≠ 3`，`4 ≤ 4`）即矛盾。 -/

section Counterexample

/-- 反例用平凡 OTM：单状态、单字母、原地不动。 -/
def M0 : OTM (Fin 1) (Fin 1) where
  start := ⟨0, by norm_num⟩
  accept := ⟨0, by norm_num⟩
  reject := ⟨0, by norm_num⟩
  blank := ⟨0, by norm_num⟩
  inp := fun _ => ⟨0, by norm_num⟩
  δ := fun _ _ => (⟨0, by norm_num⟩, ⟨0, by norm_num⟩, Dir.stay)
  ask := ⟨0, by norm_num⟩
  yes := ⟨0, by norm_num⟩
  no := ⟨0, by norm_num⟩
  wr := fun _ _ => none

/-- 反例用编码：单符号，四格全空。 -/
def e0 : Fin 1 → Blk4 :=
  fun _ => ⟨none, none, none, none⟩

/-- 反例用被模拟机配置：空带、头在唯一格。 -/
def c0 : Cfg (Fin 1) (Fin 1) := ⟨⟨0, by norm_num⟩, [], ⟨0, by norm_num⟩, []⟩

/-- 反例用字母嵌入：把三格全映到左标记 `wmL`（无任何「正确性」要求）。 -/
def ι0 : Option Bool → Fin (altCount 1 2) :=
  fun _ => InterpBMachineWrite.wmL (m := 1) (B := 2) (by norm_num)

/-- **L208 `RouteStepWrite` 是假命题。** 状态分量迫使 `qc = q3`，而陈述对 `qc` 全称量化。 -/
theorem routeStepWrite_false : ¬ InterpBMachineDispatch.RouteStepWrite := by
  intro h
  obtain ⟨t, L₀, a, tl, heq⟩ :=
    h 1 1 1 1 4 2 (by norm_num) (by norm_num)
      M0 e0 c0 0 0 ι0 ⟨0, by norm_num⟩
  -- 状态分量：`ctrlState ⟨0⟩ = ctrlState ⟨3⟩`
  have hfin : (⟨0, by norm_num⟩ : Fin 4) = ⟨3, by norm_num⟩ :=
    ctrlState_injective (k := 1) (P := 1) (ki := 1) (ctrl := 4) (by
      simpa [InterpBEntryBridge.lift5, InterpBMachineWrite.writePhaseIn,
        InterpBMachineWrite.q3] using congrArg Cfg.state heq)
  have hv : (0 : ℕ) = 3 := congrArg Fin.val hfin
  exact absurd hv (by norm_num)

end Counterexample

/-! ## §3 修正版：`qc` 钉死 + 右带可切 ⇒ 路由成立（真证）

把 `qc` 固定成 6′ 入口控制态 `⟨3, ·⟩`，并**显式**要求补白后的右带
（经 `ι` 映射后）形如 `wmL :: pack t ++ wmR :: tl`。两条约束一写出来，路由就是真定理：
左带、头格由 `ι` 直接映过去；`t / tl` 由右带切分给出。 -/

section Repaired

variable {k m P ki ctrl B : ℕ}

theorem routeStepWrite_pinned_of_band
    (hc : 4 ≤ ctrl) (B2 : 2 ≤ B)
    (M : OTM (Fin k) (Fin m)) (e : Fin m → Blk4)
    (ι : Option Bool → Fin (altCount m B))
    (qc : Fin ctrl) (hq3 : qc = ⟨3, by omega⟩)
    (hband : ∀ (c' : Cfg (Fin k) (Fin m)) (i j : ℕ),
      ι ((e c'.head).c1) = InterpBMachineWrite.wmL (m := m) (B := B) B2 ∧
        ∃ t tl, ι ((e c'.head).c2) :: ι ((e c'.head).c3)
            :: (BlockSim.encList4 e
                  (c'.right ++ List.replicate j M.toTM.blank)).map ι
          = InterpBSeg2c.pack (m := m) (B := B) t
              ++ InterpBMachineWrite.wmR (m := m) (B := B) B2 :: tl)
    (c' : Cfg (Fin k) (Fin m)) (i j : ℕ) :
    ∃ (t : List InterpBSeg2c.G10) (L₀ : List (Fin (altCount m B)))
      (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))),
      InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
          (Fin k) (Fin m) ι qc
          (InterpBMachineStep.stepPhaseOut M.toTM e c' i j)
        = InterpBMachineWrite.writePhaseIn (m := m) (B := B) hc B2 t L₀ a tl := by
  obtain ⟨hhead, t, tl, htail⟩ := hband c' i j
  refine ⟨t,
    (BlockSim.encLeft4 e (c'.left ++ List.replicate i M.toTM.blank)).map ι,
    ι ((e c'.head).c0), tl, ?_⟩
  -- 两侧都是结构字面量；逐字段展开
  simp only [InterpBEntryBridge.lift5, InterpBMachineStep.stepPhaseOut,
    BlockSim.bz, BlankNorm.padCfg, InterpBMachineWrite.writePhaseIn,
    InterpBMachineWrite.q3]
  rw [Cfg.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- state：`ctrlState qc = ctrlState ⟨3,·⟩`
    exact congrArg (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl)) hq3
  · -- left：两边都是 `(encLeft4 …).map ι`
    rfl
  · -- head：两边都是 `ι ((e c'.head).c0)`
    rfl
  · -- right：`wmL :: pack t ++ wmR :: tl`
    simp only [List.map_cons, List.cons_append]
    rw [hhead, htail]

end Repaired

/-! ## §4 4.5′ 槽位：一个**空桥**（诚实标注 vacuous）

`Dispatcher.transPhase` 是 `Option`。把一个 **恒真出口契约** 的槽位塞进去能让
`Dispatcher.complete` 变成 `true`——但这**什么也没证**：它不是 4′→5′ 的路由，
只是「每个配置等于它自己」。留着它作**反面教材**（与 `AuditVacuity` 同规矩）：
`complete` 不是真义务，`assemblyObligation` 才是。 -/

section Bridge

/-- **空桥槽位**：入口 = 配置自身、`0` 步、出口契约恒真。对任何 `TM` 都成立，
但**不**把 4′ 出口接到 5′ 入口——它只把配置接到它自己。 -/
def identitySlot {σ α : Type} [DecidableEq σ] (T : TM σ α) :
    InterpBMachineDispatch.PhaseSlot σ α where
  machine := T
  dom := Cfg σ α
  inCfg := fun c => c
  steps := fun _ => 0
  outP := fun _ _ => True
  lands := fun _ => trivial

/-- 空桥的出口契约恒真（这就是它 vacuous 的证据）。 -/
theorem identitySlot_outP {σ α : Type} [DecidableEq σ] (T : TM σ α)
    (c c' : Cfg σ α) : (identitySlot T).outP c c' := trivial

/-- 用空桥填满 4.5′ 的派发器。 -/
def dispatcherWithBridge {σO αO σB αB : Type} [DecidableEq σO] [DecidableEq σB]
    (i : InterpBMachineDispatch.PhaseSlot σO αO)
    (s : InterpBMachineDispatch.PhaseSlot σB αB)
    (w : InterpBMachineDispatch.PhaseSlot σO αO) :
    InterpBMachineDispatch.Dispatcher σO αO σB αB where
  initPhase := i
  transPhase := some (identitySlot i.machine)
  stepPhase := s
  writePhase := w

/-- 空桥派发器 `complete` 为真——**但这不代表 4′→5′ 已交付**（见 §4 引言）。 -/
theorem dispatcherWithBridge_complete {σO αO σB αB : Type}
    [DecidableEq σO] [DecidableEq σB]
    (i : InterpBMachineDispatch.PhaseSlot σO αO)
    (s : InterpBMachineDispatch.PhaseSlot σB αB)
    (w : InterpBMachineDispatch.PhaseSlot σO αO) :
    (dispatcherWithBridge i s w).complete := rfl

end Bridge

/-! ## §5 审计出口 -/

#print axioms PvsNP.InterpBRouteStepWrite.encList4_append
#print axioms PvsNP.InterpBRouteStepWrite.encLeft4_append
#print axioms PvsNP.InterpBRouteStepWrite.bz_padCfg_right
#print axioms PvsNP.InterpBRouteStepWrite.bz_padCfg_left
#print axioms PvsNP.InterpBRouteStepWrite.bz_padCfg_decomp
#print axioms PvsNP.InterpBRouteStepWrite.routeStepWrite_false
#print axioms PvsNP.InterpBRouteStepWrite.routeStepWrite_pinned_of_band
#print axioms PvsNP.InterpBRouteStepWrite.identitySlot_outP
#print axioms PvsNP.InterpBRouteStepWrite.dispatcherWithBridge_complete

end InterpBRouteStepWrite
end PvsNP
