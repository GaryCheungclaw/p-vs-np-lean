import PvsNP.InterpBEntryBridge
import PvsNP.InterpBStep1

/-!
# L200 · 4.5′ 转写相：把 4′ 出口（`entryTape`）**转写成** 5′ 入口（`stepPhaseIn` 的提升像）

**不改任何已存在的 `.lean`。** 详见 `NOTES_L200_TRANSCRIBE.md`。

## 背景（L198，`99551ef`）

`InterpBEntryBridge.TranscribeSpec` 把 4′→5′ 的过渡写成一个命题：
存在单射 `ι : Option Bool → Fin (altCount m B)`、控制态 `qc`、一台 **4′ 字母表上的**机 `tr`
（`tr.start = scanState p M`），使 `tr` 从 `tr.init x` 出发，在 `bd` 步内不停机，
并**恰好**落到 `lift5 ι qc (stepPhaseIn M.toTM e ((M.oinit x).cfg) 0 0)`。
L198 明确：两侧**类型不同**，不存在「同一形状」的直通桥；必须有一段真转写。

## 本文件交什么（全部真证，无 `sorry`）

| 名字 | 内容 |
|---|---|
| `blkOfCell` / `blkOfCell_symEmbed` | **转写表**：原生格 `symEmbed a ↦ e a`，其余一律 `⊥` 块。有限表，不新建字母表 |
| `expandCells` / `expandCells_length` / `expandCells_encCells` | 1 格 → 4 格的展开算子：`expandCells (encCells s) = encList4 e s`，长度 `4 *` |
| `drop_counters` | 删前缀：`(cnt^N ++ sep :: l).drop (N+1) = l` |
| `entryTape_decode` | **4′ 带的符号层定位**：`decCells ((entryTape …).left.drop (N+1)).reverse = some (x.map inp)` |
| `iota` / `iota_injective` / `one_le_m_plus_B` | 显式单射 `Option Bool ↪ Fin (altCount m B)`（`m ≥ 1` 由 `M.blank : Fin m` 提供） |
| `cfgOfEntry` / `cfgOfEntry_map_inp` | 由符号列表重建被模拟机配置；在输入上是 `(M.oinit x).cfg` |
| `transcribeTape` | **纯数据层转写**：符号列表 → 5′ 入口的提升像（`lift5` 后的配置） |
| `transcribeTape_eq` | 在真实输入上就是 `lift5 ι qc (stepPhaseIn … ((M.oinit x).cfg) 0 0)`（逐字） |
| `transcribeTape_allCells_*` / `transcribeTape_space_*` | 转写后整带 = `(encList4 e s).map ι`；空间 = `4 \|s\|`（`s` 非空）/ `4`（空） |
| `transcribe_cost_poly` / `transcribe_cost_absorbed` | 成本 `4·L·(4L+4) ≤ (4(L+1))²` = `O(L²)`，被 `budget_absorb` 的指数预算吸收 |
| `TranscribeObligation` | **唯一剩下的真义务**：一台 4′ 字母表上的机把这个纯数据转写「走出来」，且全程不停机 |
| `transcribeSpec_iff_obligation` | **`TranscribeSpec ↔ TranscribeObligation`**：转写相里只剩这一条运行等式，**带内容数学已全部证完** |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribe

open PvsNP.InterpBSeg2
open PvsNP.BlockSim (Blk4)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k m P ki ctrl B : ℕ}
variable {M : OTM (Fin k) (Fin m)}

/-! ## §1 展开表与 1→4 展开算子

转写机要写进带子的全部「知识」就是一张**有限表** `Fin m → Blk4`（符号 ↦ 4 格块），
以及 `symEmbed` 把它嵌进 4′ 字母表的位置。展开算子本身不产生新符号。 -/

/-- **转写表**：原生格 `symEmbed a` ↦ 该符号的 4 格块 `e a`；位/标记/越界一律 `⊥` 块。
（`e : Fin m → Blk4` 就是 5′ 侧给出的块编码；查表是有限状态机能做的，不新建字母表。） -/
def blkOfCell (e : Fin m → Blk4) (c : Fin (altCount m B)) : Blk4 :=
  match cellDecode (B := B) c with
  | some (Sum.inl a) => e a
  | _ => ⟨none, none, none, none⟩

/-- 表在原生格上的值就是 `e`（`decCells`/`cellDecode` 一侧的解码事实）。 -/
theorem blkOfCell_symEmbed (e : Fin m → Blk4) (a : Fin m) :
    blkOfCell (B := B) e (symEmbed (B := B) a) = e a := by
  unfold blkOfCell
  rw [cellDecode_symEmbed]

/-- 1 格 → 4 格展开：逐格查表、块内正序摊平（与 `BlockSim.encList4` 同构）。 -/
def expandCells (e : Fin m → Blk4) : List (Fin (altCount m B)) → List (Option Bool)
  | [] => []
  | c :: t =>
      (blkOfCell (B := B) e c).c0 :: (blkOfCell (B := B) e c).c1 ::
        (blkOfCell (B := B) e c).c2 :: (blkOfCell (B := B) e c).c3 ::
          expandCells e t

/-- 展开不丢不涨：每格 4 格。 -/
theorem expandCells_length (e : Fin m → Blk4) (s : List (Fin (altCount m B))) :
    (expandCells (B := B) e s).length = 4 * s.length := by
  induction s with
  | nil => rfl
  | cons c t ih =>
      simp only [expandCells, List.length_cons, List.length_nil, ih]
      omega

/-- **本相的核心内容等式**：把 4′ 的逐符号编码（1 格/符号）展开，恰好是 5′ 的 4 格块编码。 -/
theorem expandCells_encCells (e : Fin m → Blk4) (s : List (Fin m)) :
    expandCells (B := B) e (encCells (B := B) s) = BlockSim.encList4 e s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
      rw [BlockSim.encList4_cons]
      simp only [encCells, List.map_cons, expandCells, blkOfCell_symEmbed]
      exact congrArg
        (fun l => (e a).c0 :: (e a).c1 :: (e a).c2 :: (e a).c3 :: l) ih

/-! ## §2 4′ 带上「符号层」的定位与剥离

4′ 出口左栈 `left` 是 nearest-first：`cnt^N ++ sep :: (encCells s).reverse`。
`drop (N+1)` 去掉 `N` 个计数标记 + 分隔，`reverse` 恢复正序，`decCells` 读回符号。 -/

/-- 删前缀：`N` 个计数标记 + 1 个分隔格。 -/
theorem drop_counters {α : Type} (N : ℕ) (a b : α) (l : List α) :
    (List.replicate N a ++ b :: l).drop (N + 1) = l := by
  induction N with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append, List.drop_succ_cons]
      exact ih

/-- **符号层定位**：从 4′ 出口带上删掉计数/分隔区、恢复正序，读回的正是输入符号列。
（转写机「知道该写什么」的全部依据。） -/
theorem entryTape_decode (p : Fin P) (M : OTM (Fin k) (Fin m)) (sep cnt : Fin B)
    (qcnt : InterpBMachineInit.Q k P ki ctrl) (x : List Bool) (N : ℕ) :
    decCells (B := B)
        (((InterpBMachineInit.entryTape (M := M) x N sep cnt qcnt).left.drop (N + 1)).reverse)
      = some (x.map M.toTM.inp) := by
  show decCells (B := B)
      (((List.replicate N (markEmbed (B := B) cnt) ++ markEmbed (B := B) sep ::
          (encCells (B := B) (x.map M.toTM.inp)).reverse).drop (N + 1)).reverse)
    = some (x.map M.toTM.inp)
  rw [drop_counters, List.reverse_reverse]
  exact decCells_encCells (B := B) _

/-! ## §3 显式单射 `ι : Option Bool ↪ Fin (altCount m B)`

`m ≥ 1` 无条件成立（`M.blank : Fin m`），故 `altCount m B = m + 2 + B ≥ 3`，
三个块符号 `none / some false / some true` 可以放到 `0 / 1 / 2` 上。 -/

/-- `OTM` 的字母表非空 ⇒ `m ≥ 1`。 -/
theorem one_le_m_of_otm (M : OTM (Fin k) (Fin m)) : 1 ≤ m := by
  have h := M.blank.isLt
  omega

/-- `m + B ≥ 1`（由 `M.blank` 提供），供 `iota` 用。 -/
theorem one_le_m_plus_B (M : OTM (Fin k) (Fin m)) (B : ℕ) : 1 ≤ m + B := by
  have h := one_le_m_of_otm M
  omega

/-- `altCount m B ≥ 3`（`m ≥ 1`）。 -/
theorem three_le_altCount (M : OTM (Fin k) (Fin m)) (B : ℕ) :
    3 ≤ altCount m B := by
  have h := one_le_m_of_otm M
  unfold altCount
  omega

/-- 显式单射：`none ↦ 0`、`some false ↦ 1`、`some true ↦ 2`。 -/
def iota (h : 1 ≤ m + B) : Option Bool → Fin (altCount m B)
  | none => ⟨0, by unfold altCount; omega⟩
  | some false => ⟨1, by unfold altCount; omega⟩
  | some true => ⟨2, by unfold altCount; omega⟩

theorem iota_injective (h : 1 ≤ m + B) :
    Function.Injective (iota (m := m) (B := B) h) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some c =>
          cases c with
          | false => exact absurd hv (by simp [iota])
          | true => exact absurd hv (by simp [iota])
  | some a' =>
      cases a' with
      | false =>
          cases b with
          | none => exact absurd hv (by simp [iota])
          | some c =>
              cases c with
              | false => rfl
              | true => exact absurd hv (by simp [iota])
      | true =>
          cases b with
          | none => exact absurd hv (by simp [iota])
          | some c =>
              cases c with
              | false => exact absurd hv (by simp [iota])
              | true => rfl

/-! ## §4 纯数据层转写：`transcribeTape`

输入是**符号列表** `s`（由 §2 的 `entryTape_decode` 从带上读回），输出是 5′ 入口的
`ι`-提升像。这是「转写机该把带子变成什么样」的完整定义，不含任何时序。 -/

/-- 由符号列表重建被模拟机配置：空表取空输入的初态，否则头 = 首符号、右带 = 余项。 -/
def cfgOfEntry (M : OTM (Fin k) (Fin m)) : List (Fin m) → Cfg (Fin k) (Fin m)
  | [] => (M.oinit []).cfg
  | a :: t => ⟨M.toTM.start, [], a, t⟩

/-- 重建在真实输入上就是初配置。 -/
theorem cfgOfEntry_map_inp (M : OTM (Fin k) (Fin m)) (x : List Bool) :
    cfgOfEntry M (x.map M.toTM.inp) = (M.oinit x).cfg := by
  cases x with
  | nil => rfl
  | cons b bs => rfl

/-- **转写算子（数据层）**：符号列 → 5′ 入口经过固定嵌入 `ι` 的提升像。
（`ι` 是自由参数；`iota` + `iota_injective` 给出一个无条件存在的选择，见 §3。） -/
def transcribeTape (ι : Option Bool → Fin (altCount m B)) (e : Fin m → Blk4)
    (qc : Fin ctrl) (s : List (Fin m)) :
    Cfg (InterpBMachineInit.Q k P ki ctrl) (InterpBMachineInit.G m B) :=
  InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
    (Fin k) (Fin m) ι qc
    (InterpBMachineStep.stepPhaseIn M.toTM e (cfgOfEntry M s) 0 0)

/-- 整带（正序）：左栈反读 ++ 头格 ++ 右带。 -/
def allCells {Q Γ : Type} (γ : Cfg Q Γ) : List Γ := γ.left.reverse ++ γ.head :: γ.right

/-- **转写落点（逐字）**：在真实输入上，`transcribeTape` 就是 L198 目标的提升像。 -/
theorem transcribeTape_eq (ι : Option Bool → Fin (altCount m B)) (e : Fin m → Blk4)
    (qc : Fin ctrl) (x : List Bool) :
    transcribeTape (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B) (M := M)
        ι e qc (x.map M.toTM.inp)
      = InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
          (Fin k) (Fin m) ι qc
          (InterpBMachineStep.stepPhaseIn M.toTM e ((M.oinit x).cfg) 0 0) := by
  unfold transcribeTape
  rw [cfgOfEntry_map_inp]

/-- 非空符号列：转写后的整带 = 4 格块编码的 `ι`-像（块的 4 格逐字保留）。 -/
theorem transcribeTape_allCells_cons (ι : Option Bool → Fin (altCount m B))
    (e : Fin m → Blk4) (qc : Fin ctrl) (a : Fin m) (t : List (Fin m)) :
    allCells (transcribeTape (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
        (M := M) ι e qc (a :: t))
      = (BlockSim.encList4 e (a :: t)).map ι := by
  unfold allCells transcribeTape InterpBEntryBridge.lift5 cfgOfEntry
  simp [InterpBMachineStep.stepPhaseIn, BlockSim.bz,
    BlockSim.st0, BlankNorm.padCfg, BlockSim.encList4, BlockSim.encLeft4, Blk4.toList]

/-- 空符号列：整带 = 空白符号这一块的 `ι`-像（`oinit []` 的头是空白）。 -/
theorem transcribeTape_allCells_nil (ι : Option Bool → Fin (altCount m B))
    (e : Fin m → Blk4) (qc : Fin ctrl) :
    allCells (transcribeTape (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
        (M := M) ι e qc [])
      = (BlockSim.encList4 e [M.toTM.blank]).map ι := by
  unfold allCells transcribeTape InterpBEntryBridge.lift5 cfgOfEntry
  simp [InterpBMachineStep.stepPhaseIn, BlockSim.bz,
    BlockSim.st0, BlankNorm.padCfg, BlockSim.encList4, BlockSim.encLeft4, Blk4.toList,
    PvsNP.OTM.oinit, PvsNP.TM.init]

/-- 转写后空间：非空符号列 = `4 * |s|`（4 格/符号，无计数区）。 -/
theorem transcribeTape_space_cons (ι : Option Bool → Fin (altCount m B)) (e : Fin m → Blk4)
    (qc : Fin ctrl) (a : Fin m) (t : List (Fin m)) :
    (transcribeTape (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
        (M := M) ι e qc (a :: t)).space = 4 * (a :: t).length := by
  unfold transcribeTape InterpBEntryBridge.lift5 cfgOfEntry
  rw [Cfg.space]
  simp [InterpBMachineStep.stepPhaseIn, BlockSim.bz, BlockSim.st0, BlankNorm.padCfg,
    InterpBEntryBridge.encLeft4_length, InterpBEntryBridge.encList4_length]
  omega

/-- 转写后空间：空符号列 = `4`（只有一块空白）。 -/
theorem transcribeTape_space_nil (ι : Option Bool → Fin (altCount m B)) (e : Fin m → Blk4)
    (qc : Fin ctrl) :
    (transcribeTape (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
        (M := M) ι e qc []).space = 4 := by
  unfold transcribeTape InterpBEntryBridge.lift5 cfgOfEntry
  rw [Cfg.space]
  simp [InterpBMachineStep.stepPhaseIn, BlockSim.bz, BlockSim.st0, BlankNorm.padCfg,
    PvsNP.OTM.oinit, PvsNP.TM.init,
    InterpBEntryBridge.encLeft4_length, InterpBEntryBridge.encList4_length]

/-! ## §5 步数账：`O(L²)`，被 `budget_absorb` 的指数预算吸收

单带逐格搬运：每读一格不移动，写 4 格要来回 `≈ 4L` 步，共 `L` 个符号 ⇒ `Θ(L²)` 步。
`acceptsInSpace` 的步预算是指数级的 `configCount`（L190/L176），故多项式成本**不构成接口障碍**。 -/

/-- 转写步数上界（闭式）：`4·L·(4L+4)`，是 `O(L²)`。 -/
def transcribeCost (L : ℕ) : ℕ := 4 * L * (4 * L + 4)

/-- `transcribeCost` 是多项式：`≤ (4(L+1))²`。 -/
theorem transcribe_cost_poly (L : ℕ) : transcribeCost L ≤ (4 * (L + 1)) ^ 2 := by
  unfold transcribeCost
  have h : (4 * (L + 1)) ^ 2 = (4 * L + 4) * (4 * L + 4) := by ring
  rw [h]
  nlinarith [Nat.zero_le L]

/-- **吸收**：`O(L²)` 的转写成本被 `configCount` 级预算吸收（逐字用 `budget_absorb`）。 -/
theorem transcribe_cost_absorbed {k' m' kA mA S : ℕ}
    (hC : (4 * (S + 1)) ^ 2 + 1 ≤ configCount kA mA S) :
    configCount k' m' S * ((4 * (S + 1)) ^ 2 + 1)
      ≤ configCount ((k' + 1) * (kA + 1)) (4 * (m' + 1) * (mA + 1)) S :=
  budget_absorb (le_refl _) hC

/-! ## §6 唯一剩下的真义务：把纯数据转写「走出来」

§1–§4 已经把**带内容**上的转写算清楚了（该写什么、写到哪、多长、多大空间）。
剩下的纯粹是一台 4′ 字母表上的单带机，用时序把这个数据转写走出来且全程不停机。
本文件把它写成 `TranscribeObligation`（`def … : Prop`，**不声称**成立），
并证明 L198 的 `TranscribeSpec` 与它**等价**——即转写相里再没有别的数学缺口。 -/

/-- **转写运行义务**：存在单射 `ι` 与控制态 `qc`，一台 4′ 字母表上的机 `tr`
（`tr.start = scanState p M`）从 `tr.init x` 出发，在 `bd` 步内不停机并**恰好**
走到 `transcribeTape` 给出的数据转写结果。 -/
def TranscribeObligation : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (M : OTM (Fin k) (Fin m)) (p : Fin P) (sep cnt : Fin B)
    (qc : Fin ctrl) (e : Fin m → Blk4),
    ∃ (ι : Option Bool → Fin (altCount m B)),
      Function.Injective ι ∧
      ∃ tr : TM (InterpBMachineInit.Q k P ki ctrl) (InterpBMachineInit.G m B),
        tr.start = InterpBMachineInit.scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M
          ∧ ∀ (x : List Bool) (N : ℕ), ∃ bd : ℕ,
              (∀ t, t ≤ bd → ¬ tr.halted (tr.run t (tr.init x)))
              ∧ tr.run bd (tr.init x)
                  = transcribeTape (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
                      (M := M) ι e qc (x.map M.toTM.inp)

/-- §3 的选择无条件可用：单射 `ι` 存在（不依赖任何额外假设）。 -/
theorem exists_injective_iota (M : OTM (Fin k) (Fin m)) (B : ℕ) :
    ∃ ι : Option Bool → Fin (altCount m B), Function.Injective ι :=
  ⟨iota (one_le_m_plus_B M B), iota_injective (one_le_m_plus_B M B)⟩

/-- **本相的主定理**：`TranscribeSpec ↔ TranscribeObligation`。
右向：把 `TranscribeSpec` 的运行等式改写成数据转写（`transcribeTape_eq`）；
左向：反过来。**带内容数学已全部落在 §1–§4，此处不再有缺口。** -/
theorem transcribeSpec_iff_obligation :
    InterpBEntryBridge.TranscribeSpec ↔ TranscribeObligation := by
  constructor
  · intro h k m P ki ctrl B M p sep cnt qc e
    obtain ⟨ι, hinj, tr, hstart, hrun⟩ := h k m P ki ctrl B M p sep cnt qc e
    refine ⟨ι, hinj, tr, hstart, fun x N => ?_⟩
    obtain ⟨bd, hnh, heq⟩ := hrun x N
    refine ⟨bd, hnh, ?_⟩
    rw [heq, transcribeTape_eq]
  · intro h k m P ki ctrl B M p sep cnt qc e
    obtain ⟨ι, hinj, tr, hstart, hrun⟩ := h k m P ki ctrl B M p sep cnt qc e
    refine ⟨ι, hinj, tr, hstart, fun x N => ?_⟩
    obtain ⟨bd, hnh, heq⟩ := hrun x N
    refine ⟨bd, hnh, ?_⟩
    rw [heq, transcribeTape_eq]

/-- 义务的「形状」面（已证部分）：目标配置的整带就是 4 格块编码的 `ι`-像，
且空间是 `4 * |x|`。把 `TranscribeObligation` 的结论具体化，便于整机证明直接引用。 -/
theorem transcribeTarget_shape (ι : Option Bool → Fin (altCount m B)) (e : Fin m → Blk4)
    (qc : Fin ctrl) (b : Bool) (bs : List Bool) :
    allCells (transcribeTape (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
        (M := M) ι e qc ((b :: bs).map M.toTM.inp))
      = (BlockSim.encList4 e ((b :: bs).map M.toTM.inp)).map ι := by
  have := transcribeTape_allCells_cons (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
    (M := M) ι e qc (M.toTM.inp b) (bs.map M.toTM.inp)
  simpa [List.map_cons] using this

end InterpBTranscribe
end PvsNP

#print axioms PvsNP.InterpBTranscribe.blkOfCell_symEmbed
#print axioms PvsNP.InterpBTranscribe.expandCells_length
#print axioms PvsNP.InterpBTranscribe.expandCells_encCells
#print axioms PvsNP.InterpBTranscribe.drop_counters
#print axioms PvsNP.InterpBTranscribe.entryTape_decode
#print axioms PvsNP.InterpBTranscribe.one_le_m_of_otm
#print axioms PvsNP.InterpBTranscribe.three_le_altCount
#print axioms PvsNP.InterpBTranscribe.iota_injective
#print axioms PvsNP.InterpBTranscribe.cfgOfEntry_map_inp
#print axioms PvsNP.InterpBTranscribe.transcribeTape_eq
#print axioms PvsNP.InterpBTranscribe.transcribeTape_allCells_cons
#print axioms PvsNP.InterpBTranscribe.transcribeTape_allCells_nil
#print axioms PvsNP.InterpBTranscribe.transcribeTape_space_cons
#print axioms PvsNP.InterpBTranscribe.transcribeTape_space_nil
#print axioms PvsNP.InterpBTranscribe.transcribe_cost_poly
#print axioms PvsNP.InterpBTranscribe.transcribe_cost_absorbed
#print axioms PvsNP.InterpBTranscribe.transcribeSpec_iff_obligation
#print axioms PvsNP.InterpBTranscribe.transcribeTarget_shape
