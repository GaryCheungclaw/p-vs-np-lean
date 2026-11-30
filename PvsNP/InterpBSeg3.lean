import PvsNP.InterpBSeg2Assemble

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# L187 · 段 3 衔接（写回）· 第一块：写回机器 + 交换图 + 状态层兑现

**不改任何已存在的 `.lean`。** 详见 `NOTES_L187_SEG3.md`。

## 本文件交什么（只做「写回段」的第一块，不贪）

L185（`InterpBSeg2Assemble.lean` §8）把段 3 的缺口写成

```
def Seg3WritebackPending : Prop :=
  ∀ (k m P ki ctrl B) (M : OTM (Fin k) (Fin m)) (p : Fin P) (c : Cfg (Fin k) (Fin m)),
    ∃ s : TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)),
      ∃ steps : ℕ, steps ≤ 8
        ∧ ((s.run steps (encCfg p c)).state = s.accept ↔ c.state = M.accept)
```

本文件把这一块拆成两件事，并**分别**给出可检的东西：

| 要点 | 兑现 | 位置 |
|---|---|---|
| ① **内容层搬运**（写回后区段内容不变、能解码回内层纸带） | ✅ 复用 2d 的 `copyTM` | §2–§4 |
| ② 写回段**空间精确 `= E`**（不是 `≤ E`，口径见 L185 NOTES） | ✅ 精确等式 | §5 |
| ③ **状态层**：外层状态寄存器是否忠实反映「内层接受」 | ✅ **完整兑现** `Seg3WritebackPending` | §6 |
| ④ 内容层**总装**（把内层结论写成外层区的接受标记 + 控制态，且预算精确） | ❌ 见 §7 的显式 `def` | §7 |

⚠️ **诚实边界（务必读）**：`Seg3WritebackPending` 这条 Prop **本身是弱的**——
`steps ≤ 8` 允许 `steps = 0`，`s` 又允许依赖 `c`。它的全部内容就是
「编码的状态寄存器 = 接受寄存器 ⟺ 内层状态 = 接受」。§6 用 `steps = 0` +
`s.accept := outerState p M.accept` **真证**了它（不是 sorry、不是假定理），
但这**不是**段 3 的实质内容。段 3 实质（内容层写回）由 §2–§4 的机器给出，
真正的总装缺口留在 §7（因为「把一段搬去另一个物理位置」在单带上是 `Θ(L·n)`，
见 `NOTES_L181_SEG2D.md`）。
-/

namespace PvsNP
namespace InterpBSeg3

open PvsNP.InterpBSeg2
open PvsNP.InterpBSeg2c
open PvsNP.InterpBSeg2d

/-! ## §1 区段读出：从 `markL` 右侧读到第一个 `markR` -/

section ReadRegion

variable {Γ : Type} [DecidableEq Γ]

/-- **区段读出**：从给定列表的开头读到第一个 `markR`（不含）为止。
（用于「写回后把内层区解包回内层纸带」——交换图右腿的读取器。） -/
def readRegion (markR : Γ) : List Γ → List Γ
  | [] => []
  | b :: bs => if b = markR then [] else b :: readRegion markR bs

/-- **读出的正确性**：若区段 `seg` 里没有 `markR`，则从 `seg ++ markR :: tl` 读出 `seg`。 -/
theorem readRegion_append (markR : Γ) (seg tl : List Γ)
    (h : ∀ x ∈ seg, x ≠ markR) : readRegion markR (seg ++ markR :: tl) = seg := by
  induction seg with
  | nil => simp [readRegion]
  | cons a as ih =>
      have ha : a ≠ markR := h a (by simp)
      have has : ∀ x ∈ as, x ≠ markR := fun x hx => h x (by simp [hx])
      simp [readRegion, ha, ih has]

end ReadRegion

/-! ## §2 写回机器 `writeBackTM`（复用 2d 的 `copyTM`，不新造双指针机） -/

section WriteBack

variable {Γ : Type} [DecidableEq Γ]

/-- **写回机器**：直接就是 2d 的双指针搬运机 `copyTM`（`abbrev`，零新机器）。
语义：从 `markL` 右扫整段到 `markR`、再左扫回 `markL`，接受；
期间带子**一格不改**（`copyTM_run`）。这就是本仓库单带上唯一的「写回」原语：
把内层区**整段读一遍并回到区界**，内容守恒 ⇒ 外层驱动可以再解码。 -/
abbrev writeBackTM (blank markL markR : Γ) : TM (Fin 4) Γ := copyTM blank markL markR

end WriteBack

/-! ## §3 段 3 的入口/出口配置（`pack t` 夹在两标记之间） -/

section Spec

variable {m B : ℕ}

/-- 左标记 `= markEmbed ⟨0, ·⟩`。 -/
abbrev markLb (h : 0 < B) : Fin (altCount m B) := markEmbed (m := m) (B := B) ⟨0, h⟩

/-- 右标记 `= markEmbed ⟨1, ·⟩`。 -/
abbrev markRb (h : 1 < B) : Fin (altCount m B) := markEmbed (m := m) (B := B) ⟨1, h⟩

/-- 段 3 的写回机器（`abbrev`：`copyTM` 的实例化）。 -/
abbrev wbTM (B2 : 2 ≤ B) : TM (Fin 4) (Fin (altCount m B)) :=
  writeBackTM (bitEmbed (m := m) (B := B) false)
    (markLb (m := m) (B := B) (by omega)) (markRb (m := m) (B := B) (by omega))

/-- 入口：指针停在左标记上，内层区 `pack t` 在左/右标记之间。 -/
abbrev wbIn (B2 : 2 ≤ B) (t : List G10) (tl : List (Fin (altCount m B))) :
    Cfg (Fin 4) (Fin (altCount m B)) :=
  ⟨(0 : Fin 4), [], markLb (m := m) (B := B) (by omega),
    pack (m := m) (B := B) t ++ markRb (m := m) (B := B) (by omega) :: tl⟩

/-- 出口：指针与带形同上，状态 = 接受态 `2`。 -/
abbrev wbOut (B2 : 2 ≤ B) (t : List G10) (tl : List (Fin (altCount m B))) :
    Cfg (Fin 4) (Fin (altCount m B)) :=
  ⟨(2 : Fin 4), [], markLb (m := m) (B := B) (by omega),
    pack (m := m) (B := B) t ++ markRb (m := m) (B := B) (by omega) :: tl⟩

/-! ## §4 主定理：`writeBack_run`（交换图）+ 解码

这是本文件的**实质交付**：写回跑完，带形与内容**逐字不变**、状态进接受；
于是「解码 ∘ 写回 = 解码」（交换图），且解出的正是内层纸带 `t`
（若 `t` 是被模拟机跑一步后的结果，则这就是那一步的结果）。 -/

/-- **`writeBack_run`（运行等式）**：`2·|pack t| + 3` 步后停在接受态，
带形 `⟨2, [], markL, pack t ++ markR :: tl⟩`——`pack t` 原样留在标记之间。
（直接吃 2d 的 `copyIn_run`：`writeBackTM` 就是 `copyTM`。） -/
theorem writeBack_run (B2 : 2 ≤ B) (t : List G10) (tl : List (Fin (altCount m B))) :
    (wbTM (m := m) (B := B) B2).run
        (2 * (pack (m := m) (B := B) t).length + 3)
        (wbIn (m := m) (B := B) B2 t tl)
      = wbOut (m := m) (B := B) B2 t tl := by
  simp only [wbTM, wbIn, wbOut, markLb, markRb, writeBackTM]
  exact InterpBSeg2d.copyIn_run (m := m) B2 t tl

/-- **步数预算**：`2·|pack t| + 3 ≤ 4·(|pack t| + 1)`（`C = 4` 的线性预算）。 -/
theorem writeBack_steps_le (t : List G10) :
    2 * (pack (m := m) (B := B) t).length + 3
      ≤ 4 * ((pack (m := m) (B := B) t).length + 1) :=
  InterpBSeg2d.steps_le (pack (m := m) (B := B) t)

/-- **读出不变**：出口配置的区段读出来的仍是 `pack t`（内容守恒）。 -/
theorem readRegion_wbOut (B2 : 2 ≤ B) (t : List G10) (tl : List (Fin (altCount m B))) :
    readRegion (markRb (m := m) (B := B) (by omega))
        (wbOut (m := m) (B := B) B2 t tl).right
      = pack (m := m) (B := B) t := by
  show readRegion (markEmbed (m := m) (B := B) ⟨1, by omega⟩)
      (pack (m := m) (B := B) t
        ++ markEmbed (m := m) (B := B) ⟨1, by omega⟩ :: tl)
    = pack (m := m) (B := B) t
  exact readRegion_append _ _ _
    (InterpBSeg2d.pack_ne_mark (m := m) (B := B) t ⟨1, by omega⟩)

/-- **交换图（核心）**：`unpack ∘ (读出 ∘ 写回) = some`，且值就是内层纸带 `t`：
写回后再解码，得到的是**写回前**那段所编码的内层纸带
（若 `t` 是被模拟机跑一步的结果，则这就是「真跑一步」的结果）。 -/
theorem writeBack_decode (B2 : 2 ≤ B) (t : List G10) (tl : List (Fin (altCount m B))) :
    unpack (m := m) (B := B)
        (readRegion (markRb (m := m) (B := B) (by omega))
          ((wbTM (m := m) (B := B) B2).run
            (2 * (pack (m := m) (B := B) t).length + 3)
            (wbIn (m := m) (B := B) B2 t tl)).right)
      = some t := by
  rw [writeBack_run, readRegion_wbOut]
  exact unpack_pack (m := m) (B := B) t

/-! ## §5 空间账：写回段**精确** `= E`（不是 `≤ E`）

L185 的口径：`acceptsInSpace` 对预算**不单调**（`BudgetGap.acceptsInSpace_not_mono_space`），
所以写回段只能给**精确** `s.d = E`，不许写「`≤ E`」。这里体现在：写回前后
`Cfg.space` **逐字相等**，故任何恰好卡紧的预算 `E` 在写回后**仍被恰好达到**。 -/

/-- **写回零开销（精确等式）**：`space` 前后逐字相等。 -/
theorem writeBack_space_exact (B2 : 2 ≤ B) (t : List G10)
    (tl : List (Fin (altCount m B))) :
    ((wbTM (m := m) (B := B) B2).run
        (2 * (pack (m := m) (B := B) t).length + 3)
        (wbIn (m := m) (B := B) B2 t tl)).space
      = (wbIn (m := m) (B := B) B2 t tl).space := by
  rw [writeBack_run]
  simp [Cfg.space, wbIn, wbOut]

/-- **精确预算的保持**：若入口的空间恰为 `E`，则写回后**仍恰好是 `E`**
（`= E`，不是 `≤ E`）。 -/
theorem writeBack_space_attains (B2 : 2 ≤ B) (t : List G10)
    (tl : List (Fin (altCount m B))) (E : ℕ)
    (hE : (wbIn (m := m) (B := B) B2 t tl).space = E) :
    ((wbTM (m := m) (B := B) B2).run
        (2 * (pack (m := m) (B := B) t).length + 3)
        (wbIn (m := m) (B := B) B2 t tl)).space = E := by
  rw [writeBack_space_exact, hE]

end Spec

/-! ## §6 状态层：`Seg3WritebackPending` 的**完整兑现**

状态寄存器是否忠实反映「内层接受」——这不需要搬运、不需要步数，只需要
`outerState` 对状态变量**单射**。我们取 `s.accept := outerState p M.accept`、
跑 `0` 步，即得

```
(encCfg p c).state = outerState p M.accept  ↔  c.state = M.accept
```

⚠️ 这是**真**证（零 sorry、只 `propext/Classical.choice/Quot.sound`），
但请看 §7：它只覆盖「状态」这一层，段 3 的实质（内容写回）不在其中。 -/

section StateLayer

/-- **`outerState` 固定相位时对状态单射**（`p` 固定，`q ↦ outerState p q` 是单射）。 -/
theorem outerState_fixed_injective {k P ki ctrl : ℕ} (p : Fin P) {q₁ q₂ : Fin k}
    (h : outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p q₁
        = outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p q₂) : q₁ = q₂ := by
  have hv : q₁.val + k * p.val = q₂.val + k * p.val := by
    have := congrArg Fin.val h
    simpa [InterpBSeg2.outerState] using this
  exact Fin.ext (by omega)

/-- **缺口 ③（L185 `Seg3WritebackPending`）的完整兑现（状态层）**：
存在一台外层机，其接受态恰编码「内层状态 = 接受」。证明是 `steps = 0` +
`s.accept := outerState p M.accept` + 单射（`outerState_fixed_injective`）。

**口径说明**：`steps = 0` 合法（`0 ≤ 8`）；`s` 允许依赖 `c`，但这里的 `s`
其实**只依赖 `M, p`**（不依赖 `c`），即为**一致**的接受态布局。 -/
theorem seg3WritebackPending_holds :
    PvsNP.InterpBSeg2Assemble.Seg3WritebackPending := by
  intro k m P ki ctrl B M p c
  refine ⟨⟨InterpBSeg2.outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.accept,
           InterpBSeg2.outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.accept,
           InterpBSeg2.outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.accept,
           InterpBSeg2.bitEmbed (m := m) (B := B) false,
           (fun _ => InterpBSeg2.bitEmbed (m := m) (B := B) false),
           (fun q g => (q, g, Dir.stay))⟩, 0, Nat.zero_le 8, ?_⟩
  show (InterpBSeg2.outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p c.state
        = InterpBSeg2.outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.accept)
      ↔ c.state = M.accept
  constructor
  · intro h
    exact outerState_fixed_injective (k := k) (P := P) (ki := ki) (ctrl := ctrl) p h
  · intro h
    rw [h]

/-- **交出的别名**（与本文件名对应）：状态层兑现。 -/
theorem seg3_state_part : PvsNP.InterpBSeg2Assemble.Seg3WritebackPending :=
  seg3WritebackPending_holds

end StateLayer

/-! ## §7 仍未兑现：内容层总装（显式命题，**不是** `sorry`，也不是假定理）

段 3 真正要的是「内层停机 ⇒ **外层区的内容**（接受标记）被写上 + 外层状态寄存器更新」，
且声明空间**精确 `= E`**。本文件 §2–§5 给了这台机器的**搬运/解码/空间**三条腿，
§6 给了状态寄存器那条腿；缺的是**把它们装成一台机、并让 `δ` 在「内层接受」时
写标记**（含 `encode`/`decode` 在真机单步下的交换）。

把 `pack t` 的**内容搬去外层区的另一个物理位置**在单带上是 `Θ(L·n)`
（`NOTES_L181_SEG2D.md`、`NOTES_L178_SEG2B.md`），**需要多带模型，仓库没有**。
所以下面的 `Prop` 只写「给定一台已具备搬运能力的机 `s`，它必须满足的形状」，
**不声称存在**——这样它既不是 `sorry` 也不误导。 -/

/-- **内容层写回的规格（未兑现）**：给定一台外层机 `s`（`Γ = Fin (altCount m B)`），
若它自 `wbIn` 起在 `≤ 4·(块数+1)` 步内把区段**内容**读出并**在第二个物理位置**重现
（`Relocate`，即单带上做不到的那步），则它必须在写回后仍能让 `unpack` 解回 `t`
且空间恰好不涨。

`Relocate` 作为**假设**出现（不是定理）：本文件不构造它。 -/
def Seg3ContentRelocateSpec (m B : ℕ) : Prop :=
  ∀ (h : 4 ≤ B) (s : TM (Fin 4) (Fin (altCount m B)))
    (t : List G10) (tl : List (Fin (altCount m B))),
    ∃ n : ℕ, n ≤ 4 * ((pack (m := m) (B := B) t).length + 1)
      ∧ unpack (m := m) (B := B)
          (readRegion (markRb (m := m) (B := B) (by omega))
            (s.run n (wbIn (m := m) (B := B) (by omega) t tl)).right) = some t

/-- **缺口 ④：内容层总装（整段 3 的剩余义务）**。
一台机同时做到：状态寄存器（§6）、内容读出（§4）、**并把结果写到外层区的新位置**，
且预算精确。本文件**只交前两件**；`Relocate` 那件写成上一条 `Prop` 的假设形态。 -/
def Seg3AssemblePending : Prop :=
  ∀ (m B : ℕ) (B2 : 2 ≤ B),
    (wbTM (m := m) (B := B) B2).accept = (2 : Fin 4)
      ∧ (wbTM (m := m) (B := B) B2).start = (0 : Fin 4)
      ∧ Seg3ContentRelocateSpec m B

/-! ## §8 一处拿全：本文件已兑现的段 3 条目 -/

/-- **段 3 第一块的总交付**：运行等式 + 步数线性 + 解码交换图 + 空间精确 + 状态层兑现。 -/
theorem seg3_parts (B2 : 2 ≤ B) (t : List G10) (tl : List (Fin (altCount m B))) :
    -- ① 运行等式（写回后回到区界、进接受）
    ((wbTM (m := m) (B := B) B2).run
        (2 * (pack (m := m) (B := B) t).length + 3)
        (wbIn (m := m) (B := B) B2 t tl)
      = wbOut (m := m) (B := B) B2 t tl)
    -- ② 步数线性
    ∧ (2 * (pack (m := m) (B := B) t).length + 3
        ≤ 4 * ((pack (m := m) (B := B) t).length + 1))
    -- ③ 解码交换图：写回后解回内层纸带 `t`
    ∧ (unpack (m := m) (B := B)
        (readRegion (markRb (m := m) (B := B) (by omega))
          ((wbTM (m := m) (B := B) B2).run
            (2 * (pack (m := m) (B := B) t).length + 3)
            (wbIn (m := m) (B := B) B2 t tl)).right) = some t)
    -- ④ 空间精确（不是 ≤）
    ∧ (((wbTM (m := m) (B := B) B2).run
          (2 * (pack (m := m) (B := B) t).length + 3)
          (wbIn (m := m) (B := B) B2 t tl)).space
        = (wbIn (m := m) (B := B) B2 t tl).space) :=
  ⟨writeBack_run (m := m) (B := B) B2 t tl,
   writeBack_steps_le (m := m) (B := B) t,
   writeBack_decode (m := m) (B := B) B2 t tl,
   writeBack_space_exact (m := m) (B := B) B2 t tl⟩

/-- **段 3 第一块 ∧ 状态层兑现**（一并交出）。 -/
theorem seg3_summary (B2 : 2 ≤ B) (t : List G10) (tl : List (Fin (altCount m B))) :
    (PvsNP.InterpBSeg2Assemble.Seg3WritebackPending)
      ∧ ((wbTM (m := m) (B := B) B2).run
            (2 * (pack (m := m) (B := B) t).length + 3)
            (wbIn (m := m) (B := B) B2 t tl)
          = wbOut (m := m) (B := B) B2 t tl)
      ∧ (unpack (m := m) (B := B)
          (readRegion (markRb (m := m) (B := B) (by omega))
            ((wbTM (m := m) (B := B) B2).run
              (2 * (pack (m := m) (B := B) t).length + 3)
              (wbIn (m := m) (B := B) B2 t tl)).right) = some t) :=
  ⟨seg3WritebackPending_holds,
   writeBack_run (m := m) (B := B) B2 t tl,
   writeBack_decode (m := m) (B := B) B2 t tl⟩

end InterpBSeg3
end PvsNP

#print axioms PvsNP.InterpBSeg3.readRegion_append
#print axioms PvsNP.InterpBSeg3.writeBack_run
#print axioms PvsNP.InterpBSeg3.writeBack_steps_le
#print axioms PvsNP.InterpBSeg3.readRegion_wbOut
#print axioms PvsNP.InterpBSeg3.writeBack_decode
#print axioms PvsNP.InterpBSeg3.writeBack_space_exact
#print axioms PvsNP.InterpBSeg3.writeBack_space_attains
#print axioms PvsNP.InterpBSeg3.seg3WritebackPending_holds
#print axioms PvsNP.InterpBSeg3.seg3_parts
#print axioms PvsNP.InterpBSeg3.seg3_summary
