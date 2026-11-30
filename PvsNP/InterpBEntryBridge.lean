import PvsNP.InterpBMachineInit
import PvsNP.InterpBMachineStep

/-!
# L198 · 入口形状对账：4′（`entryTape` / `IsStepEntry`）vs 5′（`stepPhaseIn`）

**不改任何已存在的 `.lean`。** 详见 `NOTES_L198_ENTRYBRIDGE.md`。

## 判定（一句话）

**不是同一形状。** 两者连**类型**都不同：4′ 出口是
`Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B))`，5′ 入口是
`Cfg (BState Q Γ) (Option Bool)`。逐字段比较（六组全不同）：

| 字段 | 4′ 出口（`InterpBMachineInit.entryTape`） | 5′ 入口（`InterpBMachineStep.stepPhaseIn`） |
|---|---|---|
| 状态类型 | `Fin (stateCount k P ki ctrl)`（扁平三区 `k*P+ki+ctrl`，**无相位字段**） | `BState Q Γ`（记录：`q, ph, a, d, c0, c1, c2`） |
| 状态值 | `ctrlState qcnt`（落在控制区） | `⟨c.state, Ph.r0, M.blank, Dir.stay, none, none, none⟩`（相位 `r0`） |
| 相位 `ph` | **没有这个字段** | 必须是 `Ph.r0` |
| 左带 | `N` 个一元计数标记 `cnt` ++ `sep` :: 逐格编码反读（**1 符号 / 格**） | `BlockSim.encLeft4 e (c.left ++ blank^i)`（**4 格 / 符号**） |
| 头 | 空白 `blankSym M`（在所有已写格**右边一格**） | `(e c.head).c0`（当前符号块的**首格**） |
| 右带 | `[]`（恒空） | `c1 :: c2 :: c3 :: BlockSim.encList4 e (… ++ blank^j)`（恒 ≥ 3 格） |
| 补白口径 | 预算 `N` 以**一元计数标记写在带上**（`N` 格） | 两侧各 `i`/`j` 格空白补白，预算不进带 |
| 空间（同内容） | `|x| + N + 2` | `4*(|c.left|+i) + 4*(|c.right|+j) + 4`（**4 倍展开**） |
| 字母表 | `Fin (altCount m B) = Fin (m+2+B)` | `Option Bool`（**3 个符号**） |

⇒ 「`IsStepEntry γ ↔ ∃ c i j, γ = stepPhaseIn M e c i j`」这条桥引理**写不出来**（两侧类型不同），
更不是真的；正确的结论是：**4′ 与 5′ 之间必须有一族过渡步（4.5′ 转写相）**，
其规格见 §5 的 `TranscribeSpec`。

## 本文件交什么

| 名字 | 内容 |
|---|---|
| `entryTape_right_eq_nil` / `entryTape_head_eq_blank` / `entryTape_left_length` / `entryTape_space_eq` | 4′ 出口的四个形状事实（前三条 `rfl` 级） |
| `isStepEntry_right_nil` | `IsStepEntry` ⇒ 右带空（从谓词直接取字段） |
| `stepPhaseIn_right_len_ge_three` / `stepPhaseIn_head_eq` / `stepPhaseIn_state_eq` / `stepPhaseIn_left_eq` | 5′ 入口的形状事实 |
| `encList4_length` / `encLeft4_length` / `stepPhaseIn_space` | 5′ 入口空间精确闭式（4 倍展开的出处） |
| `card_option_bool` / `card_altCount` / `no_alphabet_equiv` | **类型层不相容**：两侧字母表基数不同 ⇒ 不存在符号双射 |
| `entry_shapes_differ` | 判定汇总（四项已证事实的合取） |
| `space_gap` / `space_gap_concrete` | 同一内容下两侧空间**恒不相等**（除 `N = 3|x| - 2` 这一退化点）⇒ 转写必须**改带长** |
| `blockSim_hinp` / `initPhaseTM_hinp_iff` | `hinp` 评估：5′ 侧恒成立（`some b ≠ none`），4′ 侧与 `M` 逐字等价 |
| `TranscribeSpec` / `lift5` | **过渡相（4.5′）的明确规格**（`def … : Prop`，本文件**不声称**它成立） |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBEntryBridge

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## §1 4′ 出口的形状（`entryTape` / `IsStepEntry` 侧） -/

section FourExit

variable {k m P ki ctrl B : ℕ} {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B}

/-- **4′ 出口右带恒空**：头停在所有已写格的右边一格（`rfl`）。 -/
theorem entryTape_right_eq_nil (x : List Bool) (N : ℕ)
    (qcnt : InterpBMachineInit.Q k P ki ctrl) :
    (InterpBMachineInit.entryTape (B := B) (M := M) x N sep cnt qcnt).right = [] := rfl

/-- **4′ 出口读头格恒为空白**（`rfl`）。 -/
theorem entryTape_head_eq_blank (x : List Bool) (N : ℕ)
    (qcnt : InterpBMachineInit.Q k P ki ctrl) :
    (InterpBMachineInit.entryTape (B := B) (M := M) x N sep cnt qcnt).head
      = InterpBMachineInit.blankSym (B := B) M := rfl

/-- **4′ 出口左栈长度 = `N` 个一元计数标记 + 1 个分隔 + `|x|` 格外层编码**。
（预算 `N` 是**写在带上**的 `N` 格 `cnt`，这是与 5′ 的「补白 `i/j` + 不进带」最实质的差别。） -/
theorem entryTape_left_length (x : List Bool) (N : ℕ)
    (qcnt : InterpBMachineInit.Q k P ki ctrl) :
    (InterpBMachineInit.entryTape (B := B) (M := M) x N sep cnt qcnt).left.length
      = N + 1 + x.length := by
  unfold InterpBMachineInit.entryTape
  simp [List.length_append, List.length_replicate, List.length_map,
    InterpBSeg2.encCells_length]
  omega

/-- 4′ 出口空间精确（复述 L192 `entryTape_space`，便于本文件自足地对账）。 -/
theorem entryTape_space_eq (x : List Bool) (N : ℕ)
    (qcnt : InterpBMachineInit.Q k P ki ctrl) :
    (InterpBMachineInit.entryTape (B := B) (M := M) x N sep cnt qcnt).space
      = x.length + N + 2 :=
  InterpBMachineInit.entryTape_space (B := B) (M := M) (sep := sep) (cnt := cnt)
    (qcnt := qcnt) x N

/-- `IsStepEntry` 直接蕴含**右带空**（谓词第四分量）。 -/
theorem isStepEntry_right_nil {x : List Bool} {N : ℕ} {qcnt : Fin ctrl}
    {γ : Cfg (InterpBMachineInit.Q k P ki ctrl) (InterpBMachineInit.G m B)}
    (h : InterpBMachineInit.IsStepEntry (B := B) (M := M) sep cnt x N qcnt γ) :
    γ.right = [] := h.2.2.2

end FourExit

/-! ## §2 5′ 入口的形状（`stepPhaseIn` 侧） -/

section FiveEntry

open PvsNP.BlockSim (Blk4 Ph)

variable {Qs Γs : Type} [DecidableEq Qs] [DecidableEq Γs]

/-- 5′ 入口右带 = 块余 3 格 ++ 右块编码（`rfl`）。 -/
theorem stepPhaseIn_right_eq (M : TM Qs Γs) (e : Γs → Blk4) (c : Cfg Qs Γs) (i j : ℕ) :
    (InterpBMachineStep.stepPhaseIn M e c i j).right
      = (e c.head).c1 :: (e c.head).c2 :: (e c.head).c3 ::
          BlockSim.encList4 e (c.right ++ List.replicate j M.blank) := rfl

/-- 5′ 入口左带 = 左侧补白后的块编码（`rfl`）。 -/
theorem stepPhaseIn_left_eq (M : TM Qs Γs) (e : Γs → Blk4) (c : Cfg Qs Γs) (i j : ℕ) :
    (InterpBMachineStep.stepPhaseIn M e c i j).left
      = BlockSim.encLeft4 e (c.left ++ List.replicate i M.blank) := rfl

/-- 5′ 入口读头 = 当前符号块的**首格**（`rfl`）。 -/
theorem stepPhaseIn_head_eq (M : TM Qs Γs) (e : Γs → Blk4) (c : Cfg Qs Γs) (i j : ℕ) :
    (InterpBMachineStep.stepPhaseIn M e c i j).head = (e c.head).c0 := rfl

/-- 5′ 入口状态 = 记录含相位字段 `Ph.r0`（`rfl`）。 -/
theorem stepPhaseIn_state_eq (M : TM Qs Γs) (e : Γs → Blk4) (c : Cfg Qs Γs) (i j : ℕ) :
    (InterpBMachineStep.stepPhaseIn M e c i j).state
      = ⟨c.state, Ph.r0, M.blank, Dir.stay, none, none, none⟩ := rfl

/-- **5′ 入口右带恒 ≥ 3 格**（头块余下的 3 格）。与 4′ 的 `right = []` 直接冲突。 -/
theorem stepPhaseIn_right_len_ge_three (M : TM Qs Γs) (e : Γs → Blk4) (c : Cfg Qs Γs)
    (i j : ℕ) :
    3 ≤ (InterpBMachineStep.stepPhaseIn M e c i j).right.length := by
  rw [stepPhaseIn_right_eq]
  simp

/-- 块编码长度：每符号 4 格。 -/
theorem encList4_length (e : Γs → Blk4) (l : List Γs) :
    (BlockSim.encList4 e l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp [BlockSim.encList4, ih]; omega

/-- 左侧块编码长度：同样每符号 4 格。 -/
theorem encLeft4_length (e : Γs → Blk4) (l : List Γs) :
    (BlockSim.encLeft4 e l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp [BlockSim.encLeft4, ih]; omega

/-- **5′ 入口空间精确闭式**（4 格 / 符号的出处）：
`4*(|c.left|+i) + 4*(|c.right|+j) + 4`。与 4′ 的 `|x|+N+2` 差一个**展开因子 4**。 -/
theorem stepPhaseIn_space (M : TM Qs Γs) (e : Γs → Blk4) (c : Cfg Qs Γs) (i j : ℕ) :
    (InterpBMachineStep.stepPhaseIn M e c i j).space
      = 4 * (c.left.length + i) + 4 * (c.right.length + j) + 4 := by
  have hl := stepPhaseIn_left_eq M e c i j
  have hr := stepPhaseIn_right_eq M e c i j
  unfold Cfg.space
  rw [hl, hr]
  simp [encLeft4_length, encList4_length, List.length_append, List.length_replicate]
  omega

end FiveEntry

/-! ## §3 类型层不相容：两侧字母表基数不同 ⇒ 连符号双射都不存在 -/

/-- `Option Bool` 有 3 个符号。 -/
theorem card_option_bool : Fintype.card (Option Bool) = 3 := by simp

/-- `Fin (altCount m B)` 有 `m + 2 + B` 个符号。 -/
theorem card_altCount (m B : ℕ) : Fintype.card (Fin (InterpBSeg2.altCount m B)) = m + 2 + B := by
  rw [InterpBSeg2.altCount, Fintype.card_fin]

/-- **字母表不可等同**：`altCount m B ≠ 3` 时 `Fin (altCount m B)` 与 `Option Bool` 之间
**不存在双射**，故 4′ 出口与 5′ 入口的纸带**连逐符号比较都做不到**（更谈不上「同一形状」）。 -/
theorem no_alphabet_equiv (m B : ℕ) (h : InterpBSeg2.altCount m B ≠ 3) :
    ¬ Nonempty (Fin (InterpBSeg2.altCount m B) ≃ Option Bool) := by
  rintro ⟨ee⟩
  have hc : Fintype.card (Fin (InterpBSeg2.altCount m B)) = Fintype.card (Option Bool) :=
    Fintype.card_congr ee
  rw [card_altCount, card_option_bool] at hc
  exact h (by rw [InterpBSeg2.altCount]; exact hc)

/-- 常用参数下的实例（`3 < altCount m B` ⇒ 不可等同）。 -/
theorem alphabet_ne_of_three_lt (m B : ℕ) (h : 3 < InterpBSeg2.altCount m B) :
    ¬ Nonempty (Fin (InterpBSeg2.altCount m B) ≃ Option Bool) := by
  refine no_alphabet_equiv m B ?_
  intro he
  omega

/-- **判定汇总**（四项已证事实的合取）：右带 4′ 空 / 5′ ≥ 3、字母表基数 3 与 `m+2+B`。 -/
theorem entry_shapes_differ :
    (∀ (k m P ki ctrl B : ℕ) (M : OTM (Fin k) (Fin m)) (x : List Bool) (N : ℕ)
        (sep cnt : Fin B) (qcnt : InterpBMachineInit.Q k P ki ctrl),
      (InterpBMachineInit.entryTape (B := B) (M := M) x N sep cnt qcnt).right = [])
    ∧ (∀ (Qs Γs : Type) [DecidableEq Qs] [DecidableEq Γs] (M : TM Qs Γs)
        (e : Γs → BlockSim.Blk4) (c : Cfg Qs Γs) (i j : ℕ),
      3 ≤ (InterpBMachineStep.stepPhaseIn M e c i j).right.length)
    ∧ Fintype.card (Option Bool) = 3
    ∧ (∀ m B : ℕ, Fintype.card (Fin (InterpBSeg2.altCount m B)) = m + 2 + B) :=
  ⟨fun k m P ki ctrl B M x N sep cnt qcnt => entryTape_right_eq_nil (M := M) x N qcnt,
   fun Qs Γs _ _ M e c i j => stepPhaseIn_right_len_ge_three M e c i j,
   card_option_bool, card_altCount⟩

section SpaceLedger

variable {k m P ki ctrl B : ℕ}

/-! ## §4 空间账：同一内容下两侧空间恒不等（⇒ 转写必须**改带长**）

4′ 出口空间 = `|x| + N + 2`（一元计数器占 `N` 格）；
5′ 入口空间（补白 `0`）= `4 * (|c.left| + |c.right|) + 4 = 4 * c.space`。
取被模拟机初配置 `c = (M.oinit x).cfg`（非空输入 `x = b :: bs` 时 `space = |x|`），
则 5′ 空间 `= 4 * |x|`，与 4′ 的 `|x| + N + 2` 相等 **iff** `N = 3|x| - 2`。 -/

/-- 非空输入下初配置的 `space = |x|`。 -/
theorem oinit_cfg_space_cons (M : OTM (Fin k) (Fin m)) (b : Bool) (bs : List Bool) :
    ((M.oinit (b :: bs)).cfg).space = bs.length + 1 := by
  rw [InterpBSeg1Init.oinit_cfg_cons]
  unfold Cfg.space
  simp
  omega

/-- **空间不相容（一般式）**：`N ≠ 3|x| - 2` 时两侧空间必然不等。 -/
theorem space_gap (M : OTM (Fin k) (Fin m))
    (b : Bool) (bs : List Bool) (N : ℕ) (hn : N + 2 ≠ 3 * (bs.length + 1)) :
    ((M.oinit (b :: bs)).cfg).space * 4
      ≠ (b :: bs).length + N + 2 := by
  rw [oinit_cfg_space_cons]
  simp only [List.length_cons]
  omega

/-- **空间不相容（具体点）**：`x = [true]`、`N = 0` 时，5′ 需要 4 格而 4′ 只有 3 格。 -/
theorem space_gap_concrete : (4 : ℕ) ≠ 1 + 0 + 2 := by norm_num

end SpaceLedger

/-! ## §5 `hinp` 评估：`hinp : ∀ b, M.inp b ≠ M.blank`

* **5′ 侧恒成立**（`blockSim` 的 `inp = some`, `blank = none`，`Option` 构造子不交）；
* **4′ 侧与 `M` 逐字等价**（`inp = symEmbed ∘ M.inp`、`blank = symEmbed M.blank`，`symEmbed` 单射），
  即 4′ 不引入也不消除这条假设；
* 这条**不是** `TM` 结构的公理（`TM.inp : Bool → Γ` 无约束），标准写法（`blank ∉ range inp`）
  满足它；`Fin m` 侧需要 `m ≥ 2` 才能使 `Bool` 的两个输入字母都不撞空白。 -/

section Hinp

variable {k m P ki ctrl B : ℕ}
variable {Qs Γs : Type} [DecidableEq Qs] [DecidableEq Γs]

/-- **5′ 入口机（`blockSim`）的 `hinp` 恒成立**（定义级：`some b ≠ none`）。 -/
theorem blockSim_hinp (M : TM Qs Γs) (e : Γs → BlockSim.Blk4) (dec : BlockSim.Blk4 → Γs) :
    ∀ b, (BlockSim.blockSim M e dec).inp b ≠ (BlockSim.blockSim M e dec).blank := by
  intro b
  exact Option.some_ne_none b

/-- **4′ 机的 `hinp` ↔ `M` 的 `hinp`**（`symEmbed` 单射，逐字等价；无额外损失）。 -/
theorem initPhaseTM_hinp_iff (p : Fin P) (M : OTM (Fin k) (Fin m)) (sep cnt : Fin B)
    (qcnt acc rej : InterpBMachineInit.Q k P ki ctrl) :
    (∀ b, (InterpBMachineInit.initPhaseTM p M sep cnt qcnt acc rej).inp b
        ≠ (InterpBMachineInit.initPhaseTM p M sep cnt qcnt acc rej).blank)
      ↔ (∀ b, M.toTM.inp b ≠ M.toTM.blank) := by
  constructor
  · intro h b hb
    exact h b (by simp [InterpBMachineInit.initPhaseTM, hb])
  · intro h b
    exact (InterpBSeg2.symEmbed_injective (m := m) (B := B)).ne (h b)

end Hinp

/-! ## §6 过渡相（4.5′）的规格：4′ 出口 → 5′ 入口的**转写**

既然两侧类型不同、带长恒不等（§3/§4），**不存在**「同一形状」的桥；
正确的接口是把 5′ 入口**提回 4′ 字母表**（`lift5`，用固定嵌入 `ι`），
再要求有一台过渡机把 4′ 出口送到这个提升后的目标。这就是 `TranscribeSpec`。 -/

section Transcribe

variable {k m P ki ctrl B : ℕ}

/-- 把 5′ 入口配置**提回 4′ 字母表**：状态换回控制态 `qc`，逐格用 `ι` 映到 `Fin (altCount m B)`。 -/
def lift5 {k m P ki ctrl B : ℕ} (Qs Γs : Type) (ι : Option Bool → Fin (InterpBSeg2.altCount m B))
    (qc : Fin ctrl)
    (γ : Cfg (BlockSim.BState Qs Γs) (Option Bool)) :
    Cfg (InterpBMachineInit.Q k P ki ctrl) (InterpBMachineInit.G m B) where
  state := InterpBSeg2.ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) qc
  left := γ.left.map ι
  head := ι γ.head
  right := γ.right.map ι

/-- **过渡相（4.5′）规格**（`def … : Prop`；本文件**不声称**它成立，只把它必须满足的内容写死）：

存在固定嵌入 `ι : Option Bool ↪ Fin (altCount m B)`、控制态 `qc`、一台**在 4′ 字母表上**的
过渡机 `tr`（参数只随 `p, M, sep, cnt`，不随输入/预算定制），使对任意输入 `x`、预算 `N`：

1. 从 4′ 出口 `entryTape x N sep cnt qcnt` 出发（`tr.init x` 落在同一台 4′ 相态上）；
2. 在某个步数 `bd` 内**不停机**（`∀ t ≤ bd, ¬ halted`）；
3. 到达的配置**恰好是 5′ 入口的 `ι`-像** `lift5 ι qc (stepPhaseIn M.toTM e ((M.oinit x).cfg) 0 0)`。

⇒ 转写必须：删掉 `N` 个计数标记 + `sep`（`N+1` 格），并把每个外层符号从 **1 格展开成 4 格**。
它是**真的**相（不是同一形状的直通），且单带逐格搬家的成本是 `Ω(L²)`（`L` = 带长）——
这就是「4′ 与 5′ 之间必须有一族过渡步」的形式化出口。 -/
def TranscribeSpec : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (M : OTM (Fin k) (Fin m)) (p : Fin P) (sep cnt : Fin B)
    (qc : Fin ctrl) (e : Fin m → BlockSim.Blk4),
    ∃ (ι : Option Bool → Fin (InterpBSeg2.altCount m B)),
      Function.Injective ι ∧
      ∃ tr : TM (InterpBMachineInit.Q k P ki ctrl) (InterpBMachineInit.G m B),
        tr.start = InterpBMachineInit.scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M
          ∧ ∀ (x : List Bool) (N : ℕ), ∃ bd : ℕ,
              (∀ t, t ≤ bd → ¬ tr.halted (tr.run t (tr.init x)))
              ∧ tr.run bd (tr.init x)
                  = lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
                      (Fin k) (Fin m) ι qc
                      (InterpBMachineStep.stepPhaseIn M.toTM e ((M.oinit x).cfg) 0 0)

end Transcribe

end InterpBEntryBridge
end PvsNP

#print axioms PvsNP.InterpBEntryBridge.entryTape_right_eq_nil
#print axioms PvsNP.InterpBEntryBridge.entryTape_head_eq_blank
#print axioms PvsNP.InterpBEntryBridge.entryTape_left_length
#print axioms PvsNP.InterpBEntryBridge.entryTape_space_eq
#print axioms PvsNP.InterpBEntryBridge.isStepEntry_right_nil
#print axioms PvsNP.InterpBEntryBridge.stepPhaseIn_right_len_ge_three
#print axioms PvsNP.InterpBEntryBridge.stepPhaseIn_space
#print axioms PvsNP.InterpBEntryBridge.no_alphabet_equiv
#print axioms PvsNP.InterpBEntryBridge.entry_shapes_differ
#print axioms PvsNP.InterpBEntryBridge.oinit_cfg_space_cons
#print axioms PvsNP.InterpBEntryBridge.space_gap
#print axioms PvsNP.InterpBEntryBridge.space_gap_concrete
#print axioms PvsNP.InterpBEntryBridge.blockSim_hinp
#print axioms PvsNP.InterpBEntryBridge.initPhaseTM_hinp_iff
