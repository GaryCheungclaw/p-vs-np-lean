import PvsNP.PSPACEWithB

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# L173 · `InlineSimSpecB_weak` 段 2 · 第一块：布局 + 字母表/状态桥接

**不改任何已存在的 `.lean`。** 详见 `NOTES_L173_SEG2.md`。

## 判定（先判后做）

段 2 要给的是「内联模拟器」这台**真机** `s : SpaceDecider`，它的
`M : TM (Fin K) (Fin Γ)` 必须同时承载三样东西：

1. **外层带**（被模拟机 `M₀ : OTM (Fin k) (Fin m)` 的纸带）—— 原生格，一格对一格；
2. **内层工作区**（`sA.M` 在 `simCells` 位打包下的运行区）—— 位打包格；
3. **交界标记**（带的两端、外层/内层区边界、外层状态寄存器）。

所以桥接**不是**同构，而是：

* **状态侧 = 打标签的不交并（分格）**：
  `Fin K = Fin (k*P) ⊔ Fin ki ⊔ Fin ctrl`（数值上摊平成 `k*P + ki + ctrl`），
  其中 `Fin (k*P)` 内部再分 `P` 个相位（`q + k*p`，`p` 是相位、`q` 是外层状态）。
  `Fin k → Fin K` 是**射入第 0 区（某一相位列）的单射**，不是满射、也不是整个 `Fin K`。
* **字母表侧 = 打标签的不交并（嵌入 + 标记）**：
  `Γ = m + 2 + B`：`Fin m` 原生格、`Bool` 位、`B` 个交界/控制符号。三者像两两不交。

本文件只证这层桥接的**最小可证单元**（状态嵌入 + 解码往返 + 三区不交 +
字母表嵌入 + 解码往返 + 带编码（保长、单射、可解回）+ 配置编码**空间一格不涨**）。
段 2 的第二块（`interpStep` 的真机单步 / 带内搬运）不在此文件。

边界：`k = 0` 时 `TM (Fin 0) (Fin m)` **不可居留**（`start : Fin 0`），
`InlineSimSpecB*` 在该点空真 ⇒ 下面状态解码带显式 `hk : 0 < k`。
-/

namespace PvsNP
namespace InterpBSeg2

/-! ## §1 状态桥：`Fin k → Fin K` 射入相位列（分格的第一格） -/

variable {k P ki ctrl : ℕ}

/-- 状态总数：外层相位网格 `k*P` + 内层机状态 `ki` + 控制态 `ctrl`。 -/
def stateCount (k P ki ctrl : ℕ) : ℕ := k * P + ki + ctrl

/-- 外层状态 `q` 在相位 `p` 下摊平成 `Fin K` 的下标：`q + k*p`。
（`q` 是最低位，故 `q < k` 时 `/k`、`%k` 精确还原相位与状态。） -/
def outerState (p : Fin P) (q : Fin k) : Fin (stateCount k P ki ctrl) :=
  ⟨q.val + k * p.val, by
    have hq : q.val < k := q.isLt
    have hp : p.val + 1 ≤ P := p.isLt
    have h1 : q.val + k * p.val < k * P := by
      calc q.val + k * p.val < k + k * p.val := Nat.add_lt_add_right hq _
        _ = k * (p.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ k * P := Nat.mul_le_mul_left k hp
    unfold stateCount
    omega⟩

theorem outerState_val_lt (p : Fin P) (q : Fin k) :
    q.val + k * p.val < k * P := by
  have hq : q.val < k := q.isLt
  have hp : p.val + 1 ≤ P := p.isLt
  calc q.val + k * p.val < k + k * p.val := Nat.add_lt_add_right hq _
    _ = k * (p.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ k * P := Nat.mul_le_mul_left k hp

/-- 内层机（`sA.M`）状态射入第 1 区。 -/
def innerState (j : Fin ki) : Fin (stateCount k P ki ctrl) :=
  ⟨k * P + j.val, by unfold stateCount; omega⟩

theorem innerState_val (j : Fin ki) :
    (innerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) j).val = k * P + j.val := rfl

/-- 控制态射入第 2 区。 -/
def ctrlState (c : Fin ctrl) : Fin (stateCount k P ki ctrl) :=
  ⟨k * P + ki + c.val, by unfold stateCount; omega⟩

theorem ctrlState_val (c : Fin ctrl) :
    (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) c).val = k * P + ki + c.val := rfl

/-- **状态解码**：`Fin K` 三区还原成 `(相位,外层状态) ⊔ 内层状态 ⊔ 控制态`。
`hk : 0 < k` 只用于第一区的 `/`、`%`；`k = 0` 时该区是空的。 -/
def stateDecode (hk : 0 < k) (j : Fin (stateCount k P ki ctrl)) :
    (Fin P × Fin k) ⊕ Fin ki ⊕ Fin ctrl :=
  if h : j.val < k * P then
    Sum.inl (⟨j.val / k, by
        have h' : j.val < P * k := by rw [Nat.mul_comm]; exact h
        exact (Nat.div_lt_iff_lt_mul (x := j.val) (y := P) hk).mpr h'⟩,
      ⟨j.val % k, Nat.mod_lt _ hk⟩)
  else if h2 : j.val < k * P + ki then
    Sum.inr (Sum.inl ⟨j.val - k * P, by unfold stateCount at h2 ⊢; omega⟩)
  else
    Sum.inr (Sum.inr ⟨j.val - (k * P + ki), by unfold stateCount at *; omega⟩)

/-- **往返（第一区）**：解码认出外层 `(p,q)`。这是「模拟器知道自己在哪个外层状态」的形式化。 -/
theorem stateDecode_outerState (hk : 0 < k) (p : Fin P) (q : Fin k) :
    stateDecode (ki := ki) (ctrl := ctrl) hk
        (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p q)
      = Sum.inl (p, q) := by
  have hq : q.val < k := q.isLt
  have hb : (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p q).val < k * P :=
    outerState_val_lt p q
  have hdiv : (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p q).val / k = p.val := by
    simp only [outerState]
    rw [Nat.add_mul_div_left q.val p.val (y := k) hk, Nat.div_eq_of_lt hq, Nat.zero_add]
  have hmod : (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p q).val % k = q.val := by
    simp only [outerState]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  unfold stateDecode
  rw [dif_pos hb]
  simp only [Sum.inl.injEq, Prod.mk.injEq]
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

/-- **往返（第二区）**：解码认出内层机状态。 -/
theorem stateDecode_innerState (hk : 0 < k) (j : Fin ki) :
    stateDecode (P := P) (ctrl := ctrl) hk
        (innerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) j)
      = Sum.inr (Sum.inl j) := by
  have hj : j.val < ki := j.isLt
  have h1 : ¬ (innerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) j).val < k * P := by
    rw [innerState_val]; omega
  have h2 : (innerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) j).val < k * P + ki := by
    rw [innerState_val]; omega
  unfold stateDecode
  rw [dif_neg h1, dif_pos h2]
  simp only [Sum.inr.injEq, Sum.inl.injEq]
  exact Fin.ext (by
    show (innerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) j).val - k * P = j.val
    rw [innerState_val]; omega)

/-- **往返（第三区）**：解码认出控制态。 -/
theorem stateDecode_ctrlState (hk : 0 < k) (c : Fin ctrl) :
    stateDecode (P := P) (ki := ki) hk
        (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) c)
      = Sum.inr (Sum.inr c) := by
  have hc : c.val < ctrl := c.isLt
  have h1 : ¬ (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) c).val < k * P := by
    rw [ctrlState_val]; omega
  have h2 : ¬ (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) c).val < k * P + ki := by
    rw [ctrlState_val]; omega
  unfold stateDecode
  rw [dif_neg h1, dif_neg h2]
  simp only [Sum.inr.injEq]
  exact Fin.ext (by
    show (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) c).val - (k * P + ki) = c.val
    rw [ctrlState_val]; omega)

/-- 第一区是**单射**（同一相位列里外层状态不会撞）。 -/
theorem outerState_injective (hk : 0 < k) :
    Function.Injective (fun pq : Fin P × Fin k =>
      outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) pq.1 pq.2) := by
  rintro ⟨p1, q1⟩ ⟨p2, q2⟩ h
  have h' := congrArg (stateDecode (ki := ki) (ctrl := ctrl) hk) h
  simp only [stateDecode_outerState] at h'
  exact Sum.inl.inj h'

/-! ## §2 三区两两不交（分格是真的分格） -/

theorem outerState_ne_inner (p : Fin P) (q : Fin k) (j : Fin ki) :
    outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p q ≠ innerState j := by
  intro h
  have hlt : q.val + k * p.val < k * P := outerState_val_lt p q
  have hv : q.val + k * p.val = k * P + j.val := by
    have := congrArg Fin.val h
    simpa [outerState, innerState] using this
  omega

theorem outerState_ne_ctrl (p : Fin P) (q : Fin k) (c : Fin ctrl) :
    outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p q ≠ ctrlState c := by
  intro h
  have hlt : q.val + k * p.val < k * P := outerState_val_lt p q
  have hv : q.val + k * p.val = k * P + ki + c.val := by
    have := congrArg Fin.val h
    simpa [outerState, ctrlState] using this
  omega

theorem innerState_ne_ctrl (j : Fin ki) (c : Fin ctrl) :
    innerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) j ≠ ctrlState c := by
  intro h
  have hj : j.val < ki := j.isLt
  have hv : k * P + j.val = k * P + ki + c.val := by
    have := congrArg Fin.val h
    simpa [innerState, ctrlState] using this
  omega

/-- 内层状态嵌入是单射。 -/
theorem innerState_injective :
    Function.Injective (innerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) :
      Fin ki → Fin (stateCount k P ki ctrl)) := by
  intro a b h
  have ha : a.val < ki := a.isLt
  have hv : k * P + a.val = k * P + b.val := by
    have := congrArg Fin.val h
    simpa [innerState] using this
  exact Fin.ext (by omega)

/-- 控制态嵌入是单射。 -/
theorem ctrlState_injective :
    Function.Injective (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) :
      Fin ctrl → Fin (stateCount k P ki ctrl)) := by
  intro a b h
  have hv : k * P + ki + a.val = k * P + ki + b.val := by
    have := congrArg Fin.val h
    simpa [ctrlState] using this
  exact Fin.ext (by omega)

/-! ## §3 字母表桥：`Γ = m + 2 + B` 的标签不交并 -/

variable {m B : ℕ}

/-- 符号总数：原生 `Fin m` + 两位打包 + `B` 个标记/控制符号。 -/
def altCount (m B : ℕ) : ℕ := m + 2 + B

/-- 外层原生格：`Fin m ↪ Fin Γ`。 -/
def symEmbed (a : Fin m) : Fin (altCount m B) := ⟨a.val, by unfold altCount; omega⟩

/-- 打包位：`false ↦ m`，`true ↦ m+1`。 -/
def bitEmbed : Bool → Fin (altCount m B)
  | false => ⟨m, by unfold altCount; omega⟩
  | true => ⟨m + 1, by unfold altCount; omega⟩

/-- 交界/控制标记：`Fin B ↪ Fin Γ`。 -/
def markEmbed (j : Fin B) : Fin (altCount m B) := ⟨m + 2 + j.val, by unfold altCount; omega⟩

/-- 符号解码的像类型。 -/
abbrev CellTag (m B : ℕ) := Fin m ⊕ (Bool ⊕ Fin B)

/-- **符号解码**：`Fin Γ → Option (原生 ⊔ 位 ⊔ 标记)`。 -/
def cellDecode (c : Fin (altCount m B)) : Option (CellTag m B) :=
  if h : c.val < m then some (Sum.inl ⟨c.val, h⟩)
  else if _h2 : c.val < m + 2 then
    some (Sum.inr (Sum.inl (decide (c.val = m + 1))))
  else
    some (Sum.inr (Sum.inr ⟨c.val - (m + 2), by
      have hc : c.val < m + 2 + B := by simpa [altCount] using c.isLt
      omega⟩))

theorem cellDecode_symEmbed (a : Fin m) :
    cellDecode (B := B) (symEmbed (B := B) a) = some (Sum.inl a) := by
  have hv : (symEmbed (B := B) a).val = a.val := rfl
  have h1 : (symEmbed (B := B) a).val < m := by rw [hv]; exact a.isLt
  unfold cellDecode
  rw [dif_pos h1]
  simp only [hv]

theorem cellDecode_bitEmbed (b : Bool) :
    cellDecode (m := m) (B := B) (bitEmbed (m := m) (B := B) b)
      = some (Sum.inr (Sum.inl b)) := by
  cases b with
  | false =>
      have hv : (bitEmbed (m := m) (B := B) false).val = m := rfl
      have h1 : ¬ (bitEmbed (m := m) (B := B) false).val < m := by rw [hv]; omega
      have h2 : (bitEmbed (m := m) (B := B) false).val < m + 2 := by rw [hv]; omega
      unfold cellDecode
      rw [dif_neg h1, dif_pos h2]
      simp [hv]
  | true =>
      have hv : (bitEmbed (m := m) (B := B) true).val = m + 1 := rfl
      have h1 : ¬ (bitEmbed (m := m) (B := B) true).val < m := by rw [hv]; omega
      have h2 : (bitEmbed (m := m) (B := B) true).val < m + 2 := by rw [hv]; omega
      unfold cellDecode
      rw [dif_neg h1, dif_pos h2]
      simp [hv]

theorem cellDecode_markEmbed (j : Fin B) :
    cellDecode (m := m) (markEmbed (m := m) j) = some (Sum.inr (Sum.inr j)) := by
  have hv : (markEmbed (m := m) j).val = m + 2 + j.val := rfl
  have h1 : ¬ (markEmbed (m := m) j).val < m := by rw [hv]; omega
  have h2 : ¬ (markEmbed (m := m) j).val < m + 2 := by rw [hv]; omega
  unfold cellDecode
  rw [dif_neg h1, dif_neg h2]
  simp only [hv, Option.some.injEq, Sum.inr.injEq]
  exact Fin.ext (by show m + 2 + j.val - (m + 2) = j.val; omega)

theorem symEmbed_injective :
    Function.Injective (symEmbed (m := m) (B := B) : Fin m → Fin (altCount m B)) := by
  intro a b h
  have hv := congrArg Fin.val h
  exact Fin.ext (by simpa [symEmbed] using hv)

theorem bitEmbed_injective :
    Function.Injective (bitEmbed (m := m) (B := B) : Bool → Fin (altCount m B)) := by
  intro a b h
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp_all [bitEmbed]

/-- 原生格与打包位**不撞**。 -/
theorem symEmbed_ne_bitEmbed (a : Fin m) (b : Bool) :
    symEmbed (B := B) a ≠ bitEmbed (m := m) (B := B) b := by
  have hlt : a.val < m := a.isLt
  cases b <;> (intro h; have hv := congrArg Fin.val h; simp [symEmbed, bitEmbed] at hv; omega)

/-- 原生格与标记**不撞**。 -/
theorem symEmbed_ne_markEmbed (a : Fin m) (j : Fin B) :
    symEmbed (B := B) a ≠ markEmbed (m := m) j := by
  have hlt : a.val < m := a.isLt
  intro h
  have hv := congrArg Fin.val h
  simp [symEmbed, markEmbed] at hv
  omega

/-- 打包位与标记**不撞**。 -/
theorem bitEmbed_ne_markEmbed (b : Bool) (j : Fin B) :
    bitEmbed (m := m) (B := B) b ≠ markEmbed (m := m) j := by
  cases b <;> (intro h; have hv := congrArg Fin.val h; simp [bitEmbed, markEmbed] at hv; omega)

/-! ## §4 纸带与配置：外层带编码**一格不涨** -/

/-- 外层带（原生格列表）逐格编码。 -/
def encCells (t : List (Fin m)) : List (Fin (altCount m B)) := t.map symEmbed

theorem encCells_length (t : List (Fin m)) :
    (encCells (B := B) t).length = t.length := by
  simp [encCells]

theorem encCells_injective :
    Function.Injective (encCells (m := m) (B := B) : List (Fin m) → List (Fin (altCount m B))) := by
  intro s t h
  have h' : s.map (symEmbed (m := m) (B := B)) = t.map symEmbed := h
  exact List.map_injective_iff.mpr symEmbed_injective h'

/-- 带解码：只有**全是原生格**时才成功（遇位/标记就 `none`，正是「这是内层区」的信号）。 -/
def decCells : List (Fin (altCount m B)) → Option (List (Fin m))
  | [] => some []
  | c :: cs =>
      (cellDecode c).bind fun t =>
        match t with
        | Sum.inl a => (decCells cs).map (List.cons a)
        | Sum.inr _ => none

theorem decCells_encCells (t : List (Fin m)) :
    decCells (B := B) (encCells (B := B) t) = some t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
      have hmap : decCells (B := B) (List.map (symEmbed (B := B)) t) = some t := by
        simpa [encCells] using ih
      simp only [encCells, List.map_cons, decCells, cellDecode_symEmbed, hmap]
      rfl

/-- 配置编码：状态射入相位列，纸带三部分逐格编码。 -/
def encCfg (p : Fin P) (c : Cfg (Fin k) (Fin m)) :
    Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)) where
  state := outerState p c.state
  left := encCells (B := B) c.left
  head := symEmbed (B := B) c.head
  right := encCells (B := B) c.right

/-- **布局的零开销事实**：外层带的编码**一格不涨**（`space` 逐字相等）。 -/
theorem space_encCfg (p : Fin P) (c : Cfg (Fin k) (Fin m)) :
    (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).space = c.space := by
  unfold encCfg Cfg.space
  simp [encCells_length]

/-- 编码后的状态可解回。 -/
theorem encCfg_state (hk : 0 < k) (p : Fin P) (c : Cfg (Fin k) (Fin m)) :
    stateDecode (ki := ki) (ctrl := ctrl) hk
        (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).state
      = Sum.inl (p, c.state) :=
  stateDecode_outerState hk p c.state

/-- **桥接的全套件（一处汇总，段 2 第二块直接吃）**：
状态嵌入单射 + 三区两两不交 + 状态/带可解回 + 空间不涨。 -/
theorem bridge_bundle (hk : 0 < k) :
    Function.Injective (fun pq : Fin P × Fin k =>
        outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) pq.1 pq.2)
    ∧ (∀ (p : Fin P) (q : Fin k) (j : Fin ki),
        outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p q ≠ innerState j)
    ∧ (∀ (p : Fin P) (q : Fin k) (c2 : Fin ctrl),
        outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p q ≠ ctrlState c2)
    ∧ (∀ (j : Fin ki) (c2 : Fin ctrl),
        innerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) j ≠ ctrlState c2)
    ∧ (∀ (p : Fin P) (q : Fin k),
        stateDecode (ki := ki) (ctrl := ctrl) hk
            (outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p q) = Sum.inl (p, q))
    ∧ (∀ (p : Fin P) (c : Cfg (Fin k) (Fin m)),
        (encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).space = c.space)
    ∧ (∀ (t : List (Fin m)), decCells (B := B) (encCells (B := B) t) = some t) :=
  ⟨outerState_injective hk,
   fun p q j => outerState_ne_inner p q j,
   fun p q c2 => outerState_ne_ctrl p q c2,
   fun j c2 => innerState_ne_ctrl j c2,
   fun p q => stateDecode_outerState hk p q,
   fun p c => space_encCfg p c,
   fun t => decCells_encCells t⟩

end InterpBSeg2
end PvsNP

#print axioms PvsNP.InterpBSeg2.stateDecode_outerState
#print axioms PvsNP.InterpBSeg2.stateDecode_innerState
#print axioms PvsNP.InterpBSeg2.stateDecode_ctrlState
#print axioms PvsNP.InterpBSeg2.outerState_injective
#print axioms PvsNP.InterpBSeg2.outerState_ne_inner
#print axioms PvsNP.InterpBSeg2.cellDecode_symEmbed
#print axioms PvsNP.InterpBSeg2.cellDecode_bitEmbed
#print axioms PvsNP.InterpBSeg2.cellDecode_markEmbed
#print axioms PvsNP.InterpBSeg2.decCells_encCells
#print axioms PvsNP.InterpBSeg2.space_encCfg
#print axioms PvsNP.InterpBSeg2.bridge_bundle
