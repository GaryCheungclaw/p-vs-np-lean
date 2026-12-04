/-
  PvsNP/WellFormed.lean — M2m：把「合法电路」显式化，让 ACC⁰ 计数有落脚点

  ## 为什么需要（诚实声明，务必读）

  真 ACC⁰ 的标准定义：扇入**无界**、mod 模数 **m 任意（≥2）**、深度常数、size 多项式。
  `ACC0Concrete.Gate` 忠实于此（`args` 任意长、`modG m` 无界），所以 `Gate n d` 是**无限类型**
  （`ACC0Counting.gate_infinite` / `gate_no_fintype`），不能直接 `Fintype.card`。

  ⚠️ 本文件为之计数的**不是** ACC⁰，而是裁剪子类 `WellFormed M s`：扇入 ≤ 2、
  模数 `m ∈ [2, M+1]`（`M` 即 `Kacc0` 的模数种数）、引用下标 `< s`。

  **这个裁剪是「用计数法」的代价，不是 ACC⁰ 的定义。** 本文件（与 M2k 的
  `exists_hard_acc0`）的下界只对**裁剪后的子类**成立；要读成「不在 ACC⁰」还差一步
  「无界扇入/无界 mod 可归约到有界」的模拟论证 —— 这正是计数法在 ACC⁰ 上
  不如在一般电路上干净的**根本原因**。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.ACC0Concrete
import PvsNP.ACC0Counting

set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 合法性谓词 `WellFormed`

`Gate.WellFormed M s g` 只谈语法：引用下标 `< s`、mod 模数 `≤ M+1`、扇入 ≤ 2。
（`m ≤ M+1` 与 `Kacc0` 的 `M` 种模数 `2..M+1` 完全一致；若坚持 `m ≤ M`，取子片段
 `WellFormed (M-1) s` 即可，见文件末 `wf_mono_M`。） -/

namespace ACC0Concrete
namespace Gate

/-- 门的合法性（可数片段）：扇入 ≤ 2、`modG` 的模数 `≤ M+1`、所有引用 `< s`。 -/
def WellFormed {n d : Nat} (M s : Nat) : Gate n d → Prop
  | .andG a b => a < s ∧ b < s
  | .orG a b => a < s ∧ b < s
  | .notG a => a < s
  | .modG m _ args => m ≤ M + 1 ∧ args.length ≤ 2 ∧ ∀ i ∈ args, i < s
  | .inpG _ => True

end Gate
end ACC0Concrete

namespace ACC0WellFormed

open PvsNP.ACC0Concrete (Gate)
open PvsNP.ACC0Counting (Kacc0 card_BGate)

/-! ## §2 门代码 `WFGate`：把合法门编码进一个有限类型

分量依次是：输入门 `Fin n`；¬ `Fin s`；∧ `Fin s × Fin s`；∨ `Fin s × Fin s`；
mod 门 `Fin M × ArgsCode s`（`m = val + 2`，与 M2k 的 `ModM` 同一约定）。 -/

/-- 扇入 ≤ 2 的 mod 参数表：`none` = `[]`，`some (a,none)` = `[a]`，`some (a,some b)` = `[a,b]`。 -/
abbrev ArgsCode (s : Nat) : Type := Option (Fin s × Option (Fin s))

/-- 参数表代码 → 下标列表。 -/
def ArgsCode.toList {s : Nat} : ArgsCode s → List Nat
  | none => []
  | some (a, none) => [a.val]
  | some (a, some b) => [a.val, b.val]

/-- 参数表长度 ≤ 2。 -/
theorem ArgsCode.length_toList {s : Nat} (c : ArgsCode s) : c.toList.length ≤ 2 := by
  rcases c with _ | ⟨a, r⟩
  · simp [ArgsCode.toList]
  · rcases r with _ | b <;> simp [ArgsCode.toList]

/-- 参数表里每个下标都 `< s`。 -/
theorem ArgsCode.mem_toList_lt {s : Nat} (c : ArgsCode s) : ∀ i ∈ c.toList, i < s := by
  rcases c with _ | ⟨a, r⟩
  · intro i hi; simp [ArgsCode.toList] at hi
  · rcases r with _ | b
    · intro i hi
      have ha := a.isLt
      have h : i = a.val := by simpa [ArgsCode.toList] using hi
      omega
    · intro i hi
      have ha := a.isLt; have hb := b.isLt
      simp only [ArgsCode.toList, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h | h <;> omega

/-- 所有合法门（扇入 ≤ 2、`m ∈ [2,M+1]`、引用 < s）的编码类型。 -/
abbrev WFGate (n s M : Nat) : Type :=
  (Fin n ⊕ Fin s ⊕ (Fin s × Fin s) ⊕ (Fin s × Fin s)) ⊕ (Fin M × ArgsCode s)

/-- 代码解码成 `Gate n d`（扇入 ≤ 2 的 mod 门 = `modG (m+2) _ [a,b]`）。 -/
def WFGate.toGate {n d : Nat} {s M : Nat} : WFGate n s M → Gate n d
  | .inl (.inl i) => .inpG i
  | .inl (.inr (.inl a)) => .notG a.val
  | .inl (.inr (.inr (.inl p))) => .andG p.1.val p.2.val
  | .inl (.inr (.inr (.inr p))) => .orG p.1.val p.2.val
  | .inr (m, args) => .modG (m.val + 2) (by have := m.isLt; omega) args.toList

/-- 解码出来的门必然合法。 -/
theorem WFGate.toGate_wf {n d : Nat} (M s : Nat) (c : WFGate n s M) :
    (c.toGate (d := d)).WellFormed M s := by
  rcases c with a | ⟨m, args⟩
  · rcases a with i | a' | p | p
    exacts [trivial, a'.isLt, ⟨p.1.isLt, p.2.isLt⟩, ⟨p.1.isLt, p.2.isLt⟩]
  · exact ⟨by have := m.isLt; omega, ArgsCode.length_toList args, ArgsCode.mem_toList_lt args⟩

/-- 下标列表 → 参数表代码（长度 ≤ 2 时）。 -/
def argsToCode {s : Nat} : (l : List Nat) → l.length ≤ 2 → (∀ i ∈ l, i < s) → ArgsCode s
  | [], _, _ => none
  | [a], _, h => some (⟨a, h a (by simp)⟩, none)
  | a :: b :: _, _, h => some (⟨a, h a (by simp)⟩, some (⟨b, h b (by simp)⟩))

/-- 编码再解码回原列表（长度 ≤ 2 的列表）。 -/
theorem toList_argsToCode {s : Nat} :
    ∀ (l : List Nat) (hl : l.length ≤ 2) (hm : ∀ i ∈ l, i < s),
      (argsToCode l hl hm).toList = l
  | [], _, _ => rfl
  | [a], _, _ => rfl
  | a :: b :: rest, hl, _ => by
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons] at hl; omega)
      subst hrest
      rfl

/-- 参数表代码 → 列表 → 代码，回到原代码。 -/
theorem argsToCode_toList {s : Nat} (c : ArgsCode s) :
    ∃ (hl : c.toList.length ≤ 2) (hm : ∀ i ∈ c.toList, i < s),
      argsToCode c.toList hl hm = c := by
  rcases c with _ | ⟨a, r⟩
  · exact ⟨ArgsCode.length_toList _, ArgsCode.mem_toList_lt _, rfl⟩
  · rcases r with _ | b <;> exact ⟨ArgsCode.length_toList _, ArgsCode.mem_toList_lt _, rfl⟩

/-- 合法门 → 代码（`m ↦ m-2`，引用 ↦ `Fin s`）。 -/
def Gate.toCode {n d : Nat} (M s : Nat) : (g : Gate n d) → g.WellFormed M s → WFGate n s M
  | .andG a b, h => .inl (.inr (.inr (.inl (⟨a, h.1⟩, ⟨b, h.2⟩))))
  | .orG a b, h => .inl (.inr (.inr (.inr (⟨a, h.1⟩, ⟨b, h.2⟩))))
  | .notG a, h => .inl (.inr (.inl ⟨a, h⟩))
  | .modG m _ args, h =>
      .inr (⟨m - 2, by have := h.1; omega⟩, argsToCode args h.2.1 h.2.2)
  | .inpG i, _ => .inl (.inl i)

/-- **编码 → 解码 = 原门**（合法性只是语法裁剪，不改变门本身）。 -/
theorem toGate_toCode {n d M s : Nat} (g : Gate n d) (h : g.WellFormed M s) :
    (Gate.toCode M s g h).toGate (d := d) = g := by
  cases g with
  | inpG i => rfl
  | notG a => rfl
  | andG a b => rfl
  | orG a b => rfl
  | modG m hm args =>
      show Gate.modG (m - 2 + 2) _ (argsToCode args h.2.1 h.2.2).toList = Gate.modG m hm args
      rw [toList_argsToCode]
      simp only [Nat.sub_add_cancel hm]

/-- **解码 → 编码 = 原代码**。 -/
theorem toCode_toGate {n d M s : Nat} (c : WFGate n s M) :
    Gate.toCode M s (c.toGate (d := d)) (c.toGate_wf M s) = c := by
  rcases c with a | ⟨m, args⟩
  · rcases a with i | a' | p | p
    · rfl
    · exact congrArg (fun x => Sum.inl (Sum.inr (Sum.inl x))) (Fin.ext rfl)
    · exact congrArg (fun x => Sum.inl (Sum.inr (Sum.inr (Sum.inl x)))) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    · exact congrArg (fun x => Sum.inl (Sum.inr (Sum.inr (Sum.inr x)))) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
  · show Sum.inr (⟨m.val + 2 - 2, _⟩, argsToCode args.toList _ _) = Sum.inr (m, args)
    refine congrArg Sum.inr (Prod.ext ?_ ?_)
    · exact Fin.ext (by simp)
    · obtain ⟨hl, hm, he⟩ := argsToCode_toList args; exact he

/-! ## §3 有限性：`Fintype` 实例与**精确** `card` -/

/-- 码空间是一族有限类型（Fin / 积 / 和 / Option）。 -/
instance instFintypeWFGate (n s M : Nat) : Fintype (WFGate n s M) := inferInstance

/-- **码空间的门数**（精确）：`n + s + 2s² + M(1+s+s²)`。 -/
theorem card_WFGate (n s M : Nat) :
    Fintype.card (WFGate n s M) = n + s + 2 * (s * s) + M * (1 + s + s * s) := by
  simp only [WFGate, ArgsCode, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_option]
  ring

/-- **合法门 ≃ 门代码**（`WellFormed` 门恰好是这些有限多个）。 -/
def wfGateEquiv (n d M s : Nat) : WFGate n s M ≃ {g : Gate n d // g.WellFormed M s} where
  toFun c := ⟨c.toGate, c.toGate_wf M s⟩
  invFun g := Gate.toCode M s g.1 g.2
  left_inv c := toCode_toGate (M := M) (s := s) c
  right_inv g := Subtype.ext (toGate_toCode (M := M) (s := s) g.1 g.2)

/-- **`WellFormed` 门构成有限类型** —— 这是本文件第一个交付。 -/
instance instFintypeWellFormed (n d M s : Nat) : Fintype {g : Gate n d // g.WellFormed M s} :=
  Fintype.ofEquiv (WFGate n s M) (wfGateEquiv n d M s)

/-- **精确门数**：合法门的个数 = `n + s + 2s² + M(1+s+s²)`。 -/
theorem card_wfGate (n d M s : Nat) :
    Fintype.card {g : Gate n d // g.WellFormed M s} =
      n + s + 2 * (s * s) + M * (1 + s + s * s) := by
  rw [← Fintype.card_congr (wfGateEquiv n d M s), card_WFGate]

/-- 合法门数 ≤ `Kacc0 n s M`（与 M2k 同一把尺子）。 -/
theorem card_wfGate_le_Kacc0 (n d M s : Nat) :
    Fintype.card {g : Gate n d // g.WellFormed M s} ≤ Kacc0 n s M := by
  rw [card_wfGate]
  simp only [Kacc0]
  have h1 : 1 + s + s * s ≤ (n + s + 1) * (n + s + 1) := by nlinarith
  have h2 : n + s + 2 * (s * s) ≤ 5 * ((n + s + 1) * (n + s + 1)) := by nlinarith
  nlinarith [Nat.mul_le_mul_left M h1]

/-! ## §4 扁平电路与计数 `wf_circuit_count`

扁平电路 = 一条门序列（单层）。`Circuit` 的层划分只是「扁平序列 + 切分数据」，
切分额外 ≤ `2^s` 种，见 §5 的说明；M2k 的 `CircuitCodeAcc` 也是扁平的。 -/

/-- 扁平电路：按顺序累积的门序列。 -/
structure FlatCircuit (n d : Nat) where
  gates : List (Gate n d)

namespace FlatCircuit

/-- 求值：顺序 foldl（与 `ACC0Concrete.Circuit.foldLayers` 同约定）。 -/
def eval {n d : Nat} (c : FlatCircuit n d) (x : List Bool) : Bool :=
  (c.gates.foldl (fun vals g => vals ++ [Gate.eval x vals g]) []).getLastD false

/-- 规模 = 门数。 -/
def size {n d : Nat} (c : FlatCircuit n d) : Nat := c.gates.length

/-- 合法电路：`size ≤ s` 且每个门 `WellFormed M s`。 -/
def AllWF {n d : Nat} (M s : Nat) (c : FlatCircuit n d) : Prop :=
  c.gates.length ≤ s ∧ ∀ g ∈ c.gates, g.WellFormed M s

end FlatCircuit

/-- 填充门（`andG 0 0`，`0 < s` 时合法）。 -/
def padCode {n s M : Nat} (hs : 0 < s) : WFGate n s M :=
  .inl (.inr (.inr (.inl (⟨0, hs⟩, ⟨0, hs⟩))))

/-- 输出下标：`size = 0` 记 `n+s`（指向「空」），否则 `n + size - 1`（最后一个门值）。 -/
def outIdx (n s : Nat) (len : Nat) (hlen : len ≤ s) : Fin (n + s + 1) :=
  ⟨if len = 0 then n + s else n + len - 1, by split <;> omega⟩

/-- 合法电路 → 码：`s` 个门槽（不足用 `andG 0 0` 填）+ 输出下标（可反推 size）。 -/
def circuitCode {n d M s : Nat} (c : {c : FlatCircuit n d // c.AllWF M s}) :
    (Fin s → WFGate n s M) × Fin (n + s + 1) :=
  (fun k =>
      if hk : k.val < c.1.gates.length then
        Gate.toCode M s (c.1.gates[k.val]'hk) (c.2.2 _ (List.getElem_mem hk))
      else padCode (n := n) (M := M) (by have := k.isLt; omega),
   outIdx n s c.1.gates.length c.2.1)

/-- 编码是**单射**（输出下标反推 size，于是逐门可恢复）。 -/
theorem circuitCode_injective {n d M s : Nat} :
    Function.Injective (circuitCode (n := n) (d := d) (M := M) (s := s)) := by
  intro c c' h
  have hfun : (circuitCode c).1 = (circuitCode c').1 := congrArg Prod.fst h
  have houtv : (if c.1.gates.length = 0 then n + s else n + c.1.gates.length - 1)
      = (if c'.1.gates.length = 0 then n + s else n + c'.1.gates.length - 1) :=
    congrArg Fin.val (congrArg Prod.snd h)
  have hlen : c.1.gates.length = c'.1.gates.length := by
    have hc := c.2.1; have hc' := c'.2.1
    by_cases h0 : c.1.gates.length = 0
    · have h0' : c'.1.gates.length = 0 := by
        by_contra hne; rw [if_pos h0, if_neg hne] at houtv; omega
      omega
    · have hne' : c'.1.gates.length ≠ 0 := by
        intro h0'; rw [if_neg h0, if_pos h0'] at houtv; omega
      rw [if_neg h0, if_neg hne'] at houtv
      omega
  have hgates : c.1.gates = c'.1.gates := by
    apply List.ext_getElem hlen
    intro k hk hk'
    have hks : k < s := by have := c.2.1; omega
    have hpoint := congrFun hfun ⟨k, hks⟩
    simp only [circuitCode] at hpoint
    rw [dif_pos hk, dif_pos hk'] at hpoint
    have := congrArg (fun g => g.toGate (d := d)) hpoint
    simpa [toGate_toCode] using this
  obtain ⟨⟨lg⟩, hlg⟩ := c
  obtain ⟨⟨lg'⟩, hlg'⟩ := c'
  have hgg : lg = lg' := hgates
  exact Subtype.ext (congrArg FlatCircuit.mk hgg)

/-- **合法电路是有限类型**（单射拉回）。 -/
noncomputable instance instFintypeFlatWF (n d M s : Nat) : Fintype {c : FlatCircuit n d // c.AllWF M s} :=
  Fintype.ofInjective (circuitCode (n := n) (d := d) (M := M) (s := s))
    (circuitCode_injective (n := n) (d := d) (M := M) (s := s))

/-- **`wf_circuit_count`**：`size ≤ s` 的合法扁平电路数 ≤ `Kacc0^s·(n+s+1)`。
    与 M2k 的 `card_codes_acc` 完全同形 —— 这就是「合法电路也数得清」的交付。 -/
theorem wf_circuit_count (n d M s : Nat) :
    Fintype.card {c : FlatCircuit n d // c.AllWF M s} ≤
      Kacc0 n s M ^ s * (n + s + 1) := by
  have h1 : Fintype.card {c : FlatCircuit n d // c.AllWF M s}
      ≤ Fintype.card ((Fin s → WFGate n s M) × Fin (n + s + 1)) :=
    Fintype.card_le_of_injective _ (circuitCode_injective (n := n) (d := d) (M := M) (s := s))
  have h2 : Fintype.card ((Fin s → WFGate n s M) × Fin (n + s + 1))
      = Fintype.card (WFGate n s M) ^ s * (n + s + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have h3 : Fintype.card (WFGate n s M) ≤ Kacc0 n s M := by
    rw [card_WFGate]
    have h := card_wfGate_le_Kacc0 n d M s
    rwa [card_wfGate] at h
  calc Fintype.card {c : FlatCircuit n d // c.AllWF M s}
      ≤ Fintype.card ((Fin s → WFGate n s M) × Fin (n + s + 1)) := h1
    _ = Fintype.card (WFGate n s M) ^ s * (n + s + 1) := h2
    _ ≤ Kacc0 n s M ^ s * (n + s + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3 s)

/-! ## §5 `eval_wf`：裁剪不改变语义（只裁语法） -/

/-- **合法性不改变 `eval`**：把合法门编码再解码回来就是原门，
    所以 `Gate.eval` 在裁剪前后的值逐字相同 —— `WellFormed` 只删语法，不动语义。 -/
theorem eval_wf {n d M s : Nat} (g : Gate n d) (h : g.WellFormed M s) (x vals : List Bool) :
    Gate.eval x vals ((Gate.toCode M s g h).toGate (d := d)) = Gate.eval x vals g := by
  rw [toGate_toCode]

/-! ## §6 边界：单调性与「m ≤ M」的读法 -/

/-- 模数上界放宽：`M` 增大，合法类只增不减（所以 `m ≤ M` 一律可用 `m ≤ M+1` 的计数）。 -/
theorem wf_mono_M {n d : Nat} (M s : Nat) (g : Gate n d) :
    g.WellFormed M s → g.WellFormed (M + 1) s := by
  cases g with
  | inpG _ => exact id
  | notG _ => exact id
  | andG _ _ => exact id
  | orG _ _ => exact id
  | modG m hm args =>
      intro h
      simp only [Gate.WellFormed] at h ⊢
      exact ⟨by omega, h.2.1, h.2.2⟩

/-! ## §7 数字自检（`#eval`） -/

-- 合法门数 `n=2, s=2, M=2`：2+2+2·4+2·(1+2+4) = 26；对比 `Kacc0 2 2 2 = 7·25 = 175`
#eval (2 : Nat) + 2 + 2 * (2 * 2) + 2 * (1 + 2 + 2 * 2)
#eval Kacc0 2 2 2
end ACC0WellFormed
end PvsNP
