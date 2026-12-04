/-
  PvsNP/FanInTradeoff.lean — M2t：扇入的代价（门数 ↔ 扇入 的定量对照）

  `ACC0Concrete.Gate` 的 `andG`/`orG` 是二元（扇入固定 2），只有 `modG` 带 `args`。
  这里把**扇入变成一等参数**，给出「同样算 `andN 3`，扇入不同、门数不同」的对照表。

  主结果（全部机器检查，零 sorry / 零 admit / 零新增 axiom）：
  1. `FGate n` 扇入参数化的门；`FGate.fanIn` / `fanInOK F g := g.fanIn ≤ F`。
  2. `FanInCircuit n d F`：每门扇入 ≤ F、门数 ≤ d；`size`（只数计算门，输入免费，
     与 `ACC0Concrete.size` 数 `inpG` 的口径不同）/ `eval`。
  3. `andN_gate`（上界，1 门，所有 n）：单门 `andG [0,…,n-1]`，前提扇入 ≥ n。
  4. `and3_not_one_gate_fanin2`（下界，n = 3）：扇入 ≤ 2 的任何单门算不出 `andN 3`。
     走依赖集而非枚举：`deps` 基数 ≤ 2 而 `{0,1,2}` 有 3 个下标 ⇒ 有 j<3 不在 deps；
     翻第 j 位不改门值却改 `andN 3`。五类门全覆盖（含任意模数 m 的 `modG`）。
  5. `and3_needs_two_at_fanin2`（`size = 1` 失败）+ `and3_two_gates_fanin2`（2 门可行）
     ⇒ 下界紧；`fanin_tradeoff_table` 一条定理串起三件。§6 给旧门集翻译与求值一致性。

  边界：下界只对 n = 3 断言，**不外推到一般 n**；上界 `andN_gate` 对所有 n 成立。
-/

import Mathlib.Tactic
import PvsNP.BitsOfN
import PvsNP.ACC0Concrete

set_option autoImplicit false
set_option linter.unusedVariables false

open PvsNP.BitsOfN (bitsOf)

namespace PvsNP
namespace FanInTradeoff

/-! ## §1 扇入参数化的门 -/

/-- 扇入参数化的门：`andG/orG/modG` 的操作数是任意长下标表 `args`，
    `notG` 扇入 1，`inpG` 扇入 0。下标指向值表位置，值表初值 = 输入串。 -/
inductive FGate (n : Nat) : Type
  | andG (args : List Nat)
  | orG (args : List Nat)
  | notG (a : Nat)
  | modG (m : Nat) (hm : 2 ≤ m) (args : List Nat)
  | inpG (i : Fin n)

namespace FGate
/-- 门要求的扇入（操作数个数）。 -/
def fanIn {n : Nat} (g : FGate n) : Nat :=
  match g with
  | andG args => args.length
  | orG args => args.length
  | notG _ => 1
  | modG _ _ args => args.length
  | inpG _ => 0
/-- 门真正读到的下标集合（`inpG` 读输入位 `i`）。 -/
def deps {n : Nat} (g : FGate n) : Finset Nat :=
  match g with
  | andG args => args.toFinset
  | orG args => args.toFinset
  | notG a => {a}
  | modG _ _ args => args.toFinset
  | inpG i => {i.val}
/-- 越界安全的读取。 -/
def bit (vals : List Bool) (k : Nat) : Bool := vals.getD k false
/-- 单门求值：`x` 是输入串，`vals` 是值表（下标 = 位置）。 -/
def eval {n : Nat} (x vals : List Bool) (g : FGate n) : Bool :=
  match g with
  | andG args => args.all (fun i => bit vals i)
  | orG args => args.any (fun i => bit vals i)
  | notG a => !bit vals a
  | modG m _ args =>
      decide ((args.map (fun i => if bit vals i then 1 else 0)).sum % m = 0)
  | inpG i => x.getD i.val false

end FGate

/-- 扇入约束：门 `g` 的操作数个数 ≤ `F`。 -/
def fanInOK {n : Nat} (F : Nat) (g : FGate n) : Prop := g.fanIn ≤ F

/-! ## §2 电路：所有门满足扇入预算 -/

/-- `n` 输入、门数 ≤ `d`、每门扇入 ≤ `F` 的电路（顺序门表，值表初值 = 输入）。 -/
structure FanInCircuit (n d F : Nat) where
  gates : List (FGate n)
  fanIn_ok : ∀ g ∈ gates, fanInOK F g
  depth_ok : gates.length ≤ d

namespace FanInCircuit
/-- 门数（输入不计）。 -/
def size {n d F : Nat} (c : FanInCircuit n d F) : Nat := c.gates.length

/-- 逐门累积值表。 -/
def vals {n d F : Nat} (c : FanInCircuit n d F) (x : List Bool) : List Bool :=
  c.gates.foldl (fun acc g => acc ++ [FGate.eval x acc g]) x

/-- 电路求值：最后一个计算门；空电路为 `false`。 -/
def eval {n d F : Nat} (c : FanInCircuit n d F) (x : List Bool) : Bool :=
  match c.gates with
  | [] => false
  | _ => (c.vals x).getLastD false

end FanInCircuit

/-- `n` 个输入的全 1 合取（读 `x.getD`，越界为假）。 -/
def andN (n : Nat) (x : List Bool) : Bool :=
  (List.range n).all (fun i => x.getD i false)

/-! ## §3 小工具 -/

lemma getD_false_of_len {l : List Bool} {k : Nat} (h : l.length ≤ k) :
    l.getD k false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
lemma all_eq_of_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.all_cons, List.all_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

lemma any_eq_of_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.any_cons, List.any_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- 长度 3 的输入串都是 `[a,b,c]` 形。 -/
lemma length3_cases {x : List Bool} (h : x.length = 3) : ∃ a b c, x = [a, b, c] := by
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    first | exact ⟨a, b, c, rfl⟩ | simp_all

/-! ## §4 依赖集：门值只取决于 `deps` 上的输入 -/

/-- 两个输入串在 `g.deps` 上一致 ⇒ 门值一致（两边的 `vals` 都取各自 `x`）。 -/
lemma eval_of_deps {n : Nat} (g : FGate n) {x₁ x₂ : List Bool}
    (h : ∀ k ∈ g.deps, x₁.getD k false = x₂.getD k false) :
    g.eval x₁ x₁ = g.eval x₂ x₂ := by
  cases g with
  | andG args =>
      exact all_eq_of_mem (fun a ha => h a (by simp [FGate.deps, ha]))
  | orG args =>
      exact any_eq_of_mem (fun a ha => h a (by simp [FGate.deps, ha]))
  | notG a =>
      simp only [FGate.eval, FGate.bit]
      rw [h a (by simp [FGate.deps])]
  | modG m hm args =>
      simp only [FGate.eval]
      have hpt : ∀ a ∈ args, (if FGate.bit x₁ a then 1 else 0)
          = (if FGate.bit x₂ a then 1 else 0) := by
        intro a ha
        have h' : x₁.getD a false = x₂.getD a false := h a (by simp [FGate.deps, ha])
        simp only [List.getD_eq_getElem?_getD] at h'
        cases hb : x₁[a]?.getD false
        · have hb2 : x₂[a]?.getD false = false := by rw [← h', hb]
          simp [FGate.bit, hb, hb2]
        · have hb2 : x₂[a]?.getD false = true := by rw [← h', hb]
          simp [FGate.bit, hb, hb2]
      have hsum : (args.map (fun i => if FGate.bit x₁ i then 1 else 0)).sum
          = (args.map (fun i => if FGate.bit x₂ i then 1 else 0)).sum := by
        rw [List.map_congr_left hpt]
      exact Bool.decide_congr (by rw [hsum])
  | inpG i =>
      exact h i.val (by simp [FGate.deps])

/-- 扇入 ≤ 2 的门，依赖集基数 ≤ 2（`inpG`/`notG` 只读 1 位）。 -/
lemma deps_card_le_two {n : Nat} {g : FGate n} (hg : g.fanIn ≤ 2) : g.deps.card ≤ 2 := by
  have key : ∀ args : List Nat, args.length ≤ 2 → args.toFinset.card ≤ 2 :=
    fun args _ => by have := List.toFinset_card_le (l := args); omega
  cases g with
  | andG args => simpa [FGate.deps, FGate.fanIn] using key args hg
  | orG args => simpa [FGate.deps, FGate.fanIn] using key args hg
  | notG a => simp [FGate.deps]
  | modG m hm args => simpa [FGate.deps, FGate.fanIn] using key args hg
  | inpG i => simp [FGate.deps]

/-- 扇入 ≤ 2 ⇒ 存在一个下标 `j < 3` 不被该门读到。 -/
lemma exists_notin_deps {n : Nat} {g : FGate n} (hg : g.fanIn ≤ 2) :
    ∃ j, j < 3 ∧ j ∉ g.deps := by
  have hcard := deps_card_le_two hg
  have hsub : ¬ (Finset.range 3) ⊆ g.deps := by
    intro hs
    have h3 := Finset.card_le_card hs
    rw [Finset.card_range] at h3
    omega
  obtain ⟨j, hj, hjd⟩ := Finset.not_subset.mp hsub
  exact ⟨j, Finset.mem_range.mp hj, hjd⟩

/-! ## §5 权衡：n = 3 上「扇入 2 要 2 门、扇入 3 只要 1 门」 -/

/-- 把第 `j` 位翻成假（其余位读成真）的输入串的第 `k` 位。 -/
def flipAt (j k : Nat) : Bool := decide (k ≠ j)

/-- **下界（门级）**：扇入 ≤ 2 的单门算不出 `andN 3`。
    五类门一次覆盖（`modG` 的 m 任意，不枚举）。 -/
theorem and3_not_one_gate_fanin2 (g : FGate 3) (hg : fanInOK 2 g) :
    ∃ x : List Bool, g.eval x x ≠ andN 3 x := by
  obtain ⟨j, hj3, hjd⟩ := exists_notin_deps hg
  have hagree : ∀ k ∈ g.deps, ([true, true, true] : List Bool).getD k false
      = ([flipAt j 0, flipAt j 1, flipAt j 2] : List Bool).getD k false := by
    intro k hk
    have hkj : k ≠ j := fun h => hjd (h ▸ hk)
    by_cases h3 : k < 3
    · interval_cases k <;> simp [flipAt, hkj]
    · rw [getD_false_of_len (by simpa using Nat.le_of_not_lt h3),
          getD_false_of_len (by simp; omega)]
  have hAN : andN 3 [flipAt j 0, flipAt j 1, flipAt j 2] = false := by
    interval_cases j <;> decide
  cases hb : g.eval [flipAt j 0, flipAt j 1, flipAt j 2]
      [flipAt j 0, flipAt j 1, flipAt j 2]
  · exact ⟨_, by rw [eval_of_deps g hagree, hb]; decide⟩
  · exact ⟨_, by rw [hb, hAN]; decide⟩

/-- **下界（电路级）**：`FanInCircuit 3 1 2` 且 `size = 1` ⇒ 算不出 `andN 3`。 -/
theorem and3_needs_two_at_fanin2 (c : FanInCircuit 3 1 2) (hsize : c.size = 1) :
    ∃ x : List Bool, c.eval x ≠ andN 3 x := by
  obtain ⟨g, hc⟩ : ∃ g : FGate 3, c.gates = [g] := by
    rcases hl : c.gates with _ | ⟨g, tl⟩
    · simp [FanInCircuit.size, hl] at hsize
    · rcases tl with _ | ⟨g2, rest⟩
      · exact ⟨_, rfl⟩
      · simp [FanInCircuit.size, hl] at hsize
  obtain ⟨x, hx⟩ := and3_not_one_gate_fanin2 g (c.fanIn_ok g (by rw [hc]; simp))
  exact ⟨x, by simpa [FanInCircuit.eval, FanInCircuit.vals, hc] using hx⟩

/-- **上界（1 门，所有 n）**：单门 `andG [0,…,n-1]`，扇入预算 n。 -/
def andNOneGate (n : Nat) : FanInCircuit n 1 n where
  gates := [FGate.andG ((List.finRange n).map (fun i => i.val))]
  fanIn_ok := fun g hg => by
    simp only [List.mem_singleton] at hg
    subst hg
    simp [fanInOK, FGate.fanIn]
  depth_ok := by simp

/-- 单门上界正确：求值恰是 `andN n`。 -/
theorem andN_gate (n : Nat) (x : List Bool) : (andNOneGate n).eval x = andN n x := by
  simp [andNOneGate, FanInCircuit.eval, FanInCircuit.vals, FGate.eval, FGate.bit, andN]

/-- **上界（2 门，扇入 2）**：`and(and(x0,x1), x2)`。 -/
def and3TwoGates : FanInCircuit 3 2 2 where
  gates := [FGate.andG [0, 1], FGate.andG [3, 2]]
  fanIn_ok := fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [fanInOK, FGate.fanIn]
  depth_ok := by simp

/-- 两门上界正确：长度 3 的输入上恰算 `andN 3`。 -/
theorem and3_two_gates_fanin2 (x : List Bool) (hx : x.length = 3) :
    and3TwoGates.eval x = andN 3 x := by
  obtain ⟨a, b, c, rfl⟩ := length3_cases hx
  cases a <;> cases b <;> cases c <;> decide

/-- **权衡表**：扇入 3 ⇒ 1 门够；扇入 2 的 1 门必失败；扇入 2 ⇒ 2 门够（下界紧）。 -/
theorem fanin_tradeoff_table :
    (∃ c : FanInCircuit 3 1 3, c.size = 1 ∧ ∀ x : List Bool, c.eval x = andN 3 x)
  ∧ (∀ c : FanInCircuit 3 1 2, c.size = 1 → ∃ x : List Bool, c.eval x ≠ andN 3 x)
  ∧ (∃ c : FanInCircuit 3 2 2, c.size = 2 ∧
        ∀ x : List Bool, x.length = 3 → c.eval x = andN 3 x) :=
  ⟨⟨andNOneGate 3, by simp [FanInCircuit.size, andNOneGate], andN_gate 3⟩,
   fun c hc => and3_needs_two_at_fanin2 c hc,
   ⟨and3TwoGates, by simp [FanInCircuit.size, and3TwoGates], and3_two_gates_fanin2⟩⟩

/-! ## §6 与 `ACC0Concrete.Gate` 的关系 -/

/-- 旧门集翻译进本语言（二元 `andG/orG` → 二元 `args`）。 -/
def ofACC {n d : Nat} : ACC0Concrete.Gate n d → FGate n
  | .andG a b => .andG [a, b]
  | .orG a b => .orG [a, b]
  | .notG a => .notG a
  | .modG m hm args => .modG m hm args
  | .inpG i => .inpG i

/-- 旧门集的扇入：和/或/非/输入门 ≤ 2；只有 `modG` 本来就无界（`args.length`）。 -/
theorem ofACC_fanIn {n d : Nat} (g : ACC0Concrete.Gate n d) :
    (ofACC g).fanIn ≤ 2 ∨ ∃ (m : Nat) (hm : 2 ≤ m) (args : List Nat), g = .modG m hm args := by
  cases g with
  | andG a b => exact Or.inl (by simp [ofACC, FGate.fanIn])
  | orG a b => exact Or.inl (by simp [ofACC, FGate.fanIn])
  | notG a => exact Or.inl (by simp [ofACC, FGate.fanIn])
  | modG m hm args => exact Or.inr ⟨m, hm, args, rfl⟩
  | inpG i => exact Or.inl (by simp [ofACC, FGate.fanIn])

/-- 翻译保持求值逐点一致：本语言是旧门集的保守扩张。 -/
theorem ofACC_eval {n d : Nat} (g : ACC0Concrete.Gate n d) (x vals : List Bool) :
    (ofACC g).eval x vals = ACC0Concrete.Gate.eval x vals g := by
  cases g <;> simp [ofACC, FGate.eval, FGate.bit, ACC0Concrete.Gate.eval, ACC0Concrete.Gate.bit]

/-! ## §7 `#eval` 实测：三条电路真值表逐位对照 -/

-- `andN 3` 真值表（输入 `bitsOf 3 i`，LSB 在前）
#eval (List.finRange 8).map (fun i => andN 3 (bitsOf 3 i.val))
-- 扇入 3、1 门 vs 扇入 2、2 门
#eval (List.finRange 8).map (fun i => (andNOneGate 3).eval (bitsOf 3 i.val))
#eval (List.finRange 8).map (fun i => and3TwoGates.eval (bitsOf 3 i.val))
-- 逐位相同？规模？
#eval (List.finRange 8).all (fun i =>
  (andNOneGate 3).eval (bitsOf 3 i.val) == andN 3 (bitsOf 3 i.val))
#eval (List.finRange 8).all (fun i =>
  and3TwoGates.eval (bitsOf 3 i.val) == andN 3 (bitsOf 3 i.val))
#eval ((andNOneGate 3).size, and3TwoGates.size)

end FanInTradeoff
end PvsNP
