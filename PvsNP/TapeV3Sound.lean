import PvsNP.TapeV3

/-!
# L6p · V3 良形修补：`decodeV3` 的位格不收窄，`wfV3_iff_exists` 为假

交接卡：`CARD_L6p_V3良形.md`。`TapeV3.lean` 一律不改，全部结论写在本文。

## 结论一（反例，已坐实）

`V3Sym.b (x : ℕ)` 不限制 `x ≤ 1`，`readBits` 只在 `sep` 处数够 `k` 位就收，
**不查每位是否真是 0/1**。取 `k = 1`：

```
badTape = start · hd · b 2 · sep · endCfg · b 0 · sep · endSt
```

`decodeV3 1 badTape = some ⟨[], 2, [], 0⟩`（成功），但 `encodeV3 1 _` 的像里
每个 `b` 的参数都是 `n / 2^i % 2 ≤ 1`，永远不会出现 `.b 2`。
故 `badTape` 不是任何配置的编码 ⇒ 「解码成功 ⇔ 是某编码」**为假**。

## 结论二（修法）

`decodeV3S`：在 `decodeV3` 前加一道「干净性」闸门（所有 `b x` 必须 `x ≤ 1`），
编码的像干净（`allB_encodeV3`），故 `decodeV3S_encodeV3` 成立；
干净带子上与 `decodeV3` 逐字一致（`decodeV3S_eq_decodeV3`），且 `badTape` 被拒。

## 判据

零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

namespace PvsNP
namespace TapeV3

open PvsNP.SimStepExact
open PvsNP.TapeL5g
open PvsNP.StateBlock (stateBlock stateBlock_length stateBlock_eq_map_code)

set_option autoImplicit false

/-! ## 1. 「干净」判定：每个位格的载荷必须 ≤ 1 -/

/-- 干净性（`Bool` 版）：所有 `b x` 都满足 `x ≤ 1`；结构符号无载荷，恒干净。 -/
def allB : List V3Sym → Bool
  | [] => true
  | V3Sym.b x :: t => decide (x ≤ 1) && allB t
  | _ :: t => allB t

theorem allB_append (a b : List V3Sym) : allB (a ++ b) = (allB a && allB b) := by
  induction a with
  | nil => simp [allB]
  | cons s t ih =>
      cases s with
      | b x => simp [allB, ih, Bool.and_assoc]
      | sep => simp [allB, ih]
      | hd => simp [allB, ih]
      | start => simp [allB, ih]
      | endCfg => simp [allB, ih]
      | endSt => simp [allB, ih]

/-- 干净表里不可能混进 `b x`（`x ≥ 2`）。 -/
theorem allB_bad_mem (x : ℕ) (hx : ¬ x ≤ 1) :
    ∀ l : List V3Sym, V3Sym.b x ∈ l → allB l = false
  | [], h => by simp at h
  | s :: t, h => by
      rcases List.mem_cons.mp h with hs | h'
      · subst hs
        simp [allB, hx]
      · cases s with
        | b y => simp [allB, allB_bad_mem x hx t h']
        | sep => simp [allB, allB_bad_mem x hx t h']
        | hd => simp [allB, allB_bad_mem x hx t h']
        | start => simp [allB, allB_bad_mem x hx t h']
        | endCfg => simp [allB, allB_bad_mem x hx t h']
        | endSt => simp [allB, allB_bad_mem x hx t h']

/-! ## 2. 编码的像一律干净 -/

theorem mem_bits_lt_two (k n x : ℕ) (hx : x ∈ bits k n) : x < 2 := by
  simp only [bits, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact Nat.mod_lt _ (by norm_num)

theorem allB_map_b (bs : List ℕ) (h : ∀ x ∈ bs, x ≤ 1) :
    allB (bs.map V3Sym.b) = true := by
  induction bs with
  | nil => simp [allB]
  | cons x t ih =>
      have hx : x ≤ 1 := h x (by simp)
      have ht : ∀ y ∈ t, y ≤ 1 := fun y hy => h y (by simp [hy])
      simp [allB, hx, ih ht]

theorem allB_blk (k n : ℕ) : allB (blk k n) = true := by
  refine allB_map_b _ (fun x hx => ?_)
  exact Nat.lt_succ_iff.mp (mem_bits_lt_two k n x (by simpa [blk] using hx))

theorem allB_cell (k n : ℕ) : allB (cell k n) = true := by
  show allB (blk k n ++ [V3Sym.sep]) = true
  rw [allB_append, allB_blk]
  rfl

theorem allB_cells (k : ℕ) : ∀ vs : List ℕ, allB (cells k vs) = true
  | [] => by simp [cells, allB]
  | v :: vs => by
      rw [cells_cons, allB_append, allB_cell, allB_cells k vs]
      rfl

theorem allB_encodeV3 (k : ℕ) (c : XCfg) : allB (encodeV3 k c) = true := by
  obtain ⟨L, h, R, s⟩ := c
  rw [encodeV3_mk]
  simp only [allB, allB_append, allB_cells, allB_cell]
  rfl

/-! ## 3. 反例：`decodeV3` 接受 `.b 2`，但编码像里没有它 -/

/-- `k = 1` 的坏带子：头格位是 `.b 2`（不是位）。 -/
def badTape : List V3Sym :=
  [V3Sym.start, V3Sym.hd, V3Sym.b 2, V3Sym.sep, V3Sym.endCfg, V3Sym.b 0,
    V3Sym.sep, V3Sym.endSt]

/-- `decodeV3` 照样接受它：解出「左空、头符号 2、右空、状态 0」。 -/
theorem decodeV3_badTape : decodeV3 1 badTape = some ⟨[], 2, [], 0⟩ := by
  decide

/-- 任何 `encodeV3 1 _` 都不含 `.b 2`（编码每位是 `n / 2^i % 2 ≤ 1`）。 -/
theorem b_two_not_mem_encode (c : XCfg) : V3Sym.b 2 ∉ encodeV3 1 c := by
  intro hmem
  have hfalse := allB_bad_mem 2 (by norm_num) (encodeV3 1 c) hmem
  have htrue := allB_encodeV3 1 c
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

/-- **核心反例**：`wfV3_iff_exists` 型命题为假。 -/
theorem wfV3_not_iff_exists :
    ∃ (k : ℕ) (l : List V3Sym), (decodeV3 k l).isSome = true ∧
      ∀ c' : XCfg, encodeV3 k c' ≠ l := by
  refine ⟨1, badTape, ?_, ?_⟩
  · rw [decodeV3_badTape]; rfl
  · intro c' h
    have hmem : V3Sym.b 2 ∈ encodeV3 1 c' := by rw [h]; simp [badTape]
    exact b_two_not_mem_encode c' hmem

/-- 同一件事的否定式表述：不存在「解码成功 ⇔ 是某编码」的良形定理。 -/
theorem wfV3_iff_exists_false :
    ¬ ∀ (k : ℕ) (l : List V3Sym),
      ((decodeV3 k l).isSome = true ↔ ∃ c : XCfg, encodeV3 k c = l) := by
  intro hiff
  obtain ⟨k, l, hdec, hno⟩ := wfV3_not_iff_exists
  obtain ⟨c, hc⟩ := (hiff k l).mp hdec
  exact hno c hc

/-! ## 4. 修法：`decodeV3S` —— 先过干净闸门再解码 -/

/-- 严格解码：带子必须先「干净」（所有位格载荷 ≤ 1），否则直接拒绝。
这样 `.b 2` 这类非位符号再也进不了解码器，与编码像对齐。 -/
def decodeV3S (k : ℕ) (l : List V3Sym) : Option XCfg :=
  if allB l then decodeV3 k l else none

/-- 严格版接受一切编码（编码像必干净）。 -/
theorem decodeV3S_encodeV3 (k : ℕ) (c : XCfg)
    (hb : ∀ v ∈ c.left ++ c.head :: c.right ++ [c.st], v < 2 ^ k) :
    decodeV3S k (encodeV3 k c) = some c := by
  unfold decodeV3S
  rw [allB_encodeV3 k c, decodeV3_encodeV3 k c hb]
  simp

/-- 干净带子上，严格版与原版逐字一致。 -/
theorem decodeV3S_eq_decodeV3 (k : ℕ) (l : List V3Sym) (h : allB l = true) :
    decodeV3S k l = decodeV3 k l := by
  unfold decodeV3S
  rw [h]
  simp

/-- 修复生效：`badTape` 被严格版判死。 -/
theorem decodeV3S_badTape : decodeV3S 1 badTape = none := by
  have h : allB badTape = false := rfl
  simp [decodeV3S, h]

/-- 一般拒收：带 `.b x`（`x ≥ 2`）的带子一律拒绝。 -/
theorem decodeV3S_rejects_nonbit (k x : ℕ) (l : List V3Sym)
    (hx : ¬ x ≤ 1) (hmem : V3Sym.b x ∈ l) : decodeV3S k l = none := by
  have h : allB l = false := allB_bad_mem x hx l hmem
  simp [decodeV3S, h]

end TapeV3
end PvsNP

/-! ## 5. 公理体检 -/

#print axioms PvsNP.TapeV3.allB_bad_mem
#print axioms PvsNP.TapeV3.allB_encodeV3
#print axioms PvsNP.TapeV3.decodeV3_badTape
#print axioms PvsNP.TapeV3.b_two_not_mem_encode
#print axioms PvsNP.TapeV3.wfV3_not_iff_exists
#print axioms PvsNP.TapeV3.wfV3_iff_exists_false
#print axioms PvsNP.TapeV3.decodeV3S_encodeV3
#print axioms PvsNP.TapeV3.decodeV3S_eq_decodeV3
#print axioms PvsNP.TapeV3.decodeV3S_rejects_nonbit
