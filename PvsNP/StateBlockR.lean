import PvsNP.ReadStateTM

/-!
# L6m · 状态块位序统一 `stateBlockR`（高位在前）

交接卡：`CARD_L6m_位序统一.md`。

`StateBlock.stateBlock` 是**低位在前**（与 `Code.code` 同序），而 L6h 的读状态机
用 Horner `q ← 2q + b` 正向读，必须**高位在前**，所以 `readState_run` 的前提写作
`(stateBlock k n).reverse`。本文件把「反序块」升格为正式定义，并把它的长度、
单射性、解码值、值域、以及与 `readState_run` 带子前提的对接一次性钉死。

命名注记：`StateBlock` 命名空间里已有一个同名递归函数
`StateBlock.stateBlockR`（**与 `stateBlock` 同位序**，低位在前，见
`stateBlock_eq_stateBlockR`）。本文件的新定义放在
`PvsNP.StateBlockR` 命名空间下，全名 `StateBlockR.stateBlockR`，二者不冲突；
本文件的 `stateBlockR` **专指反序版**（高位在前）。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace StateBlockR

open PvsNP.TapeL5g PvsNP.StateBlock
open PvsNP.TapeV2
open PvsNP.ReadStateTM

/-! ## 1. 定义 -/

/-- **高位在前的状态块**：`stateBlock k n` 的反序。 -/
def stateBlockR (k n : ℕ) : List LSym := (stateBlock k n).reverse

/-- 左折叠一步：`q ← 2q + b`；坏位或前态失败 ⇒ `none`。 -/
def rStep (acc : Option ℕ) (s : LSym) : Option ℕ :=
  match acc with
  | some q => (stVal s).map (fun b => q * 2 + b)
  | none => none

/-- **高位在前的解码**：从头往尾做 Horner。 -/
def stateBlockRVal (l : List LSym) : Option ℕ := l.foldl rStep (some 0)

/-! ## 2. 基本形状 -/

/-- 定义式（`rfl` 级）。 -/
theorem stateBlockR_eq_reverse (k n : ℕ) :
    stateBlockR k n = (stateBlock k n).reverse := rfl

/-- **`stateBlockR_length`**：块长恒为 `k`。 -/
theorem stateBlockR_length (k n : ℕ) : (stateBlockR k n).length = k := by
  simp [stateBlockR, stateBlock_length]

/-- **`stateBlockR_injective`**：界内单射（反序不改变相等性）。 -/
theorem stateBlockR_injective (k n m : ℕ) (hn : n < 2 ^ k) (hm : m < 2 ^ k)
    (h : stateBlockR k n = stateBlockR k m) : n = m :=
  stateBlock_injective k n m hn hm (List.reverse_injective h)

/-! ## 3. 折叠引理与解码值 -/

/-- 对 `st` 壳做左折叠 = 正向 Horner `walkVal`（要求每位 `≤ 1`）。 -/
theorem foldl_rStep_map_st (L : List ℕ) (h : ∀ b ∈ L, b ≤ 1) :
    ∀ q : ℕ, List.foldl rStep (some q) (L.map LSym.st) = some (walkVal q L) := by
  induction L with
  | nil => intro q; simp [walkVal]
  | cons b t ih =>
      intro q
      have hb : b ≤ 1 := h b (by simp)
      have ht : ∀ x ∈ t, x ≤ 1 := fun x hx => h x (by simp [hx])
      simp only [List.map_cons, List.foldl_cons, rStep,
        stVal_st_of_le_one hb, Option.map_some]
      exact ih ht (q * 2 + b)

/-- **`stateBlockR_val`**：界内解码复原。 -/
theorem stateBlockR_val (k n : ℕ) (hn : n < 2 ^ k) :
    stateBlockRVal (stateBlockR k n) = some n := by
  have hbits : ∀ b ∈ (blkV2Bits k n).reverse, b ≤ 1 := by
    intro b hb
    rw [List.mem_reverse] at hb
    exact blkV2Bits_le k n b hb
  have hmap : stateBlockR k n = ((blkV2Bits k n).reverse).map LSym.st := by
    rw [stateBlockR_eq_reverse, stateBlock_eq_blkV2Bits, ← List.map_reverse]
  rw [hmap, stateBlockRVal, foldl_rStep_map_st _ hbits 0,
    ← foldVal_eq_walkVal, foldVal_reverse_eq_blkNum, blkNum_blkV2Bits k n hn]

/-- **`stateBlockR_val_iff`（值域刻画）**：界内块解码恰为它自己，
故 `stateBlockR` 把 `[0, 2^k)` 一一映到可取到的值。 -/
theorem stateBlockR_val_iff (k n m : ℕ) (hm : m < 2 ^ k) :
    stateBlockRVal (stateBlockR k m) = some n ↔ n = m := by
  constructor
  · intro h
    rw [stateBlockR_val k m hm] at h
    exact (Option.some.inj h).symm
  · intro h
    rw [h]
    exact stateBlockR_val k m hm

/-! ## 4. 与 L6h `readState_run` 的带子对齐 -/

/-- 把 `st` 壳换成读状态机的位符号（其余记号换成空白，正常布局里不会出现）。 -/
def bitOf (s : LSym) : Option V2Sym :=
  match s with
  | LSym.st b => bitSym b
  | _ => none

/-- **位串同一**：`readState_run` 用的 ℕ 位串就是 `stateBlockR` 的逐位像。 -/
theorem stateBlockR_bits (k n : ℕ) :
    (blkV2Bits k n).reverse.map bitSym = (stateBlockR k n).map bitOf := by
  rw [stateBlockR_eq_reverse, stateBlock_eq_blkV2Bits, ← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro b _
  rfl

/-- **`readState_block_align`**：`readState_run` 前提里 `endCfg` 右侧那块
（`(blkV2Bits k n).reverse.map bitSym`）**就是** `stateBlockR k n` 的位像。

也就是说 L6h 已经在用高位在前的块，本定义只是给它正名。 -/
theorem readState_block_align (k n : ℕ) (tail : List (Option V2Sym)) :
    (some V2Sym.endCfg ::
        ((blkV2Bits k n).reverse.map bitSym ++ some V2Sym.endSt :: tail))
      = (some V2Sym.endCfg ::
        ((stateBlockR k n).map bitOf ++ some V2Sym.endSt :: tail)) := by
  rw [stateBlockR_bits]

/-! ## 5. 小测 -/

-- k = 3, n = 5 (位 101)：反序后仍是回文
example : stateBlockR 3 5 = [LSym.st 1, LSym.st 0, LSym.st 1] := by decide

-- k = 3, n = 6 (位 110)：反序非回文
example : stateBlockR 3 6 = [LSym.st 1, LSym.st 1, LSym.st 0] := by decide

example : stateBlockRVal (stateBlockR 3 5) = some 5 := by decide
example : stateBlockRVal (stateBlockR 3 6) = some 6 := by decide

-- 坏位（`data`）⇒ `none`
example : stateBlockRVal [LSym.st 1, LSym.data 1] = none := by decide
-- 超界位（`st 2`）⇒ `none`
example : stateBlockRVal [LSym.st 2, LSym.st 1] = none := by decide

/-! ## 6. 公理表 -/

#print axioms stateBlockR_eq_reverse
#print axioms stateBlockR_length
#print axioms stateBlockR_injective
#print axioms foldl_rStep_map_st
#print axioms stateBlockR_val
#print axioms stateBlockR_val_iff
#print axioms stateBlockR_bits
#print axioms readState_block_align

end StateBlockR
end PvsNP
