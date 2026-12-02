import PvsNP.StateBlock
import PvsNP.SeqTM

/-!
# L6d · 读块机 `readBlockTM`（Q 严格有限，值放状态）

交接卡：`CARD_L6d_读块机.md`。

把 `stateBlock k n` 的值**读进有限状态**：状态集 `Fin (2^k + 2)`，
`0 … 2^k-1` 载「已读位的值」，`2^k` = accept，`2^k+1` = reject。

## 读向与位序

`stateBlock k n = [b₀, b₁, …, b_{k-1}]`（低位在前）。机器读头从块的**末格**
`b_{k-1}` 起向左走，逐格做 Horner：`q ← 2q + b`，于是第 `i` 步后
`q = b_{k-1}·2^{i-1} + … + b_{k-i}`，走满 `k` 格恰得 `n`。

* 块的前一格必须是结构记号（本文件用 `markS`）：它是终止符；
* 块内出现 `st 2` / `data _` / 空白 ⇒ 立即 reject；
* 带子一字不改（只动读头），`k` 步后状态值 = `n`，`k+1` 步后进 accept。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ReadBlockTM

open PvsNP.TapeL5g PvsNP.StateBlock

/-! ## 1. 位值折叠（与 `Code.codeVal` 同向） -/

/-- 单枚记号的位值：只有 `st 0`/`st 1` 有意义，其余按 0（坏记号由机器拒绝）。 -/
def symBit : LSym → ℕ
  | LSym.st 0 => 0
  | LSym.st 1 => 1
  | _ => 0

/-- 从**尾部**往头部 Horner（与 `Code.codeVal` / `stateBlockVal` 同向）。 -/
def blkVal : List LSym → ℕ
  | [] => 0
  | s :: rest => blkVal rest * 2 + symBit s

/-- 从左往右的 Horner（机器读向）。 -/
def valList (l : List ℕ) : ℕ := l.foldl (fun q b => q * 2 + b) 0

/-- 带累加器的 Horner（机器第 `i` 步的状态值，递归形状定义得好用）。 -/
def walkVal (q : ℕ) : List ℕ → ℕ
  | [] => q
  | b :: t => walkVal (q * 2 + b) t

/-! ## 2. 数值层引理 -/

theorem valList_append_singleton (l : List ℕ) (c : ℕ) :
    valList (l ++ [c]) = valList l * 2 + c := by
  simp [valList, List.foldl_append]

theorem foldl_eq_walkVal (q : ℕ) :
    ∀ l : List ℕ, l.foldl (fun q b => q * 2 + b) q = walkVal q l
  | [] => rfl
  | b :: t => foldl_eq_walkVal (q * 2 + b) t

/-- `valList` 就是 `walkVal` 从 0 起跑。 -/
theorem walkVal_zero (l : List ℕ) : walkVal 0 l = valList l :=
  (foldl_eq_walkVal 0 l).symm

/-- 累加器单调（每步 `q ← 2q+b ≥ q`）。 -/
theorem le_walkVal (q : ℕ) : ∀ l : List ℕ, q ≤ walkVal q l
  | [] => le_rfl
  | b :: _ => le_trans (by omega) (le_walkVal (q * 2 + b) _)

/-- 反向 `valList` 就是 `blkVal`（位序对齐的核心）。 -/
theorem valList_reverse_map_symBit (l : List LSym) :
    valList ((l.map symBit).reverse) = blkVal l := by
  induction l with
  | nil => rfl
  | cons s t ih =>
      rw [List.map_cons, List.reverse_cons, valList_append_singleton, ih]
      rfl

/-- `st` 壳与 `data` 壳在 `{0,1}` 位上取值相同。 -/
theorem blkVal_map_st_eq_codeVal :
    ∀ (L : List ℕ), (∀ b ∈ L, b ≤ 1) →
      blkVal (L.map (fun b => LSym.st b)) = PvsNP.Code.codeVal (L.map (fun b => LSym.data b))
  | [], _ => rfl
  | b :: t, h => by
      have hb : b ≤ 1 := h b (by simp)
      have ht : ∀ x ∈ t, x ≤ 1 := fun x hx => h x (by simp [hx])
      have hb0 : symBit (LSym.st b) = b := by interval_cases b <;> rfl
      simp only [List.map_cons, blkVal, PvsNP.Code.codeVal, PvsNP.Code.symVal]
      rw [blkVal_map_st_eq_codeVal t ht, hb0]

/-- 状态块的值就是 `n % 2^k`（与 `Code.code` 位序一致）。 -/
theorem blkVal_stateBlock (k n : ℕ) : blkVal (stateBlock k n) = n % 2 ^ k := by
  have hbits : ∀ b ∈ (List.range k).map (fun i => n / 2 ^ i % 2), b ≤ 1 := by
    intro b hb
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hb
    subst hi
    have h2 : n / 2 ^ i % 2 < 2 := Nat.mod_lt (n / 2 ^ i) (by decide)
    omega
  have hstep : stateBlock k n =
      ((List.range k).map (fun i => n / 2 ^ i % 2)).map (fun b => LSym.st b) := by
    simp [stateBlock, List.map_map]
  have hcode : PvsNP.Code.code k n =
      ((List.range k).map (fun i => n / 2 ^ i % 2)).map (fun b => LSym.data b) := by
    simp [PvsNP.Code.code, List.map_map]
  rw [hstep, blkVal_map_st_eq_codeVal _ hbits, ← hcode, PvsNP.Code.code_eq_codeR]
  exact PvsNP.Code.codeVal_codeR k n

/-- 读序（块的反序）上的 `valList` 值。 -/
theorem valList_stateBlock_rev (k n : ℕ) :
    valList ((stateBlock k n).reverse.map symBit) = n % 2 ^ k := by
  rw [List.map_reverse, valList_reverse_map_symBit, blkVal_stateBlock]

end ReadBlockTM
end PvsNP
