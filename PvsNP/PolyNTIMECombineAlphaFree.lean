/-
# E33：拆掉 `CompatPair` 的字母表限制 —— 任意两台机器的并

E30（`PvsNP/PolyNTIMECombineGeneral.lean`）把 `MachineOrCombine` 参数化到
**任意两台共享字母表**的机器：核心模拟引理 `run_combine` 说「先分派一步，
此后两支各自逐字模拟」。它的降级项 1 明确登记：`CompatPair` 要求两台机的
`nΓ`、`blank`、`inp` 一致，**字母表不同就没法并**，所以没有 E25 字面上的
全称 `MachineOrCombine`。

本文件把这条限制拆掉：对**任意两台机器**（`nΓ` 可以不同、`inp` 可以不同、
`blank` 可以不同）构造合并机 `combineA`。

## 构造

1. **联合字母表**（`nGu = nΓ₁ + nΓ₂ + 4`，符号类型 `Fin (nΓ∪+1)`）：

   | 下标 | 含义 |
   |---|---|
   | `0` | 两支共享的「空白占位符」`blank∪` |
   | `1 .. nΓ₁+1` | `M1` 的符号块（`ι₁ a = a+1`） |
   | `nΓ₁+2 .. nΓ₁+nΓ₂+2` | `M2` 的符号块（`ι₂ b = nΓ₁+b+2`） |
   | `nΓ₁+nΓ₂+3` | 专属输入位符号 `bit0` |
   | `nΓ₁+nΓ₂+4` | 专属输入位符号 `bit1` |

   两个嵌入 `ι₁`、`ι₂` 的像互不相交，且都不含 `0` —— 所以「本机符号」与
   「对方符号 / 共享空白」在联合字母表里是可区分的。注意 `M1.blank` /
   `M2.blank` 是**任意**符号（不必是 `0`）：下标 `0` 只是占位符，由
   `readEmb1 0 = M1.blank`、`readEmb2 0 = M2.blank` 分别解释。

2. **读符号翻译** `readEmb1 / readEmb2`：分支一读到 `M2` 的符号时读成
   `blank₁`；读到专属位符号 `bit b` 时译成 `M1.inp b`（这是「编码转换」
   的核心：输入位在联合带上以专属符号存储，各分支按自己的 `inp` 解释）；
   读到本机符号块时原样还原。分支二对称。这就是 E30 边界说明里要求的
   「编码转换相位」的**符号级**实现，把转换摊到每次读带上，不需要独立的
   扫描相位。

   * `readEmb1 (ι₁ a) = a`（`readEmb1_iota1`）
   * `readEmb2 (ι₂ b) = b`（`readEmb2_iota2`）
   * `readEmb1 (bit b) = M1.inp b`，`readEmb2 (bit b) = M2.inp b`
   * `readEmb1 blank∪ = M1.blank`，`readEmb2 blank∪ = M2.blank`

3. **合并机** `combineA`：状态布局与 E30 相同（首态 `0` 一步非确定分派到
   `emb1 M1.start` / `emb2 M2.start`），字母表是联合字母表，`inp := bit`，
   `blank := blank∪`。

4. **逐分支模拟**：`proj1 / proj2` 把合并机格局投影回子机格局，
   `step_proj1 / step_proj2` 说单步交换，`run_proj1 / run_proj2` 说 `t` 步交换。
   主引理 **`run_combine_alpha_free`**：

       (run (combineA M1 M2) (t+1) (init … x)).map (tagCfg …)
         = (run M1 t (init M1 x)).map Sum.inl ++ (run M2 t (init M2 x)).map Sum.inr

   即「一步分派之后，两支分别、带重数地等于两台子机各自的运行」。

   **为什么要 `tagCfg` 而不是字面的 `map mapCfg1'`**：两条分支共用同一条
   初始带，而分支一需要带子是 `ι₁`-编码、分支二需要 `ι₂`-编码；同一串
   `x` 不可能同时满足两者（除非 `ι₁ = ι₂`，即 E30 的 `CompatPair`）。
   所以字面等式对任意 `x` 不成立；`tagCfg` 按状态把合并机格局送到
   `proj1`/`proj2`，给出的正是「逐分支正确」的精确内容，且足够推出
   总性与接受性。§7 有精确说明。

5. **总性 / 接受性**：`combineA_total_poly` / `combineA_accepts_poly`，时间界
   `(c₁+c₂+1)(n+1)^(max k₁ k₂)` —— 与 E30 完全相同的多项式形状（联合字母表
   不增加时间，只增加状态/字母表大小这一常数）。

6. **收口**：`machineOrCombine_alpha_free`（E25 字段结构，**无 `CompatPair`
   前提**）；`union_mem_PolyNTIME_alpha_free`（任意两语言的并属于 `PolyNTIME`，
   只要两台机各自在自己的界内总停机）。

7. **反退化**：`A1`（`nΓ = 1`）与 `A2`（`nΓ = 3`）两台**字母表确实不同**的
   具体机器，证 `a1a2_not_compat`（`CompatPair` 不可能存在）、
   `ca_accepts_nil` / `ca_accepts_true` / `ca_rejects_false`。

## 边界（必读）

* **总停机前提仍在**（与 E30 相同，不是本次引入的）。E25 的
  `MachineOrCombine` 定义里没有「子机在给定界内全停机」这一条；但对非总
  停机机器，该等价式一般不成立：子机可能在界外接受，而合并机的界更大。
  E25 的实际使用（`PolyNTIME_union_of_combine`）里两台机都来自 `PolyNTIME`，
  总性是现成的。本文件把总性写成**显式前提**，其余全部无条件。
* **字母表限制已拆**：本文件的 `combineA` 对任意 `nΓ₁, nΓ₂`、任意
  `blank`、任意 `inp` 都有定义，且模拟/总性/接受性定理都不带兼容性前提。
  这是相对 E30 的实质进展。
* 不碰 `MachineAndCombine`（交）、不碰重编码。
* 零 `sorry` / `admit` / 新增 `axiom`；公理足迹见 §9。
-/

import PvsNP.PolyNTIMECombineGeneral
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PvsNP.PolyNTIMECombineAlphaFree

open PvsNP.NondetTMReal
open PvsNP.PolyNTIMESingle (PolyNTIME)

/-! ## 1. 联合字母表 -/

/-- 联合字母表大小：`nΓ₁ + nΓ₂ + 4`
（`+4` = 一个共享空白占位符 + 两个专属输入位符号 + 一个备用）。 -/
@[reducible] def nGu (M1 M2 : NondetTM) : Nat := M1.nΓ + M2.nΓ + 4

/-- `M1` 的符号嵌入：`a ↦ a+1`（跳过共享空白占位符 `0`）。 -/
def iota1 (M1 M2 : NondetTM) (a : Fin (M1.nΓ + 1)) : Fin (nGu M1 M2 + 1) :=
  ⟨(a : Nat) + 1, by have := a.isLt; simp [nGu]; omega⟩

/-- `M2` 的符号嵌入：`b ↦ nΓ₁+b+2`（在 `M1` 块之后）。 -/
def iota2 (M1 M2 : NondetTM) (b : Fin (M2.nΓ + 1)) : Fin (nGu M1 M2 + 1) :=
  ⟨M1.nΓ + (b : Nat) + 2, by have := b.isLt; simp [nGu]; omega⟩

/-- 专属输入位符号：`false ↦ bit0`。 -/
def bit0 (M1 M2 : NondetTM) : Fin (nGu M1 M2 + 1) :=
  ⟨M1.nΓ + M2.nΓ + 3, by simp [nGu]⟩

/-- 专属输入位符号：`true ↦ bit1`。 -/
def bit1 (M1 M2 : NondetTM) : Fin (nGu M1 M2 + 1) :=
  ⟨M1.nΓ + M2.nΓ + 4, by simp [nGu]⟩

/-- 分支一读带：占位符 `0` 读成 `M1.blank`；`M1` 块原样还原；
`bit b` 译成 `M1.inp b`；其余（`M2` 块）读成 `M1.blank`。 -/
def readEmb1 (M1 M2 : NondetTM) (a : Fin (nGu M1 M2 + 1)) : Fin (M1.nΓ + 1) :=
  if (a : Nat) = 0 then M1.blank
  else if h1 : (a : Nat) ≤ M1.nΓ + 1 then ⟨(a : Nat) - 1, by omega⟩
  else if (a : Nat) = M1.nΓ + M2.nΓ + 3 then M1.inp false
  else if (a : Nat) = M1.nΓ + M2.nΓ + 4 then M1.inp true
  else M1.blank

/-- 分支二读带：占位符 `0` 读成 `M2.blank`；`M1` 块读成 `M2.blank`；
`M2` 块原样还原；`bit b` 译成 `M2.inp b`。 -/
def readEmb2 (M1 M2 : NondetTM) (a : Fin (nGu M1 M2 + 1)) : Fin (M2.nΓ + 1) :=
  if (a : Nat) = 0 then M2.blank
  else if (a : Nat) ≤ M1.nΓ + 1 then M2.blank
  else if h2 : (a : Nat) ≤ M1.nΓ + M2.nΓ + 2 then
    ⟨(a : Nat) - (M1.nΓ + 2), by omega⟩
  else if (a : Nat) = M1.nΓ + M2.nΓ + 3 then M2.inp false
  else M2.inp true

/-! ### 1.1 读符号的一般接口 -/

theorem readEmb1_of_zero (M1 M2 : NondetTM) :
    readEmb1 M1 M2 (0 : Fin (nGu M1 M2 + 1)) = M1.blank := by
  simp [readEmb1]

theorem readEmb2_of_zero (M1 M2 : NondetTM) :
    readEmb2 M1 M2 (0 : Fin (nGu M1 M2 + 1)) = M2.blank := by
  simp [readEmb2]

theorem readEmb1_of_block (M1 M2 : NondetTM) (a : Fin (nGu M1 M2 + 1))
    (h0 : (a : Nat) ≠ 0) (h1 : (a : Nat) ≤ M1.nΓ + 1) :
    readEmb1 M1 M2 a = ⟨(a : Nat) - 1, by omega⟩ := by
  simp only [readEmb1]
  rw [if_neg h0, dif_pos h1]

theorem readEmb2_of_m1block (M1 M2 : NondetTM) (a : Fin (nGu M1 M2 + 1))
    (h0 : (a : Nat) ≠ 0) (h1 : (a : Nat) ≤ M1.nΓ + 1) :
    readEmb2 M1 M2 a = M2.blank := by
  simp only [readEmb2]
  rw [if_neg h0, if_pos h1]

theorem readEmb2_of_block (M1 M2 : NondetTM) (a : Fin (nGu M1 M2 + 1))
    (h0 : (a : Nat) ≠ 0) (h1 : ¬ (a : Nat) ≤ M1.nΓ + 1)
    (h2 : (a : Nat) ≤ M1.nΓ + M2.nΓ + 2) :
    readEmb2 M1 M2 a = ⟨(a : Nat) - (M1.nΓ + 2), by omega⟩ := by
  simp only [readEmb2]
  rw [if_neg h0, if_neg h1, dif_pos h2]

/-! ### 1.2 读符号引理 -/

theorem readEmb1_iota1 (M1 M2 : NondetTM) (a : Fin (M1.nΓ + 1)) :
    readEmb1 M1 M2 (iota1 M1 M2 a) = a := by
  have h0 : ((iota1 M1 M2 a : Fin (nGu M1 M2 + 1)) : Nat) ≠ 0 := by
    show (a : Nat) + 1 ≠ 0
    omega
  have h1 : ((iota1 M1 M2 a : Fin (nGu M1 M2 + 1)) : Nat) ≤ M1.nΓ + 1 := by
    show (a : Nat) + 1 ≤ M1.nΓ + 1
    omega
  exact (readEmb1_of_block M1 M2 (iota1 M1 M2 a) h0 h1).trans (by
    apply Fin.ext
    simp [iota1])

theorem readEmb2_iota2 (M1 M2 : NondetTM) (b : Fin (M2.nΓ + 1)) :
    readEmb2 M1 M2 (iota2 M1 M2 b) = b := by
  have h0 : ((iota2 M1 M2 b : Fin (nGu M1 M2 + 1)) : Nat) ≠ 0 := by
    show M1.nΓ + (b : Nat) + 2 ≠ 0
    omega
  have h1 : ¬ ((iota2 M1 M2 b : Fin (nGu M1 M2 + 1)) : Nat) ≤ M1.nΓ + 1 := by
    show ¬ (M1.nΓ + (b : Nat) + 2 ≤ M1.nΓ + 1)
    omega
  have h2 : ((iota2 M1 M2 b : Fin (nGu M1 M2 + 1)) : Nat) ≤ M1.nΓ + M2.nΓ + 2 := by
    show M1.nΓ + (b : Nat) + 2 ≤ M1.nΓ + M2.nΓ + 2
    omega
  exact (readEmb2_of_block M1 M2 (iota2 M1 M2 b) h0 h1 h2).trans (by
    apply Fin.ext
    simp [iota2])

theorem readEmb1_bit0 (M1 M2 : NondetTM) :
    readEmb1 M1 M2 (bit0 M1 M2) = M1.inp false := by
  have h0 : ((bit0 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) ≠ 0 := by
    show M1.nΓ + M2.nΓ + 3 ≠ 0
    omega
  have h1 : ¬ ((bit0 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) ≤ M1.nΓ + 1 := by
    show ¬ (M1.nΓ + M2.nΓ + 3 ≤ M1.nΓ + 1)
    omega
  have h2 : ((bit0 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) = M1.nΓ + M2.nΓ + 3 := rfl
  simp only [readEmb1]
  rw [if_neg h0, dif_neg h1, if_pos h2]

theorem readEmb1_bit1 (M1 M2 : NondetTM) :
    readEmb1 M1 M2 (bit1 M1 M2) = M1.inp true := by
  have h0 : ((bit1 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) ≠ 0 := by
    show M1.nΓ + M2.nΓ + 4 ≠ 0
    omega
  have h1 : ¬ ((bit1 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) ≤ M1.nΓ + 1 := by
    show ¬ (M1.nΓ + M2.nΓ + 4 ≤ M1.nΓ + 1)
    omega
  have h2 : ¬ ((bit1 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) = M1.nΓ + M2.nΓ + 3 := by
    show ¬ (M1.nΓ + M2.nΓ + 4 = M1.nΓ + M2.nΓ + 3)
    omega
  have h3 : ((bit1 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) = M1.nΓ + M2.nΓ + 4 := rfl
  simp only [readEmb1]
  rw [if_neg h0, dif_neg h1, if_neg h2, if_pos h3]

theorem readEmb2_bit0 (M1 M2 : NondetTM) :
    readEmb2 M1 M2 (bit0 M1 M2) = M2.inp false := by
  have h0 : ((bit0 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) ≠ 0 := by
    show M1.nΓ + M2.nΓ + 3 ≠ 0
    omega
  have h1 : ¬ ((bit0 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) ≤ M1.nΓ + 1 := by
    show ¬ (M1.nΓ + M2.nΓ + 3 ≤ M1.nΓ + 1)
    omega
  have h2 : ¬ ((bit0 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) ≤ M1.nΓ + M2.nΓ + 2 := by
    show ¬ (M1.nΓ + M2.nΓ + 3 ≤ M1.nΓ + M2.nΓ + 2)
    omega
  have h3 : ((bit0 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) = M1.nΓ + M2.nΓ + 3 := rfl
  simp only [readEmb2]
  rw [if_neg h0, if_neg h1, dif_neg h2, if_pos h3]

theorem readEmb2_bit1 (M1 M2 : NondetTM) :
    readEmb2 M1 M2 (bit1 M1 M2) = M2.inp true := by
  have h0 : ((bit1 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) ≠ 0 := by
    show M1.nΓ + M2.nΓ + 4 ≠ 0
    omega
  have h1 : ¬ ((bit1 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) ≤ M1.nΓ + 1 := by
    show ¬ (M1.nΓ + M2.nΓ + 4 ≤ M1.nΓ + 1)
    omega
  have h2 : ¬ ((bit1 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) ≤ M1.nΓ + M2.nΓ + 2 := by
    show ¬ (M1.nΓ + M2.nΓ + 4 ≤ M1.nΓ + M2.nΓ + 2)
    omega
  have h3 : ¬ ((bit1 M1 M2 : Fin (nGu M1 M2 + 1)) : Nat) = M1.nΓ + M2.nΓ + 3 := by
    show ¬ (M1.nΓ + M2.nΓ + 4 = M1.nΓ + M2.nΓ + 3)
    omega
  simp only [readEmb2]
  rw [if_neg h0, if_neg h1, dif_neg h2, if_neg h3]

/-! ## 2. 状态布局与嵌入（与 E30 同构，但对任意两台机） -/

/-- 合并机 `nQ`：`1 + (nQ₁+1) + (nQ₂+1) - 1`。 -/
@[reducible] def cNQ (M1 M2 : NondetTM) : Nat := M1.nQ + M2.nQ + 2

def emb1 (M1 M2 : NondetTM) (i : Fin (M1.nQ + 1)) : Fin (cNQ M1 M2 + 1) :=
  ⟨1 + (i : Nat), by have := i.isLt; simp [cNQ]; omega⟩

def emb2 (M1 M2 : NondetTM) (j : Fin (M2.nQ + 1)) : Fin (cNQ M1 M2 + 1) :=
  ⟨M1.nQ + 2 + (j : Nat), by have := j.isLt; simp [cNQ]; omega⟩

def dec1 (M1 M2 : NondetTM) (q : Fin (cNQ M1 M2 + 1)) : Fin (M1.nQ + 1) :=
  ⟨min ((q : Nat) - 1) M1.nQ,
    by have := Nat.min_le_right ((q : Nat) - 1) M1.nQ; omega⟩

def dec2 (M1 M2 : NondetTM) (q : Fin (cNQ M1 M2 + 1)) : Fin (M2.nQ + 1) :=
  ⟨min ((q : Nat) - (M1.nQ + 2)) M2.nQ,
    by have := Nat.min_le_right ((q : Nat) - (M1.nQ + 2)) M2.nQ; omega⟩

theorem dec1_emb1 (M1 M2 : NondetTM) (i : Fin (M1.nQ + 1)) :
    dec1 M1 M2 (emb1 M1 M2 i) = i := by
  apply Fin.ext
  show min (1 + (i : Nat) - 1) M1.nQ = (i : Nat)
  rw [show 1 + (i : Nat) - 1 = (i : Nat) by omega,
    Nat.min_eq_left (by have := i.isLt; omega)]

theorem dec2_emb2 (M1 M2 : NondetTM) (j : Fin (M2.nQ + 1)) :
    dec2 M1 M2 (emb2 M1 M2 j) = j := by
  apply Fin.ext
  show min (M1.nQ + 2 + (j : Nat) - (M1.nQ + 2)) M2.nQ = (j : Nat)
  rw [show M1.nQ + 2 + (j : Nat) - (M1.nQ + 2) = (j : Nat) by omega,
    Nat.min_eq_left (by have := j.isLt; omega)]

theorem emb1_dec1 (M1 M2 : NondetTM) (q : Fin (cNQ M1 M2 + 1))
    (h0 : (q : Nat) ≠ 0) (h1 : (q : Nat) ≤ M1.nQ + 1) :
    emb1 M1 M2 (dec1 M1 M2 q) = q := by
  apply Fin.ext
  show 1 + min ((q : Nat) - 1) M1.nQ = (q : Nat)
  rw [Nat.min_eq_left (by omega)]
  omega

theorem emb2_dec2 (M1 M2 : NondetTM) (q : Fin (cNQ M1 M2 + 1))
    (h0 : M1.nQ + 1 < (q : Nat)) :
    emb2 M1 M2 (dec2 M1 M2 q) = q := by
  apply Fin.ext
  show M1.nQ + 2 + min ((q : Nat) - (M1.nQ + 2)) M2.nQ = (q : Nat)
  have hq : (q : Nat) ≤ M1.nQ + M2.nQ + 2 := by
    have := q.isLt; simp [cNQ] at this; omega
  rw [Nat.min_eq_left (by omega)]
  omega

/-! ## 3. 合并机 -/

/-- **合并机**：任意两台机器（字母表可不同）之并。首态一步非确定分派到两支；
`emb1` 区间复制 `M1` 的转移（读 `readEmb1 a`、写 `ι₁`），`emb2` 区间复制
`M2` 的转移（读 `readEmb2 a`、写 `ι₂`）。 -/
@[reducible] def combineA (M1 M2 : NondetTM) : NondetTM where
  nQ := cNQ M1 M2
  nΓ := nGu M1 M2
  start := ⟨0, by simp [cNQ]⟩
  blank := ⟨0, by simp [nGu]⟩
  inp := fun b => if b then bit1 M1 M2 else bit0 M1 M2
  stepN := fun q a =>
    if _h0 : (q : Nat) = 0 then
      [(emb1 M1 M2 M1.start, a, Dir.stay), (emb2 M1 M2 M2.start, a, Dir.stay)]
    else if _h1 : (q : Nat) ≤ M1.nQ + 1 then
      (M1.stepN (dec1 M1 M2 q) (readEmb1 M1 M2 a)).map
        (fun p => (emb1 M1 M2 p.1, iota1 M1 M2 p.2.1, p.2.2))
    else
      (M2.stepN (dec2 M1 M2 q) (readEmb2 M1 M2 a)).map
        (fun p => (emb2 M1 M2 p.1, iota2 M1 M2 p.2.1, p.2.2))

theorem combineA_blank (M1 M2 : NondetTM) :
    (combineA M1 M2).blank = (0 : Fin (nGu M1 M2 + 1)) := rfl

theorem combineA_inp_false (M1 M2 : NondetTM) :
    (combineA M1 M2).inp false = bit0 M1 M2 := rfl

theorem combineA_inp_true (M1 M2 : NondetTM) :
    (combineA M1 M2).inp true = bit1 M1 M2 := rfl

theorem readEmb1_blank (M1 M2 : NondetTM) :
    readEmb1 M1 M2 (combineA M1 M2).blank = M1.blank := by
  rw [combineA_blank]
  exact readEmb1_of_zero M1 M2

theorem readEmb2_blank (M1 M2 : NondetTM) :
    readEmb2 M1 M2 (combineA M1 M2).blank = M2.blank := by
  rw [combineA_blank]
  exact readEmb2_of_zero M1 M2

theorem stepN_combineA_zero (M1 M2 : NondetTM) (a : Fin (nGu M1 M2 + 1)) :
    (combineA M1 M2).stepN (0 : Fin (cNQ M1 M2 + 1)) a =
      [(emb1 M1 M2 M1.start, a, Dir.stay), (emb2 M1 M2 M2.start, a, Dir.stay)] := rfl

theorem stepN_combineA_emb1 (M1 M2 : NondetTM) (i : Fin (M1.nQ + 1))
    (a : Fin (nGu M1 M2 + 1)) :
    (combineA M1 M2).stepN (emb1 M1 M2 i) a =
      (M1.stepN i (readEmb1 M1 M2 a)).map
        (fun p => (emb1 M1 M2 p.1, iota1 M1 M2 p.2.1, p.2.2)) := by
  simp only [combineA]
  have hv : ((emb1 M1 M2 i : Fin (cNQ M1 M2 + 1)) : Nat) = 1 + (i : Nat) := rfl
  rw [hv]
  have h0 : ¬ (1 + (i : Nat) = 0) := by omega
  rw [dif_neg h0]
  have h1 : 1 + (i : Nat) ≤ M1.nQ + 1 := by have := i.isLt; omega
  rw [dif_pos h1, dec1_emb1]

theorem stepN_combineA_emb2 (M1 M2 : NondetTM) (j : Fin (M2.nQ + 1))
    (a : Fin (nGu M1 M2 + 1)) :
    (combineA M1 M2).stepN (emb2 M1 M2 j) a =
      (M2.stepN j (readEmb2 M1 M2 a)).map
        (fun p => (emb2 M1 M2 p.1, iota2 M1 M2 p.2.1, p.2.2)) := by
  simp only [combineA]
  have hv : ((emb2 M1 M2 j : Fin (cNQ M1 M2 + 1)) : Nat) = M1.nQ + 2 + (j : Nat) := rfl
  rw [hv]
  have h0 : ¬ (M1.nQ + 2 + (j : Nat) = 0) := by omega
  rw [dif_neg h0]
  have h1 : ¬ (M1.nQ + 2 + (j : Nat) ≤ M1.nQ + 1) := by omega
  rw [dif_neg h1, dec2_emb2]

/-! ## 4. 格局投影 -/

/-- 合并机格局投影到 `M1`：状态取 `dec1`，带子逐符号 `readEmb1`。 -/
def proj1 (M1 M2 : NondetTM) (c : C (combineA M1 M2)) : C M1 :=
  ⟨dec1 M1 M2 c.state, c.left.map (readEmb1 M1 M2), readEmb1 M1 M2 c.head,
    c.right.map (readEmb1 M1 M2)⟩

/-- 合并机格局投影到 `M2`。 -/
def proj2 (M1 M2 : NondetTM) (c : C (combineA M1 M2)) : C M2 :=
  ⟨dec2 M1 M2 c.state, c.left.map (readEmb2 M1 M2), readEmb2 M1 M2 c.head,
    c.right.map (readEmb2 M1 M2)⟩

theorem move_state (M : NondetTM) (s : Fin (M.nQ + 1))
    (l : List (Fin (M.nΓ + 1))) (a : Fin (M.nΓ + 1))
    (r : List (Fin (M.nΓ + 1))) (d : Dir) :
    (move M s l a r d).state = s := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

theorem proj1_move (M1 M2 : NondetTM) (s : Fin (cNQ M1 M2 + 1))
    (l : List (Fin (nGu M1 M2 + 1))) (a : Fin (nGu M1 M2 + 1))
    (r : List (Fin (nGu M1 M2 + 1))) (d : Dir) :
    proj1 M1 M2 (move (combineA M1 M2) s l a r d) =
      move M1 (dec1 M1 M2 s) (l.map (readEmb1 M1 M2)) (readEmb1 M1 M2 a)
        (r.map (readEmb1 M1 M2)) d := by
  cases d with
  | stay => rfl
  | left =>
      cases l with
      | nil =>
          show (⟨dec1 M1 M2 s, [], readEmb1 M1 M2 (combineA M1 M2).blank,
              readEmb1 M1 M2 a :: List.map (readEmb1 M1 M2) r⟩ : C M1) =
            ⟨dec1 M1 M2 s, [], M1.blank,
              readEmb1 M1 M2 a :: List.map (readEmb1 M1 M2) r⟩
          rw [readEmb1_blank]
      | cons b l' => rfl
  | right =>
      cases r with
      | nil =>
          show (⟨dec1 M1 M2 s, readEmb1 M1 M2 a :: List.map (readEmb1 M1 M2) l,
              readEmb1 M1 M2 (combineA M1 M2).blank, []⟩ : C M1) =
            ⟨dec1 M1 M2 s, readEmb1 M1 M2 a :: List.map (readEmb1 M1 M2) l,
              M1.blank, []⟩
          rw [readEmb1_blank]
      | cons b r' => rfl

theorem proj2_move (M1 M2 : NondetTM) (s : Fin (cNQ M1 M2 + 1))
    (l : List (Fin (nGu M1 M2 + 1))) (a : Fin (nGu M1 M2 + 1))
    (r : List (Fin (nGu M1 M2 + 1))) (d : Dir) :
    proj2 M1 M2 (move (combineA M1 M2) s l a r d) =
      move M2 (dec2 M1 M2 s) (l.map (readEmb2 M1 M2)) (readEmb2 M1 M2 a)
        (r.map (readEmb2 M1 M2)) d := by
  cases d with
  | stay => rfl
  | left =>
      cases l with
      | nil =>
          show (⟨dec2 M1 M2 s, [], readEmb2 M1 M2 (combineA M1 M2).blank,
              readEmb2 M1 M2 a :: List.map (readEmb2 M1 M2) r⟩ : C M2) =
            ⟨dec2 M1 M2 s, [], M2.blank,
              readEmb2 M1 M2 a :: List.map (readEmb2 M1 M2) r⟩
          rw [readEmb2_blank]
      | cons b l' => rfl
  | right =>
      cases r with
      | nil =>
          show (⟨dec2 M1 M2 s, readEmb2 M1 M2 a :: List.map (readEmb2 M1 M2) l,
              readEmb2 M1 M2 (combineA M1 M2).blank, []⟩ : C M2) =
            ⟨dec2 M1 M2 s, readEmb2 M1 M2 a :: List.map (readEmb2 M1 M2) l,
              M2.blank, []⟩
          rw [readEmb2_blank]
      | cons b r' => rfl

/-! ## 5. 单步交换 -/

theorem step_proj1 (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (h0 : (c.state : Nat) ≠ 0) (h1 : (c.state : Nat) ≤ M1.nQ + 1) :
    (step (combineA M1 M2) c).map (proj1 M1 M2) = step M1 (proj1 M1 M2 c) := by
  have hstepC : step (combineA M1 M2) c =
      (M1.stepN (dec1 M1 M2 c.state) (readEmb1 M1 M2 c.head)).map
        (fun p => move (combineA M1 M2) (emb1 M1 M2 p.1) c.left
          (iota1 M1 M2 p.2.1) c.right p.2.2) := by
    show ((combineA M1 M2).stepN c.state c.head).map
        (fun p => move (combineA M1 M2) p.1 c.left p.2.1 c.right p.2.2) = _
    simp only [combineA]
    rw [dif_neg h0, dif_pos h1, List.map_map]
    simp
  have hstep1 : step M1 (proj1 M1 M2 c) =
      (M1.stepN (dec1 M1 M2 c.state) (readEmb1 M1 M2 c.head)).map
        (fun p => move M1 p.1 (c.left.map (readEmb1 M1 M2))
          p.2.1 (c.right.map (readEmb1 M1 M2)) p.2.2) := rfl
  rw [hstepC, hstep1, List.map_map]
  apply List.map_congr_left
  intro p _
  show proj1 M1 M2 (move (combineA M1 M2) (emb1 M1 M2 p.1) c.left
      (iota1 M1 M2 p.2.1) c.right p.2.2) = _
  rw [proj1_move, dec1_emb1, readEmb1_iota1]

theorem step_proj2 (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (h0 : M1.nQ + 1 < (c.state : Nat)) :
    (step (combineA M1 M2) c).map (proj2 M1 M2) = step M2 (proj2 M1 M2 c) := by
  have hstepC : step (combineA M1 M2) c =
      (M2.stepN (dec2 M1 M2 c.state) (readEmb2 M1 M2 c.head)).map
        (fun p => move (combineA M1 M2) (emb2 M1 M2 p.1) c.left
          (iota2 M1 M2 p.2.1) c.right p.2.2) := by
    show ((combineA M1 M2).stepN c.state c.head).map
        (fun p => move (combineA M1 M2) p.1 c.left p.2.1 c.right p.2.2) = _
    simp only [combineA]
    rw [dif_neg (by omega), dif_neg (by omega), List.map_map]
    simp
  have hstep1 : step M2 (proj2 M1 M2 c) =
      (M2.stepN (dec2 M1 M2 c.state) (readEmb2 M1 M2 c.head)).map
        (fun p => move M2 p.1 (c.left.map (readEmb2 M1 M2))
          p.2.1 (c.right.map (readEmb2 M1 M2)) p.2.2) := rfl
  rw [hstepC, hstep1, List.map_map]
  apply List.map_congr_left
  intro p _
  show proj2 M1 M2 (move (combineA M1 M2) (emb2 M1 M2 p.1) c.left
      (iota2 M1 M2 p.2.1) c.right p.2.2) = _
  rw [proj2_move, dec2_emb2, readEmb2_iota2]

/-! ### 5.1 分支稳定性 -/

theorem stepN_combineA_at_branch1 (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (h0 : (c.state : Nat) ≠ 0) (h1 : (c.state : Nat) ≤ M1.nQ + 1) :
    (combineA M1 M2).stepN c.state c.head =
      (M1.stepN (dec1 M1 M2 c.state) (readEmb1 M1 M2 c.head)).map
        (fun q => (emb1 M1 M2 q.1, iota1 M1 M2 q.2.1, q.2.2)) := by
  simp only [combineA]
  rw [dif_neg h0, dif_pos h1]

theorem stepN_combineA_at_branch2 (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (h2 : M1.nQ + 1 < (c.state : Nat)) :
    (combineA M1 M2).stepN c.state c.head =
      (M2.stepN (dec2 M1 M2 c.state) (readEmb2 M1 M2 c.head)).map
        (fun q => (emb2 M1 M2 q.1, iota2 M1 M2 q.2.1, q.2.2)) := by
  simp only [combineA]
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem step_preserves_branch1 (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (h0 : (c.state : Nat) ≠ 0) (h1 : (c.state : Nat) ≤ M1.nQ + 1) :
    ∀ c' ∈ step (combineA M1 M2) c,
      (c'.state : Nat) ≠ 0 ∧ (c'.state : Nat) ≤ M1.nQ + 1 := by
  intro c' hc'
  have hstep : step (combineA M1 M2) c =
      ((combineA M1 M2).stepN c.state c.head).map
        (fun p => move (combineA M1 M2) p.1 c.left p.2.1 c.right p.2.2) := rfl
  rw [hstep, stepN_combineA_at_branch1 M1 M2 c h0 h1, List.map_map] at hc'
  simp only [List.mem_map] at hc'
  obtain ⟨q, _hq, rfl⟩ := hc'
  simp only [Function.comp_apply]
  rw [move_state]
  show (1 + (q.1 : Nat) : Nat) ≠ 0 ∧ (1 + (q.1 : Nat) : Nat) ≤ M1.nQ + 1
  constructor
  · omega
  · have := q.1.isLt
    omega

theorem step_preserves_branch2 (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (h2 : M1.nQ + 1 < (c.state : Nat)) :
    ∀ c' ∈ step (combineA M1 M2) c, M1.nQ + 1 < (c'.state : Nat) := by
  intro c' hc'
  have hstep : step (combineA M1 M2) c =
      ((combineA M1 M2).stepN c.state c.head).map
        (fun p => move (combineA M1 M2) p.1 c.left p.2.1 c.right p.2.2) := rfl
  rw [hstep, stepN_combineA_at_branch2 M1 M2 c h2, List.map_map] at hc'
  simp only [List.mem_map] at hc'
  obtain ⟨q, _hq, rfl⟩ := hc'
  simp only [Function.comp_apply]
  rw [move_state]
  show M1.nQ + 1 < (M1.nQ + 2 + (q.1 : Nat) : Nat)
  omega

theorem stepN_combineA_mem_ne_zero (M1 M2 : NondetTM) (q : Fin (cNQ M1 M2 + 1))
    (h : (q : Nat) ≠ 0) (a : Fin (nGu M1 M2 + 1)) :
    ∀ p ∈ (combineA M1 M2).stepN q a, (p.1 : Nat) ≠ 0 := by
  intro p hp
  simp only [combineA] at hp
  rw [dif_neg h] at hp
  by_cases hq : (q : Nat) ≤ M1.nQ + 1
  · rw [dif_pos hq] at hp
    rcases List.mem_map.mp hp with ⟨r, _hr, rfl⟩
    show (1 + (r.1 : Nat) : Nat) ≠ 0
    omega
  · rw [dif_neg hq] at hp
    rcases List.mem_map.mp hp with ⟨r, _hr, rfl⟩
    show (M1.nQ + 2 + (r.1 : Nat) : Nat) ≠ 0
    omega

theorem step_preserves_ne_zero (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (h : (c.state : Nat) ≠ 0) :
    ∀ c' ∈ step (combineA M1 M2) c, (c'.state : Nat) ≠ 0 := by
  intro c' hc'
  have hstep : step (combineA M1 M2) c =
      ((combineA M1 M2).stepN c.state c.head).map
        (fun p => move (combineA M1 M2) p.1 c.left p.2.1 c.right p.2.2) := rfl
  rw [hstep] at hc'
  simp only [List.mem_map] at hc'
  obtain ⟨p, hp, rfl⟩ := hc'
  simp only [Function.comp_apply]
  rw [move_state]
  exact stepN_combineA_mem_ne_zero M1 M2 c.state h c.head p hp

/-! ## 6. 运行级模拟 -/

theorem flatMap_run_comm (M : NondetTM) (b : Nat) (x : C M) :
    (run M b x).flatMap (step M) = (step M x).flatMap (run M b) := by
  induction b generalizing x with
  | zero =>
      rw [run_zero]
      have h0 : run M 0 = (fun c : C M => [c]) := by funext c; rfl
      rw [h0]
      simp
  | succ b ih =>
      rw [run_succ]
      calc
        List.flatMap (step M) (List.flatMap (step M) (run M b x))
            = List.flatMap (step M) (List.flatMap (run M b) (step M x)) := by rw [ih x]
        _ = List.flatMap (fun y => List.flatMap (step M) (run M b y)) (step M x) := by
              rw [List.flatMap_assoc]
        _ = List.flatMap (run M (b + 1)) (step M x) := by
              rw [show (fun y => List.flatMap (step M) (run M b y)) = run M (b + 1) from by
                funext y
                rw [run_succ]]

theorem step_flatMap_run (M : NondetTM) (b : Nat) (x : C M) :
    (step M x).flatMap (run M b) = run M (b + 1) x :=
  (flatMap_run_comm M b x).symm

theorem run_add (M : NondetTM) (a b : Nat) (c : C M) :
    run M (a + b) c = (run M a c).flatMap (run M b) := by
  induction a generalizing c with
  | zero =>
      have h0 : run M 0 = (fun c : C M => [c]) := by funext c; rfl
      rw [h0]
      simp
  | succ a ih =>
      rw [show Nat.succ a + b = (a + b) + 1 from by omega, run_succ, ih c,
        List.flatMap_assoc, run_succ, List.flatMap_assoc]
      have hcongr : ∀ l : List (C M),
          List.flatMap (fun x => List.flatMap (step M) (run M b x)) l
            = List.flatMap (fun x => List.flatMap (run M b) (step M x)) l := by
        intro l
        induction l with
        | nil => rfl
        | cons y t ih2 =>
            simp only [List.flatMap_cons]
            rw [flatMap_run_comm M b y, ih2]
      exact hcongr (run M a c)

theorem run_branch1 (M1 M2 : NondetTM) (t : Nat) (c : C (combineA M1 M2))
    (h0 : (c.state : Nat) ≠ 0) (h1 : (c.state : Nat) ≤ M1.nQ + 1) :
    ∀ c' ∈ run (combineA M1 M2) t c,
      (c'.state : Nat) ≠ 0 ∧ (c'.state : Nat) ≤ M1.nQ + 1 := by
  induction t generalizing c with
  | zero =>
      intro c' hc'
      simp only [run_zero, List.mem_singleton] at hc'
      subst hc'
      exact ⟨h0, h1⟩
  | succ t ih =>
      intro c' hc'
      rw [run_succ, List.mem_flatMap] at hc'
      obtain ⟨c'', hc'', hstep⟩ := hc'
      exact step_preserves_branch1 M1 M2 c'' (ih c h0 h1 c'' hc'').1
        (ih c h0 h1 c'' hc'').2 c' hstep

theorem run_branch2 (M1 M2 : NondetTM) (t : Nat) (c : C (combineA M1 M2))
    (h2 : M1.nQ + 1 < (c.state : Nat)) :
    ∀ c' ∈ run (combineA M1 M2) t c, M1.nQ + 1 < (c'.state : Nat) := by
  induction t generalizing c with
  | zero =>
      intro c' hc'
      simp only [run_zero, List.mem_singleton] at hc'
      subst hc'
      exact h2
  | succ t ih =>
      intro c' hc'
      rw [run_succ, List.mem_flatMap] at hc'
      obtain ⟨c'', hc'', hstep⟩ := hc'
      exact step_preserves_branch2 M1 M2 c'' (ih c h2 c'' hc'') c' hstep

theorem run_proj1 (M1 M2 : NondetTM) (t : Nat) (c : C (combineA M1 M2))
    (h0 : (c.state : Nat) ≠ 0) (h1 : (c.state : Nat) ≤ M1.nQ + 1) :
    (run (combineA M1 M2) t c).map (proj1 M1 M2) = run M1 t (proj1 M1 M2 c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      rw [run_succ, List.map_flatMap, run_succ]
      have hcongr : ∀ l : List (C (combineA M1 M2)),
          (∀ c' ∈ l, (c'.state : Nat) ≠ 0 ∧ (c'.state : Nat) ≤ M1.nQ + 1) →
          l.flatMap (fun c' => (step (combineA M1 M2) c').map (proj1 M1 M2))
            = l.flatMap (fun c' => step M1 (proj1 M1 M2 c')) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a t ih2 =>
            intro hall
            rw [List.flatMap_cons, List.flatMap_cons,
              step_proj1 M1 M2 a (hall a (by simp)).1 (hall a (by simp)).2,
              ih2 (fun x hx => hall x (by simp [hx]))]
      rw [hcongr (run (combineA M1 M2) t c) (run_branch1 M1 M2 t c h0 h1),
        ← List.flatMap_map, ih c h0 h1]

theorem run_proj2 (M1 M2 : NondetTM) (t : Nat) (c : C (combineA M1 M2))
    (h2 : M1.nQ + 1 < (c.state : Nat)) :
    (run (combineA M1 M2) t c).map (proj2 M1 M2) = run M2 t (proj2 M1 M2 c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      rw [run_succ, List.map_flatMap, run_succ]
      have hcongr : ∀ l : List (C (combineA M1 M2)),
          (∀ c' ∈ l, M1.nQ + 1 < (c'.state : Nat)) →
          l.flatMap (fun c' => (step (combineA M1 M2) c').map (proj2 M1 M2))
            = l.flatMap (fun c' => step M2 (proj2 M1 M2 c')) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a t ih2 =>
            intro hall
            rw [List.flatMap_cons, List.flatMap_cons,
              step_proj2 M1 M2 a (hall a (by simp)),
              ih2 (fun x hx => hall x (by simp [hx]))]
      rw [hcongr (run (combineA M1 M2) t c) (run_branch2 M1 M2 t c h2),
        ← List.flatMap_map, ih c h2]

/-! ## 7. 主模拟引理 -/

/-- 分派后分支一的「起点格局」：状态换成 `emb1 M1.start`，带子原样。 -/
def cStart1 (M1 M2 : NondetTM) (x : List Bool) : C (combineA M1 M2) :=
  ⟨emb1 M1 M2 M1.start, (init (combineA M1 M2) x).left,
    (init (combineA M1 M2) x).head, (init (combineA M1 M2) x).right⟩

/-- 分派后分支二的「起点格局」。 -/
def cStart2 (M1 M2 : NondetTM) (x : List Bool) : C (combineA M1 M2) :=
  ⟨emb2 M1 M2 M2.start, (init (combineA M1 M2) x).left,
    (init (combineA M1 M2) x).head, (init (combineA M1 M2) x).right⟩

theorem cStart1_ne_zero (M1 M2 : NondetTM) (x : List Bool) :
    ((cStart1 M1 M2 x).state : Nat) ≠ 0 := by
  show (1 + (M1.start : Nat) : Nat) ≠ 0
  omega

theorem cStart1_le (M1 M2 : NondetTM) (x : List Bool) :
    ((cStart1 M1 M2 x).state : Nat) ≤ M1.nQ + 1 := by
  show (1 + (M1.start : Nat) : Nat) ≤ M1.nQ + 1
  have := M1.start.isLt
  omega

theorem cStart2_ne_zero (M1 M2 : NondetTM) (x : List Bool) :
    ((cStart2 M1 M2 x).state : Nat) ≠ 0 := by
  show (M1.nQ + 2 + (M2.start : Nat) : Nat) ≠ 0
  omega

theorem cStart2_gt (M1 M2 : NondetTM) (x : List Bool) :
    M1.nQ + 1 < ((cStart2 M1 M2 x).state : Nat) := by
  show M1.nQ + 1 < (M1.nQ + 2 + (M2.start : Nat) : Nat)
  omega

/-- 分派恰好一步：首态走一步就得到两支的起点格局。 -/
theorem run_combineA_one (M1 M2 : NondetTM) (x : List Bool) :
    run (combineA M1 M2) 1 (init (combineA M1 M2) x) =
      [cStart1 M1 M2 x, cStart2 M1 M2 x] := by
  rw [run_succ, run_zero, List.flatMap_singleton]
  cases x with
  | nil => simp [step, combineA, init, move, cStart1, cStart2]
  | cons b bs => simp [step, combineA, init, move, cStart1, cStart2]

/-- 合并机输入符号（与 `combineA.inp` 定义等价）。 -/
def inpA (M1 M2 : NondetTM) (b : Bool) : Fin (nGu M1 M2 + 1) :=
  if b then bit1 M1 M2 else bit0 M1 M2

theorem readEmb1_inp (M1 M2 : NondetTM) (b : Bool) :
    readEmb1 M1 M2 (if b then bit1 M1 M2 else bit0 M1 M2) = M1.inp b := by
  cases b with
  | false => simp [readEmb1_bit0]
  | true => simp [readEmb1_bit1]

theorem readEmb2_inp (M1 M2 : NondetTM) (b : Bool) :
    readEmb2 M1 M2 (if b then bit1 M1 M2 else bit0 M1 M2) = M2.inp b := by
  cases b with
  | false => simp [readEmb2_bit0]
  | true => simp [readEmb2_bit1]

theorem proj1_cStart1 (M1 M2 : NondetTM) (x : List Bool) :
    proj1 M1 M2 (cStart1 M1 M2 x) = init M1 x := by
  cases x with
  | nil =>
      simp [proj1, cStart1, init, dec1_emb1, readEmb1_of_zero]
  | cons b bs =>
      simp [proj1, cStart1, init, dec1_emb1, readEmb1_inp]

theorem proj2_cStart2 (M1 M2 : NondetTM) (x : List Bool) :
    proj2 M1 M2 (cStart2 M1 M2 x) = init M2 x := by
  cases x with
  | nil =>
      simp [proj2, cStart2, init, dec2_emb2, readEmb2_of_zero]
  | cons b bs =>
      simp [proj2, cStart2, init, dec2_emb2, readEmb2_inp]

/-- 按状态把合并机格局分成两支：分支一送到 `proj1`，分支二送到 `proj2`；
分派态（`t = 0`）给一个永不出现在 `t ≥ 1` 的哑值。 -/
def tagCfg (M1 M2 : NondetTM) (c : C (combineA M1 M2)) : C M1 ⊕ C M2 :=
  if (c.state : Nat) = 0 then Sum.inl ⟨M1.start, [], M1.blank, []⟩
  else if (c.state : Nat) ≤ M1.nQ + 1 then Sum.inl (proj1 M1 M2 c)
  else Sum.inr (proj2 M1 M2 c)

def stepSum (M1 M2 : NondetTM) : C M1 ⊕ C M2 → List (C M1 ⊕ C M2)
  | Sum.inl c1 => (step M1 c1).map Sum.inl
  | Sum.inr c2 => (step M2 c2).map Sum.inr

theorem tagCfg_of_branch1 (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (h0 : (c.state : Nat) ≠ 0) (h1 : (c.state : Nat) ≤ M1.nQ + 1) :
    tagCfg M1 M2 c = Sum.inl (proj1 M1 M2 c) := by
  simp only [tagCfg]
  rw [if_neg h0, if_pos h1]

theorem tagCfg_of_branch2 (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (h0 : (c.state : Nat) ≠ 0) (h2 : ¬ (c.state : Nat) ≤ M1.nQ + 1) :
    tagCfg M1 M2 c = Sum.inr (proj2 M1 M2 c) := by
  simp only [tagCfg]
  rw [if_neg h0, if_neg h2]

theorem tagCfg_inl (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (c1 : C M1) (h : tagCfg M1 M2 c = Sum.inl c1)
    (h0 : (c.state : Nat) ≠ 0) :
    (c.state : Nat) ≤ M1.nQ + 1 ∧ proj1 M1 M2 c = c1 := by
  by_cases h1 : (c.state : Nat) ≤ M1.nQ + 1
  · rw [tagCfg_of_branch1 M1 M2 c h0 h1] at h
    exact ⟨h1, Sum.inl.inj h⟩
  · rw [tagCfg_of_branch2 M1 M2 c h0 h1] at h
    exact absurd h (by simp)

theorem tagCfg_inr (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (c2 : C M2) (h : tagCfg M1 M2 c = Sum.inr c2)
    (h0 : (c.state : Nat) ≠ 0) :
    ¬ (c.state : Nat) ≤ M1.nQ + 1 ∧ proj2 M1 M2 c = c2 := by
  by_cases h1 : (c.state : Nat) ≤ M1.nQ + 1
  · rw [tagCfg_of_branch1 M1 M2 c h0 h1] at h
    exact absurd h (by simp)
  · rw [tagCfg_of_branch2 M1 M2 c h0 h1] at h
    exact ⟨h1, Sum.inr.inj h⟩

/-- **主模拟引理（无字母表前提）**：一步分派之后，两支分别、带重数地等于
两台子机各自的运行（经 `tagCfg` 按状态投影）。 -/
theorem run_combine_alpha_free (M1 M2 : NondetTM) (x : List Bool) (t : Nat) :
    (run (combineA M1 M2) (t + 1) (init (combineA M1 M2) x)).map (tagCfg M1 M2) =
      (run M1 t (init M1 x)).map Sum.inl ++ (run M2 t (init M2 x)).map Sum.inr := by
  have hsplit : run (combineA M1 M2) (t + 1) (init (combineA M1 M2) x) =
      run (combineA M1 M2) t (cStart1 M1 M2 x) ++
        run (combineA M1 M2) t (cStart2 M1 M2 x) := by
    rw [show t + 1 = 1 + t from by omega, run_add, run_combineA_one]
    simp
  rw [hsplit, List.map_append]
  congr 1
  · have htag : ∀ c' ∈ run (combineA M1 M2) t (cStart1 M1 M2 x),
        tagCfg M1 M2 c' = (Sum.inl (proj1 M1 M2 c') : C M1 ⊕ C M2) := by
      intro c' hc'
      have hbr := run_branch1 M1 M2 t (cStart1 M1 M2 x) (cStart1_ne_zero M1 M2 x)
        (cStart1_le M1 M2 x) c' hc'
      exact tagCfg_of_branch1 M1 M2 c' hbr.1 hbr.2
    rw [List.map_congr_left htag]
    rw [show (fun c' => (Sum.inl (proj1 M1 M2 c') : C M1 ⊕ C M2))
          = (fun z : C M1 => (Sum.inl z : C M1 ⊕ C M2)) ∘ (proj1 M1 M2) from rfl,
      ← List.map_map]
    rw [run_proj1 M1 M2 t (cStart1 M1 M2 x) (cStart1_ne_zero M1 M2 x)
      (cStart1_le M1 M2 x), proj1_cStart1]
  · have htag : ∀ c' ∈ run (combineA M1 M2) t (cStart2 M1 M2 x),
        tagCfg M1 M2 c' = (Sum.inr (proj2 M1 M2 c') : C M1 ⊕ C M2) := by
      intro c' hc'
      have hgt := run_branch2 M1 M2 t (cStart2 M1 M2 x) (cStart2_gt M1 M2 x) c' hc'
      exact tagCfg_of_branch2 M1 M2 c' (by omega) (by omega)
    rw [List.map_congr_left htag]
    rw [show (fun c' => (Sum.inr (proj2 M1 M2 c') : C M1 ⊕ C M2))
          = (fun z : C M2 => (Sum.inr z : C M1 ⊕ C M2)) ∘ (proj2 M1 M2) from rfl,
      ← List.map_map]
    rw [run_proj2 M1 M2 t (cStart2 M1 M2 x) (cStart2_gt M1 M2 x), proj2_cStart2]

/-- `t+1` 步之后（`t ≥ 0`）绝不处于分派态。 -/
theorem run_nondispatch (M1 M2 : NondetTM) (x : List Bool) (t : Nat) :
    ∀ c ∈ run (combineA M1 M2) (t + 1) (init (combineA M1 M2) x),
      (c.state : Nat) ≠ 0 := by
  induction t with
  | zero =>
      intro c hc
      rw [run_combineA_one] at hc
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
      rcases hc with hc | hc
      · subst hc; exact cStart1_ne_zero M1 M2 x
      · subst hc; exact cStart2_ne_zero M1 M2 x
  | succ t ih =>
      intro c hc
      rw [run_succ, List.mem_flatMap] at hc
      obtain ⟨c', hc', hstep⟩ := hc
      exact step_preserves_ne_zero M1 M2 c' (ih c' hc') c hstep

/-- 合并机接受集：分派态拒绝；两支各自转交子机接受集。 -/
def accA (M1 M2 : NondetTM) (acc1 : Fin (M1.nQ + 1) → Bool)
    (acc2 : Fin (M2.nQ + 1) → Bool) : Fin ((combineA M1 M2).nQ + 1) → Bool :=
  fun q =>
    if (q : Nat) = 0 then false
    else if (q : Nat) ≤ M1.nQ + 1 then acc1 (dec1 M1 M2 q)
    else acc2 (dec2 M1 M2 q)

theorem accA_emb1 (M1 M2 : NondetTM) (acc1 : Fin (M1.nQ + 1) → Bool)
    (acc2 : Fin (M2.nQ + 1) → Bool) (i : Fin (M1.nQ + 1)) :
    accA M1 M2 acc1 acc2 (emb1 M1 M2 i) = acc1 i := by
  have h0 : ((emb1 M1 M2 i : Fin (cNQ M1 M2 + 1)) : Nat) ≠ 0 := by
    show (1 + (i : Nat) : Nat) ≠ 0
    omega
  have h1 : ((emb1 M1 M2 i : Fin (cNQ M1 M2 + 1)) : Nat) ≤ M1.nQ + 1 := by
    show (1 + (i : Nat) : Nat) ≤ M1.nQ + 1
    have := i.isLt
    omega
  simp only [accA]
  rw [if_neg h0, if_pos h1, dec1_emb1]

theorem accA_emb2 (M1 M2 : NondetTM) (acc1 : Fin (M1.nQ + 1) → Bool)
    (acc2 : Fin (M2.nQ + 1) → Bool) (j : Fin (M2.nQ + 1)) :
    accA M1 M2 acc1 acc2 (emb2 M1 M2 j) = acc2 j := by
  have h0 : ((emb2 M1 M2 j : Fin (cNQ M1 M2 + 1)) : Nat) ≠ 0 := by
    show (M1.nQ + 2 + (j : Nat) : Nat) ≠ 0
    omega
  have h1 : ¬ ((emb2 M1 M2 j : Fin (cNQ M1 M2 + 1)) : Nat) ≤ M1.nQ + 1 := by
    show ¬ (M1.nQ + 2 + (j : Nat) : Nat) ≤ M1.nQ + 1
    omega
  simp only [accA]
  rw [if_neg h0, if_neg h1, dec2_emb2]

/-- 分支一格局上：停机与 `M1` 的停机一致。 -/
theorem halted_combineA_branch1 (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (h0 : (c.state : Nat) ≠ 0) (h1 : (c.state : Nat) ≤ M1.nQ + 1) :
    Halted (combineA M1 M2) c ↔ Halted M1 (proj1 M1 M2 c) := by
  show ((combineA M1 M2).stepN c.state c.head = []) ↔
    (M1.stepN (dec1 M1 M2 c.state) (readEmb1 M1 M2 c.head) = [])
  rw [stepN_combineA_at_branch1 M1 M2 c h0 h1]
  exact List.map_eq_nil_iff

/-- 分支二格局上：停机与 `M2` 的停机一致。 -/
theorem halted_combineA_branch2 (M1 M2 : NondetTM) (c : C (combineA M1 M2))
    (h2 : ¬ (c.state : Nat) ≤ M1.nQ + 1) :
    Halted (combineA M1 M2) c ↔ Halted M2 (proj2 M1 M2 c) := by
  show ((combineA M1 M2).stepN c.state c.head = []) ↔
    (M2.stepN (dec2 M1 M2 c.state) (readEmb2 M1 M2 c.head) = [])
  rw [stepN_combineA_at_branch2 M1 M2 c (by omega)]
  exact List.map_eq_nil_iff

theorem accA_of_branch1 (M1 M2 : NondetTM) (acc1 : Fin (M1.nQ + 1) → Bool)
    (acc2 : Fin (M2.nQ + 1) → Bool) (c : C (combineA M1 M2))
    (h0 : (c.state : Nat) ≠ 0) (h1 : (c.state : Nat) ≤ M1.nQ + 1) :
    accA M1 M2 acc1 acc2 c.state = acc1 (dec1 M1 M2 c.state) := by
  simp only [accA]
  rw [if_neg h0, if_pos h1]

theorem accA_of_branch2 (M1 M2 : NondetTM) (acc1 : Fin (M1.nQ + 1) → Bool)
    (acc2 : Fin (M2.nQ + 1) → Bool) (c : C (combineA M1 M2))
    (h0 : (c.state : Nat) ≠ 0) (h2 : ¬ (c.state : Nat) ≤ M1.nQ + 1) :
    accA M1 M2 acc1 acc2 c.state = acc2 (dec2 M1 M2 c.state) := by
  simp only [accA]
  rw [if_neg h0, if_neg h2]

theorem combineA_not_halted_init (M1 M2 : NondetTM) (x : List Bool) :
    ¬ Halted (combineA M1 M2) (init (combineA M1 M2) x) := by
  intro h
  cases x with
  | nil =>
      have h' : (combineA M1 M2).stepN (0 : Fin (cNQ M1 M2 + 1))
          (combineA M1 M2).blank = [] := h
      rw [stepN_combineA_zero] at h'
      exact absurd h' (by simp)
  | cons b bs =>
      have h' : (combineA M1 M2).stepN (0 : Fin (cNQ M1 M2 + 1))
          ((combineA M1 M2).inp b) = [] := h
      rw [stepN_combineA_zero] at h'
      exact absurd h' (by simp)

/-! ## 8. 总性与接受性（无字母表前提） -/

/-- **总性**：两支各自在 `T1 x` / `T2 x` 步内全停机 ⇒
合并机在 `max (T1 x) (T2 x) + 1` 步内全停机。 -/
theorem combineA_total_fun (M1 M2 : NondetTM)
    (acc1 : Fin (M1.nQ + 1) → Bool) (acc2 : Fin (M2.nQ + 1) → Bool)
    (T1 T2 : List Bool → Nat)
    (h1 : ∀ x : List Bool, ∀ c ∈ run M1 (T1 x) (init M1 x), Halted M1 c)
    (h2 : ∀ x : List Bool, ∀ c ∈ run M2 (T2 x) (init M2 x), Halted M2 c)
    (x : List Bool) :
    ∀ c ∈ run (combineA M1 M2) (max (T1 x) (T2 x) + 1) (init (combineA M1 M2) x),
      Halted (combineA M1 M2) c := by
  intro c hc
  have hne : (c.state : Nat) ≠ 0 := run_nondispatch M1 M2 x (max (T1 x) (T2 x)) c hc
  have htag : tagCfg M1 M2 c ∈
      (run M1 (max (T1 x) (T2 x)) (init M1 x)).map Sum.inl ++
      (run M2 (max (T1 x) (T2 x)) (init M2 x)).map Sum.inr := by
    rw [← run_combine_alpha_free M1 M2 x (max (T1 x) (T2 x))]
    exact List.mem_map.2 ⟨c, hc, rfl⟩
  rcases List.mem_append.mp htag with hm | hm
  · rcases List.mem_map.mp hm with ⟨c1, hc1, htag1⟩
    have hbr := tagCfg_inl M1 M2 c c1 htag1.symm hne
    exact (halted_combineA_branch1 M1 M2 c hne hbr.1).mpr
      (hbr.2.symm ▸ PvsNP.PolyNTIMECombineGeneral.halted_at_later M1 x (h1 x)
        (le_max_left (T1 x) (T2 x)) c1 hc1)
  · rcases List.mem_map.mp hm with ⟨c2, hc2, htag2⟩
    have hbr := tagCfg_inr M1 M2 c c2 htag2.symm hne
    exact (halted_combineA_branch2 M1 M2 c hbr.1).mpr
      (hbr.2.symm ▸ PvsNP.PolyNTIMECombineGeneral.halted_at_later M2 x (h2 x)
        (le_max_right (T1 x) (T2 x)) c2 hc2)

/-- **接受性**：合并机在 `max T1 T2 + 1` 步内接受 ⟺ 某台子机在自己的界内接受。 -/
theorem combineA_accepts_fun (M1 M2 : NondetTM)
    (acc1 : Fin (M1.nQ + 1) → Bool) (acc2 : Fin (M2.nQ + 1) → Bool)
    (T1 T2 : List Bool → Nat)
    (h1 : ∀ x : List Bool, ∀ c ∈ run M1 (T1 x) (init M1 x), Halted M1 c)
    (h2 : ∀ x : List Bool, ∀ c ∈ run M2 (T2 x) (init M2 x), Halted M2 c)
    (x : List Bool) :
    AcceptsWithin (combineA M1 M2) (accA M1 M2 acc1 acc2) x (max (T1 x) (T2 x) + 1) ↔
      AcceptsWithin M1 acc1 x (T1 x) ∨ AcceptsWithin M2 acc2 x (T2 x) := by
  constructor
  · rintro ⟨s, hs, c, hc, hh, ha⟩
    rcases s with _ | t
    · rw [run_zero] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact absurd hh (combineA_not_halted_init M1 M2 x)
    · have hc' : tagCfg M1 M2 c ∈
          (run (combineA M1 M2) (t + 1) (init (combineA M1 M2) x)).map (tagCfg M1 M2) :=
        List.mem_map.2 ⟨c, hc, rfl⟩
      rw [run_combine_alpha_free M1 M2 x t] at hc'
      have hne : (c.state : Nat) ≠ 0 := run_nondispatch M1 M2 x t c hc
      rcases List.mem_append.mp hc' with hmem | hmem
      · rcases List.mem_map.mp hmem with ⟨c1, hc1, htag⟩
        have hbr := tagCfg_inl M1 M2 c c1 htag.symm hne
        have hhalt : Halted M1 c1 := by
          rw [← hbr.2]
          exact (halted_combineA_branch1 M1 M2 c hne hbr.1).mp hh
        have hacc : acc1 c1.state = true := by
          rw [← hbr.2]
          have ha' := ha
          rw [accA_of_branch1 M1 M2 acc1 acc2 c hne hbr.1] at ha'
          exact ha'
        refine Or.inl ?_
        by_cases ht : t ≤ T1 x
        · exact acceptsWithin_mono M1 acc1 x ht ⟨t, le_rfl, c1, hc1, hhalt, hacc⟩
        · exact acceptsWithin_of_le_of_total M1 acc1 x (t := T1 x) (t' := t)
            (h1 x) (by omega) ⟨t, le_rfl, c1, hc1, hhalt, hacc⟩
      · rcases List.mem_map.mp hmem with ⟨c2, hc2, htag⟩
        have hbr := tagCfg_inr M1 M2 c c2 htag.symm hne
        have hhalt : Halted M2 c2 := by
          rw [← hbr.2]
          exact (halted_combineA_branch2 M1 M2 c hbr.1).mp hh
        have hacc : acc2 c2.state = true := by
          rw [← hbr.2]
          have ha' := ha
          rw [accA_of_branch2 M1 M2 acc1 acc2 c hne hbr.1] at ha'
          exact ha'
        refine Or.inr ?_
        by_cases ht : t ≤ T2 x
        · exact acceptsWithin_mono M2 acc2 x ht ⟨t, le_rfl, c2, hc2, hhalt, hacc⟩
        · exact acceptsWithin_of_le_of_total M2 acc2 x (t := T2 x) (t' := t)
            (h2 x) (by omega) ⟨t, le_rfl, c2, hc2, hhalt, hacc⟩
  · rintro (h | h)
    · obtain ⟨s, hs, c1, hc1, hhalt, hacc⟩ := h
      have hmem : Sum.inl c1 ∈
          (run (combineA M1 M2) (s + 1) (init (combineA M1 M2) x)).map (tagCfg M1 M2) := by
        rw [run_combine_alpha_free M1 M2 x s]
        exact List.mem_append_left _ (List.mem_map.2 ⟨c1, hc1, rfl⟩)
      rcases List.mem_map.mp hmem with ⟨c, hc, htag⟩
      have hne : (c.state : Nat) ≠ 0 := run_nondispatch M1 M2 x s c hc
      have hbr := tagCfg_inl M1 M2 c c1 htag hne
      exact ⟨s + 1, by omega, c, hc,
        (halted_combineA_branch1 M1 M2 c hne hbr.1).mpr (by rwa [hbr.2]),
        by
          have hse : dec1 M1 M2 c.state = c1.state := by
            simpa [proj1] using congrArg Cfg.state hbr.2
          rw [accA_of_branch1 M1 M2 acc1 acc2 c hne hbr.1, hse]
          exact hacc⟩
    · obtain ⟨s, hs, c2, hc2, hhalt, hacc⟩ := h
      have hmem : Sum.inr c2 ∈
          (run (combineA M1 M2) (s + 1) (init (combineA M1 M2) x)).map (tagCfg M1 M2) := by
        rw [run_combine_alpha_free M1 M2 x s]
        exact List.mem_append_right _ (List.mem_map.2 ⟨c2, hc2, rfl⟩)
      rcases List.mem_map.mp hmem with ⟨c, hc, htag⟩
      have hne : (c.state : Nat) ≠ 0 := run_nondispatch M1 M2 x s c hc
      have hbr := tagCfg_inr M1 M2 c c2 htag hne
      exact ⟨s + 1, by omega, c, hc,
        (halted_combineA_branch2 M1 M2 c hbr.1).mpr (by rwa [hbr.2]),
        by
          have hse : dec2 M1 M2 c.state = c2.state := by
            simpa [proj2] using congrArg Cfg.state hbr.2
          rw [accA_of_branch2 M1 M2 acc1 acc2 c hne hbr.1, hse]
          exact hacc⟩


/-! ## 9. 多项式形式 -/

/-- **总性（多项式形式）**：两台的界 `cᵢ(n+1)^{kᵢ}` ⇒
合并机的界 `(c₁+c₂+1)(n+1)^{max k₁ k₂}` 内全停机。 -/
theorem combineA_total_poly (M1 M2 : NondetTM)
    (acc1 : Fin (M1.nQ + 1) → Bool) (acc2 : Fin (M2.nQ + 1) → Bool)
    (c1 k1 : Nat)
    (h1 : ∀ x : List Bool, ∀ c ∈ run M1 (c1 * (x.length + 1) ^ k1) (init M1 x),
      Halted M1 c)
    (c2 k2 : Nat)
    (h2 : ∀ x : List Bool, ∀ c ∈ run M2 (c2 * (x.length + 1) ^ k2) (init M2 x),
      Halted M2 c) :
    ∀ x : List Bool,
      ∀ c ∈ run (combineA M1 M2) ((c1 + c2 + 1) * (x.length + 1) ^ (max k1 k2))
        (init (combineA M1 M2) x), Halted (combineA M1 M2) c := by
  intro x c hc
  exact PvsNP.PolyNTIMECombineGeneral.halted_at_later (combineA M1 M2) x
    (combineA_total_fun M1 M2 acc1 acc2 (fun x => c1 * (x.length + 1) ^ k1)
      (fun x => c2 * (x.length + 1) ^ k2) h1 h2 x)
    (PvsNP.PolyNTIMECombineGeneral.poly_bound c1 k1 c2 k2 (x.length)) c hc

/-- **接受性（多项式形式）**：合并机在 `(c₁+c₂+1)(n+1)^{max k₁ k₂}` 步内接受
⟺ 某台子机在自己的界内接受。 -/
theorem combineA_accepts_poly (M1 M2 : NondetTM)
    (acc1 : Fin (M1.nQ + 1) → Bool) (acc2 : Fin (M2.nQ + 1) → Bool)
    (c1 k1 : Nat)
    (h1 : ∀ x : List Bool, ∀ c ∈ run M1 (c1 * (x.length + 1) ^ k1) (init M1 x),
      Halted M1 c)
    (c2 k2 : Nat)
    (h2 : ∀ x : List Bool, ∀ c ∈ run M2 (c2 * (x.length + 1) ^ k2) (init M2 x),
      Halted M2 c) (x : List Bool) :
    AcceptsWithin (combineA M1 M2) (accA M1 M2 acc1 acc2) x
        ((c1 + c2 + 1) * (x.length + 1) ^ (max k1 k2)) ↔
      AcceptsWithin M1 acc1 x (c1 * (x.length + 1) ^ k1) ∨
        AcceptsWithin M2 acc2 x (c2 * (x.length + 1) ^ k2) := by
  have hb := PvsNP.PolyNTIMECombineGeneral.poly_bound c1 k1 c2 k2 (x.length)
  constructor
  · intro h
    have h' : AcceptsWithin (combineA M1 M2) (accA M1 M2 acc1 acc2) x
        (max (c1 * (x.length + 1) ^ k1) (c2 * (x.length + 1) ^ k2) + 1) :=
      acceptsWithin_of_le_of_total (combineA M1 M2) (accA M1 M2 acc1 acc2) x
        (combineA_total_fun M1 M2 acc1 acc2 (fun x => c1 * (x.length + 1) ^ k1)
          (fun x => c2 * (x.length + 1) ^ k2) h1 h2 x) hb h
    exact (combineA_accepts_fun M1 M2 acc1 acc2
      (fun x => c1 * (x.length + 1) ^ k1) (fun x => c2 * (x.length + 1) ^ k2)
      h1 h2 x).mp h'
  · intro h
    exact acceptsWithin_mono (combineA M1 M2) (accA M1 M2 acc1 acc2) x hb
      ((combineA_accepts_fun M1 M2 acc1 acc2
        (fun x => c1 * (x.length + 1) ^ k1) (fun x => c2 * (x.length + 1) ^ k2)
        h1 h2 x).mpr h)

/-! ## 10. 收口：无 `CompatPair` 前提的 `MachineOrCombine` 字段结构 -/

/-- **E25 字段结构的无兼容性版本**：对任意两台机器（字母表可不同）与任意
接受集，若两台机各自在自己的多项式界内总停机，则存在合并机、接受集与多项式
界，使「合并机接受 ⟺ 某一台接受」。**没有 `CompatPair` 前提**；唯一前提是
两处总停机（E25 的 `MachineOrCombine` 定义中缺失的那一条，对非总停机机器
本质上不可去，见文件头「边界」）。 -/
theorem machineOrCombine_alpha_free (M1 M2 : NondetTM)
    (acc1 : Fin (M1.nQ + 1) → Bool) (acc2 : Fin (M2.nQ + 1) → Bool)
    (c1 k1 : Nat)
    (h1 : ∀ x : List Bool, ∀ c ∈ run M1 (c1 * (x.length + 1) ^ k1) (init M1 x),
      Halted M1 c)
    (c2 k2 : Nat)
    (h2 : ∀ x : List Bool, ∀ c ∈ run M2 (c2 * (x.length + 1) ^ k2) (init M2 x),
      Halted M2 c) :
    ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (c k : Nat),
      (∀ x : List Bool, ∀ cf ∈ run M (c * (x.length + 1) ^ k) (init M x), Halted M cf) ∧
      (∀ x : List Bool,
        AcceptsWithin M acc x (c * (x.length + 1) ^ k) ↔
          AcceptsWithin M1 acc1 x (c1 * (x.length + 1) ^ k1) ∨
            AcceptsWithin M2 acc2 x (c2 * (x.length + 1) ^ k2)) :=
  ⟨combineA M1 M2, accA M1 M2 acc1 acc2, c1 + c2 + 1, max k1 k2,
    combineA_total_poly M1 M2 acc1 acc2 c1 k1 h1 c2 k2 h2,
    fun x => combineA_accepts_poly M1 M2 acc1 acc2 c1 k1 h1 c2 k2 h2 x⟩

/-- 任意两个 `PolyNTIME` 语言的并仍属于 `PolyNTIME`（无字母表前提）。 -/
theorem union_mem_PolyNTIME_alpha_free {L1 L2 : Lang} {M1 M2 : NondetTM}
    {acc1 : Fin (M1.nQ + 1) → Bool} {acc2 : Fin (M2.nQ + 1) → Bool}
    {c1 k1 c2 k2 : Nat}
    (h1 : ∀ x : List Bool, ∀ c ∈ run M1 (c1 * (x.length + 1) ^ k1) (init M1 x),
      Halted M1 c)
    (hm1 : ∀ x : List Bool, L1 x ↔
      AcceptsWithin M1 acc1 x (c1 * (x.length + 1) ^ k1))
    (h2 : ∀ x : List Bool, ∀ c ∈ run M2 (c2 * (x.length + 1) ^ k2) (init M2 x),
      Halted M2 c)
    (hm2 : ∀ x : List Bool, L2 x ↔
      AcceptsWithin M2 acc2 x (c2 * (x.length + 1) ^ k2)) :
    PvsNP.PolyNTIMESingle.PolyNTIME (fun x : List Bool => L1 x ∨ L2 x) := by
  refine ⟨combineA M1 M2, accA M1 M2 acc1 acc2, c1 + c2 + 1, max k1 k2,
    combineA_total_poly M1 M2 acc1 acc2 c1 k1 h1 c2 k2 h2, fun x => ?_⟩
  rw [combineA_accepts_poly M1 M2 acc1 acc2 c1 k1 h1 c2 k2 h2 x]
  exact ⟨fun h => h.elim (fun h1' => Or.inl ((hm1 x).mp h1'))
      (fun h2' => Or.inr ((hm2 x).mp h2')),
    fun h => h.elim (fun h1' => Or.inl ((hm1 x).mpr h1'))
      (fun h2' => Or.inr ((hm2 x).mpr h2'))⟩

/-! ## 11. 反退化实例：`nΓ = 1` 与 `nΓ = 3` 两台字母表确实不同的机器 -/

/-- `A1`：`nΓ = 1`（字母表 `{blank, sym}`），只接受空串 —— 1 步总停机。 -/
def A1 : NondetTM where
  nQ := 2
  nΓ := 1
  start := ⟨0, by decide⟩
  blank := ⟨0, by decide⟩
  inp := fun _ => ⟨1, by decide⟩
  stepN := fun q a =>
    if (q : Nat) = 0 then
      (if (a : Nat) = 0 then [(⟨1, by decide⟩, a, Dir.stay)]
       else [(⟨2, by decide⟩, a, Dir.stay)])
    else []

/-- `A2`：`nΓ = 3`（字母表 `{blank, 1, 2, 3}`），接受所有以 `true` 开头的串
（`inp false = 1`、`inp true = 2`）—— 1 步总停机。 -/
def A2 : NondetTM where
  nQ := 2
  nΓ := 3
  start := ⟨0, by decide⟩
  blank := ⟨0, by decide⟩
  inp := fun b => if b then ⟨2, by decide⟩ else ⟨1, by decide⟩
  stepN := fun q a =>
    if (q : Nat) = 0 then
      (if (a : Nat) = 2 then [(⟨1, by decide⟩, a, Dir.stay)]
       else [(⟨2, by decide⟩, a, Dir.stay)])
    else []

def acc1 : Fin (A1.nQ + 1) → Bool := fun q => (q : Nat) == 1

def acc2 : Fin (A2.nQ + 1) → Bool := fun q => (q : Nat) == 1

theorem a1_nG : A1.nΓ = 1 := rfl
theorem a2_nG : A2.nΓ = 3 := rfl

/-- 两台机字母表确实不同：E30 的 `CompatPair` 在此**不可能**存在。 -/
theorem a1a2_not_compat : A1.nΓ ≠ A2.nΓ := by decide

theorem a1_run_one_nil :
    run A1 1 (init A1 []) = [⟨⟨1, by decide⟩, [], ⟨0, by decide⟩, []⟩] := by
  rw [run_succ, run_zero, List.flatMap_singleton]
  rfl

theorem a1_run_one_cons (b : Bool) (bs : List Bool) :
    run A1 1 (init A1 (b :: bs)) =
      [⟨⟨2, by decide⟩, [], ⟨1, by decide⟩, (init A1 (b :: bs)).right⟩] := by
  rw [run_succ, run_zero, List.flatMap_singleton]
  rfl

theorem a2_run_one_nil :
    run A2 1 (init A2 []) = [⟨⟨2, by decide⟩, [], ⟨0, by decide⟩, []⟩] := by
  rw [run_succ, run_zero, List.flatMap_singleton]
  rfl

theorem a2_run_one_false (bs : List Bool) :
    run A2 1 (init A2 (false :: bs)) =
      [⟨⟨2, by decide⟩, [], ⟨1, by decide⟩, (init A2 (false :: bs)).right⟩] := by
  rw [run_succ, run_zero, List.flatMap_singleton]
  rfl

theorem a2_run_one_true (bs : List Bool) :
    run A2 1 (init A2 (true :: bs)) =
      [⟨⟨1, by decide⟩, [], ⟨2, by decide⟩, (init A2 (true :: bs)).right⟩] := by
  rw [run_succ, run_zero, List.flatMap_singleton]
  rfl

theorem a1_total_one (x : List Bool) :
    ∀ c ∈ run A1 1 (init A1 x), Halted A1 c := by
  intro c hc
  cases x with
  | nil =>
      rw [a1_run_one_nil] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      simp [Halted, A1]
  | cons b bs =>
      rw [a1_run_one_cons] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      simp [Halted, A1]

theorem a2_total_one (x : List Bool) :
    ∀ c ∈ run A2 1 (init A2 x), Halted A2 c := by
  intro c hc
  cases x with
  | nil =>
      rw [a2_run_one_nil] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      simp [Halted, A2]
  | cons b bs =>
      cases b with
      | false =>
          rw [a2_run_one_false] at hc
          simp only [List.mem_singleton] at hc
          subst hc
          simp [Halted, A2]
      | true =>
          rw [a2_run_one_true] at hc
          simp only [List.mem_singleton] at hc
          subst hc
          simp [Halted, A2]

theorem a1_accepts_iff (x : List Bool) : AcceptsWithin A1 acc1 x 1 ↔ x = [] := by
  constructor
  · rintro ⟨s, hs, c, hc, hh, ha⟩
    have hs' : s = 0 ∨ s = 1 := by omega
    rcases hs' with rfl | rfl
    · rw [run_zero] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      cases x with
      | nil => exact absurd hh (by simp [Halted, init, A1])
      | cons b bs => exact absurd hh (by simp [Halted, init, A1])
    · cases x with
      | nil => rfl
      | cons b bs =>
          exfalso
          rw [a1_run_one_cons] at hc
          simp only [List.mem_singleton] at hc
          subst hc
          simp [acc1] at ha
  · rintro rfl
    refine ⟨1, le_rfl, ⟨⟨1, by decide⟩, [], ⟨0, by decide⟩, []⟩, ?_, ?_, ?_⟩
    · rw [a1_run_one_nil]; exact List.mem_singleton.2 rfl
    · simp [Halted, A1]
    · simp [acc1]

theorem a2_accepts_iff (x : List Bool) :
    AcceptsWithin A2 acc2 x 1 ↔ ∃ r : List Bool, x = true :: r := by
  constructor
  · rintro ⟨s, hs, c, hc, hh, ha⟩
    have hs' : s = 0 ∨ s = 1 := by omega
    rcases hs' with rfl | rfl
    · rw [run_zero] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      cases x with
      | nil => exact absurd hh (by simp [Halted, init, A2])
      | cons b bs =>
          cases b with
          | false => exact absurd hh (by simp [Halted, init, A2])
          | true => exact absurd hh (by simp [Halted, init, A2])
    · cases x with
      | nil =>
          exfalso
          rw [a2_run_one_nil] at hc
          simp only [List.mem_singleton] at hc
          subst hc
          simp [acc2] at ha
      | cons b bs =>
          cases b with
          | false =>
              exfalso
              rw [a2_run_one_false] at hc
              simp only [List.mem_singleton] at hc
              subst hc
              simp [acc2] at ha
          | true => exact ⟨bs, rfl⟩
  · rintro ⟨r, rfl⟩
    refine ⟨1, le_rfl, ⟨⟨1, by decide⟩, [], ⟨2, by decide⟩,
      (init A2 (true :: r)).right⟩, ?_, ?_, ?_⟩
    · rw [a2_run_one_true]; exact List.mem_singleton.2 rfl
    · simp [Halted, A2]
    · simp [acc2]

theorem a1_total (x : List Bool) :
    ∀ c ∈ run A1 (1 * (x.length + 1) ^ 0) (init A1 x), Halted A1 c := by
  have h : 1 * (x.length + 1) ^ 0 = 1 := by simp
  rw [h]
  exact a1_total_one x

theorem a2_total (x : List Bool) :
    ∀ c ∈ run A2 (1 * (x.length + 1) ^ 0) (init A2 x), Halted A2 c := by
  have h : 1 * (x.length + 1) ^ 0 = 1 := by simp
  rw [h]
  exact a2_total_one x

/-- 合并机（`nΓ∪ = 1 + 3 + 4 = 8`）接受空串。 -/
theorem ca_accepts_nil :
    AcceptsWithin (combineA A1 A2) (accA A1 A2 acc1 acc2) [] 3 := by
  have h : AcceptsWithin (combineA A1 A2) (accA A1 A2 acc1 acc2) []
      ((1 + 1 + 1) * ([].length + 1) ^ (max 0 0)) :=
    (combineA_accepts_poly A1 A2 acc1 acc2 1 0 a1_total 1 0 a2_total []).mpr
      (Or.inl ((a1_accepts_iff []).mpr rfl))
  simpa using h

/-- 合并机接受 `[true]`。 -/
theorem ca_accepts_true :
    AcceptsWithin (combineA A1 A2) (accA A1 A2 acc1 acc2) [true] 3 := by
  have h : AcceptsWithin (combineA A1 A2) (accA A1 A2 acc1 acc2) [true]
      ((1 + 1 + 1) * ([true].length + 1) ^ (max 0 0)) :=
    (combineA_accepts_poly A1 A2 acc1 acc2 1 0 a1_total 1 0 a2_total [true]).mpr
      (Or.inr ((a2_accepts_iff [true]).mpr ⟨[], rfl⟩))
  simpa using h

/-- 合并机拒绝 `[false]` —— 两台子机都不接受它（交集外）。 -/
theorem ca_rejects_false :
    ¬ AcceptsWithin (combineA A1 A2) (accA A1 A2 acc1 acc2) [false] 3 := by
  intro h
  have h' : AcceptsWithin (combineA A1 A2) (accA A1 A2 acc1 acc2) [false]
      ((1 + 1 + 1) * ([false].length + 1) ^ (max 0 0)) := by
    simpa using h
  rcases (combineA_accepts_poly A1 A2 acc1 acc2 1 0 a1_total 1 0 a2_total [false]).mp h'
    with h1 | h2
  · have := (a1_accepts_iff [false]).mp h1
    simp at this
  · obtain ⟨r, hr⟩ := (a2_accepts_iff [false]).mp h2
    simp at hr

/-- 联合字母表大小（实例级）：`1 + 3 + 4 = 8`。 -/
theorem ca_nG : (combineA A1 A2).nΓ = 8 := rfl

/-! ## 12. 公理足迹 -/

#print axioms run_combine_alpha_free
#print axioms combineA_total_poly
#print axioms combineA_accepts_poly
#print axioms machineOrCombine_alpha_free
#print axioms union_mem_PolyNTIME_alpha_free
#print axioms ca_accepts_nil
#print axioms ca_accepts_true
#print axioms ca_rejects_false

end PvsNP.PolyNTIMECombineAlphaFree
