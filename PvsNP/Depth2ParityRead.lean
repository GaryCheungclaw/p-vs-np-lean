/-
  PvsNP/Depth2ParityRead.lean  —  AC⁰ 主线 AI1（2026-12-05）

  ## 补的是哪一块洞

  S1（`ACC0NoParity.acc0_no_parity_of_depth`）与 S2（`ACC0NoParityBinMod`）的结论
  `n ≤ 2 ^ depth` 只用到「扇入 ≤ 2、深度 `d` 的电路最多读 `2 ^ d` 个输入」。
  **那条界跟奇偶性毫无关系**：换任何依赖全部输入的函数（AND_n、OR_n）都成立。

  本文件把「依赖全部输入」跟**门的类型（深度 2 的 AND/OR 形状）**挂钩：

  * 复用 `PvsNP/Dnf.lean` 的现成口径：`Term`（合取项 = 文字列表）/ `DNF`
    （= 项列表，即顶层 OR、底层 AND 的深度 2 de Morgan 电路）/ `termEval` /
    `dnfEval` / `termVars` / `termEval_congr`。**没有另造语法层。**
  * 核心计数命题 `exists_unread`：宽度 `t.length < n` 的项，在 `0..n-1` 里
    **至少有一个变量读不到**（`j ∉ termVars t`）。
  * 语义形式 `term_insensitive_of_width_lt`：于是存在一个坐标 `j < n`，
    把该坐标翻过来，项的真值不变（而 PARITY 翻转）。
  * 主定理 `dnf_no_parity_of_width_lt`：所有项宽度 `< n` 的 DNF **算不了**
    `parityBool n`（`0 < n`；`n ≥ 2` 版见 §4 推论）。

  证明骨架（不用任何分类/概率工具，纯计数 + 取反例）：
  取只有一个真位的输入 `x₀`（奇校验 → DNF 必须输出 `true`），
  于是某个项 `t` 被满足；`exists_unread` 给出 `t` 读不到的坐标 `j`；
  把 `j` 翻过来得 `x₁`，`t` 仍被满足（`termEval_congr`，因 `j ∉ termVars t`），
  故 DNF 在 `x₁` 上也输出 `true`；但 `parityBool_flipAt` 说 `x₁` 是偶校验 →
  与 `hcomp` 矛盾。**这一步真正用到了「门是 AND（只依赖自己读到的变量）」。**

  ## 这个文件**没有**说什么

  1. 不是「PARITY ∉ AC⁰」。这里深度固定为 2、扇入不限（宽 DNF），
     结论是「**宽度**必须达到 `n`」，不是「深度必须 `log n`」。
     AC⁰ 的下界要在「限制/随机限制」层面做，本文件不涉及。
  2. 结论对任何「对每个坐标都敏感」的函数同样成立（`parityBool_flipAt`
     只用到了「翻一位 ⇒ 值取反」）。奇偶性在这里只是最自然的例子；
     真正的收获是「**AND 项 ⇒ 读不到全部输入 ⇒ 不可能逐位敏感**」这条机制。
  3. `n = 0` 与 `n = 1` 时界退化（`0 < n` 下：宽度 `< 1` 的项只有空项，
     空项是常数 `true`，本来就算不了 `x₀`；定理仍成立，见 §3 的 `hn` 前提）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.Dnf
import PvsNP.ACC0NoParity

set_option autoImplicit false

namespace PvsNP
namespace Depth2ParityRead

open PvsNP.Dnf
open PvsNP.ACC0NoParity (parityBool)

/-! ## §1 把 `Fin n → Bool` 读成 `Dnf` 要求的 `ℕ → Bool` -/

/-- 把 `n` 位赋值读成 `ℕ → Bool`（越界坐标一律 `false`）。
`Dnf.dnfEval` 的定义域是 `ℕ → Bool`，这个转换是唯一的桥。 -/
def toBits (n : ℕ) (x : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then x ⟨i, h⟩ else false

/-- 界内坐标上的读法就是原值。 -/
theorem toBits_apply {n : ℕ} (x : Fin n → Bool) {i : ℕ} (h : i < n) :
    toBits n x i = x ⟨i, h⟩ := by
  simp [toBits, h]

/-- 把第 `j` 位翻转。 -/
def flipAt {n : ℕ} (j : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = j then !(x i) else x i

/-- `toBits` 与 `flipAt` 交换：翻转第 `j` 位后再读 = 读出来再翻转第 `j` 坐标。 -/
theorem toBits_flipAt {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    toBits n (flipAt j x) =
      fun i => if i = (j : ℕ) then !(toBits n x i) else toBits n x i := by
  funext i
  by_cases hi : i < n
  · have hiff : (⟨i, hi⟩ : Fin n) = j ↔ i = (j : ℕ) := by
      constructor
      · intro h; rw [← h]
      · intro h; exact Fin.ext h
    rw [toBits_apply (flipAt j x) hi, toBits_apply x hi]
    simp [flipAt, hiff]
  · have hji : i ≠ (j : ℕ) := fun h => hi (h ▸ j.isLt)
    simp [toBits, hi, hji]

/-! ## §2 核心计数命题：宽度 `< n` 的项读不到全部输入 -/

/-- **核心（第 2 步）**：项 `t` 的宽度 `< n` ⇒ 在 `0..n-1` 中至少有一个变量
不出现在 `t` 里。

证明纯计数：若每个 `j < n` 都在 `termVars t` 里，则 `range n ⊆ (termVars t).toFinset`，
故 `n ≤ card ≤ length (termVars t) ≤ t.length < n`，矛盾。 -/
theorem exists_unread {n : ℕ} (_hn : 0 < n) {t : Term} (h : t.length < n) :
    ∃ j, j < n ∧ j ∉ termVars t := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hsub : Finset.range n ⊆ (termVars t).toFinset := by
    intro j hj
    exact List.mem_toFinset.mpr (hcon j (Finset.mem_range.mp hj))
  have h1 : n ≤ ((termVars t).toFinset).card := by
    simpa using Finset.card_le_card hsub
  have h2 : ((termVars t).toFinset).card ≤ (termVars t).length :=
    List.toFinset_card_le (termVars t)
  have h3 : (termVars t).length = t.length := by simp [termVars]
  omega

/-- 读不到的坐标可以随便翻：项的真值不变（`termEval_congr` 的直接推论）。 -/
theorem termEval_flip_unread {x : ℕ → Bool} {t : Term} {j : ℕ}
    (hj : j ∉ termVars t) :
    termEval (fun i => if i = j then !(x i) else x i) t = termEval x t := by
  refine termEval_congr (fun i hi => ?_)
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  simp [hij]

/-! ## §3 奇偶性：翻一位 ⇒ 值取反 -/

/-- `decide (Odd (k+1)) = !decide (Odd k)`（Bool 层的取反规律）。 -/
theorem decide_odd_succ (k : ℕ) : decide (Odd (k + 1)) = !(decide (Odd k)) := by
  by_cases hk : Odd k
  · have hk1 : ¬ Odd (k + 1) := fun h => (Nat.odd_add_one.mp h) hk
    simp [hk, hk1]
  · have hk1 : Odd (k + 1) := Nat.odd_add_one.mpr hk
    simp [hk, hk1]

/-- 反向形式：`decide (Odd k) = !decide (Odd (k+1))`。 -/
theorem decide_odd_succ' (k : ℕ) : decide (Odd k) = !(decide (Odd (k + 1))) := by
  rw [decide_odd_succ]
  simp

/-- **翻一位则 PARITY 取反**：这正是「PARITY 对每个坐标都敏感」。 -/
theorem parityBool_flipAt {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    parityBool n (flipAt j x) = !(parityBool n x) := by
  classical
  unfold parityBool
  set S : Finset (Fin n) := Finset.univ.filter (fun i => x i) with hS
  set T : Finset (Fin n) := Finset.univ.filter (fun i => flipAt j x i) with hT
  have hmem : j ∈ S ↔ x j = true := by simp [hS]
  by_cases hxj : x j = true
  · -- 原来为真：翻成假 ⇒ `T = S.erase j`
    have hjS : j ∈ S := hmem.mpr hxj
    have hTeq : T = S.erase j := by
      ext i
      simp only [hT, hS, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      by_cases hij : i = j
      · subst hij
        simp [flipAt, hxj]
      · simp [flipAt, hij]
    have hcard : (S.erase j).card + 1 = S.card := Finset.card_erase_add_one hjS
    rw [hTeq]
    have : (S.erase j).card + 1 = S.card := hcard
    rw [← this]
    exact decide_odd_succ' (S.erase j).card
  · -- 原来为假：翻成真 ⇒ `T = insert j S`
    have hxj' : x j = false := by
      cases hx : x j <;> simp_all
    have hjS : j ∉ S := by
      simp [hmem, hxj']
    have hTeq : T = insert j S := by
      ext i
      simp only [hT, hS, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      by_cases hij : i = j
      · subst hij
        simp [flipAt, hxj']
      · simp [flipAt, hij]
    have hcard : (insert j S).card = S.card + 1 :=
      Finset.card_insert_of_notMem hjS
    rw [hTeq, hcard]
    exact decide_odd_succ S.card

/-- **第 2 步的语义形式**：宽度 `< n` 的项，在某一对「只差一个坐标、
且奇偶性相反」的输入上取同一个真值。 -/
theorem term_insensitive_of_width_lt {n : ℕ} (hn : 0 < n) {t : Term}
    (h : t.length < n) (x : Fin n → Bool) :
    ∃ (j : Fin n) (x' : Fin n → Bool),
      x' = flipAt j x ∧
      parityBool n x' = !(parityBool n x) ∧
      termEval (toBits n x') t = termEval (toBits n x) t := by
  obtain ⟨j, hjlt, hjnot⟩ := exists_unread hn h
  refine ⟨⟨j, hjlt⟩, flipAt ⟨j, hjlt⟩ x, rfl, ?_, ?_⟩
  · exact parityBool_flipAt ⟨j, hjlt⟩ x
  · rw [toBits_flipAt]
    exact termEval_flip_unread hjnot

/-! ## §4 主定理：宽度 `< n` 的 DNF 算不了 PARITY -/

/-- 项被满足 ⇒ DNF 输出 `true`。 -/
theorem dnfEval_of_mem {x : ℕ → Bool} {d : DNF} {t : Term}
    (ht : t ∈ d) (h : termEval x t = true) : dnfEval x d = true :=
  List.any_eq_true.mpr ⟨t, ht, h⟩

/-- 只有一个真位的输入。 -/
def singleOne {n : ℕ} (hn : 0 < n) : Fin n → Bool :=
  fun i => i = ⟨0, hn⟩

/-- 单点输入是奇校验。 -/
theorem parityBool_singleOne {n : ℕ} (hn : 0 < n) :
    parityBool n (singleOne hn) = true := by
  unfold parityBool singleOne
  have hf : Finset.univ.filter (fun i : Fin n => (i = ⟨0, hn⟩ : Bool)) =
      {⟨0, hn⟩} := by
    ext i
    simp [eq_comm]
  rw [hf]
  simp

/-- **主定理（AI1）**：所有项宽度 `< n` 的 DNF（= 深度 2、底层 AND 扇入
`< n` 的 de Morgan 电路）在 `0..n-1` 上**算不出** PARITY。

反例思路：单点输入 `x₀` 是奇校验，DNF 必须输出 `true`，故某项 `t` 被满足；
`exists_unread` 给出 `t` 读不到的坐标 `j`，翻转 `j` 后 `t` 仍被满足
（AND 只依赖自己读到的变量），但 PARITY 已取反 —— 矛盾。 -/
theorem dnf_no_parity_of_width_lt {n : ℕ} (hn : 0 < n) (d : DNF)
    (hwidth : ∀ t ∈ d, t.length < n) :
    ¬ ∀ x : Fin n → Bool, dnfEval (toBits n x) d = parityBool n x := by
  intro hcomp
  have hx₀ : dnfEval (toBits n (singleOne hn)) d = true := by
    rw [hcomp, parityBool_singleOne hn]
  obtain ⟨t, ht, htpos⟩ := List.any_eq_true.mp (by simpa [dnfEval] using hx₀)
  obtain ⟨j, hjlt, hjnot⟩ := exists_unread hn (hwidth t ht)
  let jf : Fin n := ⟨j, hjlt⟩
  have hpar₁ : parityBool n (flipAt jf (singleOne hn)) = false := by
    rw [parityBool_flipAt, parityBool_singleOne hn]
    rfl
  have hterm₁ : termEval (toBits n (flipAt jf (singleOne hn))) t = true := by
    rw [toBits_flipAt, termEval_flip_unread hjnot]
    exact htpos
  have hx₁ : dnfEval (toBits n (flipAt jf (singleOne hn))) d = true :=
    dnfEval_of_mem ht hterm₁
  rw [hcomp, hpar₁] at hx₁
  exact Bool.noConfusion hx₁

/-- 任务书要的 `n ≥ 2` 版（`0 < n` 的直接弱化）。 -/
theorem dnf_no_parity_of_width_lt_two {n : ℕ} (hn : 2 ≤ n) (d : DNF)
    (hwidth : ∀ t ∈ d, t.length < n) :
    ¬ ∀ x : Fin n → Bool, dnfEval (toBits n x) d = parityBool n x :=
  dnf_no_parity_of_width_lt (by omega) d hwidth

/-! ## §5 自检与小值验算 -/

/-- 读数桥在 `n = 2` 上的检查：`x = (true,false)` 读出来第 0 位是 `true`。 -/
example : toBits 2 (fun i : Fin 2 => i = 0) 0 = true := by decide

/-- 宽度 `< 2` 的项读不到全部两个输入（`n = 2` 的直接实例）。 -/
example : ∃ j, j < 2 ∧ j ∉ termVars ([Lit.pos 0] : Term) := by decide

/-- PARITY 在单点输入上确实为 `true`（`n = 3`）。 -/
example : parityBool 3 (singleOne (by omega : 0 < 3)) = true :=
  parityBool_singleOne _

#eval dnfEval (toBits 2 (fun i : Fin 2 => i = 0)) [[Lit.pos 0, Lit.pos 1]]
#eval parityBool 2 (fun i : Fin 2 => i = 0)

#print axioms PvsNP.Depth2ParityRead.exists_unread
#print axioms PvsNP.Depth2ParityRead.termEval_flip_unread
#print axioms PvsNP.Depth2ParityRead.parityBool_flipAt
#print axioms PvsNP.Depth2ParityRead.dnf_no_parity_of_width_lt

end Depth2ParityRead
end PvsNP
