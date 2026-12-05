/-
  PvsNP/Depth2ParityEndToEnd.lean — AU2（2026-12-05）：深度 2 电路算不了 PARITY，端到端

  ## 本文件干什么

  把三块现成零件接成一条**没有洞**的链（每一步只引用现成定理，不重证）：

    §1 立方体上的 PARITY 与「奇点」计数（`oddSet`, `oddSet_card`）
    §2 一个**能接受某个输入的项必须提到全部 n 个变量**（`term_mentions_all`），
       以及「提到全部变量的项至多接受一个输入」（`term_pins_all`）
    §3 打点计数：奇点集 → 项集 是单射 ⇒ `2^(n-1) ≤ d.length`（`parity_dnf_terms_lower_bound`）
    §4 电路口径三步：
       ① `depth2_parity_needs_wide_term` ← `CircuitDnfBridge.circuit_parity_implies_wide`
       ② `depth2_parity_exponential`     ← `toDNF_correct` + §3
       ③ `no_small_depth2_circuit`       ← ①、② 合成的结论句
    §5 非平凡数值：`xorCircuit`（7 门）算 PARITY₂，`toDNF` 得 2 个项，界 `2^(2-1)=2` 取等。

  ## 诚实条款（必读）

  1. **任务卡里「宽度 ≥ n 的项只能覆盖 1 个点」不成立**：`Term` 是文字**列表**，允许
     重复文字。宽度 2 的项 `[pos 0, pos 0]`（n = 2）在两个不同输入上都为真（见 §2 两条
     `example`）。正确的锋利形式是「**每个坐标 j < n 都出现在 `termVars T` 里**」
     （`term_mentions_all` 给出的正是这一条），它直接推出 `term_pins_all`（唯一接受点）。
  2. **深度 2 + 扇入 ≤ 2 + 本仓库的分层口径下，PARITY_{n≥2} 造不出来**：NOT 要单独占
     一层，AND/OR 再各占一层（库里 `xorCircuit` 的最小例子 depth 就是 4）。所以 ②③
     的深度前提只有 `n = 1` 的非空实例（单个输入门 `x₀`）。**真正有内容的是去掉
     深度前提的 `parity_terms_exponential`**：它在 `xorCircuit` 上给出
     `2 ≤ d.length`，而 `d.length = 2`，取等。
     ① 本身对任意深度成立（`toDNF` 是通用的 De Morgan 展开桥）。

  零 sorry / admit / 新 axiom；不用 native_decide；只新建本文件。
-/

import PvsNP.CircuitDnfBridge
import PvsNP.Depth2ParityRead

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.Depth2ParityEndToEnd

open PvsNP.Dnf
open PvsNP.ACC0Syntax
open PvsNP.Depth2ParityRead (toBits toBits_apply flipAt toBits_flipAt)
open PvsNP.CircuitDnfBridge
  (parityN parityN_flip circuitEval toDNF toDNF_correct circuit_parity_implies_wide
   xorCircuit xorDNF toDNF_xorCircuit xorDNF_parity)

/-! ## §1 立方体上的 PARITY 与「奇点」计数 -/

/-- 翻一位则 PARITY 取反（立方体口径）。复用 `CircuitDnfBridge.parityN_flip`。 -/
theorem parity_toBits_flip {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    parityN n (toBits n (flipAt j x)) = !(parityN n (toBits n x)) := by
  rw [toBits_flipAt]
  exact parityN_flip (n := n) j.isLt (toBits n x)

/-- 翻两次回到原处。 -/
theorem flipAt_flipAt {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    flipAt j (flipAt j x) = x := by
  funext i
  by_cases h : i = j <;> simp [flipAt, h]

/-- 奇校验点。 -/
def oddSet (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => parityN n (toBits n x) = true)

/-- 偶校验点。 -/
def evenSet (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => parityN n (toBits n x) = false)

/-- 奇点 + 偶点 = 全部点（每个点按 `parityN` 的取值二分）。 -/
theorem even_add_odd_card (n : ℕ) : (evenSet n).card + (oddSet n).card = 2 ^ n := by
  have hdisj : Disjoint (evenSet n) (oddSet n) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [evenSet, oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rw [hx] at hy
    exact Bool.noConfusion hy
  have hunion : evenSet n ∪ oddSet n = (Finset.univ : Finset (Fin n → Bool)) := by
    apply Finset.Subset.antisymm
    · intro x _; exact Finset.mem_univ x
    · intro x _
      by_cases h : parityN n (toBits n x) = true
      · exact Finset.mem_union_right _ (by simp [oddSet, h])
      · have hf : parityN n (toBits n x) = false := by
          cases hp : parityN n (toBits n x) <;> simp_all
        exact Finset.mem_union_left _ (by simp [evenSet, hf])
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun]
  simp

/-- 翻第 0 位把偶点双射到奇点（`n ≥ 1`），于是两类点数相等。 -/
theorem even_card_eq_odd_card {n : ℕ} (hn : 0 < n) : (evenSet n).card = (oddSet n).card := by
  let j : Fin n := ⟨0, hn⟩
  apply Finset.card_bij (fun x _ => flipAt j x)
  · intro x hx
    simp only [evenSet, oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [parity_toBits_flip j x, hx]
    rfl
  · intro x _ y _ hxy
    calc x = flipAt j (flipAt j x) := (flipAt_flipAt j x).symm
      _ = flipAt j (flipAt j y) := by rw [hxy]
      _ = y := flipAt_flipAt j y
  · intro y hy
    simp only [evenSet, oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨flipAt j y, by rw [parity_toBits_flip j y, hy]; rfl, flipAt_flipAt j y⟩

/-- **奇点数 = `2^(n-1)`**（`n ≥ 1`）。 -/
theorem oddSet_card {n : ℕ} (hn : 0 < n) : (oddSet n).card = 2 ^ (n - 1) := by
  have hsum := even_add_odd_card n
  have heq := even_card_eq_odd_card hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have hsub : ((m + 1) - 1) = m := by omega
  rw [hsub]
  rw [pow_succ'] at hsum
  omega

/-! ## §2 项的「提到全部变量」与「唯一接受点」 -/

/-- 反例（诚实条款 1）：宽度 2 的项 `[pos 0, pos 0]` 在 n = 2 的两个**不同**输入上都为真。
故「宽度 ≥ n ⇒ 至多接受一个点」不成立；下面改用「提到全部变量」。 -/
example : termEval (toBits 2 (fun i : Fin 2 => i = ⟨0, by norm_num⟩))
    [Lit.pos 0, Lit.pos 0] = true := by decide

example : termEval (toBits 2 (fun _ : Fin 2 => true)) [Lit.pos 0, Lit.pos 0] = true := by decide

/-- **关键引理**：在等于 PARITY 的 DNF 里，任何**能接受某个输入**的项都必须提到
全部 `n` 个坐标（`j < n ⇒ j ∈ termVars T`）。
证明：若某个 `j < n` 读不到，翻第 `j` 位后项仍被满足 ⇒ DNF 仍输出 true，
但 PARITY 取反（`parity_toBits_flip`）——矛盾。 -/
theorem term_mentions_all {n : ℕ} {d : DNF}
    (hcomp : ∀ x : Fin n → Bool, dnfEval (toBits n x) d = parityN n (toBits n x))
    {T : Term} (hT : T ∈ d) {x : Fin n → Bool}
    (hxT : termEval (toBits n x) T = true) :
    ∀ j : Fin n, (j : ℕ) ∈ termVars T := by
  intro j
  by_contra hj
  have hagree : ∀ i, i ∈ termVars T → toBits n (flipAt j x) i = toBits n x i := by
    intro i hi
    have hne : i ≠ (j : ℕ) := fun h => hj (h ▸ hi)
    rw [toBits_flipAt]
    simp [hne]
  have hxT' : termEval (toBits n (flipAt j x)) T = true := by
    rw [termEval_congr hagree, hxT]
  have htrue : dnfEval (toBits n x) d = true := List.any_eq_true.mpr ⟨T, hT, hxT⟩
  have htrue' : dnfEval (toBits n (flipAt j x)) d = true :=
    List.any_eq_true.mpr ⟨T, hT, hxT'⟩
  have hpar : parityN n (toBits n x) = true := by rw [← hcomp x]; exact htrue
  have hpar' : parityN n (toBits n (flipAt j x)) = true := by
    rw [← hcomp _]; exact htrue'
  rw [parity_toBits_flip j x, hpar] at hpar'
  exact Bool.noConfusion hpar'

/-- 同一个文字在两个输入上同时为真 ⇒ 两个输入在该文字的变量上取值相同。 -/
theorem lit_val_eq {x y : ℕ → Bool} {l : Lit}
    (hx : litEval x l = true) (hy : litEval y l = true) : x l.var = y l.var := by
  cases l with
  | pos i =>
      show x i = y i
      have hx' : x i = true := by simpa [litEval] using hx
      have hy' : y i = true := by simpa [litEval] using hy
      rw [hx', hy']
  | neg i =>
      show x i = y i
      have hx' : x i = false := by
        cases h : x i <;> simp_all [litEval]
      have hy' : y i = false := by
        cases h : y i <;> simp_all [litEval]
      rw [hx', hy']

/-- **提到全部变量的项至多接受一个输入**（逐坐标读同一个文字的值）。 -/
theorem term_pins_all {n : ℕ} {T : Term}
    (hm : ∀ j : Fin n, (j : ℕ) ∈ termVars T)
    {x y : Fin n → Bool}
    (hx : termEval (toBits n x) T = true) (hy : termEval (toBits n y) T = true) :
    x = y := by
  funext j
  obtain ⟨l, hlT, hlv⟩ := List.mem_map.1 (hm j)
  have hxl : litEval (toBits n x) l = true := List.all_eq_true.1 hx l hlT
  have hyl : litEval (toBits n y) l = true := List.all_eq_true.1 hy l hlT
  have hv := lit_val_eq hxl hyl
  rw [hlv] at hv
  rw [toBits_apply x j.isLt, toBits_apply y j.isLt] at hv
  simpa using hv

/-! ## §3 打点计数：奇点 → 项，单射 ⇒ 项数 ≥ 2^(n-1) -/

/-- 若项有接受点，取其中一个（选择公理）。 -/
noncomputable def termWitness (n : ℕ) (T : Term) : Option (Fin n → Bool) :=
  if h : ∃ x : Fin n → Bool, termEval (toBits n x) T = true then
    some (Classical.choose h) else none

/-- 在等于 PARITY 的 DNF 里，能接受 `x` 的项，其 witness 就是 `x`（`term_pins_all`）。 -/
theorem termWitness_eq_some {n : ℕ} {d : DNF}
    (hcomp : ∀ x : Fin n → Bool, dnfEval (toBits n x) d = parityN n (toBits n x))
    {T : Term} (hT : T ∈ d) {x : Fin n → Bool} (hxT : termEval (toBits n x) T = true) :
    termWitness n T = some x := by
  have hm := term_mentions_all hcomp hT hxT
  unfold termWitness
  split_ifs with h
  · exact congrArg some (term_pins_all hm (Classical.choose_spec h) hxT)
  · exact absurd ⟨x, hxT⟩ h

/-- **项数下界**：逐点等于 PARITY 的 DNF 至少 `2^(n-1)` 个项。
本证明复用 `Depth2ParityRead.dnf_no_parity_of_width_lt` 的核心机制（翻一个未读坐标），
但把它升级为「每个奇点独占一个项」的打点论证。 -/
theorem parity_dnf_terms_lower_bound {n : ℕ} (hn : 0 < n) (d : DNF)
    (hcomp : ∀ x : Fin n → Bool, dnfEval (toBits n x) d = parityN n (toBits n x)) :
    2 ^ (n - 1) ≤ d.length := by
  classical
  have hsub : (oddSet n).image some ⊆ (d.toFinset).image (termWitness n) := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ho
    have hxpar : parityN n (toBits n x) = true := by
      have h := hx
      simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    have hdtrue : dnfEval (toBits n x) d = true := by rw [hcomp x]; exact hxpar
    obtain ⟨T, hT, hxT⟩ := List.any_eq_true.1 hdtrue
    exact Finset.mem_image.2 ⟨T, List.mem_toFinset.2 hT, termWitness_eq_some hcomp hT hxT⟩
  have hle : (oddSet n).card ≤ d.length := by
    calc (oddSet n).card = ((oddSet n).image some).card :=
          (Finset.card_image_of_injective _ (Option.some_injective _)).symm
      _ ≤ ((d.toFinset).image (termWitness n)).card := Finset.card_le_card hsub
      _ ≤ (d.toFinset).card := Finset.card_image_le
      _ ≤ d.length := List.toFinset_card_le d
  rwa [oddSet_card hn] at hle

/-! ## §4 电路口径：三步 -/

/-- **① 宽度项必然存在**（直接复用 `circuit_parity_implies_wide`）。
深度/扇入前提是任务卡的设定；本步的桥对**任意**门表成立，不依赖它们
（`toDNF` 只排除 MOD 门，见 `CircuitDnfBridge` 头注）。 -/
theorem depth2_parity_needs_wide_term (C : Circuit) (d : DNF) (n : ℕ)
    (hWF : C.WellFormed) (hdepth : C.depth ≤ 2) (hfan : C.fanin ≤ 2)
    (hd : toDNF C = some d) (hn : 0 < n)
    (hpar : ∀ x : ℕ → Bool, circuitEval C x = parityN n x) :
    ∃ t ∈ d, n ≤ t.length :=
  circuit_parity_implies_wide hd hn hpar

/-- **②的一般版**：去掉深度/扇入前提。这是真正有内容的形状（见 §5 的取等实例）。 -/
theorem parity_terms_exponential (C : Circuit) (d : DNF) (n : ℕ)
    (hd : toDNF C = some d) (hn : 0 < n)
    (hpar : ∀ x : ℕ → Bool, circuitEval C x = parityN n x) :
    2 ^ (n - 1) ≤ d.length := by
  refine parity_dnf_terms_lower_bound hn d ?_
  intro x
  rw [toDNF_correct hd, hpar]

/-- **② 指数项数**（电路版）：`toDNF` 成功且电路逐点算 PARITY ⇒ 项数 `≥ 2^(n-1)`。
只用到 `toDNF_correct` 与 §3；深度/扇入前提保留以对齐任务口径（见诚实条款 2）。 -/
theorem depth2_parity_exponential (C : Circuit) (d : DNF) (n : ℕ)
    (hWF : C.WellFormed) (hdepth : C.depth ≤ 2) (hfan : C.fanin ≤ 2)
    (hd : toDNF C = some d) (hn : 0 < n)
    (hpar : ∀ x : ℕ → Bool, circuitEval C x = parityN n x) :
    2 ^ (n - 1) ≤ d.length :=
  parity_terms_exponential C d n hd hn hpar

/-- **③ 结论句**：`toDNF` 只给出少于 `2^(n-1)` 个项的回路，算不了 PARITY。
（把 ①（宽项必然存在）与 ②（指数项数）合成；证明只用 ②，①是同一事实的弱形式。） -/
theorem no_small_depth2_circuit (C : Circuit) (d : DNF) (n : ℕ)
    (hWF : C.WellFormed) (hdepth : C.depth ≤ 2) (hfan : C.fanin ≤ 2)
    (hd : toDNF C = some d) (hn : 0 < n)
    (hsmall : d.length < 2 ^ (n - 1)) :
    ¬ ∀ x : ℕ → Bool, circuitEval C x = parityN n x := by
  intro hpar
  have h := depth2_parity_exponential C d n hWF hdepth hfan hd hn hpar
  omega

/-! ## §5 非平凡数值：`xorCircuit` 上的界取等 -/

/-- `xorCircuit`（7 门）算 PARITY₂，`toDNF` 得到 `xorDNF`（2 个项）。 -/
theorem xor_terms_bound : 2 ^ (2 - 1) ≤ xorDNF.length :=
  parity_terms_exponential xorCircuit xorDNF 2 toDNF_xorCircuit (by norm_num)
    (fun x => by rw [← toDNF_correct toDNF_xorCircuit x, xorDNF_parity])

/-- 具体数字：界是 `2`，项数也是 `2`（不是严格不等号）。 -/
theorem xor_bound_tight : 2 ^ (2 - 1) ≤ xorDNF.length ∧ xorDNF.length = 2 :=
  ⟨xor_terms_bound, rfl⟩

/-- 同一条界换个数：`n = 2` 时 `2^(n-1) = 2`。 -/
example : 2 ^ (2 - 1) = 2 := by norm_num

end PvsNP.Depth2ParityEndToEnd
