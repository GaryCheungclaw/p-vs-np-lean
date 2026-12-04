/-
# M1c — `hW` / `hEW'` 收口：见证关系与 easy witness

本文件只回答两件事。**结论先说**：

1. **`hW`（`WitnessSystem NT W`，`W : Nat → List Bool → List Bool → Prop`）按现在的签名
   不可填**，不是"还没做"，而是**它不可能有非平凡模型**：
   `WitnessSystem.sound` 对**所有** `NEXP` 语言同时成立，而 `W` 里没有语言参数。
   于是只要 `NEXP NT` 含两个不交语言（任何真实的 NEXP 都含 `Σ*` 与 `∅`）并且某个
   长度正确输入上有见证，`sound` 就要求该输入同时属于两者 —— 矛盾。
   定理：`no_witnessSystem_with_witness`（§1.3）。

   修法：把 `W` 升一层成 `BinLang → Nat → List Bool → List Bool → Prop`
   （`WitnessSystemL`，§2.1），并且**这一版是能填的**：`witnessSystemL_machine`（§2.3）
   用 `PvsNP.NondetTM.AcceptsWithin` 的语义直接给出实例，§2.4 还给出一个具体见证
   （`toy` 机 + `[]`），证明它不是空真。

2. **`hEW'` 就是 IKW 引理（不含前提的那一半）**：
   * `IKW C NT W m Sew`（§3.1）逐字等于仓库已有的 `EasyWitnessCircuits.short`
     —— `ikw_iff_easyWitnessCircuits`，两边互相 `⟨·⟩` / `.short`，零内容；
   * `WilliamsConcrete.lean` 里那条 `hEW'` 是 **`IKW` 去掉前提 `NEXP ⊆ C`**
     （`EWUncond`，§3.2）。`EWUncond → IKW` 可证；反过来要 `NEXP ⊆ C`，
     而 `NEXP ⊆ C` 恰好是 Williams 结论的否定 —— 所以 `hEW'` 不是"更强的 IKW"，
     而是"把结论前提塞进假设"。
     而且在**一般电路类**上可以证明它真的严格更强：取电路类型为空的 `emptyClass`，
     `IKW` 空真成立（`ikw_emptyClass`）而 `EWUncond` 为假（`ewUncond_false_of_positive`），
     于是 `ewUncond_strictly_stronger_than_ikw`。

   因此 §4 给出修好的 wrapper `williams_acc0_concrete_ikw`：**同样的结论，
   但假设里只放 `IKW`**（引擎 `williams_acc0` 的证明只在 `hsub : NEXP ⊆ C` 的作用域内
   用 `hEW.short hsub`，见 `RouteWilliams3.williams_acc0` 的 `intro hsub`，
   所以无条件版是白要的）。

**还差什么**（精确到名字）：`IKW` 本身（文献里的 IKW easy witness lemma）；
以及一条 `truthTable ↔ eval` 的逐位一致性引理 —— `RouteWilliams3` §1 明说
"第 i 位等于第 i 个赋值上的 eval 这条语义没有形式化"，没有它就无法把
"见证 = 电路真值表" 变成 `SubsetC`。

顺带一条审计事实（影响引用）：`PvsNP/EasyWitness.lean` **当前不编译**
（`open PvsNP.NondetTMReal (...)`：仓库里没有 `PvsNP.NondetTMReal` 命名空间，
文件里的命名空间是 `PvsNP.NondetTM`；`Lang` / `NTIME` / `Poly` 三个名字全库不存在）。
所以 `nexp_easy_of_poly`（该文件第 377 行附近）不可引用，本文件不依赖它。

纪律：零 `sorry` / 零 `admit` / 零新增 `axiom`；只新建本文件。
单文件编译：`lake env lean PvsNP/EasyWitnessConcrete.lean`。
-/

import PvsNP.WilliamsConcrete
import PvsNP.NondetTMFresh

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace EasyWitnessConcrete

open PvsNP.RouteWilliams3
open PvsNP.ACC0Concrete (Circuit truthTable truthTable_length toCircuitClass)

/-! ## §1 原签名 `hW`：精确语义 + 不可填定理 -/

section FixedW

variable {NT : (Nat → Nat) → BinLang → Prop}
variable {W : Nat → List Bool → List Bool → Prop}

/-- `WitnessSystem` 的语义展开：见证在某输入上存在 ⇒ **该输入属于该长度上的所有
    `NEXP` 语言**。注意 `L` 是 `∀` 在最外层，`W` 里没有 `L`。 -/
theorem witnessSystem_forces_all (h : WitnessSystem NT W)
    {n : Nat} {x : List Bool} (hx : x.length = n) (hw : ∃ w : List Bool, W n x w) :
    ∀ (L : BinLang), NEXP NT L → L x :=
  fun L hL => h.sound L hL n x hx hw

/-- 两个不交语言同时出现在 `NEXP` 里 ⇒ 该输入上不可能有见证。 -/
theorem witness_system_conflict (h : WitnessSystem NT W)
    {L₁ L₂ : BinLang} (h₁ : NEXP NT L₁) (h₂ : NEXP NT L₂)
    {n : Nat} {x : List Bool} (hx : x.length = n) (hw : ∃ w : List Bool, W n x w)
    (hdisj : ¬ (L₁ x ∧ L₂ x)) : False :=
  hdisj ⟨h.sound L₁ h₁ n x hx hw, h.sound L₂ h₂ n x hx hw⟩

/-- `Σ*`。 -/
def trueLang : BinLang := fun _ => True

/-- `∅`。 -/
def falseLang : BinLang := fun _ => False

/-- 最便宜的 NEXP 实例：`NEXP` 里恰好装着 `Σ*` 和 `∅`（`k = 0` 就够）。
    任何真实的非确定时间类都同时含这两个语言。 -/
def NTToy (_f : Nat → Nat) (L : BinLang) : Prop := L = trueLang ∨ L = falseLang

theorem nexp_toy_trueLang : NEXP NTToy trueLang := ⟨0, Or.inl rfl⟩

theorem nexp_toy_falseLang : NEXP NTToy falseLang := ⟨0, Or.inr rfl⟩

/-- **`hW` 不可填**（本文件的核心否定结论）：

    不存在见证关系 `W`，使得 `WitnessSystem NTToy W` 成立、**并且**在某个长度正确的
    输入上真的有见证。原因：`Σ*` 与 `∅` 都在 `NEXP NTToy` 里，`sound` 会把任何见证
    同时推成"属于 `Σ*`"和"属于 `∅`"。

    注意这条**不依赖任何机器模型**：它是 `WitnessSystem` 这个签名的纯逻辑后果。 -/
theorem no_witnessSystem_with_witness :
    ¬ ∃ W : Nat → List Bool → List Bool → Prop,
        WitnessSystem NTToy W ∧ ∃ (x w : List Bool), W x.length x w := by
  rintro ⟨W, hW, x, w, hw⟩
  have h₁ : trueLang x := hW.sound trueLang nexp_toy_trueLang x.length x rfl ⟨w, hw⟩
  have h₂ : falseLang x := hW.sound falseLang nexp_toy_falseLang x.length x rfl ⟨w, hw⟩
  simp [falseLang] at h₂

end FixedW

/-! ## §2 修好的签名 `WitnessSystemL` + 从机器语义填上 -/

/-- **语言下标的可靠见证关系**（修好的 `hW`）。

    与 `WitnessSystem` 的唯一差别：`W` 多了第一个参数 `L : BinLang`，
    即"`w` 是 `x ∈ L` 的见证"。这正是任何真实验证器（`V_L`）的形态，
    也是 `WitnessSystem` 缺的那一格。 -/
structure WitnessSystemL (NT : (Nat → Nat) → BinLang → Prop)
    (W : BinLang → Nat → List Bool → List Bool → Prop) : Prop where
  sound : ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n →
    (∃ w : List Bool, W L n x w) → L x

/-- 原签名是修好版的特例（`W` 忽略语言参数时）。这条把"改名"这件事本身钉住。 -/
theorem witnessSystemL_of_fixed {NT} {W : Nat → List Bool → List Bool → Prop}
    (h : WitnessSystem NT W) :
    WitnessSystemL NT (fun (_ : BinLang) (n : Nat) (x : List Bool) (w : List Bool) => W n x w) := by
  refine ⟨?_⟩
  intro L hL n x hx hw
  exact h.sound L hL n x hx hw

section MachineWitness

open PvsNP.NondetTM (AcceptsWithin)

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-- `AcceptsWithin` 对时间界单调（`∃ k ≤ n` 的 `k` 原封不动，只放大上界）。 -/
theorem acceptsWithin_mono (M : NondetTM Q Γ) {x : List Bool} {n m : Nat}
    (h : AcceptsWithin M x n) (hnm : n ≤ m) : AcceptsWithin M x m := by
  obtain ⟨k, hk, c, hc, hst⟩ := h
  exact ⟨k, Nat.le_trans hk hnm, c, hc, hst⟩

/-- **真非确定时间类**：`L ∈ NTIME(f)` 当且仅当某个非确定机在 `f |x|` 步内接受
    恰好 `L`。这就是 `NEXP` 该用的 `NT`（`NEXP NT L = ∃ k, NT (2^(n+k+1)) L`）。 -/
def NTIMEc (M : NondetTM Q Γ) : (Nat → Nat) → BinLang → Prop :=
  fun f L => ∀ x : List Bool, L x ↔ AcceptsWithin M x (f x.length)

/-- **`hW` 填上了**（修好签名版，用 `AcceptsWithin` 语义）：

    `W L n x _ := |x| = n ∧ ∃ k, (L 就是 `k` 档上这台机接受的语言) ∧ 机器在 `k` 档上接受 x`。

    可靠性就是"机器算得对"：见证自带它所在的那一档 `k` 的**接受语言定义**
    `∀ y, L y ↔ Acc y 2^(|y|+k+1)`，于是 `Acc x 2^(|x|+k+1)` 直接给出 `L x`。
    这里不需要 `NTIME` 单调性（那反而会绕远）。 -/
theorem witnessSystemL_machine (M : NondetTM Q Γ) :
    WitnessSystemL (NTIMEc M)
      (fun L n x _ => x.length = n ∧ ∃ k : Nat,
        (∀ y : List Bool, L y ↔ AcceptsWithin M y (2 ^ (y.length + k + 1))) ∧
        AcceptsWithin M x (2 ^ (n + k + 1))) := by
  refine ⟨?_⟩
  intro L hL n x hx hw
  obtain ⟨w, hw'⟩ := hw
  obtain ⟨hlen, hk⟩ := hw'
  obtain ⟨k, hiff, hacc⟩ := hk
  rw [← hlen] at hacc
  exact (hiff x).mpr hacc

end MachineWitness

/-! ### §2.3 非空真：`toy` 机上一条真正的 `NEXP` 语言 + 具体见证 -/

open PvsNP.NondetTM (AcceptsWithin)

/-- `toy` 机在第 2 档上接受的语言。 -/
def toyLang2 : BinLang := fun x => AcceptsWithin PvsNP.toy x (2 ^ (x.length + 2 + 1))

/-- 它确实在 `NEXP (NTIMEc toy)` 里（`k = 2`，证明是 `Iff.rfl`）。 -/
theorem toyLang2_nexp : NEXP (NTIMEc PvsNP.toy) toyLang2 :=
  ⟨2, fun _ => Iff.rfl⟩

/-- `toy` 在空串上 3 步内接受。`AcceptsWithin` 含无界存在量词（`∃ k, k ≤ n ∧ …`），
    不能 `decide`，所以走 `acceptsAt`（有限集）的基数：`toy_one_accept` 说 3 步后恰有 1 条。 -/
theorem toy_accepts_nil : AcceptsWithin PvsNP.toy [] 3 := by
  have hpos : 0 < (PvsNP.toy.acceptsAt [] 3).card := by
    rw [PvsNP.toy_one_accept]; exact Nat.zero_lt_one
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  rw [PvsNP.NondetTM.acceptsAt, Finset.mem_filter] at hc
  exact ⟨3, le_rfl, c, hc.1, hc.2⟩

/-- 空串上真的有见证（`k = 2` 档，上界 `2^(0+2+1) = 8 ≥ 3`）。 -/
theorem toyLang2_witness :
    (fun (L : BinLang) (n : Nat) (x : List Bool) (_ : List Bool) => x.length = n ∧ ∃ k : Nat,
      (∀ y : List Bool, L y ↔ AcceptsWithin PvsNP.toy y (2 ^ (y.length + k + 1))) ∧
      AcceptsWithin PvsNP.toy x (2 ^ (n + k + 1))) toyLang2 0 [] [] := by
  refine ⟨rfl, 2, fun _ => Iff.rfl, ?_⟩
  exact acceptsWithin_mono PvsNP.toy toy_accepts_nil (by decide : 3 ≤ 8)

/-- 上面那条见证经 `sound` 换回来的成员事实——证明这一格不是空转。 -/
theorem toyLang2_mem_nil : toyLang2 [] :=
  (witnessSystemL_machine PvsNP.toy).sound toyLang2 toyLang2_nexp 0 [] rfl
    ⟨[], toyLang2_witness⟩

/-! ## §3 `hEW'` 归到 IKW -/

open PvsNP.RouteWilliams3 (CircuitClass NEXPSubsetC EasyWitnessCircuits)

/-- **IKW easy witness 引理（电路形态）**，逐字取 `EasyWitnessCircuits.short` 的陈述：

    `NEXP ⊆ C ⇒ 正实例的见证可取成 "m n 个输入、规模 ≤ Sew n 的 C-电路" 的真值表`。 -/
def IKW (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop) (m Sew : Nat → Nat) : Prop :=
  NEXPSubsetC NT C →
    ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n → L x →
      ∃ e : C.Circuit (m n),
        C.size (m n) e ≤ Sew n ∧ W n x (C.truthTable (m n) e)

/-- **`hEW'` 等于 IKW**：两边互转零内容（结构只有一个字段）。 -/
theorem ikw_iff_easyWitnessCircuits (C : CircuitClass)
    (NT : (Nat → Nat) → BinLang → Prop) (W : Nat → List Bool → List Bool → Prop)
    (m Sew : Nat → Nat) :
    IKW C NT W m Sew ↔ EasyWitnessCircuits C NT W m Sew :=
  ⟨fun h => ⟨h⟩, fun h => h.short⟩

/-- **无条件形态**（`WilliamsConcrete.lean` 的 `hEW'` / `RouteWilliams3` 的第三个参数
    就是它）：去掉 `NEXP ⊆ C` 前提的 IKW。 -/
def EWUncond (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop) (m Sew : Nat → Nat) : Prop :=
  ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n → L x →
    ∃ e : C.Circuit (m n),
      C.size (m n) e ≤ Sew n ∧ W n x (C.truthTable (m n) e)

/-- `williams_acc0_concrete` 的 `hEW'` 就是 `EWUncond (toCircuitClass d) … (n ↦ n^c) …`
    —— 只是把 `C.Circuit` 展开成 `Circuit · d`。 -/
theorem williamsEW_eq_ewUncond (d c : Nat) (Sew : Nat → Nat)
    (NT : (Nat → Nat) → BinLang → Prop) (W : Nat → List Bool → List Bool → Prop) :
    EWUncond (ACC0Concrete.toCircuitClass d) NT W (fun n => n ^ c) Sew ↔
      (∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n → L x →
        ∃ e : ACC0Concrete.Circuit (n ^ c) d,
          ACC0Concrete.Circuit.size e ≤ Sew n ∧ W n x (ACC0Concrete.truthTable e)) :=
  Iff.rfl

/-- 无条件 ⇒ 有条件（把前提丢掉）。 -/
theorem ewUncond_imp_ikw {C NT W m Sew} (h : EWUncond C NT W m Sew) :
    IKW C NT W m Sew :=
  fun _ => h

/-- 有条件 + 前提 ⇒ 无条件（前提由外部的 `hsub` 提供）。 -/
theorem ikw_imp_ewUncond_of_subset {C NT W m Sew} (hsub : NEXPSubsetC NT C)
    (h : IKW C NT W m Sew) : EWUncond C NT W m Sew :=
  h hsub

/-! ### §3.3 严格性：`EWUncond` 真比 `IKW` 强（一般电路类上可证） -/

/-- 电路类型为空的电路类：没有任何电路。 -/
def emptyClass : CircuitClass where
  Circuit := fun _ => Empty
  size := fun _ _ => 0
  eval := fun _ e _ => Empty.elim e
  truthTable := fun _ e => Empty.elim e
  truthTable_length := fun _ e => Empty.elim e

/-- 只要 `NEXP NT` 非空，就没有任何语言属于 `emptyClass`（没有电路可用）。 -/
theorem not_nexpSubsetC_emptyClass {NT : (Nat → Nat) → BinLang → Prop} {L : BinLang}
    (hL : NEXP NT L) : ¬ NEXPSubsetC NT emptyClass := by
  intro hsub
  obtain ⟨c, _⟩ := hsub L hL 0
  exact Empty.elim c

/-- 于是 `IKW` 对 `emptyClass` 空真成立（前提假）。 -/
theorem ikw_emptyClass {NT W m Sew} {L : BinLang} (hL : NEXP NT L) :
    IKW emptyClass NT W m Sew :=
  fun hsub => absurd hsub (not_nexpSubsetC_emptyClass hL)

/-- 而 `EWUncond` 对 `emptyClass` 为假：正实例要求存在一个空类型的元素。 -/
theorem ewUncond_false_of_positive {NT W m Sew} {L : BinLang} {n : Nat} {x : List Bool}
    (hL : NEXP NT L) (hx : x.length = n) (hxL : L x) :
    ¬ EWUncond emptyClass NT W m Sew := by
  intro h
  obtain ⟨e, _⟩ := h L hL n x hx hxL
  exact Empty.elim e

/-- **严格性强于**：存在 `(NT, W, m, Sew)` 使 `IKW` 成立而 `EWUncond` 不成立。
    也就是说 `WilliamsConcrete` 那条 `hEW'` 不是 IKW 的等价改写，而是它的加强版。 -/
theorem ewUncond_strictly_stronger_than_ikw :
    ∃ (NT : (Nat → Nat) → BinLang → Prop)
      (W : Nat → List Bool → List Bool → Prop) (m Sew : Nat → Nat),
      IKW emptyClass NT W m Sew ∧ ¬ EWUncond emptyClass NT W m Sew :=
  ⟨NTToy, fun _ _ _ => False, fun n => n, fun _ => 0,
    ikw_emptyClass nexp_toy_trueLang,
    ewUncond_false_of_positive (NT := NTToy) (W := fun _ _ _ => False)
      (m := fun n => n) (Sew := fun _ => 0) (L := trueLang) (n := 0) (x := [])
      nexp_toy_trueLang rfl trivial⟩

/-! ## §4 修好的 wrapper：同样的结论，假设只放 IKW -/

open PvsNP.WilliamsConcrete
  (ConcreteACCSATAlgorithm SuccinctRefutationConcrete succinctRefutation_bridge)

/-- **Williams（具体电路形态，修好版）**。

    把 `williams_acc0_concrete` 的无条件 `hEW'` 换成 `IKW`（`EasyWitnessCircuits`，
    带 `NEXP ⊆ ACC⁰` 前提）—— 结论不变。

    能这样换的理由在引擎里：`RouteWilliams3.williams_acc0` 的证明是
    `intro hsub`，之后只用 `hEW.short hsub`。无条件版多要的那部分（在 `hsub`
    之外给见证）从未被用到。 -/
theorem williams_acc0_concrete_ikw
    (d : Nat) (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (Sew Sr : Nat → Nat)
    (hW : WitnessSystem NT W)
    (hIKW : IKW (ACC0Concrete.toCircuitClass d) NT W (fun n => n ^ c) Sew)
    (hRed : SuccinctRefutationConcrete d W (fun n => n ^ c) Sew Sr)
    (hAlg : ConcreteACCSATAlgorithm d)
    (hSize : ∀ n : Nat, Sr n ≤ hAlg.sizeLimit (n ^ c))
    (hFits : ∀ n : Nat, n + Sew n ≤ hAlg.time (n ^ c))
    (hGuess : GuessAndSolve NT (ACC0Concrete.toCircuitClass d) (fun n => n ^ c))
    (hNTmono : NTMonotone NT)
    (hTier : NEXPTierGap NT) :
    ¬ NEXPSubsetC NT (ACC0Concrete.toCircuitClass d) :=
  williams_acc0 (ACC0Concrete.toCircuitClass d) NT W c Sew Sr
    hW ⟨hIKW⟩
    ((succinctRefutation_bridge d W (fun n => n ^ c) Sew Sr).mpr hRed)
    hAlg.toAbstract hSize hFits hGuess hNTmono hTier

/-- 反过来：老的 wrapper 能从新的推出（说明新版确实是"同一结论、更弱假设"）。 -/
theorem williams_acc0_concrete_ikw_of_old
    (d : Nat) (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (Sew Sr : Nat → Nat)
    (hW : WitnessSystem NT W)
    (hEW' : ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool),
      x.length = n → L x →
        ∃ e : ACC0Concrete.Circuit (n ^ c) d,
          ACC0Concrete.Circuit.size e ≤ Sew n ∧ W n x (ACC0Concrete.truthTable e))
    (hRed : SuccinctRefutationConcrete d W (fun n => n ^ c) Sew Sr)
    (hAlg : ConcreteACCSATAlgorithm d)
    (hSize : ∀ n : Nat, Sr n ≤ hAlg.sizeLimit (n ^ c))
    (hFits : ∀ n : Nat, n + Sew n ≤ hAlg.time (n ^ c))
    (hGuess : GuessAndSolve NT (ACC0Concrete.toCircuitClass d) (fun n => n ^ c))
    (hNTmono : NTMonotone NT)
    (hTier : NEXPTierGap NT) :
    ¬ NEXPSubsetC NT (ACC0Concrete.toCircuitClass d) :=
  williams_acc0_concrete_ikw d NT W c Sew Sr hW
    (ewUncond_imp_ikw ((williamsEW_eq_ewUncond d c Sew NT W).mpr hEW'))
    hRed hAlg hSize hFits hGuess hNTmono hTier

/-! ## §4b 引擎升一层：`W` 带语言参数的 Williams（`williams_acc0L`）

    §2 的 `WitnessSystemL` 要能真的用起来，`SuccinctRefutation` / `GuessAndSolve`
    里的 `W` 也必须带 `L`：refute 电路本来就是对**给定语言**的机器做的 tableau，
    固定一台 refute 对所有 `L` 同时有效是非物理的。升一层之后引擎证明逐行不变
    （`refute` 在 `intro L hL` 之后用 `hRed L` 取）。

    另外 `williams_acc0L_of_fixed` 证明旧引擎是它的特例 —— 升层没有丢东西。 -/

/-- `W` 带语言参数的 succinct refutation：`∃ refute_L, satisfiable ↔ tt(d) 不是 L 的见证`。 -/
def SuccinctRefutationL (C : CircuitClass)
    (W : BinLang → Nat → List Bool → List Bool → Prop)
    (m Sew Sr : Nat → Nat) : Prop :=
  ∀ L : BinLang, ∃ refute : (n : Nat) → List Bool → C.Circuit (m n) → C.Circuit (m n),
    (∀ (n : Nat) (x : List Bool) (d : C.Circuit (m n)),
      C.size (m n) d ≤ Sew n → C.size (m n) (refute n x d) ≤ Sr n) ∧
    (∀ (n : Nat) (x : List Bool) (d : C.Circuit (m n)),
      Satisfiable C (m n) (refute n x d) ↔ ¬ W L n x (C.truthTable (m n) d))

/-- `W` 带语言参数的 IKW（= `WitnessSystemL` 的搭档）。 -/
structure EasyWitnessCircuitsL (C : CircuitClass)
    (NT : (Nat → Nat) → BinLang → Prop)
    (W : BinLang → Nat → List Bool → List Bool → Prop)
    (m Sew : Nat → Nat) : Prop where
  short : NEXPSubsetC NT C →
    ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n → L x →
      ∃ d : C.Circuit (m n),
        C.size (m n) d ≤ Sew n ∧ W L n x (C.truthTable (m n) d)

/-- **Williams 引擎（`W` 带语言参数版）**：与 `RouteWilliams3.williams_acc0`
    同一套证明，只是 `hRed L` 的 refute 依赖 `L`，`hW.sound L` / `hEW.short hsub L`。 -/
theorem williams_acc0L
    (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop)
    (W : BinLang → Nat → List Bool → List Bool → Prop)
    (c : Nat) (Sew Sr : Nat → Nat)
    (hW : WitnessSystemL NT W)
    (hEW : EasyWitnessCircuitsL C NT W (fun n => n ^ c) Sew)
    (hRed : SuccinctRefutationL C W (fun n => n ^ c) Sew Sr)
    (hAlg : ACCSATAlgorithm C)
    (hSize : ∀ n : Nat, Sr n ≤ hAlg.sizeLimit (n ^ c))
    (hFits : ∀ n : Nat, n + Sew n ≤ hAlg.time (n ^ c))
    (hGuess : GuessAndSolve NT C (fun n => n ^ c))
    (hNTmono : NTMonotone NT)
    (hTier : NEXPTierGap NT) :
    ¬ NEXPSubsetC NT C := by
  classical
  intro hsub
  refine absurd ?_ (hTier c hAlg.saving hAlg.saving_pos)
  intro L hL
  obtain ⟨refute, hRedSize, hRedSpec⟩ := hRed L
  have hf : NT (fun n => hAlg.time (n ^ c)) L := by
    refine hGuess (fun n => hAlg.time (n ^ c)) Sew
      (fun n x d => ¬ Satisfiable C (n ^ c) (refute n x d))
      (fun n x d => Bool.not (hAlg.decide (n ^ c) (refute n x d))) L ?_ ?_ ?_
    · intro n x hx
      constructor
      · intro hLx
        obtain ⟨d, hd, hwit⟩ := hEW.short hsub L hL n x hx hLx
        exact ⟨d, hd, fun hsat => (hRedSpec n x d).mp hsat hwit⟩
      · rintro ⟨d, hd, hnsat⟩
        have hwit : W L n x (C.truthTable (n ^ c) d) := by
          apply Classical.byContradiction
          intro hcon
          exact hnsat ((hRedSpec n x d).mpr hcon)
        exact hW.sound L hL n x hx ⟨_, hwit⟩
    · intro n x d _ hd
      have hsz : C.size (n ^ c) (refute n x d) ≤ hAlg.sizeLimit (n ^ c) :=
        Nat.le_trans (hRedSize n x d hd) (hSize n)
      have hcor := hAlg.correct (n ^ c) (refute n x d) hsz
      cases hb : hAlg.decide (n ^ c) (refute n x d) with
      | true =>
        have hsat : Satisfiable C (n ^ c) (refute n x d) := hcor.mp hb
        simp [hsat]
      | false =>
        have hnsat : ¬ Satisfiable C (n ^ c) (refute n x d) := by
          intro hsat
          have h1 : hAlg.decide (n ^ c) (refute n x d) = true := hcor.mpr hsat
          rw [hb] at h1
          exact Bool.false_ne_true h1
        simp [hnsat]
    · intro n
      exact hFits n
  exact hNTmono (fun n => hAlg.time (n ^ c))
    (fun n => 2 ^ (n ^ c) / (n ^ c + 2) ^ hAlg.saving)
    (fun n => hAlg.time_spec (n ^ c)) L hf

/-- **旧引擎是 `L` 版的特例**（升层不丢东西）。 -/
theorem williams_acc0_of_L
    (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (Sew Sr : Nat → Nat)
    (hW : WitnessSystem NT W)
    (hEW : EasyWitnessCircuits C NT W (fun n => n ^ c) Sew)
    (hRed : SuccinctRefutation C W (fun n => n ^ c) Sew Sr)
    (hAlg : ACCSATAlgorithm C)
    (hSize : ∀ n : Nat, Sr n ≤ hAlg.sizeLimit (n ^ c))
    (hFits : ∀ n : Nat, n + Sew n ≤ hAlg.time (n ^ c))
    (hGuess : GuessAndSolve NT C (fun n => n ^ c))
    (hNTmono : NTMonotone NT)
    (hTier : NEXPTierGap NT) :
    ¬ NEXPSubsetC NT C :=
  williams_acc0L C NT (fun _ => W) c Sew Sr
    (witnessSystemL_of_fixed hW)
    ⟨fun hsub L hL n x hx hxL => hEW.short hsub L hL n x hx hxL⟩
    (by
      obtain ⟨refute, h1, h2⟩ := hRed
      exact fun _ => ⟨refute, h1, h2⟩)
    hAlg hSize hFits hGuess hNTmono hTier

/-! ## §5 `#eval` 实跑：`toy` 机在空串上的接受与见证档位

    不是装饰：这两条走的是 `AcceptsWithin` 的 `decide` 计算路径，
    说明 §2.4 的"具体见证"确实是算出来的，不是手填的常量。 -/

/-- 1 步后接受格局数（`toy` 从 `q0` 出发，最短接受路径要 2 步）。 -/
def toyAcc1 : Nat := (PvsNP.toy.acceptsAt [] 1).card

/-- 2 步后接受格局数。 -/
def toyAcc2 : Nat := (PvsNP.toy.acceptsAt [] 2).card

/-- 3 步后接受格局数。 -/
def toyAcc3 : Nat := (PvsNP.toy.acceptsAt [] 3).card

#eval toyAcc1
#eval toyAcc2
#eval toyAcc3

/-- 三个具体值：`0 / 1 / 1`（= 「1 步不够，2 步就够」，不是手填常量）。 -/
theorem toyAcc1_eq : toyAcc1 = 0 := by decide

theorem toyAcc2_eq : toyAcc2 = 1 := by decide

theorem toyAcc3_eq : toyAcc3 = 1 := by decide

/-! ## §6 假设归约表（`hW` / `hEW'` 各需要什么、还差什么）

| 假设 | 本仓库已有的最接近的砖 | 差什么 |
|---|---|---|
| `hW`（原签名） | `NondetTM.AcceptsWithin`（`PvsNP.NondetTM`，真定义） | **签名错**：`W` 没有语言参数，`sound` 又是对所有 `NEXP` 语言。定理 `no_witnessSystem_with_witness` 证明它在含 `Σ*`/`∅` 的类上无见证可放，因此不可填。修法见 `WitnessSystemL`；填好的实例见 `witnessSystemL_machine`（§2.2）。要把它塞进 Williams 引擎还需把 `SuccinctRefutation` / `GuessAndSolve` 的 `W` 一起升一层（引擎改动的确切形状：`W → BinLang → …`，`refute`/`dec` 变成 `L` 的依赖函数），本文件未改引擎。 |
| `hEW'` | `RouteWilliams3.EasyWitnessCircuits.short`（= `IKW`，逐字相同，`ikw_iff_easyWitnessCircuits`） | **IKW 引理本身**（文献 Impagliazzo–Kabanets–Wigderson）。另外需要一条 `truthTable ↔ eval` 的逐位一致性（`RouteWilliams3` §1 注明未形式化），否则"见证 = 电路真值表"无法变成 `SubsetC`。注意 `EasyWitness.lean` 的 `nexp_easy_of_poly` **不能**用来干这件事：该文件当前不编译（`PvsNP.NondetTMReal` 命名空间不存在、`Lang`/`NTIME`/`Poly` 全库未定义），而且它讲的是 `NEXP = NEXP_easy`（公式/`PPoly` 口径），不是"见证的电路形态"。 |

另外一条对 `hW` 的**定量**后果（给主控的账）：`williams_acc0_concrete` 在
`NEXP NT` 含 `Σ*` 与 `∅`（任何真实 NEXP 都含）且存在一个正实例时是**空真空真**的
—— `hW` 与"有见证"的 `hEW'` 不能同时成立（`no_witnessSystem_with_witness`
直接给出矛盾）。这不是 Williams 定理的问题，是那个 wrapper 把 `W` 钉死成
语言无关的后果。
-/

#print axioms no_witnessSystem_with_witness
#print axioms witnessSystemL_machine
#print axioms ikw_iff_easyWitnessCircuits
#print axioms ewUncond_strictly_stronger_than_ikw
#print axioms williams_acc0_concrete_ikw
#print axioms williams_acc0L
#print axioms williams_acc0_of_L
#print axioms toyLang2_mem_nil

end EasyWitnessConcrete
end PvsNP
