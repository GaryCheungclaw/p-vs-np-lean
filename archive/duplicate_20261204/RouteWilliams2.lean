/-
  PvsNP/RouteWilliams2.lean  —  E5：Williams 路线的第二步收紧（量化 easy witness）

  ## 与 RouteWilliams.lean 的差别（这是本卡存在的理由）

  E1 的 `EasyWitness` 定义成 `NEXPSubsetC → InFast` —— 也就是说「算法 ⇒ 下界」的
  全部数学内容被塞进了**一个直接提到结论类 `InFast` 的假设**里，主定理的证明只剩
  `fun h => hTier (hBridge hAlg h)`。那是记账，不是进展。

  本卡把第二步拆成**三层**，并且让每一层都只谈自己的对象：

  1. `QuantEasyWitness NT B c V`
     —— 「NEXP 的每个语言，在每个长度上，都有长度 ≤ `B n` 的见证，且该见证可被
        `V` 验证、验证耗时 ≤ `2^(c n + 1)`」。字段只有 `complete` / `sound` /
        `steps_bound`。**不谈 `InFast`，不谈 `SubsetC`，不谈电路类。**
  2. `SearchRealizes NT`
     —— 机器模型接口：若一个语言有「≤ `N n` 个候选、每个验证 ≤ `2^(c n+1)` 步」
        的见证系统，则它属于 `NTIME (N n * 2^(c n+1))`。这是「非确定机穷举搜索」
        这一条标准事实的接口化（本仓库没有 NTM 时间类的形式化，只能作为接口）。
        它**仍然不谈结论**。
  3. `hTier`
     —— 非确定时间层级定理的实例：任何严格小于 `2^n` 的时间界都装不下 NEXP。

  主定理 `williams_quant` 的证明因此不是一句 modus ponens：
  它**真的用了算术** —— `search_bound` 证明在 `B n + c n + 3 ≤ n` 下
  `2^(B n+1) * 2^(c n+1) < 2^n`，即搜索成本严格低于暴力枚举；
  再把 `QuantEasyWitness` 的见证系统经 `SearchRealizes` 变成 `NTIME(·)`，
  与层级定理相撞。

  ## 本卡最重要的产出其实是一个**负结果**

  `no_quant_easy_witness_of_superset`：
  若 `NEXP ⊆ C`，则**不存在**带 gap（`B n + c n + 3 ≤ n`）的量化易见证。
  而 `no_gap_of_long_descriptions` 说明：只要见证描述不短于输入（`n ≤ B n`）——
  **多项式规模电路描述正是这种情况**（描述一个 size s 的电路至少要 Ω(s) 位，
  poly 类有 s = n^Θ(1)）——gap 就永远不成立。

  两条合起来就是：**「把 easy witness 当电路描述、再暴力枚举描述」这条读法，
  对 ACC⁰ 这种多项式规模电路类是定量上死的**。Williams 2011 能过，是因为他不用
  暴力搜索，而是用 ACC⁰ 的 SAT 算法（代数化）把搜索压下去 —— 那正是本仓库
  没有形式化的部分。所以本卡不冒充 Williams：它把「差在哪、为什么差」写成了
  机器可检验的定理。

  ## 纪律
  零 import（纯 Lean core）、零 `sorry`、零 `admit`、零新增 `axiom`。
  单文件编译：`lake env lean PvsNP/RouteWilliams2.lean`。
-/

set_option linter.unusedVariables false

namespace PvsNP
namespace RouteWilliams2

/-! ## §1 位串 ↔ 自然数（真值表寻址） -/

/-- 二进制串上的语言。 -/
abbrev BinLang : Type := List Bool → Prop

/-- 低位在前的二进制解释：`[b₀,b₁,…] ↦ Σ bᵢ·2ⁱ`。 -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 1 else 0) + 2 * bitsToNat t

/-- 长度 n 的串只占 `2^n` 个下标（SAT 暴力枚举的规模）。 -/
theorem bitsToNat_lt (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b t ih =>
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    have hb : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
    omega

/-- 同长真值表寻址是单射。 -/
theorem bitsToNat_inj_of_length_eq :
    ∀ {l₁ l₂ : List Bool}, l₁.length = l₂.length → bitsToNat l₁ = bitsToNat l₂ → l₁ = l₂
  | [], l₂, hlen, _ => by
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | b :: t, [], hlen, _ => by simp at hlen
  | b :: t, c :: u, hlen, heq => by
    simp only [List.length_cons] at hlen
    have hlen' : t.length = u.length := by omega
    simp only [bitsToNat] at heq
    have hbc : b = c := by
      cases b <;> cases c <;> simp_all <;> omega
    subst hbc
    have htu : t = u := by
      have : bitsToNat t = bitsToNat u := by omega
      exact bitsToNat_inj_of_length_eq hlen' this
    rw [htu]

/-! ## §1b 幂的单调性（§2 的编码界要用） -/

/-- `2^a ≤ 2^b`（`a ≤ b`）。 -/
theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  subst hd
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, Nat.pow_succ]
    have hpos : 0 < 2 ^ (a + k) := Nat.two_pow_pos (a + k)
    omega

/-! ## §2 描述编码：把「候选见证的个数 ≤ 2^(B+1)」变成引理

  `descCode l = 2^|l| + bitsToNat l`。值落在区间 `[2^|l|, 2^(|l|+1))`，
  不同长度的区间互不相交，所以这是一个**单射**；于是长度 ≤ B 的描述
  可以单射进 `Fin (2^(B+1))`。这就是穷举搜索的候选集规模上界，
  不是口头断言，是 Lean 里检查过的。 -/

/-- 描述编码。 -/
def descCode (l : List Bool) : Nat := 2 ^ l.length + bitsToNat l

/-- 编码上界：长度 ≤ B 的描述编码 < 2^(B+1)。 -/
theorem descCode_lt {l : List Bool} {B : Nat} (h : l.length ≤ B) :
    descCode l < 2 ^ (B + 1) := by
  have hb : bitsToNat l < 2 ^ l.length := bitsToNat_lt l
  have h2 : 2 ^ (l.length + 1) = 2 ^ l.length * 2 := by rw [Nat.pow_succ]
  have hlt : descCode l < 2 ^ (l.length + 1) := by
    simp only [descCode]
    omega
  exact Nat.lt_of_lt_of_le hlt (two_pow_le_two_pow (by omega))

/-- 编码单射：区间 `[2^n, 2^(n+1))` 互不相交 + 同长寻址单射。 -/
theorem descCode_inj {B : Nat} {l₁ l₂ : List Bool}
    (h₁ : l₁.length ≤ B) (h₂ : l₂.length ≤ B)
    (he : descCode l₁ = descCode l₂) : l₁ = l₂ := by
  have hb₁ : bitsToNat l₁ < 2 ^ l₁.length := bitsToNat_lt l₁
  have hb₂ : bitsToNat l₂ < 2 ^ l₂.length := bitsToNat_lt l₂
  have hp₁ : 2 ^ (l₁.length + 1) = 2 ^ l₁.length * 2 := by rw [Nat.pow_succ]
  have hp₂ : 2 ^ (l₂.length + 1) = 2 ^ l₂.length * 2 := by rw [Nat.pow_succ]
  simp only [descCode] at he
  have hn : l₁.length = l₂.length := by
    rcases Nat.lt_trichotomy l₁.length l₂.length with hlt | heq | hgt
    · exfalso
      have hle : 2 ^ (l₁.length + 1) ≤ 2 ^ l₂.length := two_pow_le_two_pow (by omega)
      omega
    · exact heq
    · exfalso
      have hle : 2 ^ (l₂.length + 1) ≤ 2 ^ l₁.length := two_pow_le_two_pow (by omega)
      omega
  have hbEq : bitsToNat l₁ = bitsToNat l₂ := by
    rw [hn] at he
    omega
  exact bitsToNat_inj_of_length_eq hn hbEq

/-- **候选集规模引理**：长度 ≤ B 的描述空间可以单射进 `Fin (2^(B+1))`。
    这就是「穷举 2^(B+1) 个候选」这句断言的 Lean 版本。 -/
theorem desc_space_bound (B : Nat) :
    ∃ enc : (l : List Bool) → l.length ≤ B → Fin (2 ^ (B + 1)),
      ∀ (l₁ l₂ : List Bool) (h₁ : l₁.length ≤ B) (h₂ : l₂.length ≤ B),
        enc l₁ h₁ = enc l₂ h₂ → l₁ = l₂ := by
  refine ⟨fun l h => ⟨descCode l, descCode_lt h⟩, ?_⟩
  intro l₁ l₂ h₁ h₂ he
  exact descCode_inj h₁ h₂ (congrArg Fin.val he)

/-- 编码的具体值（对得上，不是空转）。 -/
example : descCode [] = 1 := rfl
example : descCode [true] = 3 := rfl
example : descCode [false] = 2 := rfl
example : descCode [true, false] = 5 := rfl

/-! ## §3 搜索成本的算术（主定理真正用到的部分） -/

/-- **搜索成本严格低于暴力**：若描述界与验证指数满足 `B + c + 3 ≤ n`，
    则「2^(B+1) 个候选 × 每个 2^(c+1) 步」的总成本 < 2^n。 -/
theorem search_bound {B c n : Nat} (h : B + c + 3 ≤ n) :
    2 ^ (B + 1) * 2 ^ (c + 1) < 2 ^ n := by
  have hEq : 2 ^ (B + 1) * 2 ^ (c + 1) = 2 ^ (B + c + 2) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hEq]
  have hstep : 2 ^ (B + c + 2) * 2 = 2 ^ ((B + c + 2) + 1) :=
    (Nat.pow_succ 2 (B + c + 2)).symm
  have hle : 2 ^ ((B + c + 2) + 1) ≤ 2 ^ n := two_pow_le_two_pow (by omega)
  have hpos : 0 < 2 ^ (B + c + 2) := Nat.two_pow_pos _
  calc
    2 ^ (B + c + 2) < 2 ^ (B + c + 2) * 2 := by omega
    _ = 2 ^ ((B + c + 2) + 1) := hstep
    _ ≤ 2 ^ n := hle

/-- gap 的直接推论：见证描述必须**严格短于**输入。 -/
theorem gap_implies_short {B c : Nat → Nat} {n : Nat}
    (h : B n + c n + 3 ≤ n) : B n < n := by
  omega

/-- 若描述不短于输入（多项式规模电路描述就是这种情形），gap 对每个 n 都不成立。 -/
theorem no_gap_of_long_descriptions {B c : Nat → Nat} (hB : ∀ n : Nat, n ≤ B n)
    (n : Nat) : ¬ (B n + c n + 3 ≤ n) := by
  intro h
  have := hB n
  omega

/-- 上述事实的全局形态：长描述 ⇒ 整条搜索路线的前提不可满足。 -/
theorem no_gap_uniformly {B c : Nat → Nat} (hB : ∀ n : Nat, n ≤ B n) :
    ¬ (∀ n : Nat, B n + c n + 3 ≤ n) := by
  intro h
  exact no_gap_of_long_descriptions hB 0 (h 0)

/-! ## §4 语言、电路类、NEXP（最小接口） -/

/-- 电路类接口。 -/
structure CircuitClass where
  InClass : (Nat → Bool) → Nat → Prop
  sizeBound : Nat → Nat

/-- `L ∈ C`（逐长度有正确计算的 C-电路）。 -/
def SubsetC (C : CircuitClass) (L : BinLang) : Prop :=
  ∀ n : Nat, ∃ f : Nat → Bool,
    C.InClass f n ∧ ∀ x : List Bool, x.length = n → (L x ↔ f (bitsToNat x) = true)

/-- NEXP 的单指数切片。 -/
def NEXP (NT : (Nat → Nat) → BinLang → Prop) (L : BinLang) : Prop :=
  ∃ k : Nat, NT (fun n => 2 ^ (n + k + 1)) L

/-- `NEXP ⊆ C`。 -/
def NEXPSubsetC (NT : (Nat → Nat) → BinLang → Prop) (C : CircuitClass) : Prop :=
  ∀ L : BinLang, NEXP NT L → SubsetC C L

/-- `NEXP ⊆ NTIME(fast)`。与 E1 的 `InFast` 同义，但**不做下标平移**
    （平移被吸收进 `fast` 本身；差别已在注释说明）。 -/
def InFast (NT : (Nat → Nat) → BinLang → Prop) (fast : Nat → Nat) : Prop :=
  ∀ L : BinLang, NEXP NT L → NT fast L

/-! ## §5 量化易见证与搜索接口

  `QuantEasyWitness` 只说三件事：正实例有短见证（`complete`）、短见证不撒谎
  （`sound`）、短见证验证起来便宜（`steps_bound`）。
  **不出现 `InFast`、不出现 `NEXPSubsetC`、不出现电路类。** -/

/-- 量化 easy witness：见证长度界 `B`、验证成本指数 `c`、验证器 `V`。 -/
structure QuantEasyWitness (NT : (Nat → Nat) → BinLang → Prop)
    (B c : Nat → Nat) (V : Nat → List Bool → List Bool → Bool) where
  /-- 验证器的运行步数（未解释的度量，界由 `steps_bound` 给出）。 -/
  steps : Nat → Nat → Nat → Nat
  /-- 长度 ≤ B n 的见证，验证耗时 ≤ 2^(c n + 1)。 -/
  steps_bound : ∀ (n : Nat) (d x : List Bool), d.length ≤ B n → x.length = n →
    steps n d.length x.length ≤ 2 ^ (c n + 1)
  /-- 完备性：NEXP 语言的正实例都有短见证。 -/
  complete : ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n →
    (L x → ∃ d : List Bool, d.length ≤ B n ∧ V n d x = true)
  /-- 可靠性：短见证只证明真命题。 -/
  sound : ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n →
    ((∃ d : List Bool, d.length ≤ B n ∧ V n d x = true) → L x)

/-- **搜索接口**（机器模型事实的接口化，唯一涉及 `NT` 语义的假设）：
    候选数 ≤ `N n`、每个验证 ≤ `2^(c n+1)` 步 ⇒ `NTIME (N n * 2^(c n+1))`。
    它不提及任何下界结论，只描述「非确定机穷举搜索」这一件事。 -/
def SearchRealizes (NT : (Nat → Nat) → BinLang → Prop) : Prop :=
  ∀ (B c : Nat → Nat) (V : Nat → List Bool → List Bool → Bool)
    (steps : Nat → Nat → Nat → Nat) (L : BinLang) (N : Nat → Nat),
    (∀ n : Nat, N n ≤ 2 ^ (B n + 1)) →
    (∀ (n : Nat) (x : List Bool), x.length = n →
      (L x ↔ ∃ d : List Bool, d.length ≤ B n ∧ V n d x = true)) →
    (∀ (n : Nat) (d x : List Bool), d.length ≤ B n → x.length = n →
      steps n d.length x.length ≤ 2 ^ (c n + 1)) →
    NT (fun n => N n * 2 ^ (c n + 1)) L

/-! ## §6 主定理 -/

/-- **量化版 Williams 条件式**：

    `NEXP ⊆ C → QuantEasyWitness`（第二步，量化版）
  + `SearchRealizes`（搜索是 NTIME 计算）
  + `B n + c n + 3 ≤ n`（**量化 gap**：见证描述 + 验证成本合起来仍短于输入）
  + 层级定理实例（NEXP 装不进任何 `< 2^n` 的时间界）
  ⇒ `¬ NEXP ⊆ C`。

  与 E1 不同，`hGap` 与 `search_bound` 在证明中被真正使用：
  结论类 `InFast` 是从见证结构**推**出来的，不是假设里写好的。 -/
theorem williams_quant
    (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop)
    (B c : Nat → Nat) (V : Nat → List Bool → List Bool → Bool)
    (hEW : NEXPSubsetC NT C → QuantEasyWitness NT B c V)
    (hSearch : SearchRealizes NT)
    (hGap : ∀ n : Nat, B n + c n + 3 ≤ n)
    (hTier : ∀ (fast : Nat → Nat), (∀ n : Nat, fast n < 2 ^ n) → ¬ InFast NT fast) :
    ¬ NEXPSubsetC NT C := by
  intro hsub
  obtain ⟨steps, hsteps, hcomp, hsound⟩ := hEW hsub
  have hfast : ∀ n : Nat, 2 ^ (B n + 1) * 2 ^ (c n + 1) < 2 ^ n :=
    fun n => search_bound (hGap n)
  refine hTier (fun n => 2 ^ (B n + 1) * 2 ^ (c n + 1)) hfast ?_
  intro L hNEXP
  have hiff : ∀ (n : Nat) (x : List Bool), x.length = n →
      (L x ↔ ∃ d : List Bool, d.length ≤ B n ∧ V n d x = true) := by
    intro n x hx
    exact ⟨hcomp L hNEXP n x hx, hsound L hNEXP n x hx⟩
  exact hSearch B c V steps L (fun n => 2 ^ (B n + 1))
    (fun n => Nat.le_refl _) hiff hsteps

/-- **负结果（本卡的主要产出）**：
    若 `NEXP ⊆ C`，则带 gap 的量化易见证**不存在**。
    换言之：`NEXP ⊆ C` 与「NEXP 有短于输入的、便宜的见证」不可共存。 -/
theorem no_quant_easy_witness_of_superset
    (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop)
    (hSub : NEXPSubsetC NT C)
    (hSearch : SearchRealizes NT)
    (hTier : ∀ (fast : Nat → Nat), (∀ n : Nat, fast n < 2 ^ n) → ¬ InFast NT fast)
    (B c : Nat → Nat) (V : Nat → List Bool → List Bool → Bool)
    (q : QuantEasyWitness NT B c V) :
    ¬ (∀ n : Nat, B n + c n + 3 ≤ n) := by
  intro hgap
  exact williams_quant C NT B c V (fun _ => q) hSearch hgap hTier hSub

/-- 只吃 easy witness（不追它从哪来）的最简形态。 -/
theorem williams_from_quant_easy_witness
    (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop)
    (B c : Nat → Nat) (V : Nat → List Bool → List Bool → Bool)
    (q : QuantEasyWitness NT B c V)
    (hSearch : SearchRealizes NT)
    (hGap : ∀ n : Nat, B n + c n + 3 ≤ n)
    (hTier : ∀ (fast : Nat → Nat), (∀ n : Nat, fast n < 2 ^ n) → ¬ InFast NT fast) :
    ¬ NEXPSubsetC NT C :=
  williams_quant C NT B c V (fun _ => q) hSearch hGap hTier

/-! ## §7 防退化 / 非空性检查 -/

/-- 恒假类。 -/
def botClass : CircuitClass := ⟨fun _ _ => False, fun _ => 0⟩

/-- 恒真类（玩具，不是 P/poly 的模型）。 -/
def topClass : CircuitClass := ⟨fun _ _ => True, fun _ => 0⟩

theorem subsetC_top (L : BinLang) : SubsetC topClass L := by
  classical
  intro n
  refine ⟨fun m => decide (∃ x : List Bool, x.length = n ∧ bitsToNat x = m ∧ L x), trivial, ?_⟩
  intro x hx
  simp only [decide_eq_true_eq]
  constructor
  · intro hL
    exact ⟨x, hx, rfl, hL⟩
  · rintro ⟨y, hy, hbits, hL⟩
    have hyx : y = x := bitsToNat_inj_of_length_eq (hy.trans hx.symm) hbits
    simpa [hyx] using hL

/-- 结论可以为假：`NEXP ⊆ topClass` 无条件成立，所以主定理不是恒真废话
    （它必须靠 `hTier` 才成立，而 `hTier` 对 `NT := 全语言` 是假的）。 -/
theorem nexpSubsetC_top (NT : (Nat → Nat) → BinLang → Prop) :
    NEXPSubsetC NT topClass :=
  fun L _ => subsetC_top L

/-- 空 NEXP：`QuantEasyWitness` 结构**可居住**（字段前提空，全部成立）。 -/
def emptyNT : (Nat → Nat) → BinLang → Prop := fun _ _ => False

def quantEasyWitness_empty (B c : Nat → Nat) (V : Nat → List Bool → List Bool → Bool) :
    QuantEasyWitness emptyNT B c V where
  steps := fun _ _ _ => 0
  steps_bound := by intro n d x _ _; exact Nat.zero_le _
  complete := by
    intro L hN n x _
    exact absurd hN (by rintro ⟨k, hk⟩; exact hk)
  sound := by
    intro L hN n x _
    exact absurd hN (by rintro ⟨k, hk⟩; exact hk)

/-- 全语言 NT：`SearchRealizes` 接口**相容**（结论恒真，不矛盾）。 -/
theorem searchRealizes_top : SearchRealizes (fun _ _ => True) := by
  intro B c V steps L N _ _ _
  trivial

/-- `NontrivialSAT` 类的非空性检查（与 E1 对齐的最小型）：恒假类上没有电路。 -/
theorem subsetC_bot (L : BinLang) : ¬ SubsetC botClass L := by
  intro h
  obtain ⟨f, hf, -⟩ := h 0
  exact hf

/-! ## §8 诚实登记

  1. `hEW` 仍未证明。文献里它由 IKW 的 easy witness lemma 提供，前提是
     `NEXP ⊆ C ⊆ P/poly`；形式化它需要「非确定机 + 见证枚举 + 电路求值」整条机器层，
     本仓库的 TM 形式化不覆盖 NTM 时间类。**本卡没有假装它自动成立。**
  2. `hSearch` 是接口：它把「穷举 `N` 个候选 × 每个 `2^(c+1)` 步」写成 NTIME 上界。
     这是标准事实，但需要 NTM 时间类的形式化才能证明；在这里它是显式假设，
     且**不提及任何下界结论**。
  3. `hTier` 是层级定理实例（`NTIME(f) ⊊ NEXP` 对 `f = o(2^n)`）。数学上已知为真，
     形式化需要 NTM 层级定理，仓库没有。
  4. **量化缺口是真的**：`no_gap_of_long_descriptions` 说明只要 `B n ≥ n`，
     整条路线的 gap 不成立。多项式规模电路描述正是 `B n ≥ n`，
     所以「把电路描述当见证、暴力枚举」对 ACC⁰ 定量上不可行。
     Williams 2011 通过 ACC⁰ 的 SAT 算法（代数化）绕开这一点——那不在本卡范围内，
     也不是本卡声称能做到的。
  5. 因此本卡的结论是：一条**非循环**的条件式 + 一个**机器可检验的负结果**
     （搜索路线对长描述类必死），而不是 `NEXP ⊄ ACC⁰`。
-/

/-! ## §9 公理自检（编译时打印） -/

#print axioms williams_quant
#print axioms no_quant_easy_witness_of_superset
#print axioms williams_from_quant_easy_witness
#print axioms search_bound
#print axioms desc_space_bound
#print axioms descCode_inj
#print axioms quantEasyWitness_empty
#print axioms searchRealizes_top

end RouteWilliams2
end PvsNP
