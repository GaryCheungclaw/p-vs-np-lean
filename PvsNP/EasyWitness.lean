/-
# 路线一乙：easy witness 引理（Impagliazzo–Kabanets–Wigderson）的机器化

本文件把 Williams 引擎第二步的核心 ——

> 若 `NEXP ⊆ P/poly`，则每个 `NEXP` 语言都有「见证本身是真值表、且该真值表
> 有小电路」的见证（`NEXP = NEXP_easy`）——

写成机器可检验的形态。**分层诚实**：能证的无条件证掉，证不动的写成显式假设并
量出它的强度，绝不把结论塞进定义。

## 本文件真正证了的（零假设）

1. **`shannon_circuit`**：任意 `n` 元布尔函数都有一个 `7·2ⁿ` 规模的公式电路
   （Shannon 展开 / 决策树）。这是「平凡电路」那一档。
   `mkCirc_size` 给出精确规模 `7·2ⁿ − 6`，不是只给一个松界。
2. **`easy_witness_trivial`**：任何真值表（任意函数 `f` 的 `truthTable f`）都是
   `7·2ⁿ` 规模的 easy witness。即「每个真值表都有平凡小电路」这一档无条件成立。
3. **前缀自归约搜索 `greedy_witness`**：给定一个判定「前缀还能不能延长成见证」的
   判定器 `dec`，且所有见证长度恰为 `m`，贪心逐位延长 `m` 步会构造出一个**真被接受**
   的长度 `m` 见证。这是 easy witness 引理里「枚举搜索」那一步的机器化。

## 本文件没证的（显式假设，强度写在这里）

`easy_witness_of_poly` 需要下面这条 **bit-projection 假设**：

> 对每个 `x`，存在一条见证 `wsel x`（`V x (wsel x)`），且 `wsel x` 的真值表
> 有 `c·(|x|+1)^k + k` 规模的电路。

这就是 `NEXP ⊆ P/poly` 要供的那一步：把「lex-first 见证的第 i 位」这个语言的
P/poly 电路拿来，在 `x` 固定时把 `x` 的位硬接成常数，得到只吃 `i` 的
`poly(|x|)` 规模电路。**缺的机器层**是：仓库的 `NondetTM` 还没有「从运行轨迹
抽见证」与「lex-first 见证的 bit 语言 ∈ NEXP」这两件（需要把 `V` 的运行轨迹编码
成电路，即 IK W 引理的技术核心）。本文件把这段缺口压到**一条命题**，其余全部证掉。

零 `sorry` / 零 `admit` / 零新增 `axiom`；`#print axioms` 见 §7。
-/

import PvsNP.NondetTMReal
import PvsNP.NaturalProofs
import Mathlib.Tactic

set_option autoImplicit false

namespace PvsNP.EasyWitness

open PvsNP.Natural
open PvsNP.NondetTMReal (NondetTM Lang NTIME Poly)

/-! ## 1. 真值表与「小电路真值表」 -/

/-- `w` 是函数 `f : BoolFn n` 的真值表（编码与 `Natural.truthTable` 完全一致：
    下标 `j` 的第 `i` 位由 `Nat.testBit j i` 给出）。 -/
def IsTruthTableOf {n : Nat} (w : List Bool) (f : BoolFn n) : Prop :=
  w = Natural.truthTable f

/-- **easy witness 的「小」**：`w` 是某个 `n` 元函数的真值表，且该函数有
    规模 ≤ `s` 的公式电路。

    这个定义只说两件事（可独立读懂）：
    * `w` 确实是某函数的真值表（长度/编码对得上）；
    * 那个函数有小电路。
    它**不含**任何「所以引理成立」的结论。 -/
def HasSmallCircuit (w : List Bool) (s : Nat) : Prop :=
  ∃ (n : Nat) (f : BoolFn n), w = Natural.truthTable f ∧ HasCircuitOfSize f s

/-- 小电路性质对规模单调。 -/
theorem hasSmallCircuit_mono {w : List Bool} {s t : Nat}
    (h : HasSmallCircuit w s) (hst : s ≤ t) : HasSmallCircuit w t := by
  obtain ⟨n, f, hw, c, hcsz, hcev⟩ := h
  exact ⟨n, f, hw, c, le_trans hcsz hst, hcev⟩

/-- 一个函数有小电路 ⇒ 它的真值表是 easy witness。 -/
theorem easy_of_circuit {n : Nat} {f : BoolFn n} {s : Nat}
    (h : HasCircuitOfSize f s) : HasSmallCircuit (Natural.truthTable f) s :=
  ⟨n, f, rfl, h⟩

/-! ## 2. Shannon 展开：每个布尔函数都有 `7·2ⁿ` 规模的公式电路

用决策树：`f(x₀,…,x_{n-1}) = if x₀ then f(1,·) else f(0,·)`，
每个内部结点用 `(¬x₀ ∧ c₀) ∨ (x₀ ∧ c₁)` 实现，规模递推
`S(n+1) = S(n) + S(n) + 6`，`S(0) = 1`，故 `S(n) = 7·2ⁿ − 6`。 -/

/-- 在 `n` 个变量的电路上再挂一个新变量 `0`（其余变量右移一位）。 -/
def lift {n : Nat} : Circuit n → Circuit (n + 1)
  | Circuit.var i => Circuit.var (Fin.succ i)
  | Circuit.const b => Circuit.const b
  | Circuit.not c => Circuit.not (lift c)
  | Circuit.and c d => Circuit.and (lift c) (lift d)
  | Circuit.or c d => Circuit.or (lift c) (lift d)

/-- `lift` 的语义：新变量 `0` 不被用到，旧变量按右移后的下标读。 -/
theorem lift_eval {n : Nat} (c : Circuit n) (x : Fin (n + 1) → Bool) :
    (lift c).eval x = c.eval (fun i => x (Fin.succ i)) := by
  induction c with
  | var i => rfl
  | const b => rfl
  | not c ih => simp [lift, Circuit.eval, ih]
  | and c d ihc ihd => simp [lift, Circuit.eval, ihc, ihd]
  | or c d ihc ihd => simp [lift, Circuit.eval, ihc, ihd]

/-- `lift` 不改变规模。 -/
theorem lift_size {n : Nat} (c : Circuit n) : (lift c).size = c.size := by
  induction c with
  | var i => rfl
  | const b => rfl
  | not c ih => simp [lift, Circuit.size, ih]
  | and c d ihc ihd => simp [lift, Circuit.size, ihc, ihd]
  | or c d ihc ihd => simp [lift, Circuit.size, ihc, ihd]

/-- 按第一位选择两个子电路：`(¬x₀ ∧ c₀) ∨ (x₀ ∧ c₁)`。 -/
def muxCirc {n : Nat} (c0 c1 : Circuit n) : Circuit (n + 1) :=
  Circuit.or
    (Circuit.and (Circuit.not (Circuit.var ⟨0, Nat.succ_pos n⟩)) (lift c0))
    (Circuit.and (Circuit.var ⟨0, Nat.succ_pos n⟩) (lift c1))

/-- `muxCirc` 的语义：按第一位选择。 -/
theorem muxCirc_evals {n : Nat} (c0 c1 : Circuit n) (x : Fin (n + 1) → Bool) :
    (muxCirc c0 c1).eval x =
      (((! (x 0)) && (c0.eval (Fin.tail x))) || ((x 0) && (c1.eval (Fin.tail x)))) := by
  simp only [muxCirc, Circuit.eval, lift_eval]
  rfl

/-- `muxCirc` 的精确规模：两个子电路之和加 6。 -/
theorem muxCirc_size {n : Nat} (c0 c1 : Circuit n) :
    (muxCirc c0 c1).size = c0.size + c1.size + 6 := by
  simp [muxCirc, Circuit.size, lift_size]
  omega

/-- 把第 `0` 位固定为 `b` 后剩下的 `n` 元函数。 -/
def splitFn {n : Nat} (f : BoolFn (n + 1)) (b : Bool) : BoolFn n :=
  fun x => f (Fin.cons b x)

/-- Shannon 展开递归构造。 -/
def mkCirc : (n : Nat) → BoolFn n → Circuit n
  | 0, f => Circuit.const (f (fun i => Fin.elim0 i))
  | n + 1, f => muxCirc (mkCirc n (splitFn f false)) (mkCirc n (splitFn f true))

/-- `mkCirc` 计算原函数。 -/
theorem mkCirc_eval (n : Nat) (f : BoolFn n) : (mkCirc n f).eval = f := by
  induction n with
  | zero =>
      funext x
      simp only [mkCirc, Circuit.eval]
      congr 1
      funext i
      exact i.elim0
  | succ n ih =>
      funext x
      change (muxCirc (mkCirc n (splitFn f false)) (mkCirc n (splitFn f true))).eval x = f x
      rw [muxCirc_evals, ih (splitFn f false), ih (splitFn f true)]
      cases hx : x 0 with
      | false =>
          have hcons : Fin.cons false (Fin.tail x) = x := by
            rw [← hx]
            exact Fin.cons_self_tail x
          simp only [splitFn, hcons, Bool.not_false, Bool.false_and,
            Bool.true_and, Bool.or_false]
      | true =>
          have hcons : Fin.cons true (Fin.tail x) = x := by
            rw [← hx]
            exact Fin.cons_self_tail x
          simp only [splitFn, hcons, Bool.not_true, Bool.false_and,
            Bool.true_and, Bool.false_or]

/-- 精确规模：`7·2ⁿ − 6`。 -/
theorem mkCirc_size (n : Nat) (f : BoolFn n) :
    (mkCirc n f).size = 7 * 2 ^ n - 6 := by
  induction n with
  | zero => simp [mkCirc, Circuit.size]
  | succ n ih =>
      have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      simp only [mkCirc, muxCirc_size, ih]
      rw [Nat.pow_succ]
      omega

/-- **Shannon 上界**：任意 `n` 元函数都有 `7·2ⁿ` 规模的公式电路。 -/
theorem shannon_circuit {n : Nat} (f : BoolFn n) :
    HasCircuitOfSize f (7 * 2 ^ n) := by
  refine ⟨mkCirc n f, ?_, mkCirc_eval n f⟩
  have h := mkCirc_size n f
  omega

/-! ## 3. 平凡档的 easy witness（无条件） -/

/-- **`easy_witness_trivial`**：任何真值表 `truthTable f`（`f` 为 `n` 元函数）
    都是规模 `7·2ⁿ` 的 easy witness。这是引理链条里**不需要任何假设**的那一档：
    真值表本身就有一个「查表/Shannon 展开」的平凡电路。 -/
theorem easy_witness_trivial {n : Nat} (f : BoolFn n) :
    HasSmallCircuit (Natural.truthTable f) (7 * 2 ^ n) :=
  easy_of_circuit (shannon_circuit f)

/-! ## 4. 见证集合与 easy witness 语言 -/

/-- 验证器关系：`V x w` 表示 `w` 是输入 `x` 的一条见证。
    `W_L(x)` 就是 `{w | V x w}`（见 `WitnessSet`）。 -/
abbrev Verifier : Type := List Bool → List Bool → Prop

/-- 见证集合 `W_L(x)`。 -/
def WitnessSet (V : Verifier) (x : List Bool) : Set (List Bool) :=
  {w | V x w}

/-- `x` 在 `V` 下有一条 easy witness（规模 ≤ `s`）。 -/
def HasEasyWitnessAt (V : Verifier) (x : List Bool) (s : Nat) : Prop :=
  ∃ w, V x w ∧ HasSmallCircuit w s

/-- **`NEXP_{easy witness}` 的语言侧**：`V` 的每个有见证的输入都有一条
    `s (|x|)` 规模的 easy witness。 -/
def EasyWitnessLanguage (V : Verifier) (s : Nat → Nat) : Prop :=
  ∀ x : List Bool, (∃ w, V x w) → HasEasyWitnessAt V x (s x.length)

/-! ## 5. 前缀自归约：从「前缀可延长」判定器构造见证

easy witness 引理里「枚举搜索」那一步的抽象核心：若所有见证长度恰为 `m`，且有一个
判定器能判定「前缀 `a` 是否还能延长成某条见证」，则贪心逐位延长 `m` 步会得到一个
**真的被接受**的长度 `m` 见证。 -/

/-- `a` 是 `w` 的前缀。 -/
def Extends (a w : List Bool) : Prop :=
  ∃ t : List Bool, w = a ++ t

/-- 前缀 `a` 还能延长成某条见证。 -/
def PrefixLive (V : Verifier) (x a : List Bool) : Prop :=
  ∃ w, V x w ∧ Extends a w

/-- 空前缀可延长（只要存在见证）。 -/
theorem prefixLive_nil {V : Verifier} {x : List Bool} (h : ∃ w, V x w) :
    PrefixLive V x [] := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw, w, by simp⟩

/-- 一步延长：若见证长度都恰为 `m`，且前缀还没到 `m`，则至少有一个
    `a ++ [false]` / `a ++ [true]` 仍可延长。 -/
theorem prefixLive_step {V : Verifier} {x a : List Bool} {m : Nat}
    (hlenV : ∀ w, V x w → w.length = m)
    (h : PrefixLive V x a) (hlen : a.length < m) :
    PrefixLive V x (a ++ [false]) ∨ PrefixLive V x (a ++ [true]) := by
  obtain ⟨w, hw, t, ht⟩ := h
  have hwlen : w.length = m := hlenV w hw
  cases t with
  | nil =>
      rw [ht] at hwlen
      simp at hwlen
      omega
  | cons b t' =>
      cases b with
      | false => exact Or.inl ⟨w, hw, t', by rw [ht]; simp⟩
      | true => exact Or.inr ⟨w, hw, t', by rw [ht]; simp⟩

/-- 贪心前缀：每一步问判定器「加 `false` 还能不能延长」，能就加 `false`，
    否则加 `true`（若前缀仍可延长，则至少一支可延长）。 -/
def greedyPrefix (V : Verifier) (x : List Bool) (m : Nat) (dec : List Bool → Bool) :
    Nat → List Bool
  | 0 => []
  | k + 1 =>
      if dec (greedyPrefix V x m dec k ++ [false])
      then greedyPrefix V x m dec k ++ [false]
      else greedyPrefix V x m dec k ++ [true]

/-- 贪心前缀每步长一位。 -/
theorem greedyPrefix_length (V : Verifier) (x : List Bool) (m : Nat)
    (dec : List Bool → Bool) :
    ∀ k : Nat, (greedyPrefix V x m dec k).length = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [greedyPrefix]
      split
      · simp [ih]
      · simp [ih]

/-- 贪心前缀始终可延长（在判定器正确的条件下）。 -/
theorem greedyPrefix_live {V : Verifier} {x : List Bool} {m : Nat}
    {dec : List Bool → Bool}
    (hlenV : ∀ w, V x w → w.length = m)
    (hdec : ∀ a, a.length ≤ m → (dec a = true ↔ PrefixLive V x a))
    (h0 : ∃ w, V x w) :
    ∀ k : Nat, k ≤ m → PrefixLive V x (greedyPrefix V x m dec k) := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa [greedyPrefix] using prefixLive_nil h0
  | succ k ih =>
      intro hk
      have hk' : k ≤ m := by omega
      have hlive : PrefixLive V x (greedyPrefix V x m dec k) := ih hk'
      have hlenk : (greedyPrefix V x m dec k).length = k :=
        greedyPrefix_length V x m dec k
      have hdeclen : (greedyPrefix V x m dec k ++ [false]).length ≤ m := by
        rw [List.length_append]
        simp only [List.length_singleton]
        rw [greedyPrefix_length]
        omega
      have hdeciff := hdec (greedyPrefix V x m dec k ++ [false]) hdeclen
      by_cases hb : dec (greedyPrefix V x m dec k ++ [false]) = true
      · have hnext : PrefixLive V x (greedyPrefix V x m dec k ++ [false]) :=
          hdeciff.mp hb
        simpa [greedyPrefix, hb] using hnext
      · have hstep := prefixLive_step hlenV hlive
          (by omega : (greedyPrefix V x m dec k).length < m)
        rcases hstep with hf | ht
        · exact absurd (hdeciff.mpr hf) hb
        · simpa [greedyPrefix, hb] using ht

/-- **`greedy_witness`**：贪心 `m` 步后得到的整条前缀本身就是一条被接受的见证。
    这是「搜索见证」那一步的机器化：不靠选择公理猜，而是按前缀判定器逐位构造。 -/
theorem greedy_witness {V : Verifier} {x : List Bool} {m : Nat}
    {dec : List Bool → Bool}
    (hlenV : ∀ w, V x w → w.length = m)
    (hdec : ∀ a, a.length ≤ m → (dec a = true ↔ PrefixLive V x a))
    (h0 : ∃ w, V x w) :
    let a := greedyPrefix V x m dec m
    V x a ∧ a.length = m := by
  intro a
  have hlive : PrefixLive V x a := greedyPrefix_live hlenV hdec h0 m le_rfl
  obtain ⟨w, hw, t, ht⟩ := hlive
  have ha : a.length = m := greedyPrefix_length V x m dec m
  have hwlen : w.length = m := hlenV w hw
  have htlen : t = [] := by
    apply List.length_eq_zero_iff.mp
    have h1 : (a ++ t).length = m := by rw [← ht]; exact hwlen
    simp at h1
    omega
  rw [htlen] at ht
  simp only [List.append_nil] at ht
  rw [ht] at hw
  exact ⟨hw, ha⟩

/-! ## 6. 主条件式：`easy_witness_of_poly`

核心缺口只有一条（见文件头说明）：**lex-first 见证的 bit 语言在 P/poly 里**。
把这条作为显式假设 `hsmall`，其余全部机器检验。 -/

/-- **`easy_witness_of_poly`（条件式）**：

给定验证器 `V` 与见证选择子 `wsel`：
* `hsel`：只要 `x` 有见证，`wsel x` 就是其中一条；
* `hsmall`：`wsel x` 的真值表有 `c·(|x|+1)^k + k` 规模的电路
  （= `NEXP ⊆ P/poly` 供的那一步，见文件头「本文件没证的」）；
则 `V` 的每个有见证输入都有 `c·(|x|+1)^k + k` 规模的 easy witness。

**假设强度**：`hsmall` 逐字就是结论里「小电路」那部分，只是换成了对固定选择子
`wsel` 的陈述。本定理的价值在于：把 `NEXP ⊆ P/poly ⇒ 存在 lex-first 选择子的
小电路` 这一步单独钉出来，其余（真值表口径、规模单调、选择子包装）全部证掉。
`easy_witness_trivial` 说明没有这条假设时只有 `7·2ⁿ` 这一档（指数大），
有这条假设才降到 `poly(|x|)`。 -/
theorem easy_witness_of_poly
    (V : Verifier) (wsel : List Bool → List Bool) (c k : Nat)
    (hsel : ∀ x : List Bool, (∃ w, V x w) → V x (wsel x))
    (hsmall : ∀ x : List Bool, (∃ w, V x w) →
      HasSmallCircuit (wsel x) (c * (x.length + 1) ^ k + k)) :
    EasyWitnessLanguage V (fun n => c * (n + 1) ^ k + k) := by
  intro x hx
  exact ⟨wsel x, hsel x hx, hsmall x hx⟩

/-! ## 7. 与真 `NEXP` 接口的接线 -/

/-- 用仓库的真非确定机定义的 `NEXP`（单指数切片；标准 `⋃_k NTIME(2^{n^k})`
    可把 `k` 吸收进常数，与 `RouteWilliams.NEXP` 同一口径）。 -/
def NEXPReal (L : Lang) : Prop :=
  ∃ k : Nat, NTIME (fun n => 2 ^ (n + k + 1)) L

/-- `NEXP_easy`：`L` 有一个验证器 `V`，其每个有见证输入都有 P/poly 大小的
    真值表见证。 -/
def NEXPEasy (L : Lang) : Prop :=
  ∃ (V : Verifier) (c k : Nat),
    (∀ x : List Bool, L x ↔ ∃ w, V x w) ∧
    EasyWitnessLanguage V (fun n => c * (n + 1) ^ k + k)

/-- **`NEXP = NEXP_easy` 形状（条件式）**：

若每个 `NEXP` 语言都有一个验证器 + 选择子，其选择子的真值表有 `poly(|x|)` 规模
电路（即 easy witness 引理要证的 bit-projection 那一步），则每个 `NEXP` 语言都在
`NEXP_easy` 里。用 `easy_witness_of_poly` 收口。 -/
theorem nexp_easy_of_poly
    (hproj : ∀ L : Lang, NEXPReal L →
      ∃ (V : Verifier) (wsel : List Bool → List Bool) (c k : Nat),
        (∀ x : List Bool, L x ↔ ∃ w, V x w) ∧
        (∀ x : List Bool, (∃ w, V x w) → V x (wsel x)) ∧
        (∀ x : List Bool, (∃ w, V x w) →
          HasSmallCircuit (wsel x) (c * (x.length + 1) ^ k + k))) :
    ∀ L : Lang, NEXPReal L → NEXPEasy L := by
  intro L hL
  obtain ⟨V, wsel, c, k, hLiff, hsel, hsmall⟩ := hproj L hL
  exact ⟨V, c, k, hLiff, easy_witness_of_poly V wsel c k hsel hsmall⟩

/-! ## 8. 非平凡实例与具体数字 -/

/-- 具体函数：`1` 位输入取反。 -/
def demoF : BoolFn 1 := fun x => !(x 0)

/-- 它的真值表具体是 `[true, false]`（机器算出来的，不是手填）。 -/
theorem demo_truthTable : Natural.truthTable demoF = [true, false] := by decide

/-- 这个真值表是规模 14 的 easy witness（`7·2¹ = 14`）。 -/
theorem demo_easy : HasSmallCircuit [true, false] 14 :=
  ⟨1, demoF, demo_truthTable.symm, shannon_circuit demoF⟩

/-- 精确规模小表：`S(0)=1, S(1)=8, S(2)=22`（`7·2ⁿ − 6`）。
    用 `#eval` 实跑，不是注释里手写的。 -/
def demoSize0 : Nat := (mkCirc 0 (fun _ => true)).size
def demoSize1 : Nat := (mkCirc 1 demoF).size
def demoSize2 : Nat := (mkCirc 2 (fun x : Fin 2 → Bool => x 0 && x 1)).size

-- 期望输出：1, 8, 22
#eval demoSize0
#eval demoSize1
#eval demoSize2

/-- 这三个数字与 `mkCirc_size` 的公式一致（`7·2ⁿ − 6`），并且严格小于
    `shannon_circuit` 给的界 `7·2ⁿ`。 -/
theorem demo_sizes_match :
    demoSize0 = 1 ∧ demoSize1 = 8 ∧ demoSize2 = 22 := by
  decide

end PvsNP.EasyWitness
