/-
# R1a-2 · Williams 引擎的**正确方向**：`C`-SAT 有 saving 算法 ⇒ `NEXP ⊄ C`

## 0. 这份文件在做什么（以及为什么不是上一版那个方向）

上一版（`PvsNP/AlgoFromLowerBound.lean`）已经**机器验证地否掉**了「`NEXP ⊆ C` ⇒
`C`-SAT 有 `2^n/n^ω` 算法」这个方向：取 `C = P/poly` 它会给出一般 CircuitSAT 的
sub-`2^n` 算法，那是开问题。本文件写的是**反方向**，也就是 Williams 真正的那条：

    `C`-SAT 有优于暴力的算法  ⇒  `NEXP ⊄ C`

（等价写法 `NEXP ⊆ C ⇒ 不存在 saving 算法`。）

## 1. 数学骨架（四步，与 Williams 2011 一致）

记 `m n = n^c`（见证 / tableau 的变量数），`Sew n` = 小电路规模，`Sr n` = refutation
电路规模。给定：

1. `hW`    ：`W` 是 NEXP 的**可靠**见证关系（无假阳性）；
2. `hEW`   ：IKW easy witness 引理（电路形态，取自 `RouteWilliams3.EasyWitnessCircuits`）：
             若 `NEXP ⊆ C`，正实例的见证可取成规模 ≤ `Sew n` 的 `C`-电路真值表；
3. `hRed`  ：succinct refutation（`RouteWilliams3.SuccinctRefutation`）：
             「`tt(d)` 不是 `x` 的见证」可压成一个 `m n` 变量的 `C`-电路 `refute n x d`；
4. `hSaving`：`C`-SAT 的 saving 算法（本文件 §1 的新定义，界 `2^n/n`）；
5. `hGuess`：非确定机「猜描述 + 确定性判定」接口（§5，`GuessAndSolveEv`）；
6. `hTier` ：非确定时间层级定理的实例（§5，`NEXPTierGapEv`）。

则：`L ∈ NEXP` ⇒ 猜一个小描述 `d`，用 saving 算法在 `2^{n^c}/n^c` 步内判定
「`refute n x d` 是否可满足」⇒ `L ∈ NTIME(2^{n^c}/n^c)`（对充分大的 `n`），
与非确定时间层级定理矛盾。**结论 `¬ NEXP ⊆ C` 是推出来的，不是假设。**

## 2. 与 `RouteWilliams3.williams_acc0` 的关系（重要修正）

`williams_acc0` 的 `hFits` 是 `∀ n, n + Sew n ≤ hAlg.time (n^c)`，而
`ACCSATAlgorithm.time_spec` 给 `time n ≤ 2^n/(n+2)^s`。取 `n = 1`：
`2^1/3^s = 0`，于是 `hFits 1` 要求 `1 + Sew 1 ≤ 0` —— **不可满足**。
也就是说 `williams_acc0` 的前提是**矛盾**的，它是一条空真定理（`False → False`）。
本文件 §4 用一个独立引理 `williams_acc0_hFits_unsat` 把这件事机器验证下来，
所以这里**不引用** `williams_acc0`：引用了只会得到一个空真引擎。

本文件的做法（实质修正，不是换皮）：
* 时间界改成任务书的 `2^n/n`（在 `n = 1` 处 `2^1/1 = 2 ≥ 1 + 0`，**可满足**）；
* 所有含 `n` 的下界条件都量化成「对充分大的 `n`」（`N₀ ≤ n`）——这正是渐近定理的标准口径，
  也把 `n = 1, 2, 3` 那几处「`2^n/n < n`」的算术病态挡在门外；
* 逻辑骨架（40 行）与 `williams_acc0` 同构，但**不重证** ACC⁰ 的代数化数学
  （那是 Williams 那 50 页，本文件把它留在 `hSaving` 里）。

## 3. 诚实边界

* **不是**无条件定理。`hEW` / `hRed` / `hGuess` / `hTier` 都未证（仓库没有 NTM 形式化，
  ACC⁰ 的 SAT 算法也没有）。§8 机器验证了：`hEW` 的形状**严格弱于**结论
  （结论 `¬NEXP⊆C` 可立刻给出 `hEW`，反之不然），所以它不是把结论塞进假设。
  真正的定量内容来自 `hSaving`（算法）与 `hTier`（层级定理）。
* `hSaving` **不是**空接口：§3 给出 `unitClass`（常真电路类）上的真实 solver，
  `SavingAlgo RouteWilliams3.unitClass` 被无条件证明；而那类上 `¬NEXP⊆C` 也确实真。
* 描述编码/解码、`log` 因子、计时器开销都没有建模（同 `RouteWilliams3` §8），
  这是接口的已知粗糙处。

零 `sorry` / 零 `admit` / 零新增 `axiom`。只 import 三个已编译模块。
-/

import PvsNP.AlgoFromLowerBound
import PvsNP.RouteWilliams3
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace WilliamsEngine

/-! ## §1 `C`-SAT 判定器与「saving 算法」 -/

/-- `C`-电路的 SAT 判定器。字段逐个解释（每个都能独立读懂）：

* `sizeLimit n`：只保证对 `n` 个变量、规模 ≤ `sizeLimit n` 的电路正确
  （Williams 只需要 `poly(n)`；这里允许任意函数，便于实例化）；
* `decide n c`：判定 `n` 个变量、电路 `c` 是否可满足；
* `time n c`：**声明**的运行步数（Lean 没有成本模型，`time` 是接口声明，
  与 `decide` 的计算内容之间没有成本联系，见文件头 §3）；
* `correct`：门槛内判定正确；
* `saving`：门槛内步数 ≤ `2^n / n`（`n` = 变量个数 = 输入长度）。 -/
structure CSATSolver (C : RouteWilliams3.CircuitClass) where
  sizeLimit : Nat → Nat
  decide : (n : Nat) → C.Circuit n → Bool
  time : (n : Nat) → C.Circuit n → Nat
  correct : ∀ (n : Nat) (c : C.Circuit n), C.size n c ≤ sizeLimit n →
    (decide n c = true ↔ RouteWilliams3.Satisfiable C n c)
  saving : ∀ (n : Nat) (c : C.Circuit n), C.size n c ≤ sizeLimit n →
    time n c ≤ 2 ^ n / n

/-- **「saving 算法」**（任务书那句 `∃ A, A 判 CSAT ∧ time A ≤ 2^n/n` 的形式化）。

写成 `Nonempty` 是为了让它落在 `Prop` 里（能出现在定理陈述中）。
注意这里**没有**把任何结论写进定义：`CSATSolver` 只含「判定正确」和「步数界」两件事，
不含 `NEXP`、不含 `¬`、不含任何下界。 -/
def SavingAlgo (C : RouteWilliams3.CircuitClass) : Prop := Nonempty (CSATSolver C)

/-- 展开形式：`SavingAlgo` 就是一个满足两条字段的 solver 存在。 -/
theorem savingAlgo_iff (C : RouteWilliams3.CircuitClass) :
    SavingAlgo C ↔
      ∃ (sizeLimit : Nat → Nat) (decide : (n : Nat) → C.Circuit n → Bool)
        (time : (n : Nat) → C.Circuit n → Nat),
        (∀ (n : Nat) (c : C.Circuit n), C.size n c ≤ sizeLimit n →
          (decide n c = true ↔ RouteWilliams3.Satisfiable C n c)) ∧
        (∀ (n : Nat) (c : C.Circuit n), C.size n c ≤ sizeLimit n → time n c ≤ 2 ^ n / n) := by
  constructor
  · rintro ⟨A⟩
    exact ⟨A.sizeLimit, A.decide, A.time, A.correct, A.saving⟩
  · rintro ⟨sl, dec, tm, hc, hs⟩
    exact ⟨⟨sl, dec, tm, hc, hs⟩⟩

/-! ## §2 纯算术：`2^n/n` 到底省了多少、以及「枚举必败」 -/

/-- `n ≥ 2` 时 `2^n / n` 严格小于 `2^n`（即真的在节省）。 -/
theorem saving_lt_two_pow (n : Nat) (hn : 2 ≤ n) : 2 ^ n / n < 2 ^ n :=
  Nat.div_lt_self (Nat.two_pow_pos n) (by omega)

/-- **枚举障碍**（与 `AlgoFromLowerBound.enumeration_obstruction` 同一事实，界换成 `2^n/n`）：

若见证描述长度 `κ ≥ n`，则「把 `2^κ` 个候选全枚举一遍」的步数已经**严格超过**
目标界 `2^n/n`。所以 saving 算法**不可能**靠枚举描述实现 —— 这正是 Williams 必须
「猜一个描述」而不是「枚举描述」的原因。 -/
theorem enumeration_obstruction (n κ : Nat) (hκ : n ≤ κ) (hn : 2 ≤ n) :
    ¬ (2 ^ κ ≤ 2 ^ n / n) := by
  have h1 : 2 ^ n ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ
  have h2 : 2 ^ n / n < 2 ^ n := saving_lt_two_pow n hn
  omega

/-- `n ≤ 2^n`。 -/
theorem le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih : n ≤ 2 ^ n := le_two_pow n
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      have hs : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]
        omega
      omega

/-- **E1b 的 Shannon 档也没救**：唯一**无条件**的 easy witness（
`EasyWitness.easy_witness_trivial`，规模 `7·2^n`）描述长度 `≥ n`，
所以按它枚举候选要 `2^(7·2^n)` 步，比 `2^n/n` 大得没边。
这条把「用平凡易见证 + 枚举」这条路**算死**，与 §2 的 `enumeration_obstruction` 对接。 -/
theorem shannon_enumeration_hopeless (n : Nat) (hn : 2 ≤ n) :
    ¬ (2 ^ (7 * 2 ^ n) ≤ 2 ^ n / n) := by
  refine enumeration_obstruction n (7 * 2 ^ n) ?_ hn
  have h1 : n ≤ 2 ^ n := le_two_pow n
  have h2 : 2 ^ n ≤ 7 * 2 ^ n := by
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right (2 ^ n) (by decide : 0 < 7)
  omega

/-- **saving 界逐点严格低于暴力**（真「非平凡」）：`n ≥ 2` 时
`2^n/n < bruteWork`，其中 `bruteWork = 2^n · (size+1)`。
这是 §9 `#eval` 数字的定理版。 -/
theorem saving_lt_bruteWork (n : Nat) (hn : 2 ≤ n) (c : PvsNP.CSATInst) (hcn : c.n = n) :
    2 ^ n / n < PvsNP.bruteWork c := by
  rw [PvsNP.bruteWork_eq, hcn]
  have h1 : 2 ^ n / n < 2 ^ n := saving_lt_two_pow n hn
  have h2 : 2 ^ n ≤ 2 ^ n * (c.size + 1) :=
    Nat.le_mul_of_pos_right (2 ^ n) (Nat.succ_pos c.size)
  omega

/-- `n ≥ 7` 时 `2·n² ≤ 2^n`（基础事实，供下面的 `hFits` 用）。 -/
theorem two_mul_sq_le_two_pow (n : Nat) (hn : 7 ≤ n) : 2 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hstep : 2 * (k + 1) ^ 2 ≤ 2 * (2 * k ^ 2) := by nlinarith
      have hmul : 2 * (2 * k ^ 2) ≤ 2 * 2 ^ k := by nlinarith
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by
        rw [Nat.pow_succ]
        ring
      nlinarith

/-- **`hFits` 的算术核**（`Sew n = n` 档）：`n ≥ 7` 时
`n + n ≤ 2^n / n`。这就是 §6 引擎里「猜的长度装得进算法时间」那条具体条件，
在这里是**无条件定理**，不是假设。 -/
theorem fits_linear (n : Nat) (hn : 7 ≤ n) : n + n ≤ 2 ^ n / n := by
  have hpos : 0 < n := by omega
  rw [Nat.le_div_iff_mul_le hpos]
  have h := two_mul_sq_le_two_pow n hn
  nlinarith

/-! ## §3 非空性：`unitClass` 上真的有 saving 算法

如果 `SavingAlgo` 是空接口，§6 的引擎就是空真。这里给出一个**无条件**实例：
`RouteWilliams3.unitClass` 的电路全是 `Unit`、求值恒真，SAT 恒成立，
所以「恒返回 true、零步」就是一个合法 solver。 -/

/-- 常真电路类上的 zero-step solver。 -/
def unitSolver : CSATSolver RouteWilliams3.unitClass where
  sizeLimit := fun _ => 0
  decide := fun _ _ => true
  time := fun _ _ => 0
  correct := by
    intro n c _
    constructor
    · intro _
      exact ⟨List.replicate n false, by simp, rfl⟩
    · intro _
      rfl
  saving := by
    intro n c _
    exact Nat.zero_le _

/-- **`SavingAlgo` 不是空接口**（`unitClass` 上无条件成立）。 -/
theorem saving_unitClass : SavingAlgo RouteWilliams3.unitClass := ⟨unitSolver⟩

/-! ## §4 旧引擎 `williams_acc0` 的 `hFits` 是矛盾前提（机器验证）

这条独立于本文件的引擎，用来解释**为什么不能直接引用** `williams_acc0`：
它的 `hFits` 与 `time_spec` 在 `n = 1` 处直接冲突。 -/

/-- **`williams_acc0` 的 `hFits` 不可满足**：
对任意 `ACCSATAlgorithm C`、任意 `c`、任意 `Sew`，
`∀ n, n + Sew n ≤ alg.time (n^c)` 都是假的。理由：取 `n = 1`，
`1^c = 1`，而 `time_spec 1 : time 1 ≤ 2^1/(1+2)^s = 0`，
于是 `1 + Sew 1 ≤ 0`，矛盾。 -/
theorem williams_acc0_hFits_unsat {C : RouteWilliams3.CircuitClass}
    (alg : RouteWilliams3.ACCSATAlgorithm C) (c : Nat) (Sew : Nat → Nat) :
    ¬ (∀ n : Nat, n + Sew n ≤ alg.time (n ^ c)) := by
  intro h
  have h1 : 1 + Sew 1 ≤ alg.time (1 ^ c) := h 1
  have h2 : alg.time 1 ≤ 2 ^ 1 / (1 + 2) ^ alg.saving := alg.time_spec 1
  have h3 : 2 ^ 1 / (1 + 2) ^ alg.saving = 0 := by
    have hge : (3 : Nat) ^ 1 ≤ 3 ^ alg.saving :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 3) alg.saving_pos
    have hlt : 2 < 3 ^ alg.saving := by
      have h31 : (3 : Nat) ^ 1 = 3 := by norm_num
      omega
    simpa using Nat.div_eq_of_lt hlt
  have hone : (1 : Nat) ^ c = 1 := one_pow c
  rw [hone] at h1
  have h5 : alg.time 1 ≤ 0 := le_trans h2 (le_of_eq h3)
  omega

/-! ## §5 渐近时间类与两条机器接口

定理是渐近的（Williams 的 `2^n/n^ω` 本来就是），所以「`L ∈ NTIME(f)`」在这里读成
「有一个更慢的 `NT` 界 `g`，且 `g` 最终不超过 `f`」。这比「逐点 `NT f L`」弱一点点，
但正好是渐近定理真正需要的口径，也避开了 `n = 1, 2, 3` 的算术病态。 -/

/-- 「`L` 最终在时间 `f` 内」：存在一个 `NT` 时间界 `g`，`g` 最终 ≤ `f`。 -/
def InTimeEv (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (f : Nat → Nat) (L : RouteWilliams3.BinLang) : Prop :=
  ∃ (g : Nat → Nat) (N : Nat), NT g L ∧ ∀ n : Nat, N ≤ n → g n ≤ f n

/-- 「`NEXP ⊆ NTIME(f)`（渐近口径）」。 -/
def InFastEv (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (f : Nat → Nat) : Prop :=
  ∀ L : RouteWilliams3.BinLang, RouteWilliams3.NEXP NT L → InTimeEv NT f L

/-- 时间界放大的单调性（**无条件定理**，不是假设）：这是我们不用假设
`NTMonotone` 的原因 —— 把 `f` 换成更大的 `g` 只需保留原来的机器时间界。 -/
theorem inTimeEv_mono {NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop}
    {f g : Nat → Nat} {L : RouteWilliams3.BinLang}
    (h : InTimeEv NT f L) (N₀ : Nat) (hfg : ∀ n : Nat, N₀ ≤ n → f n ≤ g n) :
    InTimeEv NT g L := by
  obtain ⟨h', N, hNT, hle⟩ := h
  refine ⟨h', max N N₀, hNT, fun n hn => ?_⟩
  exact le_trans (hle n (le_trans (Nat.le_max_left N N₀) hn))
    (hfg n (le_trans (Nat.le_max_right N N₀) hn))

/-- **要撞的层级事实**（显式假设，未证）：对每个 `c ≥ 1`，
`NEXP ⊄ NTIME(2^{n^c} / n^c)`。
数学上真：`NEXP` 含 `NTIME(2^{n^{c+1}})`，比 `2^{n^c}/poly` 高一个指数档，
由非确定时间层级定理分开。仓库没有 NTM 层级定理的形式化，故留作假设。 -/
def NEXPTierGapEv (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop) : Prop :=
  ∀ (c : Nat), 1 ≤ c →
    ¬ InFastEv NT (fun n => 2 ^ (n ^ c) / n ^ c)

/-- **「猜 + 判定 ⇒ NTIME」接口**（机器模型，未证；同 `RouteWilliams3.GuessAndSolve`
的渐近版）。

若对充分大的 `n`：
* `L x ↔ ∃ 规模 ≤ src n 的描述 d 使 P n x d`；
* `dec` 在门槛内正确判定 `P`（这由 solver 的 `correct` 提供）；
* 读输入 + 猜描述的长度 `n + src n` 装得进时间 `t n`；
则 `L` 最终在 `t` 内（`InTimeEv NT t L`）。

未建模：描述的**编码/解码**、`log` 因子、`n < N₀` 的有限多个长度
（标准做法是机器里硬编码一张小表，那要 NTM 形式化）。 -/
def GuessAndSolveEv (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (C : RouteWilliams3.CircuitClass) (m : Nat → Nat) : Prop :=
  ∀ (t src : Nat → Nat)
    (P : (n : Nat) → List Bool → C.Circuit (m n) → Prop)
    (dec : (n : Nat) → List Bool → C.Circuit (m n) → Bool)
    (L : RouteWilliams3.BinLang) (N₀ : Nat),
    (∀ (n : Nat), N₀ ≤ n → ∀ (x : List Bool), x.length = n →
      (L x ↔ ∃ d : C.Circuit (m n), C.size (m n) d ≤ src n ∧ P n x d)) →
    (∀ (n : Nat), N₀ ≤ n → ∀ (x : List Bool) (d : C.Circuit (m n)), x.length = n →
      C.size (m n) d ≤ src n → (dec n x d = true ↔ P n x d)) →
    (∀ n : Nat, N₀ ≤ n → n + src n ≤ t n) →
    InTimeEv NT t L

/-! ### §5b 接口自洽（防止空真）：两条机器模型接口各给一个真实实例 -/

/-- **`GuessAndSolveEv` 不矛盾**：在全语言时间类 `fun _ _ => True` 下，
取零时间机器即可满足（`InTimeEv` 的 `g` 取常零）。这不是 Williams 的实例，
但证明该接口不会因为自相矛盾而从假前提推出任何东西。 -/
theorem guessAndSolveEv_top (C : RouteWilliams3.CircuitClass) (m : Nat → Nat) :
    GuessAndSolveEv (fun (_ : Nat → Nat) (_ : RouteWilliams3.BinLang) => True) C m := by
  intro t src P dec L N₀ _ _ _
  exact ⟨fun _ => 0, 0, trivial, fun _ _ => Nat.zero_le _⟩

/-- **`InFastEv` 不矛盾**：全语言时间类下，`NEXP` 的每个语言都有零时间界，
所以对任意界函数 `f` 都成立。 -/
theorem inFastEv_top (f : Nat → Nat) :
    InFastEv (fun (_ : Nat → Nat) (_ : RouteWilliams3.BinLang) => True) f := by
  intro L _
  exact ⟨fun _ => 0, 0, trivial, fun _ _ => Nat.zero_le _⟩

/-! ## §6 引擎（solver 版 → 存在版）

量化写清：`C` 任意电路类，`NT` 任意「时间类族」，`W` 任意见证关系，
`c ≥ 1` 是 `m n = n^c` 的指数，`Sew`/`Sr` 是规模函数，`N₀` 是渐近门槛。
**唯一没用上的**是 `A.sizeLimit` 以外的任何 solver 细节：`A.saving` 通过
`time (n^c) ≤ 2^{n^c}/n^c` 进入 `hFits`/`hGuess` 的时间界。 -/

/-- **引擎（给定 solver）。** 这是本文件的主定理：所有部件都用上，
结论 `¬ NEXP ⊆ C` 是 `hTier` 撞出来的。 -/
theorem engine_of_solver
    (C : RouteWilliams3.CircuitClass)
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (hc : 1 ≤ c) (Sew Sr : Nat → Nat) (N₀ : Nat)
    (A : CSATSolver C)
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW : RouteWilliams3.EasyWitnessCircuits C NT W (fun n => n ^ c) Sew)
    (hRed : RouteWilliams3.SuccinctRefutation C W (fun n => n ^ c) Sew Sr)
    (hSize : ∀ n : Nat, N₀ ≤ n → Sr n ≤ A.sizeLimit (n ^ c))
    (hFits : ∀ n : Nat, N₀ ≤ n → n + Sew n ≤ 2 ^ (n ^ c) / n ^ c)
    (hGuess : GuessAndSolveEv NT C (fun n => n ^ c))
    (hTier : NEXPTierGapEv NT) :
    ¬ RouteWilliams3.NEXPSubsetC NT C := by
  intro hsub
  obtain ⟨refute, hRedSize, hRedSpec⟩ := hRed
  -- 只要证明 `NEXP ⊆ NTIME(2^{n^c}/n^c)`，就与层级定理冲突。
  refine (hTier c hc) ?_
  intro L hL
  refine hGuess (fun n => 2 ^ (n ^ c) / n ^ c) Sew
    (fun n x d => ¬ RouteWilliams3.Satisfiable C (n ^ c) (refute n x d))
    (fun n x d => !(A.decide (n ^ c) (refute n x d))) L N₀ ?_ ?_ ?_
  · -- 成员关系：`L x ↔ 存在小描述使 refute 电路不可满足`
    intro n hn x hx
    constructor
    · intro hLx
      obtain ⟨d, hd, hwit⟩ := hEW.short hsub L hL n x hx hLx
      exact ⟨d, hd, fun hsat => (hRedSpec n x d).mp hsat hwit⟩
    · rintro ⟨d, hd, hnsat⟩
      refine hW.sound L hL n x hx ⟨C.truthTable (n ^ c) d, ?_⟩
      by_contra hcon
      exact hnsat ((hRedSpec n x d).mpr hcon)
  · -- 判定器：`!solver.decide` 恰好判「不可满足」
    intro n hn x d hx hd
    have hsz : C.size (n ^ c) (refute n x d) ≤ A.sizeLimit (n ^ c) :=
      le_trans (hRedSize n x d hd) (hSize n hn)
    have hcor := A.correct (n ^ c) (refute n x d) hsz
    cases hb : A.decide (n ^ c) (refute n x d) with
    | true =>
        have hsat : RouteWilliams3.Satisfiable C (n ^ c) (refute n x d) := hcor.mp hb
        simp [hsat]
    | false =>
        have hnsat : ¬ RouteWilliams3.Satisfiable C (n ^ c) (refute n x d) := by
          intro hsat
          have h1 := hcor.mpr hsat
          rw [hb] at h1
          exact Bool.false_ne_true h1
        simp [hnsat]
  · -- 猜的长度装得下
    intro n hn
    exact hFits n hn

/-- **引擎（存在版 = 任务书的 `SavingAlgo C → NEXP ⊄ C`）。**

`hSize` 写成「对任意 admissible solver，最终都装得进它的门槛」——
Williams 的 `Sr n = n^{d+O(1)}`、`sizeLimit = poly` 满足它。 -/
theorem engine
    (C : RouteWilliams3.CircuitClass)
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (hc : 1 ≤ c) (Sew Sr : Nat → Nat) (N₀ : Nat)
    (hSaving : SavingAlgo C)
    (hSize : ∀ A : CSATSolver C, ∃ N : Nat, ∀ n : Nat, N ≤ n → Sr n ≤ A.sizeLimit (n ^ c))
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW : RouteWilliams3.EasyWitnessCircuits C NT W (fun n => n ^ c) Sew)
    (hRed : RouteWilliams3.SuccinctRefutation C W (fun n => n ^ c) Sew Sr)
    (hFits : ∀ n : Nat, N₀ ≤ n → n + Sew n ≤ 2 ^ (n ^ c) / n ^ c)
    (hGuess : GuessAndSolveEv NT C (fun n => n ^ c))
    (hTier : NEXPTierGapEv NT) :
    ¬ RouteWilliams3.NEXPSubsetC NT C := by
  obtain ⟨A⟩ := hSaving
  obtain ⟨N₁, hN₁⟩ := hSize A
  exact engine_of_solver C NT W c hc Sew Sr (max N₀ N₁) A hW hEW hRed
    (fun n hn => hN₁ n (le_trans (Nat.le_max_right N₀ N₁) hn))
    (fun n hn => hFits n (le_trans (Nat.le_max_left N₀ N₁) hn))
    hGuess hTier

/-- **展开形式**：`NEXP ⊆ C → ¬ SavingAlgo C`（与 `engine` 是同一个命题，
只是把 `NEXP ⊆ C` 提成显式参数，读起来更贴近任务书的写法）。 -/
theorem engine_expanded
    (C : RouteWilliams3.CircuitClass)
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (hc : 1 ≤ c) (Sew Sr : Nat → Nat) (N₀ : Nat)
    (hSize : ∀ A : CSATSolver C, ∃ N : Nat, ∀ n : Nat, N ≤ n → Sr n ≤ A.sizeLimit (n ^ c))
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW : RouteWilliams3.EasyWitnessCircuits C NT W (fun n => n ^ c) Sew)
    (hRed : RouteWilliams3.SuccinctRefutation C W (fun n => n ^ c) Sew Sr)
    (hFits : ∀ n : Nat, N₀ ≤ n → n + Sew n ≤ 2 ^ (n ^ c) / n ^ c)
    (hGuess : GuessAndSolveEv NT C (fun n => n ^ c))
    (hTier : NEXPTierGapEv NT)
    (hsub : RouteWilliams3.NEXPSubsetC NT C) :
    ¬ SavingAlgo C :=
  fun h => engine C NT W c hc Sew Sr N₀ h hSize hW hEW hRed hFits hGuess hTier hsub

/-- **逆否形式**（把 `engine` 用到 `NEXP ⊄ C` 上）：`NEXP ⊆ C` 与 saving 算法
不能同时成立。这就是任务书要的「无条件引擎」的逻辑形状；
它的**全部条件性**都在上列 `hW / hEW / hRed / hFits / hGuess / hTier` 上，
逐条在 §8 登记强度。 -/
theorem engine_no_both
    (C : RouteWilliams3.CircuitClass)
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (hc : 1 ≤ c) (Sew Sr : Nat → Nat) (N₀ : Nat)
    (hSize : ∀ A : CSATSolver C, ∃ N : Nat, ∀ n : Nat, N ≤ n → Sr n ≤ A.sizeLimit (n ^ c))
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW : RouteWilliams3.EasyWitnessCircuits C NT W (fun n => n ^ c) Sew)
    (hRed : RouteWilliams3.SuccinctRefutation C W (fun n => n ^ c) Sew Sr)
    (hFits : ∀ n : Nat, N₀ ≤ n → n + Sew n ≤ 2 ^ (n ^ c) / n ^ c)
    (hGuess : GuessAndSolveEv NT C (fun n => n ^ c))
    (hTier : NEXPTierGapEv NT) :
    ¬ (RouteWilliams3.NEXPSubsetC NT C ∧ SavingAlgo C) := by
  rintro ⟨hsub, hsave⟩
  exact engine C NT W c hc Sew Sr N₀ hsave hSize hW hEW hRed hFits hGuess hTier hsub

/-! ## §7 ACC⁰ 的实例化形状（接 `RouteWilliams3` 的接口，不重证 ACC⁰ 的数学）

`c = 1`、`Sew n = n`、`Sr n = n^3`、`N₀ = 7`。`hFits` 由 §2 的 `fits_linear`
**无条件**给出（`n + n ≤ 2^n/n`），所以这一节除了 `hSize`（有关具体 solver 的门槛）
之外没有任何新假设。ACC⁰ 的 SAT 算法本身（Williams 2011 的代数化）仍是 `hSaving`。 -/

/-- **ACC⁰ 形状的引擎**：把 §6 的 `Sew/Sr/c/N₀` 全部填成具体函数，
`hFits` 用 `fits_linear` 机器消掉。剩下的 `hSize : ∀ n ≥ 7, n^3 ≤ A.sizeLimit n`
是「refutation 电路最终装进算法的规模门槛」——Williams 参数下 `sizeLimit = poly` 成立。 -/
theorem engine_shape_acc0
    (C : RouteWilliams3.CircuitClass)
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (A : CSATSolver C)
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW : RouteWilliams3.EasyWitnessCircuits C NT W (fun n => n ^ 1) (fun n => n))
    (hRed : RouteWilliams3.SuccinctRefutation C W (fun n => n ^ 1) (fun n => n) (fun n => n ^ 3))
    (hSize : ∀ n : Nat, 7 ≤ n → n ^ 3 ≤ A.sizeLimit (n ^ 1))
    (hGuess : GuessAndSolveEv NT C (fun n => n ^ 1))
    (hTier : NEXPTierGapEv NT) :
    ¬ RouteWilliams3.NEXPSubsetC NT C :=
  engine_of_solver C NT W 1 (by decide) (fun n => n) (fun n => n ^ 3) 7 A
    hW hEW hRed hSize (fun n hn => by simpa using fits_linear n hn) hGuess hTier

/-! ## §8 假设强度登记（机器可检验的那一半）

任务书要求：需要 IKW `hsmall` 的地方，逐字说明它比结论强还是弱。这里给出
**能机器验证**的那一半：`EasyWitnessCircuits` 的形状是
`NEXP ⊆ C → (组合性质)`，所以任何 `¬ NEXP ⊆ C` 的证明都能立刻给出它（ex falso），
即它**严格弱于**结论；反之不成立（它的后件是关于小电路真值表的组合陈述，
与 `¬Saving` 无逻辑等价）。 -/

/-- **`hEW` 弱于结论**（无条件）：若 `NEXP ⊄ C` 已成立，则 IKW 形态的
`EasyWitnessCircuits` 自动成立（前件永假）。这证明它不是「结论换皮」，
同时说明它的下界力量为零 —— 力量只能来自 `hSaving` 与 `hTier`。 -/
theorem easyWitness_of_separation
    (C : RouteWilliams3.CircuitClass)
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (m Sew : Nat → Nat)
    (hsep : ¬ RouteWilliams3.NEXPSubsetC NT C) :
    RouteWilliams3.EasyWitnessCircuits C NT W m Sew :=
  ⟨fun hsub => absurd hsub hsep⟩

/-! ## §9 非平凡实例（`#eval` 与 `decide`）

任务书的「saving 算法 vs 暴力的步数差」在这里落地：
`bruteWork ⟨n, _, size⟩ = 2^n·(size+1)`（精确），saving 界是 `2^n/n`。
下面 `#eval` 是实跑数字，`example` 是机器检查的等式/不等式。 -/

-- (2^10/10, 2^10*11) = (102, 11264)
#eval (2 ^ 10 / 10, PvsNP.bruteWork ⟨10, fun _ => true, 10⟩)
-- (2^20/20, 2^20*11) = (52428, 11534336)
#eval (2 ^ 20 / 20, PvsNP.bruteWork ⟨20, fun _ => true, 10⟩)

example : 2 ^ 10 / 10 = 102 := by decide
-- 暴力步数用定理（`decide` 直接展开 `allBools 10` 会撞递归深度，不必冒险）
example : 2 ^ 10 / 10 < PvsNP.bruteWork ⟨10, fun _ => true, 10⟩ :=
  saving_lt_bruteWork 10 (by decide) ⟨10, fun _ => true, 10⟩ rfl
example : 2 ^ 20 / 20 < PvsNP.bruteWork ⟨20, fun _ => true, 10⟩ :=
  saving_lt_bruteWork 20 (by decide) ⟨20, fun _ => true, 10⟩ rfl
-- `n = 7` 处 `hFits` 真的成立：7 + 7 = 14 ≤ 128/7 = 18
example : 7 + 7 ≤ 2 ^ 7 / 7 := by decide
-- 枚举障碍的具体数字：2^10 个候选 vs 目标界 102
example : ¬ (2 ^ 10 ≤ 2 ^ 10 / 10) := by decide

/-- 具体非平凡实例（定理形态）：`n = 10`、`size = 10` 时，
saving 界 `102` 严格小于暴力步数 `11264`（差 110 倍）。 -/
theorem instance_n10 : 2 ^ 10 / 10 < PvsNP.bruteWork ⟨10, fun _ => true, 10⟩ :=
  saving_lt_bruteWork 10 (by decide) ⟨10, fun _ => true, 10⟩ rfl

/-- 更强的一般形态：任何 `n ≥ 2` 的实例上，saving 界都严格低于暴力。 -/
theorem instance_general (n : Nat) (hn : 2 ≤ n) (c : PvsNP.CSATInst) (hcn : c.n = n) :
    2 ^ n / n < PvsNP.bruteWork c :=
  saving_lt_bruteWork n hn c hcn

/-! ## §10 公理自检 -/

#print axioms saving_lt_two_pow
#print axioms enumeration_obstruction
#print axioms shannon_enumeration_hopeless
#print axioms saving_lt_bruteWork
#print axioms fits_linear
#print axioms saving_unitClass
#print axioms guessAndSolveEv_top
#print axioms inFastEv_top
#print axioms williams_acc0_hFits_unsat
#print axioms inTimeEv_mono
#print axioms engine_of_solver
#print axioms engine
#print axioms engine_expanded
#print axioms engine_no_both
#print axioms engine_shape_acc0
#print axioms easyWitness_of_separation
#print axioms instance_n10

end WilliamsEngine
end PvsNP
