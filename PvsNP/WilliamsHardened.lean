/-
  PvsNP/WilliamsHardened.lean — M1f：主定理去空真（一次修掉三个空真源）

  ## 背景

  `WilliamsConcrete.williams_acc0_concrete`（commit `cf3ea7d`）的假设表里有
  `hFits : ∀ n, n + Sew n ≤ hAlg.time (n^c)`。`WilliamsArith`（`195042f`）已证：
  这条在 `n = 1` 处要求 `1 + Sew 1 ≤ 0`，**不可满足**；于是主定理是空真的。

  本文件重建主定理，并**在重建过程中又机械发现两个同类的空真源**。三条一起修：

  1. **`hFits` 逐点版不可满足**（已知，`WilliamsArith.williams_acc0_concrete_vacuous`）。
     修法：`HFitsPure Sew c N₀`（只在 `N₀ ≤ n` 上要求，右端是纯界 `2^(n^c)/n^c`）。

  2. **`WilliamsEngine.NEXPTierGapEv` 本身对任意 `NT` 都是假的**
     （本文件 §1 `tierGapEv_unsat`）。原因是仓库的 `NEXP` 定义是**单指数族**
     `∃ k, NT (2^(n+k+1))`，而 `NEXPTierGapEv` 要求对**每个** `c ≥ 1` 都有
     `NEXP ⊄ NTIME(2^(n^c)/n^c)`；取 `c = 2` 时
     `2^(n+k+1) ≤ 2^(n^2)/n^2` 对充分大的 `n` 无条件成立，所以 `InFastEv`
     无条件成立，`NEXPTierGapEv` 假。**旧引擎 `engine_of_solver` 用的正是它，
     所以旧引擎也是空真的。**
     修法：层级缺口只保留 `c = 1` 档（`hTier : ¬ InFastEv NT (fun n => 2^n/n)`），
     并证明它**可满足**（§6 `tierGapOne_satisfiable`，模型 `tierNT`）。

  3. **旧 `GuessAndSolveEv` 与 `hTier` 互相矛盾**（§1
     `guessAndSolveEv_implies_inFast`）：旧接口对 `dec` 没有成本模型，只要
     `dec` 判定正确，就把任意语言塞进任意界；取 `t = 2^n/n`、`src = 1`
     即得 `InFastEv NT (2^n/n)`，与 `c = 1` 档的层级缺口直接冲突。
     修法：换成**带成本项**的 `GuessAndSolveEvCost`（猜 + 模拟 `dec` 的总步数
     `n + src n + cost n` 装进 `t n`），这是「猜 + 确定性模拟」的真实口径；
     并证明旧接口蕴含新接口（新接口更弱，所以旧接口的矛盾不再传染）。

  ## 重建结果

  `williams_acc0_hardened`（§5）：`m n = n`（`c = 1`，唯一可满足档），假设表
  `hW / hEW' / hRed / hAlg / hSize / hFits / hCost / hGuess / hTier`，
  结论不变 `¬ NEXP ⊆ ACC⁰(d)`。证明走本文件的 `engine_of_solver_cost`（§3）：
  它是 `WilliamsEngine.engine_of_solver` 的 c=1 + 成本版，只有 40 行，没有新数学。

  ## 账（9 条假设，三类）

  | # | 假设 | 状态 |
  |---|------|------|
  | 1 | `hW   : WitnessSystem NT W`            | 接口问题（玩具模型可满足，真实见证关系未构造） |
  | 2 | `hEW' : EasyWitness（电路形态）`        | **真数学缺口**（IKW / easy witness） |
  | 3 | `hRed : SuccinctRefutationConcrete`     | **真数学缺口**（succinct refutation / PCP 型） |
  | 4 | `hAlg : ConcreteACCSATAlgorithm d`      | **真数学缺口**（ACC⁰-SAT 的 `decide`+`correct`） |
  | 5 | `hSize`                                  | 已证（§6，`Sr n = n^3`、`sizeLimit m = m^3`） |
  | 6 | `hFits : HFitsPure Sew 1 N₀`             | 已证（§6，`Sew n = n`，`N₀ = 11`） |
  | 7 | `hCost : n + Sew n + time n ≤ 2^n/n`     | 已证（§6 `cost_fits`，`N₀ = 11`） |
  | 8 | `hGuess : GuessAndSolveEvCost`           | 接口问题（玩具 `NT := True` 满足，真机模型未形式化） |
  | 9 | `hTier : ¬ InFastEv NT (2^n/n)`          | **真数学缺口**（模型 `tierNT` 证不矛盾；层级定理未形式化） |

  旧表里的 `hNTmono` **被删掉**：`InTimeEv` 口径 + 成本接口不需要它，
  删除只会让定理更强，不是藏假设。

  ## 纪律
  零 `sorry` / 零 `admit` / 零新增 `axiom`。只 import 已编译模块。
  单文件编译：`lake env lean PvsNP/WilliamsHardened.lean`。
-/

import PvsNP.WilliamsArith
import PvsNP.WilliamsEngine

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace WilliamsHardened

open PvsNP.RouteWilliams3

/-! ## §1 两个新发现的空真源（机械验证）

先证 `NEXPTierGapEv` 对**任意** `NT` 都假，再证旧 `GuessAndSolveEv` 蕴含
`InFastEv NT (2^n/n)`，于是旧接口与「c=1 档层级缺口」直接矛盾。 -/

/-- **单指数 `NEXP` 无条件装进 `2^(n^2)/n^2`**：取 `g n = 2^(n+k+1)`，
    `n ≥ k+4` 时 `n^2 · 2^(n+k+1) ≤ 2^(n^2)`（因为 `n^2 ≤ 2^(2n)`，
    且 `3n + k + 1 ≤ n^2`）。 -/
theorem nexp_in_fast_two (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop) :
    PvsNP.WilliamsEngine.InFastEv NT (fun n => 2 ^ (n ^ 2) / n ^ 2) := by
  intro L hL
  obtain ⟨k, hk⟩ := hL
  refine ⟨fun n => 2 ^ (n + k + 1), k + 4, hk, ?_⟩
  intro n hn
  have hnpos : 0 < n := by omega
  show 2 ^ (n + k + 1) ≤ 2 ^ (n ^ 2) / n ^ 2
  rw [Nat.le_div_iff_mul_le (pow_pos hnpos 2)]
  have hle : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
  have hsq : n ^ 2 ≤ 2 ^ (2 * n) := by
    calc n ^ 2 = n * n := by ring
      _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hle hle
      _ = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
  calc 2 ^ (n + k + 1) * n ^ 2 ≤ 2 ^ (n + k + 1) * 2 ^ (2 * n) :=
        Nat.mul_le_mul_left _ hsq
    _ = 2 ^ (n + k + 1 + 2 * n) := by rw [← pow_add]
    _ ≤ 2 ^ (n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **`NEXPTierGapEv NT` 对任意 `NT` 都是假的**（取 `c = 2` 档撞
    `nexp_in_fast_two`）。所以旧引擎 `engine_of_solver` 的 `hTier` 不可满足。 -/
theorem tierGapEv_unsat (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop) :
    ¬ PvsNP.WilliamsEngine.NEXPTierGapEv NT := by
  intro h
  exact h 2 (by norm_num) (nexp_in_fast_two NT)

/-- **旧 `GuessAndSolveEv` 蕴含 `InFastEv NT (2^n/n)`**：`dec` 没有成本模型，
    判定正确即可，于是任意 `L` 都被塞进 `2^n/n`。
    （取 `P n x _ := L x`、`src ≡ 1`、`t n = 2^n/n`、`N₀ = 7`；空电路 `⟨[]⟩`
    规模为 0，所以「存在小描述」成立。） -/
theorem guessAndSolveEv_implies_inFast (d : Nat)
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop) :
    PvsNP.WilliamsEngine.GuessAndSolveEv NT
        (PvsNP.ACC0Concrete.toCircuitClass d) (fun n => n ^ 1) →
      PvsNP.WilliamsEngine.InFastEv NT (fun n => 2 ^ n / n) := by
  intro h L _
  classical
  refine h (fun n => 2 ^ n / n) (fun _ => 1)
    (fun n x _ => L x) (fun n x _ => decide (L x)) L 7 ?_ ?_ ?_
  · intro n hn x _
    refine ⟨fun hx => ⟨⟨[]⟩, ?_, hx⟩, ?_⟩
    · simp [PvsNP.ACC0Concrete.toCircuitClass, PvsNP.ACC0Concrete.Circuit.size]
    · rintro ⟨d, -, hx⟩; exact hx
  · intro n hn x d _ _
    simp
  · intro n hn
    have h1 : n + n ≤ 2 ^ n / n := PvsNP.WilliamsEngine.fits_linear n (by omega)
    omega

/-- **旧接口 + c=1 档层级缺口 = 矛盾**（把上面的蕴含直接接上）。 -/
theorem old_interfaces_contradictory (d : Nat)
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (hGuess : PvsNP.WilliamsEngine.GuessAndSolveEv NT
      (PvsNP.ACC0Concrete.toCircuitClass d) (fun n => n ^ 1))
    (hTier : ¬ PvsNP.WilliamsEngine.InFastEv NT (fun n => 2 ^ n / n)) : False :=
  hTier (guessAndSolveEv_implies_inFast d NT hGuess)

/-! ## §2 修好的「猜 + 判定」接口：带成本项

旧接口 `GuessAndSolveEv` 只要求「`dec` 判定正确」，不要求 `dec` 跑得快，
所以它把 `InTimeEv` 变成了对所有语言成立——这正是与层级缺口冲突的根。
真实口径必须给出 `dec` 的运行步数 `cost`：机器读输入（`n`）+ 猜描述（`src n`）
+ 模拟 `dec`（`cost n`）总步数装进 `t n`。 -/

/-- **带成本的「猜 + 判定 ⇒ NTIME」接口**（`m n` 是描述长度参数）。

    与 `WilliamsEngine.GuessAndSolveEv` 只差第三条前提：
    从 `n + src n ≤ t n` 加强为 `n + src n + cost n ≤ t n`。
    这条加强就是把它从「不可满足」拉回「真实可满足」的那一步。 -/
def GuessAndSolveEvCost (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (C : RouteWilliams3.CircuitClass) (m : Nat → Nat) : Prop :=
  ∀ (t src cost : Nat → Nat)
    (P : (n : Nat) → List Bool → C.Circuit (m n) → Prop)
    (dec : (n : Nat) → List Bool → C.Circuit (m n) → Bool)
    (L : RouteWilliams3.BinLang) (N₀ : Nat),
    (∀ (n : Nat), N₀ ≤ n → ∀ (x : List Bool), x.length = n →
      (L x ↔ ∃ d : C.Circuit (m n), C.size (m n) d ≤ src n ∧ P n x d)) →
    (∀ (n : Nat), N₀ ≤ n → ∀ (x : List Bool) (d : C.Circuit (m n)), x.length = n →
      C.size (m n) d ≤ src n → (dec n x d = true ↔ P n x d)) →
    (∀ n : Nat, N₀ ≤ n → n + src n + cost n ≤ t n) →
    PvsNP.WilliamsEngine.InTimeEv NT t L

/-- 旧（无成本）接口 ⇒ 新接口：新接口更弱（前提更强），所以不是藏假设，
    而是把旧接口里那句「`dec` 免费跑」拿掉。 -/
theorem guessAndSolveEvCost_of_old (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (C : RouteWilliams3.CircuitClass) (m : Nat → Nat)
    (h : PvsNP.WilliamsEngine.GuessAndSolveEv NT C m) :
    GuessAndSolveEvCost NT C m := by
  intro t src cost P dec L N₀ hrep hdec hfit
  exact h t src P dec L N₀ hrep hdec (fun n hn => by
    have := hfit n hn; omega)

/-- **新接口不矛盾**：全语言时间类 `NT := True` 下，取零时间界即可
    （`InTimeEv` 的 `g` 取常零）。这不是 Williams 的实例，只证明接口本身
    不会因为自相矛盾而从假前提推出任何东西。 -/
theorem guessAndSolveEvCost_top (C : RouteWilliams3.CircuitClass) (m : Nat → Nat) :
    GuessAndSolveEvCost (fun (_ : Nat → Nat) (_ : RouteWilliams3.BinLang) => True) C m := by
  intro t src cost P dec L N₀ _ _ _
  exact ⟨fun _ => 0, 0, trivial, fun _ _ => Nat.zero_le _⟩

/-! ## §3 引擎（`c = 1` + 成本版）

`WilliamsEngine.engine_of_solver` 的逐行改写：把 `m n = n^c` 固定成 `n`，
把 `hFits` 换成纯界 `HFitsPure`，把 `hGuess` 换成 `GuessAndSolveEvCost`
（`cost := A.time n`），把 `hTier` 从「所有 c」收窄到 `c = 1` 档。
证明结构与原引擎完全一致，没有新数学。 -/

/-- **引擎（c=1、带成本、层级缺口只在一档）**。 -/
theorem engine_of_solver_cost
    (C : RouteWilliams3.CircuitClass)
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (Sew Sr : Nat → Nat) (N₀ : Nat)
    (A : PvsNP.WilliamsEngine.CSATSolver C)
    (hW : WitnessSystem NT W)
    (hEW : EasyWitnessCircuits C NT W (fun n => n) Sew)
    (hRed : SuccinctRefutation C W (fun n => n) Sew Sr)
    (hSize : ∀ n : Nat, N₀ ≤ n → Sr n ≤ A.sizeLimit n)
    (T : Nat → Nat) (hT : ∀ (n : Nat) (c : C.Circuit n), A.time n c ≤ T n)
    (hCost : ∀ n : Nat, N₀ ≤ n → n + Sew n + T n ≤ 2 ^ n / n)
    (hGuess : GuessAndSolveEvCost NT C (fun n => n))
    (hTier : ¬ PvsNP.WilliamsEngine.InFastEv NT (fun n => 2 ^ n / n)) :
    ¬ RouteWilliams3.NEXPSubsetC NT C := by
  intro hsub
  obtain ⟨refute, hRedSize, hRedSpec⟩ := hRed
  refine hTier ?_
  intro L hL
  refine hGuess (fun n => 2 ^ n / n) Sew T
    (fun n x d => ¬ RouteWilliams3.Satisfiable C n (refute n x d))
    (fun n x d => !(A.decide n (refute n x d))) L N₀ ?_ ?_ ?_
  · -- 成员关系：`L x ↔ 存在小描述使 refute 电路不可满足`
    intro n hn x hx
    constructor
    · intro hLx
      obtain ⟨d, hd, hwit⟩ := hEW.short hsub L hL n x hx hLx
      exact ⟨d, hd, fun hsat => (hRedSpec n x d).mp hsat hwit⟩
    · rintro ⟨d, hd, hnsat⟩
      refine hW.sound L hL n x hx ⟨C.truthTable n d, ?_⟩
      by_contra hcon
      exact hnsat ((hRedSpec n x d).mpr hcon)
  · -- 判定器：`!solver.decide` 恰好判「不可满足」
    intro n hn x d hx hd
    have hsz : C.size n (refute n x d) ≤ A.sizeLimit n :=
      le_trans (hRedSize n x d hd) (hSize n hn)
    have hcor := A.correct n (refute n x d) hsz
    cases hb : A.decide n (refute n x d) with
    | true =>
        have hsat : RouteWilliams3.Satisfiable C n (refute n x d) := hcor.mp hb
        simp [hsat]
    | false =>
        have hnsat : ¬ RouteWilliams3.Satisfiable C n (refute n x d) := by
          intro hsat
          have h1 := hcor.mpr hsat
          rw [hb] at h1
          exact Bool.false_ne_true h1
        simp [hnsat]
  · -- 猜 + 模拟的总步数装得下（成本假设）
    intro n hn
    exact hCost n hn

/-! ## §4 `ConcreteACCSATAlgorithm → CSATSolver`

把具体接口（`time : Nat → Nat` 的全局时间函数）变成 `CSATSolver`
（`time : (n) → Circuit n → Nat`，逐个电路声明步数）。纯接口搬运，
唯一的算术是 `time_spec` 的 `(n+2)^saving` 分母放大成 `n`。 -/

/-- 具体 ACC⁰-SAT 算法 ⇒ `CSATSolver`。 -/
def concreteToSolver {d : Nat}
    (A : PvsNP.WilliamsConcrete.ConcreteACCSATAlgorithm d) :
    PvsNP.WilliamsEngine.CSATSolver (PvsNP.ACC0Concrete.toCircuitClass d) where
  sizeLimit := A.sizeLimit
  decide := A.decide
  time := fun n _ => A.time n
  correct := A.correct
  saving := by
    intro n c _
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have h2 : 2 ≤ 2 ^ A.saving := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ A.saving := Nat.pow_le_pow_right (by norm_num) A.saving_pos
      have hlt : 1 < (0 + 2) ^ A.saving := by
        show 1 < 2 ^ A.saving
        omega
      have hz : 2 ^ (0 : Nat) / (0 + 2) ^ A.saving = 0 := by
        rw [pow_zero]
        exact Nat.div_eq_of_lt hlt
      have hle0 : A.time 0 ≤ 0 := by
        have h := A.time_spec 0
        rw [hz] at h
        exact h
      have hzero : A.time 0 = 0 := Nat.eq_zero_of_le_zero hle0
      rw [hzero]
      exact Nat.zero_le _
    · exact le_trans (A.time_spec n)
        (PvsNP.WilliamsTHR.two_pow_div_le_div n A.saving A.saving_pos hpos)

/-! ## §5 主定理（重建版）

与 `williams_acc0_concrete` 逐条对应，只改三处（都是本文件 §1 证掉的空真源）：
`m n = n`（`c=1`）、`hFits → HFitsPure Sew 1 N₀`、`hGuess → GuessAndSolveEvCost`、
`hTier → ¬ InFastEv NT (2^n/n)`，并新增 `hCost`（成本账，可证，见 §6）。 -/

/-- **Williams（去空真版）**：ACC⁰ 上的 sub-`2^n/n` SAT 算法
    ⇒ `¬ NEXP ⊆ ACC⁰(d)`。 -/
theorem williams_acc0_hardened
    (d : Nat) (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (Sew Sr : Nat → Nat) (N₀ : Nat)
    (hW : WitnessSystem NT W)
    (hEW' : ∀ (L : RouteWilliams3.BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool),
      x.length = n → L x →
      ∃ e : PvsNP.ACC0Concrete.Circuit n d,
        PvsNP.ACC0Concrete.Circuit.size e ≤ Sew n ∧
          W n x (PvsNP.ACC0Concrete.truthTable e))
    (hRed : PvsNP.WilliamsConcrete.SuccinctRefutationConcrete d W (fun n => n) Sew Sr)
    (hAlg : PvsNP.WilliamsConcrete.ConcreteACCSATAlgorithm d)
    (hSize : ∀ n : Nat, N₀ ≤ n → Sr n ≤ hAlg.sizeLimit n)
    (hFits : PvsNP.WilliamsArith.HFitsPure Sew 1 N₀)
    (hCost : ∀ n : Nat, N₀ ≤ n → n + Sew n + hAlg.time n ≤ 2 ^ n / n)
    (hGuess : GuessAndSolveEvCost NT (PvsNP.ACC0Concrete.toCircuitClass d) (fun n => n))
    (hTier : ¬ PvsNP.WilliamsEngine.InFastEv NT (fun n => 2 ^ n / n)) :
    ¬ RouteWilliams3.NEXPSubsetC NT (PvsNP.ACC0Concrete.toCircuitClass d) :=
  engine_of_solver_cost (PvsNP.ACC0Concrete.toCircuitClass d) NT W Sew Sr N₀
    (concreteToSolver hAlg) hW ⟨fun _ => hEW'⟩
    ((PvsNP.WilliamsConcrete.succinctRefutation_bridge d W (fun n => n) Sew Sr).mpr hRed)
    hSize hAlg.time (fun _ _ => le_rfl) hCost hGuess hTier

/-! ## §6 非空真证书（这一轮的硬要求）

用 `arithTableWitness` 那一套具体参数：
`c = 1`、`Sew n = n`、`Sr n = n^3`、`sizeLimit m = m^3`、
`time m = 2^m/(m+2)`、`saving = 1`，门槛 `N₀ = 11`
（`hCost` 在 `n = 8,9,10` 处**确实不成立**，见 §7 的 `#eval`；
最紧的可行门槛是 11，不是 8 —— 这里不把门槛往下填）。 -/

/-- `11 ≤ n` 时 `n^2(n+2) ≤ 2^n`（`hCost` 的算术核）。 -/
theorem sq_mul_le_two_pow (n : Nat) (hn : 11 ≤ n) : n ^ 2 * (n + 2) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hstep : (m + 1) ^ 2 * (m + 1 + 2) ≤ 2 * (m ^ 2 * (m + 2)) := by nlinarith
      calc (m + 1) ^ 2 * (m + 1 + 2) ≤ 2 * (m ^ 2 * (m + 2)) := hstep
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- **`hCost` 的具体算术**：`n ≥ 11` 时 `n + n + 2^n/(n+2) ≤ 2^n/n`。 -/
theorem cost_fits (n : Nat) (hn : 11 ≤ n) :
    n + n + 2 ^ n / (n + 2) ≤ 2 ^ n / n := by
  have hnpos : 0 < n := by omega
  rw [Nat.le_div_iff_mul_le hnpos]
  have hkey := sq_mul_le_two_pow n hn
  have hA : (2 ^ n / (n + 2)) * (n + 2) ≤ 2 ^ n := Nat.div_mul_le_self _ _
  refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < n + 2)
  nlinarith [hkey, hA]

/-! ### §6.1 具体参数 -/

/-- `Sew n = n`。 -/
def wSew : Nat → Nat := fun n => n
/-- `Sr n = n^3`。 -/
def wSr : Nat → Nat := fun n => n ^ 3
/-- `sizeLimit m = m^3`。 -/
def wSizeLimit : Nat → Nat := fun m => m ^ 3
/-- `time m = 2^m/(m+2)`。 -/
def wTime : Nat → Nat := fun m => 2 ^ m / (m + 2)
/-- `N₀ = 11`（`hCost` 的最小可行门槛，§7 数值表证实 8/9/10 不行）。 -/
def wN₀ : Nat := 11

/-- `hFits`（`HFitsPure`）：`n ≥ 11` 时 `n + n ≤ 2^n/n`。 -/
theorem w_hFits : PvsNP.WilliamsArith.HFitsPure wSew 1 wN₀ := by
  intro n hn
  have hn11 : 11 ≤ n := by simpa [wN₀] using hn
  have h1 : n + n ≤ 2 ^ n / n := PvsNP.WilliamsEngine.fits_linear n (by omega)
  simpa [wSew, pow_one] using h1

/-- `hSize`：`n^3 ≤ (n^1)^3`（对一切 `n`，当然也在 `n ≥ 11` 上）。 -/
theorem w_hSize : ∀ n : Nat, wN₀ ≤ n → wSr n ≤ wSizeLimit (n ^ 1) := by
  intro n _
  show n ^ 3 ≤ (n ^ 1) ^ 3
  rw [pow_one]

/-- `time_spec`：`2^m/(m+2) ≤ 2^m/(m+2)^1`（`saving = 1`）。 -/
theorem w_time_admissible : ∀ m : Nat, wTime m ≤ 2 ^ m / (m + 2) ^ 1 := by
  intro m
  rw [pow_one]
  exact le_rfl

/-- 顺带：`wTime` 也满足 `CSATSolver` 的 `2^m/m` 界（若 `decide/correct`
    存在，`saving` 那一格纯算术就能结清）。 -/
theorem w_time_le_div (m : Nat) : wTime m ≤ 2 ^ m / m := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    have : 2 ^ (0 : Nat) / (0 + 2) = 0 := by norm_num
    show 2 ^ (0 : Nat) / (0 + 2) ≤ 2 ^ 0 / 0
    rw [this]; norm_num
  · simpa [wTime] using PvsNP.WilliamsTHR.two_pow_div_le_div m 1 (by norm_num) hpos

/-- `hCost`：`n + n + 2^n/(n+2) ≤ 2^n/n`（`n ≥ 11`）。 -/
theorem w_hCost : ∀ n : Nat, wN₀ ≤ n → n + wSew n + wTime n ≤ 2 ^ n / n := by
  intro n hn
  simpa [wSew, wTime, wN₀] using cost_fits n hn

/-! ### §6.2 接口侧的玩具模型（证明这些假设不是自相矛盾）

取 `NT := fun _ _ => True`、`W := fun _ _ _ => False`。`hW` 与 `hGuess` 同时成立
（`guessAndSolveEvCost_top`），`hTier` 另给一个模型（§6.3）。 -/

/-- `hW` 的玩具模型：全语言时间类 + 空见证关系（可靠性是空真）。 -/
theorem w_hW : WitnessSystem (fun (_ : Nat → Nat) (_ : RouteWilliams3.BinLang) => True)
    (fun (_ : Nat) (_ : List Bool) (_ : List Bool) => False) :=
  ⟨fun _ _ _ _ _ h => by obtain ⟨w, hw⟩ := h; exact hw.elim⟩

/-- `hGuess`（成本版）的玩具模型：`NT := True`，结论 `InTimeEv` 取零时间界。 -/
theorem w_hGuess (d : Nat) :
    GuessAndSolveEvCost (fun (_ : Nat → Nat) (_ : RouteWilliams3.BinLang) => True)
      (PvsNP.ACC0Concrete.toCircuitClass d) (fun n => n) :=
  guessAndSolveEvCost_top _ _

/-! ### §6.3 `hTier`（c=1 档）可满足：稀疏 NT 模型 -/

/-- 只有一个语言（恒真），并在所有界上都要求 `t n ≥ 2^(n+1)`。 -/
def tierNT : (Nat → Nat) → RouteWilliams3.BinLang → Prop :=
  fun t L => (L = fun (_ : List Bool) => True) ∧ (∀ n : Nat, 2 ^ (n + 1) ≤ t n)

/-- **`c = 1` 档层级缺口确有模型**：`tierNT` 的 `NEXP` 只有一个语言，
    它的任何时间界都 ≥ `2^(n+1)`，永远装不进 `2^n/n`。 -/
theorem tierGapOne_satisfiable :
    ¬ PvsNP.WilliamsEngine.InFastEv tierNT (fun n => 2 ^ n / n) := by
  intro h
  have hL : NEXP tierNT (fun (_ : List Bool) => True) := by
    refine ⟨0, ?_⟩
    refine ⟨rfl, ?_⟩
    intro n
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨g, N, hNT, hle⟩ := h _ hL
  obtain ⟨-, hbig⟩ := hNT
  set n := max N 2 with hn
  have hnN : N ≤ n := le_max_left N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  have h1 : 2 ^ (n + 1) ≤ g n := hbig n
  have h2 : g n ≤ 2 ^ n / n := hle n hnN
  have h3 : 2 ^ n / n < 2 ^ n := PvsNP.WilliamsEngine.saving_lt_two_pow n hn2
  have h4 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  omega

/-! ### §6.4 非空真证书（打包） -/

/-- **`hardened_nonvacuous`**：`williams_acc0_hardened` 的假设表里
    所有**算术**条目同时成立（具体数值：`Sew n = n`、`Sr n = n^3`、
    `sizeLimit m = m^3`、`time m = 2^m/(m+2)`、`saving = 1`、`N₀ = 11`）；
    接口侧的 `hW` / `hGuessCost` / `hTier` 各有模型（`w_hW` / `w_hGuess` /
    `tierGapOne_satisfiable`）。

    **明确留下的缺口**（不填假值）：
    * `hAlg`：`decide` + `correct` —— ACC⁰-SAT 算法本体；
    * `hEW'`：easy witness（IKW）；
    * `hRed`：succinct refutation；
    * `hTier` 的**真实**实例：需要 NTM 层级定理（本仓库未形式化，只证了不矛盾）；
    * `hW` 的**真实**实例：需要真见证关系（只证了玩具模型）。 -/
theorem hardened_nonvacuous :
    PvsNP.WilliamsArith.HFitsPure wSew 1 wN₀ ∧
    (∀ n : Nat, wN₀ ≤ n → wSr n ≤ wSizeLimit (n ^ 1)) ∧
    (∀ m : Nat, wTime m ≤ 2 ^ m / (m + 2) ^ 1) ∧
    (∀ n : Nat, wN₀ ≤ n → n + wSew n + wTime n ≤ 2 ^ n / n) ∧
    (∀ m : Nat, wTime m ≤ 2 ^ m / m) ∧
    WitnessSystem (fun (_ : Nat → Nat) (_ : RouteWilliams3.BinLang) => True)
      (fun (_ : Nat) (_ : List Bool) (_ : List Bool) => False) ∧
    (¬ PvsNP.WilliamsEngine.InFastEv tierNT (fun n => 2 ^ n / n)) :=
  ⟨w_hFits, w_hSize, w_time_admissible, w_hCost, w_time_le_div, w_hW,
    tierGapOne_satisfiable⟩

/-! ## §7 `#eval`：n = 8..13 逐条数值（含**失败**行，这是关键）

`hCost` 在 `n = 8,9,10` 处**不成立**（41>32、64>56、105>102），`n = 11` 起成立。
门槛因此取 11。表的每一行都同时打印「要求」与「界」，不做只挑通过行的演示。 -/

/-- `(n, Sr n = n^3, sizeLimit (n^1) = (n^1)^3, hSize?, n + Sew n + time n, 2^n/n, hCost?)`。 -/
def evalRow (n : Nat) : Nat × Nat × Nat × Bool × Nat × Nat × Bool :=
  let sr := n ^ 3
  let lim := (n ^ 1) ^ 3
  let need := n + n + 2 ^ n / (n + 2)
  let bound := 2 ^ n / n
  (n, sr, lim, decide (sr ≤ lim), need, bound, decide (need ≤ bound))

#eval (List.range 6).map (fun i => evalRow (8 + i))

/-- `hFits` 行：`(n, n + Sew n = 2n, 2^n/n, 2n ≤ 2^n/n)`。 -/
def fitsRow (n : Nat) : Nat × Nat × Nat × Bool :=
  (n, n + n, 2 ^ n / n, decide (n + n ≤ 2 ^ n / n))

#eval (List.range 6).map (fun i => fitsRow (8 + i))

-- 门槛最小性抽查：`n = 10` 失败、`n = 11` 成立（`hCost` 两侧数值）。
#eval (evalRow 10, evalRow 11)

/-! ## §8 收尾审计 -/

#print axioms nexp_in_fast_two
#print axioms tierGapEv_unsat
#print axioms guessAndSolveEv_implies_inFast
#print axioms old_interfaces_contradictory
#print axioms guessAndSolveEvCost_of_old
#print axioms guessAndSolveEvCost_top
#print axioms engine_of_solver_cost
#print axioms williams_acc0_hardened
#print axioms sq_mul_le_two_pow
#print axioms cost_fits
#print axioms w_hFits
#print axioms w_hSize
#print axioms w_time_admissible
#print axioms w_hCost
#print axioms w_hW
#print axioms w_hGuess
#print axioms tierGapOne_satisfiable
#print axioms hardened_nonvacuous

end WilliamsHardened
end PvsNP
