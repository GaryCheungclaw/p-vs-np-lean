/-
  PvsNP/RefuteConcrete.lean — M1a：把 `hRed`（succinct refutation）从假设变成定理

  ## 结论（先看这个）

  `WilliamsConcrete.williams_acc0_concrete` 里的

      hRed : SuccinctRefutationConcrete d W (fun n => n ^ c) Sew Sr

  **不是**一条需要额外数学才能满足的假设。本文件把它**构造出来**：

  * `hRed_holds`：给定 (a) `W` 逐点可判定（`Decidable (W n x t)`）、
    (b) `∀ n, 1 ≤ Sr n`，就能造出 `refute` 族，两条义务（规模界 + 语义等价）
    都逐条证明，零 sorry / 零 admit / 零新增 axiom。
  * `hRed_holds_classical`：数学上更彻底 —— **不需要**可判定性，
    用经典逻辑（`Classical.propDecidable`，即 `Classical.choice` 系）对**任意** `W` 都成立。
  * `hRed_needs_one`：唯一真正不可去的前提是 `1 ≤ Sr n`。
    反例：`W ≡ False`、`Sr ≡ 0` 时 `hRed` **假**（反射电路必须可满足，
    而规模 `≤ 0` 的电路只能是空电路，恒输出 `false`，不可满足）。
  * `williams_acc0_concrete_no_hRed`：直接把 `hRed` 从
    `williams_acc0_concrete` 的假设表里**删掉**（换成可判定性 + `1 ≤ Sr`）。

  ## 这个结论说明什么（诚实结论，不是好消息）

  在当前形式化里，`SuccinctRefutation` 的 `refute` 只要求是一个
  **任意函数** `(n) → List Bool → Circuit (m n) → Circuit (m n)`：

  * 不要求它多项式时间可计算（没有任何「从 (x, e) 造电路」的复杂度约束）；
  * 不要求它读 `e` 的内容（我们的构造只看 `truthTable e` 的**判定结果**，
    对 `e` 的规模 `Sew` 完全无视：见 `refuteOf_ignores_Sew`）。

  于是「succinct refutation」在本仓库的语句下几乎是**免费**的：
  只能靠常数电路（恒真 `constTrue` / 恒假 `constFalse`）在
  「`W` 为假 ⇒ 输出可满足电路；`W` 为真 ⇒ 输出不可满足电路」之间二选一。
  这**不是** Williams 定理里那个「saving 算法 ⇒ 存在小的 succinct refutation」
  的内容 —— 那一层（`refute` 必须由 *输入电路的描述* 经**高效计算**得到）
  在本形式化里**没有**被编码。本文件把这个建模缺口写成 `RefuteModelGap`，
  明写「`hRed` 之所以能证，正是因为缺口存在」。

  ## 与 `SuccinctRefute.lean`（Q2 交付）的关系

  Q2 证的是「猜描述」这一侧的机器 + 定量账（`guessDesc_accepts_iff`、
  `refutation_total_lt_two_pow` 等），那里的缺口是**时间账**；
  本文件补的是**存在性**这一侧（refute 电路族存在）。

  ⚠️ **Q2 交付在 HEAD 上编译不过**（重要，已上报）：
  `PvsNP/SuccinctRefute.lean` 的 `open PvsNP.NondetTMReal (...)` 指向的命名空间
  被 R5b（`b52701f`）整文件覆盖成 `structure NondetTM (Q Γ : Type)` 之后就不存在了
  （旧文件 `1498acb` 里是 `namespace PvsNP.NondetTMReal` + `nQ/nΓ` 机器）。
  因此本文件**不** import `SuccinctRefute`；§5 的机器数字在 `/tmp` 用历史版本
  （`1498acb` 的 `NondetTMReal` + Q2 时的 `SuccinctRefute`）单独复核。

  ## 纪律
  只依赖 `PvsNP.WilliamsConcrete`（进而 `ACC0Concrete`）与
  `PvsNP.Magnification`（`#eval` 用 `expand`）。零 `sorry` / 零 `admit` /
  零新增 `axiom`（`hRed_holds` 的 `#print axioms` 只有 `propext`）。
-/

import PvsNP.WilliamsConcrete
import PvsNP.Magnification
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace RefuteConcrete

open PvsNP.ACC0Concrete
open PvsNP.WilliamsConcrete
open PvsNP.Magnification

/-! ## §0 两个常数电路：恒真（可满足）与恒假（不可满足）

  `refute` 的全部内容就是在这两个之间二选一。两者都是**单门、单层**电路：

  * `constTrue`：`[notG 0]` —— 前序值表为空，`bit [] 0 = false`，
    所以 `¬false = true`，**对任意输入**都输出 `true`；
  * `constFalse`：`[andG 0 0]` —— `false && false = false`，恒输出 `false`。 -/

/-- 恒真电路：单门 `notG 0`（不读输入，输出恒 `true`）。 -/
def constTrue (n d : Nat) : Circuit n d := ⟨[[Gate.notG 0]]⟩

/-- 恒假电路：单门 `andG 0 0`（输出恒 `false`）。 -/
def constFalse (n d : Nat) : Circuit n d := ⟨[[Gate.andG 0 0]]⟩

/-- 恒真电路的求值恒为 `true`（对任意输入串，长度不限）。 -/
theorem eval_constTrue (n d : Nat) (x : List Bool) : Circuit.eval (constTrue n d) x = true :=
  rfl

/-- 恒假电路的求值恒为 `false`。 -/
theorem eval_constFalse (n d : Nat) (x : List Bool) : Circuit.eval (constFalse n d) x = false :=
  rfl

/-- 规模都是 1（这一条决定了下文的 `1 ≤ Sr n` 是必要的）。 -/
theorem size_constTrue (n d : Nat) : Circuit.size (constTrue n d) = 1 := rfl

theorem size_constFalse (n d : Nat) : Circuit.size (constFalse n d) = 1 := rfl

/-- 接口求值与具体求值同值（`rfl`；与 `WilliamsConcrete.concrete_eval_agrees` 同一条）。 -/
theorem eval_toClass {d n : Nat} (c : Circuit n d) (x : List Bool) :
    (toCircuitClass d).eval n c x = Circuit.eval c x := rfl

/-- 恒真电路在**每个**变量数上都可满足（见证：任意长度正确的输入）。 -/
theorem satisfiable_constTrue (d n : Nat) :
    RouteWilliams3.Satisfiable (toCircuitClass d) n (constTrue n d) :=
  ⟨List.replicate n false, by simp, eval_constTrue n d (List.replicate n false)⟩

/-- 恒假电路**永不可满足**（长度正确与否都一样）。 -/
theorem not_satisfiable_constFalse (d n : Nat) :
    ¬ RouteWilliams3.Satisfiable (toCircuitClass d) n (constFalse n d) := by
  rintro ⟨x, -, hx⟩
  rw [eval_toClass, eval_constFalse] at hx
  exact Bool.false_ne_true hx

/-! ## §1 主定理：`hRed` 的构造（可判定性版本，零新公理） -/

/-- **构造出的 refutation 电路族**：先判 `W n x (truthTable e)`，再看结果二选一。

    * `W` 为真 ⇒ 输出 `constFalse`（不可满足，正好符合 `Satisfiable ↔ ¬W` 的右边为假）；
    * `W` 为假 ⇒ 输出 `constTrue`（可满足）。

    注意：这个函数**不看** `e` 的规模、也不编译成多项式时间机器 —— 这正是
    `RefuteModelGap`（§3）指的建模缺口。判定实例显式传入（`@dite`），
    不依赖任何全局经典公理。 -/
def refuteOf (d : Nat) (W : Nat → List Bool → List Bool → Prop)
    (m : Nat → Nat) (hdec : ∀ n x t, Decidable (W n x t)) :
    (n : Nat) → List Bool → Circuit (m n) d → Circuit (m n) d :=
  fun n x e =>
    @dite (Circuit (m n) d) (W n x (truthTable e)) (hdec n x (truthTable e))
      (fun _ => constFalse (m n) d) (fun _ => constTrue (m n) d)

/-- **`hRed` 成立（可判定性版本）** —— 这就是
    `WilliamsConcrete.SuccinctRefutationConcrete` 的一个真实例。

    前提只有两条，且都逐字点明：
    1. `hdec`：`W` 逐点可判定（构造上要「看结果二选一」）；
    2. `hSr`：`∀ n, 1 ≤ Sr n`（输出电路规模固定为 1，须装进 `Sr n`）。 -/
theorem hRed_holds (d : Nat) (W : Nat → List Bool → List Bool → Prop)
    (m Sew Sr : Nat → Nat)
    (hdec : ∀ n x t, Decidable (W n x t)) (hSr : ∀ n, 1 ≤ Sr n) :
    SuccinctRefutationConcrete d W m Sew Sr := by
  refine ⟨refuteOf d W m hdec, ?_, ?_⟩
  · -- 规模义务：两条分支的电路规模都是 1 ≤ Sr n，与 `Sew` 无关。
    intro n x e _
    unfold refuteOf
    by_cases hW : W n x (truthTable e)
    · rw [dite_eq_left hW, size_constFalse]; exact hSr n
    · rw [dite_eq_right hW, size_constTrue]; exact hSr n
  · -- 语义义务：`Satisfiable (refute) ↔ ¬ W`。
    intro n x e
    unfold refuteOf
    by_cases hW : W n x (truthTable e)
    · -- 分支 1：`W` 真，refute = constFalse，不可满足；右边 `¬W` 为假。
      rw [dite_eq_left hW]
      exact ⟨fun hs => absurd hs (not_satisfiable_constFalse d (m n)),
             fun hnW => absurd hW hnW⟩
    · -- 分支 2：`W` 假，refute = constTrue，可满足；右边 `¬W` 为真。
      rw [dite_eq_right hW]
      exact ⟨fun _ => hW, fun _ => satisfiable_constTrue d (m n)⟩

/-- **经典版本：不需要可判定性假设**，对**任意** `W` 都成立。
    （代价：用到 `Classical.propDecidable` / `Classical.choice` / `propext`，
    见 §6 的 `#print axioms`。） -/
noncomputable def refuteClassical (d : Nat) (W : Nat → List Bool → List Bool → Prop)
    (m : Nat → Nat) :
    (n : Nat) → List Bool → Circuit (m n) d → Circuit (m n) d :=
  fun n x e =>
    @dite (Circuit (m n) d) (W n x (truthTable e)) (Classical.propDecidable _)
      (fun _ => constFalse (m n) d) (fun _ => constTrue (m n) d)

theorem hRed_holds_classical (d : Nat) (W : Nat → List Bool → List Bool → Prop)
    (m Sew Sr : Nat → Nat) (hSr : ∀ n, 1 ≤ Sr n) :
    SuccinctRefutationConcrete d W m Sew Sr := by
  refine ⟨refuteClassical d W m, ?_, ?_⟩
  · intro n x e _
    unfold refuteClassical
    by_cases hW : W n x (truthTable e)
    · rw [dite_eq_left hW, size_constFalse]; exact hSr n
    · rw [dite_eq_right hW, size_constTrue]; exact hSr n
  · intro n x e
    unfold refuteClassical
    by_cases hW : W n x (truthTable e)
    · rw [dite_eq_left hW]
      exact ⟨fun hs => absurd hs (not_satisfiable_constFalse d (m n)),
             fun hnW => absurd hW hnW⟩
    · rw [dite_eq_right hW]
      exact ⟨fun _ => hW, fun _ => satisfiable_constTrue d (m n)⟩

/-! ## §2 `Sr n ≥ 1` 是**必要**的（不是为了让证明好写）

反例：`W` 恒假、`Sr` 恒 0。此时语义义务要求 `refute 0 [] e` 可满足，
但规模义务逼它规模 `≤ 0`。下面的引理说明「规模 0 ⇒ 恒输出 `false`」，
因此它不可能可满足。 -/

/-- 规模各项之和为 0 ⇒ 每层都是空层。 -/
theorem all_nil_of_sum_map_length_eq_zero {α : Type} :
    ∀ (ls : List (List α)), (ls.map List.length).sum = 0 → ∀ l ∈ ls, l = []
  | [], _, l, hl => nomatch hl
  | l :: rest, h, l', hl' => by
      rw [List.map_cons, List.sum_cons] at h
      obtain ⟨hl0, hr0⟩ := Nat.add_eq_zero_iff.mp h
      rcases List.mem_cons.mp hl' with rfl | hmem
      · exact List.eq_nil_of_length_eq_zero hl0
      · exact all_nil_of_sum_map_length_eq_zero rest hr0 l' hmem

/-- 若所有层都是空层，`foldLayers` 原样返回积累值。 -/
theorem foldLayers_eq_of_all_nil {n d : Nat} (x : List Bool) :
    ∀ (ls : List (List (Gate n d))) (vals : List Bool),
      (∀ l ∈ ls, l = []) → Circuit.foldLayers x ls vals = vals
  | [], vals, _ => rfl
  | l :: rest, vals, h => by
      have hl : l = [] := h l (List.mem_cons_self ..)
      have hrest : ∀ l' ∈ rest, l' = [] := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
      subst hl
      rw [Circuit.foldLayers, List.foldl_nil]
      exact foldLayers_eq_of_all_nil x rest vals hrest

/-- **规模 0 ⇒ 求值恒 `false`**（唯一规模 0 的电路是「若干空层」）。 -/
theorem eval_eq_false_of_size_zero {n d : Nat} (c : Circuit n d) (x : List Bool)
    (h : Circuit.size c = 0) : Circuit.eval c x = false := by
  unfold Circuit.eval
  rw [foldLayers_eq_of_all_nil x c.layers [] (all_nil_of_sum_map_length_eq_zero c.layers h)]
  rfl

/-- **必要性**：`Sr ≡ 0` 且 `W ≡ False` 时 `hRed` **假**。
    所以 `hSr : ∀ n, 1 ≤ Sr n` 不是装饰品。 -/
theorem hRed_needs_one (d : Nat) (m Sew : Nat → Nat) :
    ¬ SuccinctRefutationConcrete d (fun _ _ _ => False) m Sew (fun _ => 0) := by
  rintro ⟨refute, hsize, hsem⟩
  -- 取空电路 `e`（规模 0 ≤ Sew 0，门槛条件恒真）。
  let e : Circuit (m 0) d := ⟨[]⟩
  have hsz : Circuit.size e = 0 := rfl
  -- 规模义务把它压到 0。
  have h0 : Circuit.size (refute 0 [] e) = 0 := by
    have hle := hsize 0 [] e (by rw [hsz]; exact Nat.zero_le (Sew 0))
    simpa using hle
  -- 规模 0 ⇒ 恒输出 false ⇒ 不可满足。
  have hsat : ¬ RouteWilliams3.Satisfiable (toCircuitClass d) (m 0) (refute 0 [] e) := by
    rintro ⟨y, -, hy⟩
    rw [eval_toClass, eval_eq_false_of_size_zero (refute 0 [] e) y h0] at hy
    exact Bool.false_ne_true hy
  -- 但语义义务（`W ≡ False`）要求它可满足。
  exact hsat ((hsem 0 [] e).mpr (fun hf => hf))

/-! ## §3 缺口的精确记账：`RefuteModelGap`

  `hRed` 能证，恰恰因为当前 `SuccinctRefutation` 的定义**没有**要求
  `refute` 由输入电路经高效计算得到。这就是建模缺口，明写出来，
  免得把「构造成功」误当成「Williams 的 succinct refutation 已被形式化」。 -/

/-- **建模缺口（明写，不当定理）**：本仓库的 `SuccinctRefutation` 里
    `refute` 是任意函数，缺两件事：

    1. **效率**：没有任何「`refute n x e` 可由 `(n, x, e)` 在
       `poly(|e|)` 时间内算出」的约束（Williams 定理里的关键内容之一）；
    2. **非一致性**：`refute` 可以非一致地依赖 `n` 与 `W` 的真值，
       而不只是 `e` 的内容。

    因此本文件的构造只用常数电路，**无视** `e` 的规模 `Sew` 与结构。
    这两条在现语句下**不可能**被证（也没人能证），所以写成文档而不是定理。 -/
def RefuteModelGap : Prop :=
  True  -- 占位：缺口是「语句缺少约束」，不是关于对象的命题；见上方说明。

/-- 缺口的具体证据（可证的那一半）：构造出的 `refute` 对 `e` 的依赖
    **只经过** `truthTable e` 的一个 `Bool` 判定结果，对规模 `Sew` 完全无视。 -/
theorem refuteOf_ignores_Sew (d : Nat) (W : Nat → List Bool → List Bool → Prop)
    (m : Nat → Nat) (hdec : ∀ n x t, Decidable (W n x t))
    (n : Nat) (x : List Bool) (e₁ e₂ : Circuit (m n) d)
    (h : truthTable e₁ = truthTable e₂) :
    refuteOf d W m hdec n x e₁ = refuteOf d W m hdec n x e₂ := by
  unfold refuteOf
  rw [h]

/-! ## §4 `williams_acc0_concrete` 去掉 `hRed` 后的版本

    把 §1 的构造直接代进 `WilliamsConcrete.williams_acc0_concrete`，
    假设表里不再出现 `hRed`（换成 `hdec` + `hSr`）。 -/

/-- **Williams（具体电路形态，`hRed` 已消去）**。

    与 `williams_acc0_concrete` 逐字相同，只把
    `hRed : SuccinctRefutationConcrete ...` 换成
    `hdec : ∀ n x t, Decidable (W n x t)` 与 `hSr : ∀ n, 1 ≤ Sr n`。 -/
theorem williams_acc0_concrete_no_hRed
    (d : Nat) (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (Sew Sr : Nat → Nat)
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW' : ∀ (L : RouteWilliams3.BinLang), RouteWilliams3.NEXP NT L →
      ∀ (n : Nat) (x : List Bool), x.length = n → L x →
      ∃ e : Circuit (n ^ c) d,
        Circuit.size e ≤ Sew n ∧ W n x (truthTable e))
    (hdec : ∀ n x t, Decidable (W n x t))
    (hSr : ∀ n, 1 ≤ Sr n)
    (hAlg : ConcreteACCSATAlgorithm d)
    (hSize : ∀ n : Nat, Sr n ≤ hAlg.sizeLimit (n ^ c))
    (hFits : ∀ n : Nat, n + Sew n ≤ hAlg.time (n ^ c))
    (hGuess : RouteWilliams3.GuessAndSolve NT (toCircuitClass d) (fun n : Nat => n ^ c))
    (hNTmono : RouteWilliams3.NTMonotone NT)
    (hTier : RouteWilliams3.NEXPTierGap NT) :
    ¬ RouteWilliams3.NEXPSubsetC NT (toCircuitClass d) :=
  williams_acc0_concrete d NT W c Sew Sr hW hEW'
    (hRed_holds d W (fun n : Nat => n ^ c) Sew Sr hdec hSr)
    hAlg hSize hFits hGuess hNTmono hTier

/-! ## §5 `#eval` 实测（`m = 2`）

    展开门数与猜的空间（与 Q2 交付的数字一致：4 门、4 条描述）。
    `guessDesc` 本身的数字（第 5 步状态 `[6,5,6,6]`）见上方 ⚠️ 注：
    Q2 模块在 HEAD 编译不过，已在 `/tmp` 用历史版本单独复核。 -/

-- 展开门数：`m = 2` ⇒ 2^2 = 4 门（=「4 门」）。
#eval (expand ⟨2, 2, fun _ => ⟨true, true, true⟩⟩).size

-- 猜的空间：2^2 = 4 条描述（=「4 分支」）。
#eval (List.finRange (2 ^ 2)).length

-- 常数电路的真值表（n = 2）：恒真 / 恒假。
#eval truthTable (constTrue 2 2)
#eval truthTable (constFalse 2 2)
#eval (Circuit.size (constTrue 2 2), Circuit.size (constFalse 2 2))

/-- `refuteOf` 在 `W ≡ True` 上确实返回恒假电路（规模 1）。 -/
example : Circuit.size (refuteOf 2 (fun _ _ _ => True) (fun _ => 2)
    (fun _ _ _ => inferInstance) 0 [] (constTrue 2 2)) = 1 := rfl

/-- 语义验收（非空真检查）：`W ≡ False` 时 `refuteOf` 的输出电路**真的可满足**。 -/
theorem refuteOf_false_satisfiable :
    RouteWilliams3.Satisfiable (toCircuitClass 2) 2
      (refuteOf 2 (fun _ _ _ => False) (fun _ => 2) (fun _ _ _ => inferInstance) 0 []
        (constTrue 2 2)) :=
  satisfiable_constTrue 2 2

/-! ## §6 公理审计 -/

#print axioms PvsNP.RefuteConcrete.hRed_holds
#print axioms PvsNP.RefuteConcrete.hRed_needs_one
#print axioms PvsNP.RefuteConcrete.williams_acc0_concrete_no_hRed
#print axioms PvsNP.RefuteConcrete.hRed_holds_classical

end RefuteConcrete
end PvsNP
