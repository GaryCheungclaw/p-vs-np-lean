/-
  PvsNP/RefuteHardened.lean — M1g：把 `refute` 接口加硬第一刀（+ 诚实边界）

  ## 这一轮做了什么

  1. `PolyRefute`：给「SAT 反驳器 / 求解器」形态的 `refute` 加上
     **步数函数 `cost` + 多项式界 `cost_poly` + 可靠性 `sound` + 完备性 `complete`**。
  2. `old_refute_insufficient`：**没有证成**。原因是接口里 `cost` 是**自由字段**，
     任何 sound+complete 的函数都能挂一个 `cost ≡ 0` 装扮成 `PolyRefute`
     （定理 `poly_cost_is_free`）。所以「存在老接口 refute 不是 PolyRefute」
     在字面意义上**是假的**，本文件证的是它的**否定**
     （`old_refute_insufficient_false`）。这一步**不把猜想写成定理**。
  3. 能证的最强证据：暴力枚举构造 `bruteRefute` 是 sound+complete 的 `RefuteFn`，
     其**自然步数**是 `2^n`，而 `2^n` **不可能**被任何 `n^e + e` 界住
     （`brute_cost_not_poly`，算术已机检）。这是「本仓库里没有任何已知的多项式
     时间构造」的**证据**，不是不可能性定理。
  4. `hRed_hardened`：把电路构造版接口 `SuccinctRefutationConcrete` 加一层
     `cost`（`PolySuccinctRefutationConcrete`），并接上主定理
     `williams_acc0_hardened2`。同时证 `poly_succinct_cost_free`：
     这一层 cost 同样是自由的 → 加硬在字面上**仍是空的**（诚实记账）。

  ## 纪律
  零 sorry / 零 admit / 零新增 axiom；只依赖 `PvsNP.WilliamsHardened`（进而
  `WilliamsConcrete` / `ACC0Concrete`）与 `Mathlib.Tactic`。
-/

import PvsNP.WilliamsHardened
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace RefuteHardened

open PvsNP.ACC0Concrete

/-! ## §0 赋值枚举 `allAssignments`

  `n` 个布尔变量的**全部** `2^n` 个赋值，按递归顺序列出：
  `allAssignments 0 = [[]]`，`allAssignments (n+1)` 把每个赋值分别前置 `true`
  与 `false`。这是下面暴力反驳器的搜索空间。 -/

/-- 「赋值」就是长度 `n` 的布尔串；下面的接口直接用 `List Bool`，
    长度约束由 `sound` 字段（`a.length = n`）强制，不再打子类型包装。 -/
abbrev Assignment (n : Nat) := List Bool

/-- `n` 个变量的全部赋值（长度 `2^n`，每个长 `n`）。 -/
def allAssignments : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allAssignments n).flatMap (fun a => [true :: a, false :: a])

/-- 每个出现过的赋值长度正好是 `n`。 -/
theorem length_allAssignments : ∀ (n : Nat) (a : List Bool),
    a ∈ allAssignments n → a.length = n := by
  intro n
  induction n with
  | zero =>
    intro a ha
    simp only [allAssignments, List.mem_singleton] at ha
    subst ha
    rfl
  | succ k ih =>
    intro a ha
    simp only [allAssignments, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    obtain ⟨b, hb, rfl | rfl⟩ := ha
    · simp [ih b hb]
    · simp [ih b hb]

/-- **完备性（枚举真的枚举全了）**：任何长度 `n` 的赋值都在列表里。 -/
theorem mem_allAssignments : ∀ (n : Nat) (a : List Bool),
    a.length = n → a ∈ allAssignments n := by
  intro n
  induction n with
  | zero =>
    intro a ha
    have hnil : a = [] := List.length_eq_zero_iff.mp ha
    subst hnil
    simp [allAssignments]
  | succ k ih =>
    intro a ha
    cases a with
    | nil => simp at ha
    | cons b rest =>
      have hrest : rest.length = k := by simp at ha; omega
      have hmem := ih rest hrest
      simp only [allAssignments, List.mem_flatMap]
      refine ⟨rest, hmem, ?_⟩
      cases b <;> simp

/-- 列表长度 = `2^n`（非空真：搜索空间确实是指数大小）。 -/
theorem allAssignments_length (n : Nat) : (allAssignments n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hpair : ∀ (l : List (List Bool)),
        (l.flatMap (fun a => [true :: a, false :: a])).length = 2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ihx =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil, ihx]
        omega
    simp only [allAssignments, hpair, ih, Nat.pow_succ]
    ring

/-! ## §1 暴力反驳器 `bruteRefute`（sound + complete，步数 `2^n`）

  在 `allAssignments n` 里找第一个使电路输出 `true` 的赋值。找到就返回它，
  找不到返回 `none`（此时电路确实不可满足）。**这是本仓库里唯一真实的
  「反驳器」构造**——它显然不是多项式时间：最坏要扫完 `2^n` 个赋值。 -/

/-- 暴力搜索：第一满足的赋值。 -/
def bruteRefute (n d : Nat) (c : Circuit n d) : Option (List Bool) :=
  (allAssignments n).find? (fun a => Circuit.eval c a)

/-- 找到的赋值真满足电路，且长度正确。 -/
theorem bruteRefute_sound (n d : Nat) (c : Circuit n d) (a : List Bool)
    (h : bruteRefute n d c = some a) :
    a.length = n ∧ Circuit.eval c a = true :=
  ⟨length_allAssignments n a (List.mem_of_find?_eq_some h), List.find?_some h⟩

/-- 只要存在满足赋值，暴力搜索就不会返回 `none`（完备）。 -/
theorem bruteRefute_complete (n d : Nat) (c : Circuit n d)
    (h : ∃ x : List Bool, x.length = n ∧ Circuit.eval c x = true) :
    bruteRefute n d c ≠ none := by
  obtain ⟨x, hx, he⟩ := h
  intro hnone
  have hall := (List.find?_eq_none.mp hnone) x (mem_allAssignments n x hx)
  exact hall he

/-! ## §2 两个接口：软的 `RefuteFn` 与硬的 `PolyRefute` -/

/-- **软接口**（老接口的形状）：只要求「找到就真、有解必找到」，**不提步数**。 -/
structure RefuteFn where
  refute : (n d : Nat) → Circuit n d → Option (List Bool)
  sound : ∀ (n d : Nat) (c : Circuit n d) (a : List Bool),
    refute n d c = some a → a.length = n ∧ Circuit.eval c a = true
  complete : ∀ (n d : Nat) (c : Circuit n d),
    (∃ x : List Bool, x.length = n ∧ Circuit.eval c x = true) → refute n d c ≠ none

/-- **硬接口**：软接口 + 步数函数 `cost` + 多项式界 `cost_poly`。

    ⚠️ 注意 `cost` 与 `refute` 之间**没有任何约束**（本仓库没有机器模型 /
    步数语义），所以 `cost` 是可自由填的 —— 见 §3 `poly_cost_is_free`。 -/
structure PolyRefute extends RefuteFn where
  cost : Nat → Nat
  cost_poly : ∃ e : Nat, ∀ n : Nat, cost n ≤ n ^ e + e

/-- 硬接口忘掉 cost 就是软接口。 -/
def PolyRefute.forgetCost (P : PolyRefute) : RefuteFn where
  refute := P.refute
  sound := P.sound
  complete := P.complete

/-- 暴力反驳器是合法的软接口实例。 -/
def bruteRefuteFn : RefuteFn where
  refute := bruteRefute
  sound := bruteRefute_sound
  complete := bruteRefute_complete

/-! ## §3 诚实记账（一）：`cost` 字段是自由的

  `PolyRefute` 想在「老接口」上加「必须多项式时间」这一刀，但因为
  `cost` 与 `refute` 毫无关联，这一刀落空：**任何**软接口实例都能挂
  `cost ≡ 0`、`e = 0`（`0 ≤ n^0 + 0 = 1`）变成硬接口实例。

  于是「存在老接口的 refute 能过 `hRed` 但不是 `PolyRefute`」在字面意义上
  **是假的**。我们把它的否定证出来，**不**把猜想写成定理。 -/

/-- **加硬失败（可证的那一半）**：任何软接口都能装扮成硬接口。 -/
theorem poly_cost_is_free (R : RefuteFn) :
    ∃ P : PolyRefute, P.refute = R.refute := by
  refine ⟨⟨R, fun _ => 0, ⟨0, ?_⟩⟩, rfl⟩
  intro n
  simp

/-- **`old_refute_insufficient` 的诚实版**：字面命题的否定。

    字面命题是「存在软接口 refute，不能成为任何 `PolyRefute`」。它是假的：
    由 `poly_cost_is_free`，每个软接口都能成为某个 `PolyRefute`。 -/
theorem old_refute_insufficient_false :
    ¬ (∃ R : RefuteFn, ∀ P : PolyRefute, P.refute ≠ R.refute) := by
  rintro ⟨R, hR⟩
  obtain ⟨P, hP⟩ := poly_cost_is_free R
  exact hR P hP

/-! ## §4 诚实记账（二）：自然构造的步数真的不是多项式

  `cost` 字段虽然自由，但**暴力反驳器的真实工作量**是 `2^n` 次求值。
  可以机检：`2^n` 不可能被任何 `n^e + e` 界住。这是「本仓库没有已知的
  多项式时间反驳构造」的**证据**（不是不可能性定理）。 -/

/-- 支配引理：`2^n` 最终超过每个 `n^e + e`。 -/
theorem not_poly_bound : ¬ ∃ e : Nat, ∀ n : Nat, 2 ^ n ≤ n ^ e + e := by
  rintro ⟨e, he⟩
  -- 取 `n = 2^(e+1)`：`n^e = 2^(e(e+1))`，而 `2^n = 2^(2^(e+1))`。
  have hkey : ∀ d : Nat, 1 ≤ d → d * (d + 1) + 1 ≤ 2 ^ (d + 1) := by
    intro d hd
    have hquad : ∀ m : Nat, 2 ≤ m → m * (m + 1) < 2 ^ (m + 1) := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ k ih =>
        intro hk
        rcases Nat.lt_or_ge k 2 with hlt | hge
        · interval_cases k <;> decide
        · have hprev := ih hge
          have hle : (k + 1) * (k + 2) ≤ 2 * (k * (k + 1)) := by nlinarith
          have h2 : 2 * (k * (k + 1)) < 2 * 2 ^ (k + 1) :=
            Nat.mul_lt_mul_of_pos_left hprev (by decide)
          have h3 : 2 * 2 ^ (k + 1) = 2 ^ (k + 2) := by
            rw [show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ]; ring
          rw [h3] at h2
          rw [show k + 1 + 1 = k + 2 by omega]
          omega
    rcases Nat.lt_or_ge d 2 with hlt | hge
    · interval_cases d <;> decide
    · have := hquad d hge; omega
  rcases Nat.eq_zero_or_pos e with h0 | hp
  · subst h0
    have := he 1
    simp at this
  · have hk := hkey e hp
    have hinst := he (2 ^ (e + 1))
    have hpoweq : (2 ^ (e + 1)) ^ e = 2 ^ (e * (e + 1)) := by
      rw [← Nat.pow_mul]; congr 1; ring
    rw [hpoweq] at hinst
    have hgt : e < 2 ^ (e * (e + 1)) := by
      have h1 : e < 2 ^ e := Nat.lt_two_pow_self
      have h2 : 2 ^ e ≤ 2 ^ (e * (e + 1)) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)
      omega
    have hmid : 2 ^ (e * (e + 1)) + e < 2 ^ (e * (e + 1)) + 2 ^ (e * (e + 1)) := by
      omega
    have hsum : 2 ^ (e * (e + 1)) + 2 ^ (e * (e + 1)) = 2 ^ (e * (e + 1) + 1) := by
      rw [Nat.pow_succ]; ring
    rw [hsum] at hmid
    have hfin : 2 ^ (e * (e + 1) + 1) ≤ 2 ^ (2 ^ (e + 1)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega

/-- 暴力反驳器的真实步数界 `2^n` 不满足任何多项式界。 -/
theorem brute_cost_not_poly :
    ¬ ∃ e : Nat, ∀ n : Nat, (allAssignments n).length ≤ n ^ e + e := by
  rintro ⟨e, he⟩
  apply not_poly_bound
  refine ⟨e, fun n => ?_⟩
  have h := he n
  rwa [allAssignments_length] at h

/-! ## §5 电路构造版接口的加硬：`PolySuccinctRefutationConcrete`

  `hRed`（`SuccinctRefutationConcrete`）的 `refute` 是**电路构造器**，
  不是求解器。加硬方式是给它再挂一个 `cost` 字段。同样地，这个 cost
  与构造器无关联，所以**加硬仍是空的**（`poly_succinct_cost_free`）。
  本节的定理 `williams_acc0_hardened2` 至少保证：接上主定理的管道是通的。 -/

open PvsNP.WilliamsConcrete
open PvsNP.WilliamsHardened

/-- 电路构造器版硬接口：在 `SuccinctRefutationConcrete` 上再挂 `cost`。 -/
def PolySuccinctRefutationConcrete (d : Nat)
    (W : Nat → List Bool → List Bool → Prop)
    (m Sew Sr : Nat → Nat) : Prop :=
  ∃ (refute : (n : Nat) → List Bool → Circuit (m n) d → Circuit (m n) d)
    (cost : Nat → Nat),
    (∃ e : Nat, ∀ n : Nat, cost n ≤ n ^ e + e) ∧
    (∀ (n : Nat) (x : List Bool) (e : Circuit (m n) d),
      Circuit.size e ≤ Sew n → Circuit.size (refute n x e) ≤ Sr n) ∧
    (∀ (n : Nat) (x : List Bool) (e : Circuit (m n) d),
      RouteWilliams3.Satisfiable (toCircuitClass d) (m n) (refute n x e) ↔
        ¬ W n x (truthTable e))

/-- **`hRed_hardened`**：硬接口 ⇒ 老接口（丢掉 cost 字段）。 -/
theorem hRed_hardened (d : Nat) (W : Nat → List Bool → List Bool → Prop)
    (m Sew Sr : Nat → Nat)
    (h : PolySuccinctRefutationConcrete d W m Sew Sr) :
    SuccinctRefutationConcrete d W m Sew Sr := by
  obtain ⟨refute, _, _, hsize, hsem⟩ := h
  exact ⟨refute, hsize, hsem⟩

/-- **加硬是空的（电路构造侧）**：老接口也能挂 `cost ≡ 0`。 -/
theorem poly_succinct_cost_free (d : Nat)
    (W : Nat → List Bool → List Bool → Prop) (m Sew Sr : Nat → Nat)
    (h : SuccinctRefutationConcrete d W m Sew Sr) :
    PolySuccinctRefutationConcrete d W m Sew Sr := by
  obtain ⟨refute, hsize, hsem⟩ := h
  exact ⟨refute, fun _ => 0, ⟨0, fun n => by simp⟩, hsize, hsem⟩

/-- 两侧等价：`PolySuccinctRefutationConcrete ↔ SuccinctRefutationConcrete`。 -/
theorem poly_succinct_iff (d : Nat)
    (W : Nat → List Bool → List Bool → Prop) (m Sew Sr : Nat → Nat) :
    PolySuccinctRefutationConcrete d W m Sew Sr ↔
      SuccinctRefutationConcrete d W m Sew Sr :=
  ⟨hRed_hardened d W m Sew Sr, poly_succinct_cost_free d W m Sew Sr⟩

/-- **Williams（加硬接口版）**：与 `williams_acc0_hardened` 逐条同形，
    只把 `hRed` 换成硬接口 `PolySuccinctRefutationConcrete`。 -/
theorem williams_acc0_hardened2
    (d : Nat) (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (Sew Sr : Nat → Nat) (N₀ : Nat)
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW' : ∀ (L : RouteWilliams3.BinLang), RouteWilliams3.NEXP NT L →
      ∀ (n : Nat) (x : List Bool), x.length = n → L x →
      ∃ e : Circuit n d, Circuit.size e ≤ Sew n ∧ W n x (truthTable e))
    (hRed : PolySuccinctRefutationConcrete d W (fun n => n) Sew Sr)
    (hAlg : ConcreteACCSATAlgorithm d)
    (hSize : ∀ n : Nat, N₀ ≤ n → Sr n ≤ hAlg.sizeLimit n)
    (hFits : PvsNP.WilliamsArith.HFitsPure Sew 1 N₀)
    (hCost : ∀ n : Nat, N₀ ≤ n → n + Sew n + hAlg.time n ≤ 2 ^ n / n)
    (hGuess : GuessAndSolveEvCost NT (toCircuitClass d) (fun n => n))
    (hTier : ¬ PvsNP.WilliamsEngine.InFastEv NT (fun n => 2 ^ n / n)) :
    ¬ RouteWilliams3.NEXPSubsetC NT (toCircuitClass d) :=
  williams_acc0_hardened d NT W Sew Sr N₀ hW hEW'
    (hRed_hardened d W (fun n => n) Sew Sr hRed)
    hAlg hSize hFits hCost hGuess hTier

/-! ## §6 `#eval`：具体小电路的搜索步数

  `n = 3`：搜索空间 8；`n = 4`：16。恒假电路上必须扫完全部（`find?` 返回
  `none`），所以步数恰是 `2^n` —— 这就是非多项式的可观测证据。 -/

/-- 恒假电路（单门 `andG 0 0`，恒输出 `false`）。 -/
def constFalseC (n d : Nat) : Circuit n d := ⟨[[Gate.andG 0 0]]⟩

-- n = 3：恒假电路上暴力搜索返回 none（无解），步数 = 8。
#eval (allAssignments 3).length
#eval (bruteRefute 3 3 (constFalseC 3 3)).isSome
-- n = 4：步数 = 16。
#eval (allAssignments 4).length
#eval (bruteRefute 4 4 (constFalseC 4 4)).isSome
-- 非空真：恒真电路（单门 `notG 0`）上第一条赋值就被找到。
def constTrueC (n d : Nat) : Circuit n d := ⟨[[Gate.notG 0]]⟩
#eval (bruteRefute 3 3 (constTrueC 3 3)).isSome

end RefuteHardened
end PvsNP
