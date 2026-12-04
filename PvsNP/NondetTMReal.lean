/-
# E14：把 `NP` 接到**真的非确定图灵机**上（步数记账）

E13（`PvsNP/CoNPReal.lean`）证明了 `taut_in_coNP`，但它自己登记的最大缺口是：

> `check` 没有时间上界，`NP` 未接图灵机。允许任意 `Bool` 检查器 + 经典选择时
> `check f _ := decide (L f)` 能让任意语言落进 `NP` —— 所以那份定义是 NP 的**上近似**。

本文件做两件事，并把「做了」和「没做」严格分开。

## 做了（全部机器检验，零假设）

1. **真的非确定图灵机** `NondetTM`：状态集 `Fin (nQ+1)`、字母表 `Fin (nΓ+1)`、
   起始态、空白符、输入映射、转移函数
   `stepN : Q → Γ → List (Q × Γ × Dir)`。状态与字母表都是 `Fin _`，
   所以转移表是**有限对象**（有限定义域上的函数），且 `stepN` 看不到输入串 ——
   这两点与真图灵机一致，也是它和 E13 的 `Verifier.check` 的关键区别。
   接受态集合 `acc : Fin (nQ+1) → Bool` 是 `AcceptsWithin` 的参数
   （等价于把 `F` 作为机器的字段；见 §2 注记）。
2. 单步 `step`、走 `t` 步 `run`、初始格局 `init`，全是具体总函数。
3. `AcceptsWithin M acc x t`：存在一条 ≤ `t` 步的路径**停机且停在接受态**。
   证：单调性、`t = 0` 刻画、`Det` 机器路径唯一、补接受集的对偶
   （`acceptsWithin_compl`）。
4. `NTIME f`（含「所有分支在 `f |x|` 步内停机」的总性条件）、`NTIME_mono`。
5. **反退化**（对 E13 缺口的正面回答）：
   * `not_NTIME_zero_pair`：`fun x => x = [true,true]` **不在** `NTIME (fun _ => 0)`；
   * `univ_mem_NTIME_zero`：全体语言在 `NTIME 0` 里（显式机器 `nQ = 0, nΓ = 0`）；
   * `NP_semantic_universal`：**E13 的 `NP` 包含每一个语言**（机器检验）；
   * `NP_semantic_vs_NTIME_zero`：两者合起来 —— E13 的 `NP` 不可能是机器时间类。
6. `Det`、`DTIME`、`DTIME_subset_NTIME`、`DTIME_subset_coNTIME`。

## 没做（明确标出，不许当成证了）

* **`check` 编译成机器**：`assignCheck : Formula → List Bool → Bool` 是 Lean 函数，
  本文件没有把它编译成 `NondetTM` 的转移表（需要公式编码 + 求值机）。
  §7 的 `CheckCompiled` 把这个缺口写成**命题参数**。
* **猜测证书的包装机**：`GuessWrapper` 同样是命题参数（§7）。
  因此 `NP ⊆ PolyNTIME` 是**条件式** `NP_subset_PolyNTIME_of_guessWrapper`。
* 所以 `TAUT` 的机器时间版 `coPolyNTIME` 成员资格也是条件式
  （`taut_in_coPolyNTIME_of_compiled`）。
  E13 的语义版 `coNP TAUT` 照原样重述（`taut_in_coNP_semantic`），两者不同。

零 `sorry` / `admit` / 新增 `axiom`；`#print axioms` 见 §9。
-/

import PvsNP.CoNPReal
import Mathlib.Tactic

set_option autoImplicit false

namespace PvsNP.NondetTMReal

open PvsNP.ProofSystemReal

/-! ## 1. 非确定图灵机：具体、有限、总 -/

/-- 带头移动方向。 -/
inductive Dir where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- 非确定单带图灵机。

* `nQ + 1` 个状态、`nΓ + 1` 个带符号（`+1` 保证类型非空）；
* `start` 起始态；`blank` 空白符；`inp` 把输入位映射成带符号；
* `stepN q a` 是 `(状态, 读到的符号)` 的**全部**可能后继（空表 = 该分支停机）。

`stepN` 的定义域是 `Fin (nQ+1) × Fin (nΓ+1)`，有限，所以它就是一张有限转移表；
它**不能**读输入串。

接受态集合不放在结构里，而是 `AcceptsWithin` 的显式参数
`acc : Fin (nQ+1) → Bool`。这与「把 `F` 作为机器的第六个字段」在数学上等价
（任何 `Bool` 值的有限状态函数都描述一个有限接受集），但让补语言的处理
`acc` ↔ `!acc` 不需要任何类型转换。 -/
structure NondetTM where
  nQ : Nat
  nΓ : Nat
  start : Fin (nQ + 1)
  blank : Fin (nΓ + 1)
  inp : Bool → Fin (nΓ + 1)
  stepN : Fin (nQ + 1) → Fin (nΓ + 1) → List (Fin (nQ + 1) × Fin (nΓ + 1) × Dir)

/-- 一个格局：状态 + 左带（头左侧，逆序）+ 头下符号 + 右带。 -/
structure Cfg (nQ nΓ : Nat) where
  state : Fin (nQ + 1)
  left : List (Fin (nΓ + 1))
  head : Fin (nΓ + 1)
  right : List (Fin (nΓ + 1))
  deriving DecidableEq

/-- 机器 `M` 的格局类型。 -/
abbrev C (M : NondetTM) : Type := Cfg M.nQ M.nΓ

/-- 按方向移动带头（越界补 `blank`）。 -/
def move (M : NondetTM) (s : Fin (M.nQ + 1))
    (l : List (Fin (M.nΓ + 1))) (a : Fin (M.nΓ + 1)) (r : List (Fin (M.nΓ + 1))) :
    Dir → C M
  | .stay => ⟨s, l, a, r⟩
  | .left =>
      match l with
      | [] => ⟨s, [], M.blank, a :: r⟩
      | b :: l' => ⟨s, l', b, a :: r⟩
  | .right =>
      match r with
      | [] => ⟨s, a :: l, M.blank, []⟩
      | b :: r' => ⟨s, a :: l, b, r'⟩

/-- 单步：把 `stepN` 的每个后继搬到带上。 -/
def step (M : NondetTM) (c : C M) : List (C M) :=
  (M.stepN c.state c.head).map
    (fun p => move M p.1 c.left p.2.1 c.right p.2.2)

/-- 走 `t` 步得到的所有格局（含重数：每条路径一份）。 -/
def run (M : NondetTM) : Nat → C M → List (C M)
  | 0, c => [c]
  | t + 1, c => (run M t c).flatMap (step M)

/-- 初始格局：输入位铺在带上，头在第一位。 -/
def init (M : NondetTM) (x : List Bool) : C M :=
  match x with
  | [] => ⟨M.start, [], M.blank, []⟩
  | b :: bs => ⟨M.start, [], M.inp b, bs.map M.inp⟩

/-! ## 2. 停机与「`t` 步内接受」 -/

/-- 该格局没有后继（停机）。 -/
def Halted (M : NondetTM) (c : C M) : Prop := M.stepN c.state c.head = []

/-- **`t` 步内接受**：接受集 `acc` 下，存在 `s ≤ t`、存在一条 `s` 步路径，
停在一个接受态上。 -/
def AcceptsWithin (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (x : List Bool)
    (t : Nat) : Prop :=
  ∃ s, s ≤ t ∧ ∃ c : C M, c ∈ run M s (init M x) ∧ Halted M c ∧ acc c.state = true

/-- 精确时刻的接受（`Det` + 已在 `t` 停机时与 `AcceptsWithin` 一致，§6）。 -/
def AcceptsAt (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (x : List Bool)
    (t : Nat) : Prop :=
  ∃ c : C M, run M t (init M x) = [c] ∧ acc c.state = true

@[simp] theorem run_zero (M : NondetTM) (c : C M) : run M 0 c = [c] := rfl

@[simp] theorem run_succ (M : NondetTM) (t : Nat) (c : C M) :
    run M (t + 1) c = (run M t c).flatMap (step M) := rfl

@[simp] theorem step_of_halted (M : NondetTM) {c : C M} (h : Halted M c) :
    step M c = [] := by
  unfold step
  rw [h]
  rfl

@[simp] theorem flatMap_singleton (M : NondetTM) (c : C M) :
    ([c] : List (C M)).flatMap (step M) = step M c := by
  simp

/-- 一次 `flatMap`：所有活着的格局都已停机 ⇒ 下一步为空。 -/
theorem flatMap_step_eq_nil (M : NondetTM) (l : List (C M))
    (h : ∀ c ∈ l, Halted M c) : l.flatMap (step M) = [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      have hcons : (a :: t).flatMap (step M) = step M a ++ t.flatMap (step M) := rfl
      rw [hcons, step_of_halted M (h a (by simp))]
      simp only [List.nil_append]
      exact ih (fun c hc => h c (by simp [hc]))

/-- 空运行集在更晚时刻仍为空。 -/
theorem run_nil_add (M : NondetTM) (c : C M) :
    ∀ (t k : Nat), run M t c = [] → run M (t + k) c = [] := by
  intro t k
  induction k with
  | zero => intro h; simpa using h
  | succ k ih =>
      intro h
      have h1 : run M (t + k) c = [] := ih h
      rw [show t + (k + 1) = (t + k) + 1 from by omega, run_succ, h1]
      rfl

/-- 若 `t` 时刻所有活着的分支都已停机，则从 `t+1` 起运行集全空。 -/
theorem run_nil_of_all_halted (M : NondetTM) (c : C M) {t : Nat}
    (h : ∀ d ∈ run M t c, Halted M d) : ∀ k : Nat, run M (t + 1 + k) c = [] := by
  intro k
  have h1 : run M (t + 1) c = [] := by
    rw [run_succ]
    exact flatMap_step_eq_nil M (run M t c) h
  have h2 : run M (t + 1 + k) c = [] := by
    have heq : t + 1 + k = (t + 1) + k := by omega
    rw [heq]
    exact run_nil_add M c (t + 1) k h1
  exact h2

/-- 停机格局再走一步就没了。 -/
theorem run_one_of_halted (M : NondetTM) {c : C M} (h : Halted M c) :
    run M 1 c = [] := by
  show (run M 0 c).flatMap (step M) = []
  rw [run_zero, flatMap_singleton, step_of_halted M h]

/-! ## 3. 基本性质 -/

/-- 单调性：`t ≤ t'` 时接受集变大。 -/
theorem acceptsWithin_mono (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool)
    (x : List Bool) {t t' : Nat} (h : t ≤ t') (hacc : AcceptsWithin M acc x t) :
    AcceptsWithin M acc x t' := by
  obtain ⟨s, hs, c, hc, hh, ha⟩ := hacc
  exact ⟨s, le_trans hs h, c, hc, hh, ha⟩

/-- `t = 0`：只有初始格局本身可能被接受。 -/
theorem acceptsWithin_zero (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool)
    (x : List Bool) :
    AcceptsWithin M acc x 0 ↔ Halted M (init M x) ∧ acc (init M x).state = true := by
  constructor
  · rintro ⟨s, hs, c, hc, hh, ha⟩
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
    subst hs0
    rw [run_zero] at hc
    have hc' : c = init M x := by simpa using hc
    subst hc'
    exact ⟨hh, ha⟩
  · rintro ⟨hh, ha⟩
    exact ⟨0, le_rfl, init M x, by simp, hh, ha⟩

/-! ## 4. `NTIME` 与单调性 -/

/-- 机器语言（输入是 `{0,1}*`）。 -/
abbrev Lang := List Bool → Prop

/-- `L ∈ NTIME f`：存在一台非确定机和一个接受集，使得

* **总性**：在 `f |x|` 时刻，每条还活着的分支都已停机；
* **正确性**：`L x` 当且仅当它在 `f |x|` 步内停机接受。 -/
def NTIME (f : Nat → Nat) (L : Lang) : Prop :=
  ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool),
    (∀ x : List Bool, ∀ c ∈ run M (f x.length) (init M x), Halted M c) ∧
    (∀ x : List Bool, L x ↔ AcceptsWithin M acc x (f x.length))

/-- 总性 + `Det` 下，把时间界放大不改变「接受」：接受只能发生在停机时刻，
而停机时刻必 ≤ 原界。 -/
theorem acceptsWithin_of_le_of_total (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool)
    (x : List Bool) {t t' : Nat}
    (htot : ∀ c ∈ run M t (init M x), Halted M c) (_ht : t ≤ t')
    (h : AcceptsWithin M acc x t') : AcceptsWithin M acc x t := by
  obtain ⟨s, hs, c, hc, hh, ha⟩ := h
  have hsle : s ≤ t := by
    by_contra hlt
    push Not at hlt
    have hnil : run M (t + 1 + (s - (t + 1))) (init M x) = [] :=
      run_nil_of_all_halted M (init M x) htot (s - (t + 1))
    have heq : t + 1 + (s - (t + 1)) = s := by omega
    rw [heq] at hnil
    rw [hnil] at hc
    exact absurd hc (by simp)
  exact ⟨s, hsle, c, hc, hh, ha⟩

/-- 时间界变大，类变大。 -/
theorem NTIME_mono {f g : Nat → Nat} (hfg : ∀ n, f n ≤ g n) {L : Lang}
    (hL : NTIME f L) : NTIME g L := by
  obtain ⟨M, acc, htot, hmem⟩ := hL
  refine ⟨M, acc, ?_, fun x => ?_⟩
  · intro x c hc
    by_cases hle : g x.length = f x.length
    · rw [hle] at hc; exact htot x c hc
    · have hlt : f x.length + 1 ≤ g x.length := by
        rcases lt_or_eq_of_le (hfg x.length) with h | h
        · omega
        · exact absurd h.symm hle
      have hnil : run M (f x.length + 1 + (g x.length - (f x.length + 1))) (init M x) = [] :=
        run_nil_of_all_halted M (init M x) (htot x) (g x.length - (f x.length + 1))
      have heq : f x.length + 1 + (g x.length - (f x.length + 1)) = g x.length := by omega
      rw [heq] at hnil
      rw [hnil] at hc
      exact absurd hc (by simp)
  · constructor
    · intro hx
      exact acceptsWithin_mono M acc x (hfg x.length) ((hmem x).mp hx)
    · intro hx
      exact (hmem x).mpr (acceptsWithin_of_le_of_total M acc x (htot x) (hfg x.length) hx)

/-! ## 5. 反退化：`NTIME 0` 不是万能类 -/

/-- 显式机器 `nQ = 0, nΓ = 0`：一个状态、一个符号、立刻停机。 -/
def trivialMachine : NondetTM where
  nQ := 0
  nΓ := 0
  start := 0
  blank := 0
  inp := fun _ => 0
  stepN := fun _ _ => []

/-- 它在 0 步内接受**所有**输入。 -/
theorem univ_mem_NTIME_zero : NTIME (fun _ => 0) (fun _ => True) := by
  refine ⟨trivialMachine, fun _ => true, ?_, ?_⟩
  · intro x c hc
    rw [run_zero] at hc
    have hc' : c = init trivialMachine x := by simpa using hc
    subst hc'
    show trivialMachine.stepN (init trivialMachine x).state (init trivialMachine x).head = []
    rfl
  · intro x
    constructor
    · intro _; exact ⟨0, le_rfl, init trivialMachine x, by simp, by rfl, rfl⟩
    · intro _; trivial

/-- 一个**具体的**小语言：只含输入 `[true,true]`。 -/
def pairTT : Lang := fun x => x = [true, true]

/-- **具体反例**：`pairTT ∉ NTIME (fun _ => 0)`。

`t = 0` 时接受只取决于「起始态是否接受」和「起始态是否已停机」，
而这两项只用到 `init x` 的状态和头符号。`[true,true]` 与 `[true,false]`
的初始格局状态相同、头符号相同（都是 `inp true`），因此 0 步内的接受行为一模一样；
但 `pairTT [true,false] = false`，矛盾。 -/
theorem not_NTIME_zero_pair : ¬ NTIME (fun _ => 0) pairTT := by
  rintro ⟨M, acc, htot, hmem⟩
  have h1 : AcceptsWithin M acc [true, true] 0 := (hmem [true, true]).mp rfl
  have h2 : AcceptsWithin M acc [true, false] 0 := by
    rw [acceptsWithin_zero] at h1 ⊢
    exact h1
  have h3 : pairTT [true, false] := (hmem [true, false]).mpr h2
  exact absurd h3 (by simp [pairTT])

/-- 具体计算：`trivialMachine` 在空输入上 0 步后恰有 1 个格局，1 步后 0 个。 -/
theorem trivial_run_lengths :
    (run trivialMachine 0 (init trivialMachine [])).length = 1 ∧
    (run trivialMachine 1 (init trivialMachine [])).length = 0 := by
  constructor <;> rfl

/-- 具体的语言不等：`pairTT` 不是全体语言（`[true,false]` 是反例）。 -/
theorem pairTT_ne_univ : pairTT ≠ fun _ => True := by
  intro h
  have hmem : pairTT [true, false] := by rw [h]; trivial
  simpa [pairTT] using hmem

/-- `NTIME 0` 不是万能类。 -/
theorem not_forall_NTIME_zero : ¬ (∀ L : Lang, NTIME (fun _ => 0) L) := by
  intro h
  exact not_NTIME_zero_pair (h pairTT)

/-! ## 6. `Det` 机器与 `DTIME` -/

/-- 确定：每个 `(状态, 符号)` 至多一个后继。 -/
def Det (M : NondetTM) : Prop := ∀ q a, (M.stepN q a).length ≤ 1

theorem det_step_length (M : NondetTM) (hdet : Det M) (c : C M) :
    (step M c).length ≤ 1 := by
  unfold step
  rw [List.length_map]
  exact hdet c.state c.head

/-- `Det` 下 `run` 是空的或单元素。 -/
theorem det_run_nil_or_singleton (M : NondetTM) (hdet : Det M) :
    ∀ (t : Nat) (c : C M), run M t c = [] ∨ ∃ c', run M t c = [c'] := by
  intro t
  induction t with
  | zero => intro c; exact Or.inr ⟨c, rfl⟩
  | succ t ih =>
      intro c
      rcases ih c with h | ⟨c', hc'⟩
      · left
        rw [run_succ, h]
        rfl
      · rw [run_succ, hc', flatMap_singleton]
        cases hcase : step M c' with
        | nil => exact Or.inl rfl
        | cons d ds =>
            have hlen : (d :: ds).length ≤ 1 := by
              rw [← hcase]
              exact det_step_length M hdet c'
            have hds : ds = [] := by
              cases ds with
              | nil => rfl
              | cons e es =>
                  simp only [List.length_cons] at hlen
                  exact absurd hlen (by omega)
            exact Or.inr ⟨d, by rw [hds]⟩

/-- `Det` 下，属于运行集的格局唯一确定了运行集。 -/
theorem det_run_eq_singleton (M : NondetTM) (hdet : Det M) {t : Nat} {c0 c : C M}
    (h : c ∈ run M t c0) : run M t c0 = [c] := by
  rcases det_run_nil_or_singleton M hdet t c0 with hnil | ⟨c', hc'⟩
  · rw [hnil] at h
    exact absurd h (by simp)
  · rw [hc'] at h
    have : c = c' := by simpa using h
    rw [hc', this]

/-- **补语言的核心引理**：`Det` 且 `t` 时刻全部停机时，
把接受集取反恰好得到补语言的接受谓词。 -/
theorem acceptsWithin_compl (M : NondetTM) (hdet : Det M)
    (acc : Fin (M.nQ + 1) → Bool) (x : List Bool) (t : Nat)
    (huniq : ∃ c : C M, run M t (init M x) = [c])
    (hhalt : ∀ c : C M, run M t (init M x) = [c] → Halted M c) :
    AcceptsWithin M (fun q => !acc q) x t ↔ ¬ AcceptsWithin M acc x t := by
  obtain ⟨ct, hct⟩ := huniq
  have hcth : Halted M ct := hhalt ct hct
  -- 任何「在 ≤ t 步内停机」的格局必等于 `ct`
  have key : ∀ {s : Nat} {c : C M}, s ≤ t → run M s (init M x) = [c] → Halted M c →
      c = ct := by
    intro s c hs hrun hh
    by_cases hst : s = t
    · subst hst; rw [hrun] at hct; exact (by simpa using hct : c = ct)
    · have hlt : s < t := by omega
      have hnil1 : run M (s + 1) (init M x) = [] := by
        rw [run_succ, hrun, flatMap_singleton, step_of_halted M hh]
      have hnil2 : run M t (init M x) = [] := by
        have heq : s + 1 + (t - (s + 1)) = t := by omega
        rw [← heq]
        exact run_nil_add M (init M x) (s + 1) (t - (s + 1)) hnil1
      rw [hnil2] at hct
      exact absurd hct (by simp)
  constructor
  · rintro ⟨s, hs, c, hc, hh, ha⟩
    have hrun : run M s (init M x) = [c] := det_run_eq_singleton M hdet hc
    have hc_eq : c = ct := key hs hrun hh
    have hfalse : acc c.state = false := by
      have hh2 : (!acc c.state) = true := ha
      cases hv : acc c.state with
      | false => rfl
      | true => rw [hv] at hh2; exact absurd hh2 (by simp)
    intro hA
    obtain ⟨s', hs', c', hc', hh', ha'⟩ := hA
    have hrun' : run M s' (init M x) = [c'] := det_run_eq_singleton M hdet hc'
    have hc'_eq : c' = ct := key hs' hrun' hh'
    have h1 : acc ct.state = false := by rwa [hc_eq] at hfalse
    have h2 : acc ct.state = true := by rwa [hc'_eq] at ha'
    rw [h1] at h2
    exact absurd h2 (by simp)
  · intro hA
    have hacc : acc ct.state = false := by
      by_contra hcon
      have htrue : acc ct.state = true := by
        cases hv : acc ct.state with
        | false => exact absurd hv hcon
        | true => rfl
      exact hA ⟨t, le_rfl, ct, by rw [hct]; simp, hcth, htrue⟩
    refine ⟨t, le_rfl, ct, by rw [hct]; simp, hcth, ?_⟩
    show (!acc ct.state) = true
    rw [hacc]; rfl

/-- `DTIME f`：确定机 + 接受集，`f |x|` 时刻恰好一个格局且已停机。 -/
def DTIME (f : Nat → Nat) (L : Lang) : Prop :=
  ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool), Det M ∧
    (∀ x : List Bool, ∃ c : C M, run M (f x.length) (init M x) = [c] ∧ Halted M c) ∧
    (∀ x : List Bool, L x ↔ AcceptsAt M acc x (f x.length))

/-- `DTIME` 的「≤ 步」形式：同一台机器、同一个接受集，两种接受谓词等价。 -/
theorem dtime_acceptsWithin {f : Nat → Nat} {L : Lang} (h : DTIME f L) :
    ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool), Det M ∧
      (∀ x : List Bool, ∃ c : C M, run M (f x.length) (init M x) = [c] ∧ Halted M c) ∧
      (∀ x : List Bool, ∀ c : C M, run M (f x.length) (init M x) = [c] → Halted M c) ∧
      (∀ x : List Bool, L x ↔ AcceptsWithin M acc x (f x.length)) := by
  obtain ⟨M, acc, hdet, huniq, hmem⟩ := h
  refine ⟨M, acc, hdet, huniq, ?_, fun x => ?_⟩
  · intro x c hc
    obtain ⟨c0, hc0, hh0⟩ := huniq x
    rw [hc0] at hc
    have hc' : c = c0 := (List.singleton_inj.mp hc).symm
    rw [hc']; exact hh0
  · constructor
    · intro hx
      obtain ⟨c, hc, hacc⟩ := (hmem x).mp hx
      obtain ⟨c0, hc0, hh0⟩ := huniq x
      rw [hc0] at hc
      have hc' : c = c0 := (List.singleton_inj.mp hc).symm
      have hacc' : acc c0.state = true := by rwa [hc'] at hacc
      exact ⟨f x.length, le_rfl, c0, by rw [hc0]; simp, hh0, hacc'⟩
    · intro hx
      obtain ⟨s, hs, c, hc, hh, ha⟩ := hx
      obtain ⟨c0, hc0, hh0⟩ := huniq x
      have hrun : run M s (init M x) = [c] := det_run_eq_singleton M hdet hc
      have hc_eq : c = c0 := by
        by_cases hst : s = f x.length
        · subst hst; rw [hrun] at hc0; exact List.singleton_inj.mp hc0
        · have hlt : s < f x.length := by omega
          have hnil1 : run M (s + 1) (init M x) = [] := by
            rw [run_succ, hrun, flatMap_singleton, step_of_halted M hh]
          have hnil2 : run M (f x.length) (init M x) = [] := by
            have heq : s + 1 + (f x.length - (s + 1)) = f x.length := by omega
            rw [← heq]
            exact run_nil_add M (init M x) (s + 1) (f x.length - (s + 1)) hnil1
          rw [hnil2] at hc0
          exact absurd hc0 (by simp)
      have ha' : acc c0.state = true := by rwa [hc_eq] at ha
      exact (hmem x).mpr ⟨c0, hc0, ha'⟩

/-- `DTIME ⊆ NTIME`。 -/
theorem DTIME_subset_NTIME {f : Nat → Nat} {L : Lang} (h : DTIME f L) : NTIME f L := by
  obtain ⟨M, acc, hdet, huniq, htot, hmem⟩ := dtime_acceptsWithin h
  refine ⟨M, acc, ?_, hmem⟩
  intro x c hc
  exact htot x c (det_run_eq_singleton M hdet hc)

/-- `coNTIME f L`：补语言在 `NTIME f` 里。 -/
def coNTIME (f : Nat → Nat) (L : Lang) : Prop := NTIME f (fun x => ¬ L x)

/-- `DTIME f ⊆ coNTIME f`：把接受集取反（`acc` → `!acc`）。 -/
theorem DTIME_subset_coNTIME {f : Nat → Nat} {L : Lang} (h : DTIME f L) :
    coNTIME f L := by
  obtain ⟨M, acc, hdet, huniq, htot, hmem⟩ := dtime_acceptsWithin h
  refine ⟨M, fun q => !acc q, ?_, fun x => ?_⟩
  · intro x c hc
    exact htot x c (det_run_eq_singleton M hdet hc)
  · have hkey : AcceptsWithin M (fun q => !acc q) x (f x.length) ↔
        ¬ AcceptsWithin M acc x (f x.length) := by
      refine acceptsWithin_compl M hdet acc x (f x.length) ?_ ?_
      · obtain ⟨c0, hc0, _⟩ := huniq x
        exact ⟨c0, hc0⟩
      · intro c hc
        exact htot x c hc
    constructor
    · intro hnx
      exact hkey.mpr (fun hM => hnx ((hmem x).mpr hM))
    · intro hacc
      exact fun hL => hkey.mp hacc ((hmem x).mp hL)

/-! ## 7. 多项式时间：`PolyNTIME`，以及 `NP` 接线（条件式） -/

/-- 多项式：`p n ≤ c * (n+1)^k`。 -/
def Poly (p : Nat → Nat) : Prop := ∃ c k : Nat, ∀ n : Nat, p n ≤ c * (n + 1) ^ k

/-- 多项式时间非确定类（`⋃_k NTIME(n^k)`）。 -/
def PolyNTIME (L : Lang) : Prop := ∃ c k : Nat, NTIME (fun n => c * (n + 1) ^ k) L

/-- 多项式时间 co-非确定类。 -/
def coPolyNTIME (L : Lang) : Prop := ∃ c k : Nat, NTIME (fun n => c * (n + 1) ^ k) (fun x => ¬ L x)

theorem DTIME_poly_subset_PolyNTIME {L : Lang}
    (h : ∃ c k : Nat, DTIME (fun n => c * (n + 1) ^ k) L) : PolyNTIME L := by
  obtain ⟨c, k, hdk⟩ := h
  exact ⟨c, k, DTIME_subset_NTIME hdk⟩

theorem DTIME_poly_subset_coPolyNTIME {L : Lang}
    (h : ∃ c k : Nat, DTIME (fun n => c * (n + 1) ^ k) L) : coPolyNTIME L := by
  obtain ⟨c, k, hdk⟩ := h
  exact ⟨c, k, DTIME_subset_coNTIME hdk⟩

/-- 编码后的语言：`x` 是某个 `L`-公式的编码。 -/
def EncodedLang (enc : Formula → List Bool) (L : Language) : Lang :=
  fun x => ∃ f : Formula, enc f = x ∧ L f

/-- **本文件没有构造的对象 #1**：把 `check` 编译成机器。

`check : Formula → List Bool → Bool` 是 Lean 函数；要把它变成 `NondetTM` 的转移表，
需要公式编码 + 求值机。这里把「编译正确」写成命题。 -/
def CheckCompiled (check : Formula → List Bool → Bool) (enc : Formula → List Bool) : Prop :=
  ∃ (Mchk : NondetTM) (Tchk : Nat → Nat → Nat),
    (∀ (f : Formula) (w : List Bool), check f w = true →
        AcceptsWithin Mchk (fun _ => true) (enc f ++ w) (Tchk (Formula.size f) w.length)) ∧
    (∀ (f : Formula) (w : List Bool),
        AcceptsWithin Mchk (fun _ => true) (enc f ++ w) (Tchk (Formula.size f) w.length) →
          check f w = true)

/-- **本文件没有构造的对象 #2**：「猜证书 + 跑 `check`」的包装机。

`M` 必须真的先非确定地写出长度 ≤ `q |x|` 的证书，再模拟 `CheckCompiled` 的机器。
`sound` / `complete` 把正确性写成命题。 -/
structure GuessWrapper (V : CoNPReal.Verifier) (enc : Formula → List Bool) where
  q : Nat → Nat
  T : Nat → Nat
  M : NondetTM
  acc : Fin (M.nQ + 1) → Bool
  halts : ∀ x : List Bool, ∀ c ∈ run M (T x.length) (init M x), Halted M c
  sound : ∀ x : List Bool, AcceptsWithin M acc x (T x.length) →
    ∃ f : Formula, enc f = x ∧ ∃ w : V.W, V.wlen w ≤ q x.length ∧ V.check f w = true
  complete : ∀ (f : Formula) (w : V.W), V.wlen w ≤ q (enc f).length →
    V.check f w = true → AcceptsWithin M acc (enc f) (T (enc f).length)

/-- **条件式主定理**：如果每个多项式界验证器都有一台包装机，且包装机的时间/证书界
都是多项式，那么 `NP` 落在多项式时间的 `NTIME` 里。

缺的那一步就是 `GuessWrapper` 的存在性 —— 本文件没有构造它。
注意这里**没有**要求 `enc` 单射或长度不缩：`EncodedLang` 用的是存在量化，
所以 `enc` 怎么编码都不影响陈述的正确性（编码只影响「哪个语言」）。 -/
theorem NP_subset_PolyNTIME_of_guessWrapper
    (enc : Formula → List Bool)
    (hW : ∀ V : CoNPReal.Verifier, CoNPReal.PolyWitnessBound V →
        ∃ W : GuessWrapper V enc,
          (∀ (f : Formula) (w : V.W), V.check f w = true → V.wlen w ≤ W.q (enc f).length) ∧
          Poly W.q ∧ Poly W.T)
    (L : Language) (hL : CoNPReal.NP L) :
    PolyNTIME (EncodedLang enc L) := by
  obtain ⟨V, hsound, hcomplete, hbound⟩ := hL
  obtain ⟨W, hdom, hq, hT⟩ := hW V hbound
  obtain ⟨cq, kq, hcq⟩ := hq
  obtain ⟨cT, kT, hcT⟩ := hT
  refine ⟨max cq cT, max kq kT, ?_⟩
  refine ⟨W.M, W.acc, ?_, fun x => ?_⟩
  · -- 总性：包装机在 `T |x|` 停机，故在更大的界也停机
    intro x c hc
    have hTB : W.T x.length ≤ max cq cT * (x.length + 1) ^ max kq kT := by
      have h1 : W.T x.length ≤ cT * (x.length + 1) ^ kT := hcT x.length
      have h2 : cT * (x.length + 1) ^ kT ≤
          max cq cT * (x.length + 1) ^ max kq kT := by
        apply Nat.mul_le_mul
        · exact le_max_right cq cT
        · exact Nat.pow_le_pow_right (by omega) (le_max_right kq kT)
      exact le_trans h1 h2
    by_cases heq : W.T x.length = max cq cT * (x.length + 1) ^ max kq kT
    · exact W.halts x c (by simpa [heq] using hc)
    · have hlt : W.T x.length + 1 ≤ max cq cT * (x.length + 1) ^ max kq kT := by omega
      have hnil : run W.M (W.T x.length + 1 +
          (max cq cT * (x.length + 1) ^ max kq kT - (W.T x.length + 1))) (init W.M x) = [] :=
        run_nil_of_all_halted W.M (init W.M x) (W.halts x)
          (max cq cT * (x.length + 1) ^ max kq kT - (W.T x.length + 1))
      have heq2 : W.T x.length + 1 +
          (max cq cT * (x.length + 1) ^ max kq kT - (W.T x.length + 1)) =
            max cq cT * (x.length + 1) ^ max kq kT := by omega
      rw [heq2] at hnil
      rw [hnil] at hc
      exact absurd hc (by simp)
  · constructor
    · -- `x ∈ EncodedLang` ⇒ 包装机接受
      rintro ⟨f, hf, hLf⟩
      subst hf
      obtain ⟨w, hw⟩ := hcomplete f hLf
      have hwq : V.wlen w ≤ W.q (enc f).length := hdom f w hw
      have hacc := W.complete f w hwq hw
      have hTB : W.T (enc f).length ≤ max cq cT * ((enc f).length + 1) ^ max kq kT := by
        have h1 : W.T (enc f).length ≤ cT * ((enc f).length + 1) ^ kT := hcT _
        have h2 : cT * ((enc f).length + 1) ^ kT ≤
            max cq cT * ((enc f).length + 1) ^ max kq kT := by
          apply Nat.mul_le_mul
          · exact le_max_right cq cT
          · exact Nat.pow_le_pow_right (by omega) (le_max_right kq kT)
        exact le_trans h1 h2
      exact acceptsWithin_mono W.M W.acc (enc f) hTB hacc
    · -- 包装机接受 ⇒ `x ∈ EncodedLang`
      intro hacc
      have hTB : W.T x.length ≤ max cq cT * (x.length + 1) ^ max kq kT := by
        have h1 : W.T x.length ≤ cT * (x.length + 1) ^ kT := hcT _
        have h2 : cT * (x.length + 1) ^ kT ≤
            max cq cT * (x.length + 1) ^ max kq kT := by
          apply Nat.mul_le_mul
          · exact le_max_right cq cT
          · exact Nat.pow_le_pow_right (by omega) (le_max_right kq kT)
        exact le_trans h1 h2
      have hacc' : AcceptsWithin W.M W.acc x (W.T x.length) :=
        acceptsWithin_of_le_of_total W.M W.acc x (W.halts x) hTB hacc
      obtain ⟨f, hf, w, _hwq, hchk⟩ := W.sound x hacc'
      exact ⟨f, hf, hsound f w hchk⟩

/-! ## 8. 回接 E13 -/

/-- E13 的语义版主定理，原样重述（`coNP TAUT`，没有机器时间）。 -/
theorem taut_in_coNP_semantic : CoNPReal.coNP TAUT :=
  CoNPReal.taut_in_coNP

/-- **E13 的 `NP` 是万能类**：对**每一个**语言 `L` 都有 `NP L`。

这就是 E13 §6.2 自己登记的那条退化性，现在写成机器检验的定理：
取 `W := Unit`、`check f _ := decide (L f)`（`Classical.propDecidable`）、`wlen := 0`。 -/
theorem NP_semantic_universal (L : Language) : CoNPReal.NP L := by
  classical
  refine ⟨⟨Unit, fun f _ => decide (L f), fun _ => 0⟩, ?_, ?_, ?_⟩
  · intro f w h
    exact of_decide_eq_true h
  · intro f hf
    exact ⟨(), decide_eq_true hf⟩
  · refine ⟨0, ?_⟩
    intro f w _
    show 0 ≤ (Formula.size f + 1) ^ 0 + 0
    simp

/-- **对照定理**：E13 的 `NP` 对每个公式语言成立，而 `NTIME 0` 连一个具体的
二元语言都不含。所以 E13 的 `NP` 不是机器时间类，`NP ⊆ NTIME` 不可能
从那份定义直接得到。 -/
theorem NP_semantic_vs_NTIME_zero :
    (∀ L : Language, CoNPReal.NP L) ∧ ¬ (∀ L : Lang, NTIME (fun _ => 0) L) :=
  ⟨NP_semantic_universal, not_forall_NTIME_zero⟩

/-- **条件式**：若有「猜证书」包装机，则编码后的**非重言式**语言
（即 `TAUT` 的补）落在多项式时间 `NTIME` 里 —— 这就是 `TAUT ∈ coPolyNTIME` 的
机器时间版。

前提只有 `GuessWrapper` 这一条；它已经隐含了「`check` 能被机器跑」
（`sound`/`complete` 直接对 `V.check` 说话）。`CheckCompiled` 是把这一条
进一步拆开的概念记录，本定理不需要单独假设。 -/
theorem taut_in_coPolyNTIME_of_compiled
    (enc : Formula → List Bool)
    (hW : ∀ V : CoNPReal.Verifier, CoNPReal.PolyWitnessBound V →
        ∃ W : GuessWrapper V enc,
          (∀ (f : Formula) (w : V.W), V.check f w = true → V.wlen w ≤ W.q (enc f).length) ∧
          Poly W.q ∧ Poly W.T) :
    PolyNTIME (EncodedLang enc (PvsNP.ProofSystemReal.compl TAUT)) := by
  have hNP : CoNPReal.NP (PvsNP.ProofSystemReal.compl TAUT) := CoNPReal.taut_in_coNP
  exact NP_subset_PolyNTIME_of_guessWrapper enc hW
    (PvsNP.ProofSystemReal.compl TAUT) hNP

/-! ## 9. 公理足迹 -/

#print axioms acceptsWithin_mono
#print axioms acceptsWithin_zero
#print axioms NTIME_mono
#print axioms trivial_run_lengths
#print axioms pairTT_ne_univ
#print axioms not_NTIME_zero_pair
#print axioms univ_mem_NTIME_zero
#print axioms det_run_nil_or_singleton
#print axioms acceptsWithin_compl
#print axioms DTIME_subset_NTIME
#print axioms DTIME_subset_coNTIME
#print axioms NP_semantic_universal
#print axioms NP_semantic_vs_NTIME_zero
#print axioms taut_in_coNP_semantic
#print axioms NP_subset_PolyNTIME_of_guessWrapper
#print axioms taut_in_coPolyNTIME_of_compiled

/-! ## 10. 诚实账（必读）

### 10.1 已经真正证成的（零假设）

| 定理 | 内容 |
|---|---|
| `acceptsWithin_mono` | `t ≤ t' ⇒ AcceptsWithin M acc x t → … t'` |
| `acceptsWithin_zero` | `t = 0` 时接受 ⟺ 初始格局已停机且在 `acc` 里 |
| `det_run_eq_singleton` | `Det` 下 `c ∈ run M t c₀` ⟹ `run M t c₀ = [c]`（路径唯一） |
| `acceptsWithin_compl` | `Det` + `t` 时刻全停机 ⟹ `AcceptsWithin M (!acc)` 恰是补谓词 |
| `NTIME_mono` | `f ≤ g ⇒ NTIME f ⊆ NTIME g`（用了总性把 `≤` 拉回来） |
| `DTIME_subset_NTIME` | 确定机类含于非确定机类 |
| `DTIME_subset_coNTIME` | `DTIME f ⊆ coNTIME f`（接受集取反，零额外假设） |
| `univ_mem_NTIME_zero` | 全体语言 ∈ `NTIME 0`（显式机器：`nQ = 0, nΓ = 0`） |
| `not_NTIME_zero_pair` | `{x | x = [true,true]} ∉ NTIME 0` —— **具体数值反例** |
| `NP_semantic_universal` | E13 的 `NP L` 对**每个** `L : Formula → Prop` 成立 |
| `NP_semantic_vs_NTIME_zero` | 上面两条的合取：E13 的 `NP` 不是机器时间类 |

具体数字/反例：
* `NTIME (fun _ => 0)` 含 `True`（`univ_mem_NTIME_zero`），
  但不含 `pairTT = fun x => x = [true,true]`（`not_NTIME_zero_pair`）。
  两条都是 `t = 0`，差别只在「初始格局的头符号是否被用到」：
  `[true,true]` 与 `[true,false]` 的 `init` 状态/头符号相同，故 0 步行为相同。
* E13 的 `NP` 是**所有** `Formula → Prop` 谓词（`NP_semantic_universal`），
  所以它不可能包含在 `NTIME 0` 里 —— `NP_semantic_vs_NTIME_zero` 把
  这个缺口写成一条机器检验的合取，而不是散文。

### 10.2 条件式（缺口，逐条点名）

1. **`GuessWrapper`（未构造）**：给定验证器 `V`，要造一台机器
   「先非确定地写出长度 ≤ q 的证书，再跑 `V.check`」。
   本文件只有它的**类型**（`structure GuessWrapper`），没有实例。
   `NP_subset_PolyNTIME_of_guessWrapper` 以此为唯一前提。
2. **`CheckCompiled`（未构造）**：把 `assignCheck` 变成 `NondetTM` 的有限转移表，
   需要公式编码 + 求值机。本文件把它写成 `Prop`（`def CheckCompiled`），
   没有证明它。注意它在 `taut_in_coPolyNTIME_of_compiled` 里**没有**被单独使用：
   `GuessWrapper` 的 `sound/complete` 已经直接对 `V.check` 说话。
3. **一元/二进制编码**：E13 的 `Formula.size` 是一元计数；本文件完全不碰
   `Formula` 的内部编码（`enc` 是任意函数），所以这条缺口不在本文件里，
   但也没有被解决。
4. **`coNTIME` 的定义**：`coNTIME f L := NTIME f (fun x => ¬ L x)`，
   即「补语言在 `NTIME f` 里」。这与标准 `coNTIME` 一致；
   `DTIME_subset_coNTIME` 是真的（不是条件式）。

### 10.3 明确没有证的东西

* **没有** `NP ⊆ PolyNTIME` 的无条件版本。
* **没有** `TAUT ∈ coPolyNTIME` 的无条件版本（只有条件式）。
* **没有** 任何 `NP ≠ coNP`、`P ≠ NP` 或下界结论。
* **没有** 通用图灵机 / 模拟器：`GuessWrapper` 的 `M` 必须逐实例给出，
  本文件没有「一台机器跑任意 `check`」的构造。

### 10.4 纪律

零 `sorry` / `admit` / 新增 `axiom`。`#print axioms` 见 §9；
`NP_semantic_universal` 的足迹含 `Classical.choice`（`decide (L f)` 需要
`Classical.propDecidable`），其余落在 `propext` / `Quot.sound` 内。
-/

end PvsNP.NondetTMReal
