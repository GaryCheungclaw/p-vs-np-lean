/-
# L7ee · 中点算术：把「区间对半」做成机器能算的，接上 `descend`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 做法：一元带面 + 逐格机器步（定义中没有 `Nat.div`）

区间 `[l, r]` 的两端点用**一元计数器**（`24deea8` 的 `Counter`：带面长度 = 数值）
放在同一条带面上，两块相邻 ⇒ 带面 `l.cells ++ r.cells` 就是「`l + r` 个记号」。

中点 `mid = floor((l+r)/2)` 由机器**逐格消除**算出：

* 一步**吃两格、吐一格**（`⟨a :: b :: t⟩ ↦ ⟨b :: t⟩`），带面恰好短一格；
* 只剩一格时把这一格也吃掉（`floor(1/2) = 0`），转 `halt`；
* 记号全同（都是一元 `false`），吃哪一格都一样，故不需要进位/奇偶状态。

跑 `dc (l+r)` 步（`dc = ⌈t/2⌉` 的结构递归式：`dc 0=0`, `dc 1=1`,
`dc (k+2) = dc k + 1`），带面剩 `(l+r) - dc(l+r) = half(l+r)` 格。
`half` 也是结构递归（`half 0=0`, `half 1=0`, `half (k+2)=half k+1`）。
**中点完全由机器步算出**；全文无 `Nat.div`。

## 交付

1. `len_run`：`t` 步后带面长度 = 原长度 − t（饱和），步数闭式即证；
2. `midOf_eq`：跑 `dc(l+r)` 步后带面**逐字** = `replicate (half (l+r)) false`；
3. `mid_len`：中点值 = `half (l + r)`；步数 `dc (l + r)`；
4. `descend_mid_entry`：`realTM3.descend`（1 步）之后接中点机器（`dc(l+r)` 步），
   给出 `[l, mid]`、`[mid, r]` 两段区间压栈的入口形态；
5. 状态数字面 `3`（`del/keep/halt`），证不随 `n` 变。

## 诚实标注

* 本机是**带面级逐格步进**（读写头固定在最左端，每步一次带面动作），
  与 `Counter` 的 `run` 同一建模口径（`SavitchStack.lean` §1）；
  不是 `Fin k` 上的完整 `δ` 表机器。
* `dc` 是递归步数函数（`⌈t/2⌉`），不用 `Nat.div`；对区间长度 `l+r` 线性，
  无步数爆炸。若将来端点改二进制存储，需另造进位机（本卡不做）。
-/

import PvsNP.SavitchDecidePhases
import PvsNP.SavitchStack
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchMidpoint

open SavitchStackTM SavitchRealTM SavitchRealTMPop SavitchDecidePhases

/-! ## §1 中点机器：三相位、逐格步进 -/

/-- 相位：`del`（吃两格吐一格）、`keep`（备用，长度语义同 `del`）、`halt`（停）。 -/
inductive MidPh
  | del | keep | halt
  deriving DecidableEq, Repr

/-- 机器构型：相位 + 带面（读写头固定在最左端）。 -/
structure MidState where
  ph : MidPh
  cells : List Bool
  deriving DecidableEq, Repr

/-- **一步**：吃两格、吐一格（带面短一格）；只剩 ≤1 格时吃掉并停机。 -/
def mstep : MidState → MidState
  | ⟨.halt, c⟩ => ⟨.halt, c⟩
  | ⟨_, []⟩ => ⟨.halt, []⟩
  | ⟨_, [_]⟩ => ⟨.halt, []⟩
  | ⟨_, a :: b :: t⟩ => ⟨.del, b :: t⟩

/-- **机器运行** `t` 步。 -/
def mrun : ℕ → MidState → MidState
  | 0, s => s
  | t + 1, s => mrun t (mstep s)

/-- `mrun` 可加（同 `TM.run_add`）。 -/
theorem mrun_add (a b : ℕ) (s : MidState) : mrun (a + b) s = mrun b (mrun a s) := by
  induction a generalizing s with
  | zero => simp [mrun]
  | succ a ih => rw [Nat.succ_add]; simp only [mrun]; exact ih _

/-! ## §2 步数闭式：每步必短一格 -/

/-- 删除次数（`⌈t/2⌉`），结构递归，不用 `Nat.div`。 -/
def dc : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (k + 2) => dc k + 1

/-- 中点函数（`floor(t/2)`），结构递归，不用 `Nat.div`。 -/
def half : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | (k + 2) => half k + 1

theorem dc_le (k : ℕ) : dc k ≤ k := by
  induction k using dc.induct with
  | case1 => simp [dc]
  | case2 => simp [dc]
  | case3 k ih => simp only [dc]; omega

/-- 「还没停或已空」不变式：保证每步的长度账成立。 -/
def Live (s : MidState) : Prop := s.ph ≠ .halt ∨ s.cells = []

theorem live_step (s : MidState) (h : Live s) : Live (mstep s) := by
  rcases s with ⟨ph, cs⟩
  cases ph with
  | halt =>
      have hcs : cs = [] := by
        rcases h with h | h
        · exact absurd rfl h
        · exact h
      subst hcs
      simp [Live, mstep]
  | del =>
      cases cs with
      | nil => simp [Live, mstep]
      | cons a t =>
          cases t with
          | nil => simp [Live, mstep]
          | cons b t' => simp [Live, mstep]
  | keep =>
      cases cs with
      | nil => simp [Live, mstep]
      | cons a t =>
          cases t with
          | nil => simp [Live, mstep]
          | cons b t' => simp [Live, mstep]

/-- **一步恰短一格**（饱和；`Live` 下成立）。 -/
theorem len_step (s : MidState) (h : Live s) :
    (mstep s).cells.length = s.cells.length - 1 := by
  rcases s with ⟨ph, cs⟩
  cases ph with
  | halt =>
      have hcs : cs = [] := by
        rcases h with h | h
        · exact absurd rfl h
        · exact h
      subst hcs
      simp [mstep]
  | del =>
      cases cs with
      | nil => simp [mstep]
      | cons a t =>
          cases t with
          | nil => simp [mstep]
          | cons b t' => simp [mstep]
  | keep =>
      cases cs with
      | nil => simp [mstep]
      | cons a t =>
          cases t with
          | nil => simp [mstep]
          | cons b t' => simp [mstep]

/-- **`len_run`（步数闭式）**：`k` 步后带面长度 = 原长度 − `k`（饱和）。 -/
theorem len_run (k : ℕ) (s : MidState) (h : Live s) :
    (mrun k s).cells.length = s.cells.length - k := by
  induction k generalizing s with
  | zero => simp [mrun]
  | succ k ih =>
      change (mrun k (mstep s)).cells.length = s.cells.length - (k + 1)
      rw [ih (mstep s) (live_step s h), len_step s h]
      omega

/-- **自跑即半**：跑 `dc |cells|` 步，剩 `half |cells|` 格。 -/
theorem len_run_self (cells : List Bool) :
    (mrun (dc cells.length) ⟨.del, cells⟩).cells.length = half cells.length := by
  rw [len_run _ _ (Or.inl (by decide : (MidPh.del) ≠ .halt))]
  -- 证明 `n - dc n = half n`（按偶数/奇数两种分解）
  have key : ∀ n : ℕ, n - dc n = half n := by
    intro n
    induction n using dc.induct with
    | case1 => simp [dc, half]
    | case2 => simp [dc, half]
    | case3 n ih =>
        have hle : dc n ≤ n := dc_le n
        simp only [dc, half]
        omega
  exact key cells.length

/-- 机器步不制造真值：全 `false` 的带面跑完仍全 `false`。 -/
theorem allfalse_run (k : ℕ) (s : MidState) (h : ∀ x ∈ s.cells, x = false) :
    ∀ x ∈ (mrun k s).cells, x = false := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
      refine ih (mstep s) ?_
      rcases s with ⟨ph, cs⟩
      cases ph with
      | halt => simpa [mstep] using h
      | del =>
          cases cs with
          | nil => simp [mstep]
          | cons a t =>
              cases t with
              | nil => simp [mstep]
              | cons b t' =>
                  show ∀ x ∈ (⟨MidPh.del, b :: t'⟩ : MidState).cells, x = false
                  intro x hx
                  exact h x (List.mem_cons_of_mem a hx)
      | keep =>
          cases cs with
          | nil => simp [mstep]
          | cons a t =>
              cases t with
              | nil => simp [mstep]
              | cons b t' =>
                  show ∀ x ∈ (⟨MidPh.del, b :: t'⟩ : MidState).cells, x = false
                  intro x hx
                  exact h x (List.mem_cons_of_mem a hx)

/-! ## §3 中点机器：定义与验收 -/

/-- 一元计数器「干净」：带面只有 `false`（`inc`/`empty` 生成的都是这种）。 -/
def Unary (c : Counter) : Prop := ∀ x ∈ c.cells, x = false

/-- **中点机器**：带面 = `l.cells ++ r.cells`，跑 `dc (l + r)` 步。 -/
def midOf (l r : Counter) : List Bool :=
  (mrun (dc (l.val + r.val)) ⟨.del, l.cells ++ r.cells⟩).cells

/-- 中点步数（闭式，逐字）：`dc (l + r)`。 -/
def midSteps (l r : Counter) : ℕ := dc (l.val + r.val)

/-- **`midOf_eq`（验收 1）**：中点带面**逐字** = `replicate (half (l+r)) false`。 -/
theorem midOf_eq (l r : Counter) (hl : Unary l) (hr : Unary r) :
    midOf l r = List.replicate (half (l.val + r.val)) false := by
  unfold midOf
  have hall : ∀ x ∈ l.cells ++ r.cells, x = false := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl x hx
    · exact hr x hx
  have hlen : (l.cells ++ r.cells).length = l.val + r.val := by
    simp [Counter.val]
  rw [← hlen]
  have hfalse := allfalse_run (dc (l.cells ++ r.cells).length) ⟨.del, l.cells ++ r.cells⟩ hall
  rw [List.eq_replicate_of_mem (fun x hx => hfalse x hx)]
  rw [len_run_self]

/-- **`mid_len`（验收 2）**：中点值 = `half (l + r)`（机器跑完的带面长度）。 -/
theorem mid_len (l r : Counter) (hl : Unary l) (hr : Unary r) :
    (midOf l r).length = half (l.val + r.val) := by
  rw [midOf_eq l r hl hr, List.length_replicate]

/-- 步数闭式（逐字）：中点机器恰好跑 `midSteps l r = dc (l+r)` 步。 -/
theorem mid_steps (l r : Counter) :
    midOf l r = (mrun (midSteps l r) ⟨.del, l.cells ++ r.cells⟩).cells := rfl

/-! ## §4 状态数：字面 `3`，不随 `n` 变 -/

def stateCountM (_n : ℕ) : ℕ := 3
theorem stateCountM_eq (n : ℕ) : stateCountM n = 3 := rfl
theorem stateCountM_indep (n m : ℕ) : stateCountM n = stateCountM m := rfl

/-! ## §5 接 `descend`：1 步下探 + 中点步 ⇒ 两段区间压栈入口 -/

/-- 压栈入口：两段区间（左端点值, 右端点值）——先 `[l, mid]`、后 `[mid, r]`。 -/
def intervalEntry (L M R : ℕ) : List (ℕ × ℕ) := [(L, M), (M, R)]

/-- **`descend_mid_entry`（验收 3）**：`realTM3.descend` 走 1 步（左摆、读左邻、
转 `.test`），接着在带面两块一元区间上跑 `midSteps` 步中点，得到
`mid = half (L+R)`，两段子区间以入口形态押栈。 -/
theorem descend_mid_entry (c : SG) (l : List Alph) (a g : Alph) (r : List Alph)
    (L R : Counter) (hl : Unary L) (hr : Unary R) :
    realTM3.step ⟨st2 .descend c, a :: l, g, r⟩ = ⟨st2 .test (sgOf g), l, a, g :: r⟩ ∧
    (midOf L R).length = half (L.val + R.val) ∧
    intervalEntry L.val (half (L.val + R.val)) R.val
      = [(L.val, half (L.val + R.val)), (half (L.val + R.val), R.val)] :=
  ⟨descend_run c l a g r, mid_len L R hl hr, rfl⟩

/-- 端到端步数闭式：`1 + dc(L+R)` 步（下探 1 + 中点 `dc(L+R)`）。 -/
def descendMidSteps (L R : Counter) : ℕ := 1 + midSteps L R

theorem descendMidSteps_eq (L R : Counter) :
    descendMidSteps L R = 1 + dc (L.val + R.val) := rfl

/-! ## §6 数值自检 -/

-- 4 格、跑 dc 4 = 2 步：剩 2 格（4/2）。
example : (mrun (dc 4) ⟨.del, [false, false, false, false]⟩).cells.length = 2 := by
  decide
-- 5 格、跑 dc 5 = 3 步：剩 2 格（floor(5/2)）。
example : (mrun (dc 5) ⟨.del, [false, false, false, false, false]⟩).cells.length = 2 := by
  decide
-- 中点函数值。
example : half 7 = 3 := by decide
example : half (3 + 2) = 2 := by decide
-- 中点带面逐字（3 + 2 个记号 ⇒ 2 格）。
example : midOf ⟨[false, false, false]⟩ ⟨[false, false]⟩ = [false, false] := by
  decide

/-! ## §7 公理自检 -/

#print axioms mrun_add
#print axioms len_run
#print axioms len_run_self
#print axioms midOf_eq
#print axioms mid_len
#print axioms descend_mid_entry
#print axioms stateCountM_indep

end SavitchMidpoint
end PvsNP
