import PvsNP.TuringMachine

/-!
# L250 · 两趟栈机 · 第一趟：把符号逐个搬上左栈（1 格延迟线流水）

**只新增本文件，不改任何已存在 `.lean`。** 详见 `NOTES_L250.md`。

## 约定（本卡的物理顺序口径）

`Cfg.left` 是 **nearest-cell-first**（最近的格在前，见 `TuringMachine.lean`）。
本卡的「搬上左栈」= 每次读头符号 `g`，把延迟线里的 `a` **写进读头格**（从而进入 `left`），
右移一格、延迟线吞下 `g`。这就是 `ins1TM`（L234）那台 1 格延迟线的**同型推广**：
一个符号搬一趟 = **读（1 步）+ 左走（`|L|` 步，视左栈长为准）+ 写（1 步）**，
精确步数 `|L| + 2`（无「回位」：第一趟的出口就是第二趟的入口，停在最左端）。

出口左栈 = `([a] ++ (g :: L)).reverse ++ L₀`，即 **左栈列表的逆序 = 原串正序**
（`left.reverse` 逐字 = 物理从左到右的读数），原串物理顺序完整保留。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace MvFrontPass1

open PvsNP.TM

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

variable {Γ : Type} [DecidableEq Γ]

/-! ## 1. 第一趟机 `mvFrontTM`：1 格延迟线 + 相位

状态 `⟨a, ph⟩`：`a` 是延迟线里的那一格，`ph ∈ {run, done}`。
`run` 相位：若 `a = ⊥` 且当前格 `= ⊥` 则转 `done`；否则**写出 `a`、左移、延迟线吞下当前格**。
（这是 `ins1TM` 的镜像：`ins1TM` 写 `a` 右移；本机写 `a` **左移**，把左栈内容逐个「搬上」。） -/

inductive MvPh
  | run | done
  deriving DecidableEq, Repr

/-- 第一趟机状态：一格延迟线 + 相位。 -/
structure MvSt (Γ : Type) where
  a : Γ
  ph : MvPh
  deriving DecidableEq

/-- **第一趟（搬上左栈）机**。 -/
def mvFrontTM (blank : Γ) : TM (MvSt Γ) Γ where
  start := ⟨blank, MvPh.run⟩
  accept := ⟨blank, MvPh.done⟩
  reject := ⟨blank, MvPh.done⟩
  blank := blank
  inp := fun _ => blank
  δ := fun st g =>
    match st.ph with
    | MvPh.run =>
        if st.a = blank ∧ g = blank then (⟨st.a, MvPh.done⟩, g, Dir.stay)
        else (⟨g, MvPh.run⟩, st.a, Dir.left)
    | MvPh.done => (st, g, Dir.stay)

/-- 本机空白是 `blank`。 -/
theorem mvFront_blank (blank : Γ) : (mvFrontTM blank).blank = blank := rfl

/-! ## 2. 单步语义（`run` 相位，四种子情形） -/

/-- 非 `done` 相位不停机。 -/
theorem mvFront_not_halted (blank : Γ) (a : Γ) (ph : MvPh) (hph : ph ≠ MvPh.done)
    (L : List Γ) (g : Γ) (R : List Γ) :
    ¬ (mvFrontTM blank).halted ⟨⟨a, ph⟩, L, g, R⟩ := by
  rintro (h | h)
  · have h' : ph = MvPh.done := by
      have := congrArg MvSt.ph h; simpa [mvFrontTM] using this
    exact hph h'
  · have h' : ph = MvPh.done := by
      have := congrArg MvSt.ph h; simpa [mvFrontTM] using this
    exact hph h'

/-- 单步（当前格非空白、左栈非空）：写 `a`、左移、延迟线吞下 `g`。 -/
theorem mvFront_step_cons (blank : Γ) (a b : Γ) (l' : List Γ) (g : Γ)
    (hg : g ≠ blank) (R : List Γ) :
    (mvFrontTM blank).step ⟨⟨a, MvPh.run⟩, b :: l', g, R⟩
      = ⟨⟨g, MvPh.run⟩, l', b, a :: R⟩ := by
  have hnh := mvFront_not_halted blank a MvPh.run (by simp) (b :: l') g R
  rw [TM.step, if_neg hnh]
  have hδ : (mvFrontTM blank).δ ⟨a, MvPh.run⟩ g = (⟨g, MvPh.run⟩, a, Dir.left) := by
    simp [mvFrontTM, hg]
  rw [hδ]; rfl

/-- 单步（当前格非空白、左栈已空）：写 `a`、左移后头落空白。 -/
theorem mvFront_step_nil (blank : Γ) (a : Γ) (g : Γ) (hg : g ≠ blank) (R : List Γ) :
    (mvFrontTM blank).step ⟨⟨a, MvPh.run⟩, [], g, R⟩
      = ⟨⟨g, MvPh.run⟩, [], blank, a :: R⟩ := by
  have hnh := mvFront_not_halted blank a MvPh.run (by simp) [] g R
  rw [TM.step, if_neg hnh]
  have hδ : (mvFrontTM blank).δ ⟨a, MvPh.run⟩ g = (⟨g, MvPh.run⟩, a, Dir.left) := by
    simp [mvFrontTM, hg]
  rw [hδ]; rfl

/-- 单步（当前格空白、延迟线非空、左栈非空）：照常写出 `a`、左移。 -/
theorem mvFront_step_cons_blank (blank : Γ) (a b : Γ) (l' : List Γ)
    (ha : a ≠ blank) (R : List Γ) :
    (mvFrontTM blank).step ⟨⟨a, MvPh.run⟩, b :: l', blank, R⟩
      = ⟨⟨blank, MvPh.run⟩, l', b, a :: R⟩ := by
  have hnh := mvFront_not_halted blank a MvPh.run (by simp) (b :: l') blank R
  rw [TM.step, if_neg hnh]
  have hδ : (mvFrontTM blank).δ ⟨a, MvPh.run⟩ blank = (⟨blank, MvPh.run⟩, a, Dir.left) := by
    simp [mvFrontTM, ha]
  rw [hδ]; rfl

/-- 单步（当前格空白、延迟线非空、左栈已空）。 -/
theorem mvFront_step_nil_blank (blank : Γ) (a : Γ) (ha : a ≠ blank) (R : List Γ) :
    (mvFrontTM blank).step ⟨⟨a, MvPh.run⟩, [], blank, R⟩
      = ⟨⟨blank, MvPh.run⟩, [], blank, a :: R⟩ := by
  have hnh := mvFront_not_halted blank a MvPh.run (by simp) [] blank R
  rw [TM.step, if_neg hnh]
  have hδ : (mvFrontTM blank).δ ⟨a, MvPh.run⟩ blank = (⟨blank, MvPh.run⟩, a, Dir.left) := by
    simp [mvFrontTM, ha]
  rw [hδ]; rfl

/-! ## 3. 整趟 `run` 闭式：`|L| + 1 + 1` 步

搬一趟 = **读（1）+ 左走（`|L|`）+ 写（1）**，精确 `|L|+2` 步。
出口：左栈清空、头落最左空白、**全部内容原序（物理）挪到右带**——
即 `left.reverse ++ [head] ++ right = ⊥ :: (a, g, L 的原物理序)`。 -/

/-- **第一趟单趟闭式**：`|L|+2` 步把延迟线 `a`、头 `g`、左栈 `L` **原物理序**写到新头右侧，
头停在最左空白、左栈清空、延迟线清空。 -/
theorem mvFront_run (blank : Γ) (a : Γ) (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hL : ∀ x ∈ L, x ≠ blank) :
    (mvFrontTM blank).run (L.length + 1 + 1) ⟨⟨a, MvPh.run⟩, L, g, R⟩
      = ⟨⟨blank, MvPh.run⟩, [], blank, ([a] ++ (g :: L)).reverse ++ R⟩ := by
  induction L generalizing a g R with
  | nil =>
      rw [show ([] : List Γ).length + 1 + 1 = 1 + 1 from rfl, TM.run]
      rw [mvFront_step_nil blank a g hg R]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [mvFront_step_nil_blank blank g hg (a :: R)]
      simp [TM.run]
  | cons g₁ L' ih =>
      rw [show (g₁ :: L').length + 1 + 1 = (L'.length + 1 + 1) + 1 from rfl, TM.run]
      rw [mvFront_step_cons blank a g₁ L' g hg R]
      rw [ih (a := g) (g := g₁) (R := a :: R)
            (hL g₁ (by simp)) (fun x hx => hL x (List.mem_cons_of_mem g₁ hx))]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 4. 步数账 与 多项式界（`≤ C·L²`） -/

/-- 第一趟单趟成本 `|L| + 2`。 -/
def pass1Cost (n : ℕ) : ℕ := n + 2

/-- `mvFront_run` 的步数就是 `pass1Cost |L|`。 -/
theorem mvFront_cost_eq (L : List Γ) : L.length + 1 + 1 = pass1Cost L.length := rfl

/-- **成本落在 `C·L²` 包络内**（`C = 3`）：`|L|+2 ≤ 3·(|L|+1)²`。 -/
theorem pass1_cost_poly (n : ℕ) : pass1Cost n ≤ 3 * (n + 1) * (n + 1) := by
  have e3 : 3 * (n + 1) = n + (2 * n + 3) := by
    rw [Nat.mul_add, Nat.mul_one]
    rw [show (3 : ℕ) * n = n + 2 * n from by
          rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.add_mul, Nat.one_mul]]
    rw [Nat.add_assoc]
  have h1 : pass1Cost n ≤ 3 * (n + 1) := by
    unfold pass1Cost
    rw [e3]
    exact Nat.add_le_add_left (Nat.le_add_left 2 (2 * n + 1)) n
  have hm : (n + 1) ≤ (n + 1) * (n + 1) := by
    have := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    simpa [Nat.one_mul] using this
  calc pass1Cost n ≤ 3 * (n + 1) := h1
    _ ≤ 3 * ((n + 1) * (n + 1)) := Nat.mul_le_mul_left 3 hm
    _ = 3 * (n + 1) * (n + 1) := (Nat.mul_assoc 3 (n + 1) (n + 1)).symm

/-! ## 5. `pass1_run`：`L` 符号的第一趟（步数 `pass1Cost |L|`、出口不变量精确） -/

/-- **`pass1_run`**：第一趟以 `L` 为左栈内容、`g` 为读头符号、`R` 为右带，
`pass1Cost |L|` 步后停在 `⟨⟨⊥,run⟩, [], ⊥, ([a] ++ (g :: L)).reverse ++ R⟩`。

出口不变量（供第二趟）：
* 左栈 `= []`（第一趟已把左栈内容全部搬出到右带）；
* 读头 `= ⊥`（最左空白）；
* 右带 `= ([a] ++ (g :: L)).reverse ++ R`，物理从左到右 = `a`、`g`、`L` 原物理序、`R`。 -/
theorem pass1_run (blank : Γ) (a : Γ) (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hL : ∀ x ∈ L, x ≠ blank) :
    (mvFrontTM blank).run (pass1Cost L.length) ⟨⟨a, MvPh.run⟩, L, g, R⟩
      = ⟨⟨blank, MvPh.run⟩, [], blank, ([a] ++ (g :: L)).reverse ++ R⟩ := by
  unfold pass1Cost
  exact mvFront_run blank a L g R hg hL

/-! ## 6. 收尾：停在非停机相位、且延迟线已清空 -/

/-- 第一趟出口相位仍是 `run`（不是 `done`）——第二趟可直接从同一相位续跑。 -/
theorem pass1_out_ph (blank : Γ) (a : Γ) (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hL : ∀ x ∈ L, x ≠ blank) :
    ((mvFrontTM blank).run (pass1Cost L.length)
      ⟨⟨a, MvPh.run⟩, L, g, R⟩).state.ph = MvPh.run := by
  rw [pass1_run blank a L g R hg hL]

/-- 第一趟出口延迟线 `a = ⊥`（清空）。 -/
theorem pass1_out_a (blank : Γ) (a : Γ) (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hL : ∀ x ∈ L, x ≠ blank) :
    ((mvFrontTM blank).run (pass1Cost L.length)
      ⟨⟨a, MvPh.run⟩, L, g, R⟩).state.a = blank := by
  rw [pass1_run blank a L g R hg hL]

end MvFrontPass1
end PvsNP
