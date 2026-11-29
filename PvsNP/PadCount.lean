import PvsNP.PadExact
import PvsNP.BlankContract

/-!
# E25 · 精确垫片口径：`j = k - e`

E24 把「掉格」定位到唯一一支（右带空 ∧ 往右 ∧ 未停机），并实测出 `mulU` / `roundMove`
必然吃掉空白尾巴，`j = k` 是假命题。本文件把 E24 §4.3 的机械活做完：给 `pad` 交换配上
**计数器** `cnt`（跑程内危险步的个数），于是

* `step_pad_count`：单步精确 —— 掉格量 = `min j (drop c)`（`drop ∈ {0,1}`）；
* `run_pad_count`：整跑程精确 —— 出口尾巴 = `replicate (j - cnt M n c)`，且 `cnt` 与 `j` 无关；
* `pad_comp`：两段兼容函数复合时**计数相加** —— 这就是「`e` 由各机 `e` 相加」的形式化。

由此 `j = k - e` 是恒等式（不是估计），`e := cnt`，且 `j ≤ k` 自动。

注意 `j - min j E = j - E`（自然数截断减法），所以全篇只用减法，不用 `min`。
-/

namespace PvsNP
namespace PadCount

open Classical
open PvsNP.HeadTM3

set_option synthInstance.maxSize 4000

variable {Q Γ : Type} [DecidableEq Q]

/-! ## 1. 危险步与计数 -/

/-- 危险步：右带已空、往右走、未停机 —— `pad` 唯一会瘦身的形状。 -/
def danger (M : TM Q Γ) (c : Cfg Q Γ) : Prop :=
  c.right = [] ∧ (M.δ c.state c.head).2.2 = Dir.right ∧ ¬ M.halted c

/-- 单步掉格量（0 或 1）。 -/
noncomputable def drop (M : TM Q Γ) (c : Cfg Q Γ) : ℕ :=
  if danger M c then 1 else 0

/-- 跑程前 `n` 步内的危险步个数（与尾部长度 `j` 无关）。 -/
noncomputable def cnt (M : TM Q Γ) : ℕ → Cfg Q Γ → ℕ
  | 0, _ => 0
  | n + 1, c => cnt M n (M.step c) + drop M c

/-- 定义即一层。 -/
theorem cnt_succ (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    cnt M (n + 1) c = cnt M n (M.step c) + drop M c := rfl

/-- `j - min j E = j - E`（截断减法吃掉 `min`）。 -/
theorem sub_min_self (j E : ℕ) : j - min j E = j - E := by
  rcases le_total E j with h | h
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left h, Nat.sub_eq_zero_of_le h, Nat.sub_self]

/-- 掉格量的纯算术：`j - d - A = j - (A + d)`。 -/
theorem arith (j d A : ℕ) : j - d - A = j - (A + d) := by
  rw [Nat.sub_sub, Nat.add_comm]

/-! ## 2. 单步精确（带计数） -/

/-- 右带空、往右走：`pad` 精确掉一格（`j = 0` 时平凡）。 -/
theorem move_right_nil_pad (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (j : ℕ) :
    M.move s l a (List.replicate j M.blank) Dir.right
      = TailForms.pad (List.replicate (j - 1) M.blank) (M.move s l a [] Dir.right) := by
  cases j with
  | zero => rfl
  | succ k => rfl

/-- 危险支的单步：右带空、往右、未停机 ⇒ 精确掉一格。 -/
theorem step_pad_danger (M : TM Q Γ) (q : Q) (l : List Γ) (a : Γ) (j : ℕ)
    (hnd : ¬ M.halted (⟨q, l, a, []⟩ : Cfg Q Γ))
    (hδ : (M.δ q a).2.2 = Dir.right) :
    M.step (TailForms.pad (List.replicate j M.blank) (⟨q, l, a, []⟩ : Cfg Q Γ))
      = TailForms.pad (List.replicate (j - 1) M.blank)
          (M.step (⟨q, l, a, []⟩ : Cfg Q Γ)) := by
  have hP : TailForms.pad (List.replicate j M.blank) (⟨q, l, a, []⟩ : Cfg Q Γ)
      = (⟨q, l, a, List.replicate j M.blank⟩ : Cfg Q Γ) := rfl
  rw [hP]
  rw [TM.step, if_neg (show ¬ M.halted (⟨q, l, a, List.replicate j M.blank⟩ : Cfg Q Γ) from hnd)]
  rw [TM.step, if_neg hnd]
  set p := M.δ q a with hp
  obtain ⟨s, a', d⟩ := p
  simp only at hδ
  subst hδ
  exact move_right_nil_pad M s l a' j

/-- **单步精确交换（带计数）**：`pad` 掉格量恰为 `min j (drop M c)`。 -/
theorem step_pad_count (M : TM Q Γ) (c : Cfg Q Γ) (j : ℕ) :
    M.step (TailForms.pad (List.replicate j M.blank) c)
      = TailForms.pad (List.replicate (j - min j (drop M c)) M.blank) (M.step c) := by
  by_cases hd : danger M c
  · obtain ⟨hr, hδ, hnd⟩ := hd
    obtain ⟨q, l, a, r⟩ := c
    simp only at hr
    subst hr
    have hd1 : drop M (⟨q, l, a, []⟩ : Cfg Q Γ) = 1 := by
      unfold drop
      rw [if_pos ⟨rfl, hδ, hnd⟩]
    rw [hd1, sub_min_self]
    exact step_pad_danger M q l a j hnd hδ
  · have h0 : drop M c = 0 := by unfold drop; rw [if_neg hd]
    rw [h0, Nat.min_zero, Nat.sub_zero]
    exact PadExact.step_pad_eq M c j hd

/-! ## 3. 整跑程精确（带计数） -/

/-- **主定律（精确计数版）**：任意 TM、任意步数、任意尾巴长度，
出口尾巴 = `replicate (j - cnt M n c)`，`cnt` 与 `j` 无关。 -/
theorem run_pad_count (M : TM Q Γ) (n : ℕ) :
    ∀ (c : Cfg Q Γ) (j : ℕ),
      M.run n (TailForms.pad (List.replicate j M.blank) c)
        = TailForms.pad (List.replicate (j - cnt M n c) M.blank) (M.run n c) := by
  induction n with
  | zero => intro c j; rfl
  | succ n ih =>
    intro c j
    show M.run n (M.step (TailForms.pad (List.replicate j M.blank) c))
        = TailForms.pad (List.replicate (j - cnt M (n + 1) c) M.blank) (M.run n (M.step c))
    rw [step_pad_count M c j]
    rw [ih (M.step c) (j - min j (drop M c))]
    rw [cnt_succ, sub_min_self j (drop M c),
      arith j (drop M c) (cnt M n (M.step c))]

/-- 推论：一路不危险 ⇒ `j` 一字不动（回收 E24 的 `run_pad_exact` 口径）。 -/
theorem run_pad_count_zero (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) (j : ℕ)
    (h : cnt M n c = 0) :
    M.run n (TailForms.pad (List.replicate j M.blank) c)
      = TailForms.pad (List.replicate j M.blank) (M.run n c) := by
  rw [run_pad_count M n c j, h, Nat.sub_zero]

/-- 单调：出口尾巴**只减不增**，`j' = j - cnt ≤ j`。 -/
theorem run_pad_count_le (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) (j : ℕ) :
    j - cnt M n c ≤ j :=
  Nat.sub_le j _

/-! ## 4. 复合：计数相加（「`e` 由各机 `e` 相加」的形式化） -/

/-- 若两个函数各自与 `pad` 精确交换（计数 `E₁`/`E₂`，且 `E₁` 与 `j` 无关），
则复合的计数是 `E₁ + E₂`（`E₂` 取在中间配置上）。 -/
theorem pad_comp (M : TM Q Γ) {F G : Cfg Q Γ → Cfg Q Γ} {E₁ E₂ : Cfg Q Γ → ℕ}
    (hF : ∀ (j : ℕ) (c : Cfg Q Γ),
      F (TailForms.pad (List.replicate j M.blank) c)
        = TailForms.pad (List.replicate (j - E₁ c) M.blank) (F c))
    (hG : ∀ (j : ℕ) (c : Cfg Q Γ),
      G (TailForms.pad (List.replicate j M.blank) c)
        = TailForms.pad (List.replicate (j - E₂ c) M.blank) (G c))
    (j : ℕ) (c : Cfg Q Γ) :
    G (F (TailForms.pad (List.replicate j M.blank) c))
      = TailForms.pad (List.replicate (j - (E₁ c + E₂ (F c))) M.blank) (G (F c)) := by
  rw [hF j c, hG (j - E₁ c) (F c), Nat.sub_sub]

/-- 两段 `TM.run` 复合（同一台机）：计数直接相加。 -/
theorem run_comp_pad_count (M : TM Q Γ) (n₁ n₂ : ℕ) (c : Cfg Q Γ) (j : ℕ) :
    M.run n₂ (M.run n₁ (TailForms.pad (List.replicate j M.blank) c))
      = TailForms.pad
          (List.replicate (j - (cnt M n₁ c + cnt M n₂ (M.run n₁ c))) M.blank)
          (M.run n₂ (M.run n₁ c)) :=
  pad_comp M (F := M.run n₁) (G := M.run n₂)
    (E₁ := cnt M n₁) (E₂ := cnt M n₂)
    (fun j c => run_pad_count M n₁ c j) (fun j c => run_pad_count M n₂ c j) j c

/-! ## 5. `pad` 单射（尾巴长度相同 ⇒ 配置相同） -/

/-- `pad`（固定 `p`）在右带上是右拼接，单射。 -/
theorem pad_inj {p : List Γ} {c₁ c₂ : Cfg Q Γ}
    (h : TailForms.pad p c₁ = TailForms.pad p c₂) : c₁ = c₂ := by
  obtain ⟨q₁, l₁, a₁, r₁⟩ := c₁
  obtain ⟨q₂, l₂, a₂, r₂⟩ := c₂
  simp only [TailForms.pad, Cfg.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, hr⟩ := h
  have hr' : r₁ = r₂ := List.append_cancel_right hr
  rw [hr']

/-! ## 6. `mulU` 计数实测（小例，`decide`） -/

#check @run_pad_count
#check @pad_comp
#check @pad_inj
#print axioms step_pad_count
#print axioms run_pad_count
#print axioms pad_comp

end PadCount
end PvsNP
