import PvsNP.RoundCopy

/-!
# S1b 循环层：混合副本区（`hw` 与 `ctxB`）的一回合机

`RoundCopy` 里的一回合规格只对**齐一的**副本区 `hw^ℓ` 成立。循环 `q` 回合时副本区是
`(hw^m ctxB)^i`（每回合末尾写一个非空白分隔符 `ctxB = 4`），里面混着两种符号。
本文件把「副本区」参数化成任意 `List ΓH`，只要它的每个符号在 `holdCfgH` 的状态
`2 / 3 / 5` 下都是**可跳过**的（`hw` 与 `ctxB` 都是），于是

* 走程成本只依赖副本区**长度**（每符号一步），与内容无关；
* 一回合规格：`cost(n,L) = 2n² + 7n + 4 + (2n+1)L + (n+L) + 5`，`L = |副本区|`；
* 全程不停机（`hHsafe`）在本文件内**封闭**，不再当外部前提。

判据：零 sorry、零 admit、无新 axiom。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PvsNP
namespace RoundCtx

open PvsNP HeadTM3 HoldCfgH WalkWall RoundCopy

/-! ## 0. 副本区的两种合法符号 -/

/-- 副本区里允许出现的符号：`hw`（副本）与 `ctxB`（分隔符）。 -/
def PassThru (g : ΓH) : Prop := g = hw ∨ g = ctxB

instance (g : ΓH) : Decidable (PassThru g) := by unfold PassThru; infer_instance

theorem pass_hw : PassThru hw := Or.inl rfl
theorem pass_ctxB : PassThru ctxB := Or.inr rfl

/-- 一回合产出的一块：`hw^n ctxB`。 -/
def blk (n : ℕ) : List ΓH := List.replicate n hw ++ [ctxB]

/-- `i` 块拼起来的副本区：`(hw^n ctxB)^i`。 -/
def regList : ℕ → ℕ → List ΓH
  | 0, _ => []
  | i + 1, n => regList i n ++ blk n

@[simp] theorem regList_zero (n : ℕ) : regList 0 n = [] := rfl

theorem regList_succ (i n : ℕ) : regList (i + 1) n = regList i n ++ blk n := rfl

theorem regList_length (i n : ℕ) : (regList i n).length = i * (n + 1) := by
  induction i with
  | zero => simp [regList]
  | succ k ih =>
    rw [regList_succ, List.length_append, ih]
    simp [blk, List.length_append, List.length_replicate]
    ring

theorem regList_pass (i n : ℕ) : ∀ x ∈ regList i n, PassThru x := by
  induction i with
  | zero => intro x hx; simp [regList] at hx
  | succ k ih =>
    intro x hx
    rw [regList_succ, List.mem_append] at hx
    rcases hx with h | h
    · exact ih x h
    · simp only [blk, List.mem_append, List.mem_replicate, List.mem_singleton] at h
      rcases h with ⟨-, hx⟩ | hx
      · rw [hx]; exact pass_hw
      · rw [hx]; exact pass_ctxB

/-! ## 1. 通用走程（任意列表，逐符号可跳过） -/

/-- 右行跨过 `l`（读头先吃掉自己的符号 `c`）：成本 `|l| + 1`。 -/
theorem runR_core (q : Fin 6) (c : ΓH) (l : List ΓH) (d : ΓH) (L R : List ΓH)
    (hc : holdCfgH.δ q c = (q, c, Dir.right))
    (hl : ∀ x ∈ l, holdCfgH.δ q x = (q, x, Dir.right))
    (h0 : q ≠ 0) (h1 : q ≠ 1) :
    holdCfgH.run (l.length + 1) ⟨q, L, c, l ++ d :: R⟩
      = ⟨q, l.reverse ++ (c :: L), d, R⟩ := by
  induction l generalizing L c with
  | nil =>
    show holdCfgH.run 1 ⟨q, L, c, d :: R⟩ = ⟨q, [] ++ (c :: L), d, R⟩
    rw [step_run q h0 h1 L c (d :: R) q c Dir.right hc]
    simp [TM.move]
  | cons x xs ih =>
    have hstep : holdCfgH.run 1 ⟨q, L, c, x :: xs ++ d :: R⟩
        = ⟨q, c :: L, x, xs ++ d :: R⟩ := by
      rw [step_run q h0 h1 L c (x :: xs ++ d :: R) q c Dir.right hc]
      simp [TM.move]
    rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
      simp [List.length_cons]; omega]
    rw [TM.run_add, hstep]
    rw [ih x (hl x (by simp)) (L := c :: L)
      (fun y hy => hl y (List.mem_cons_of_mem x hy))]
    simp [List.reverse_cons]

/-- 左行跨过 `l`（读头先吃掉自己的符号 `c`，再跨 `l`，最后落在 `d` 上）：成本 `|l| + 1`。 -/
theorem runL_core (q : Fin 6) (c : ΓH) (l : List ΓH) (d : ΓH) (L R : List ΓH)
    (hc : holdCfgH.δ q c = (q, c, Dir.left))
    (hl : ∀ x ∈ l, holdCfgH.δ q x = (q, x, Dir.left))
    (h0 : q ≠ 0) (h1 : q ≠ 1) :
    holdCfgH.run (l.length + 1) ⟨q, l ++ d :: L, c, R⟩
      = ⟨q, L, d, l.reverse ++ (c :: R)⟩ := by
  induction l generalizing R c with
  | nil =>
    show holdCfgH.run 1 ⟨q, d :: L, c, R⟩ = ⟨q, L, d, [] ++ (c :: R)⟩
    rw [step_run q h0 h1 (d :: L) c R q c Dir.left hc]
    simp [TM.move]
  | cons x xs ih =>
    have hstep : holdCfgH.run 1 ⟨q, x :: xs ++ d :: L, c, R⟩
        = ⟨q, xs ++ d :: L, x, c :: R⟩ := by
      rw [step_run q h0 h1 (x :: xs ++ d :: L) c R q c Dir.left hc]
      simp [TM.move]
    rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
      simp [List.length_cons]; omega]
    rw [TM.run_add, hstep]
    rw [ih x (hl x (by simp)) (R := c :: R)
      (fun y hy => hl y (List.mem_cons_of_mem x hy))]
    simp [List.reverse_cons]


/-- 右行（长度参数化版）：`j = |l|`。 -/
theorem runR_gen (q : Fin 6) (c : ΓH) (l : List ΓH) (d : ΓH) (L R : List ΓH) (j : ℕ)
    (hj : l.length = j) (hc : holdCfgH.δ q c = (q, c, Dir.right))
    (hl : ∀ x ∈ l, holdCfgH.δ q x = (q, x, Dir.right))
    (h0 : q ≠ 0) (h1 : q ≠ 1) :
    holdCfgH.run (j + 1) ⟨q, L, c, l ++ d :: R⟩
      = ⟨q, l.reverse ++ (c :: L), d, R⟩ := by
  rw [← hj]
  exact runR_core q c l d L R hc hl h0 h1

/-- 左行（长度参数化版）：`j = |l|`。 -/
theorem runL_gen (q : Fin 6) (c : ΓH) (l : List ΓH) (d : ΓH) (L R : List ΓH) (j : ℕ)
    (hj : l.length = j) (hc : holdCfgH.δ q c = (q, c, Dir.left))
    (hl : ∀ x ∈ l, holdCfgH.δ q x = (q, x, Dir.left))
    (h0 : q ≠ 0) (h1 : q ≠ 1) :
    holdCfgH.run (j + 1) ⟨q, l ++ d :: L, c, R⟩
      = ⟨q, L, d, l.reverse ++ (c :: R)⟩ := by
  rw [← hj]
  exact runL_core q c l d L R hc hl h0 h1

/-- **终点非停机 ⟹ 全程不停机**：停机态是吸收态，所以只要终点不是停机态，
    起点到终点的每一步也都不在停机态。 -/
theorem seg_safe {Q Γ : Type} [DecidableEq Q] {M : TM Q Γ} {c c' : Cfg Q Γ} {t : ℕ}
    (hrun : M.run t c = c')
    (h1 : c'.state ≠ M.accept) (h2 : c'.state ≠ M.reject) :
    ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject := by
  intro i hi
  obtain ⟨k, hk⟩ : ∃ k, t = i + 1 + k := ⟨t - i - 1, by omega⟩
  subst hk
  rw [show i + 1 + k = i + (1 + k) from by omega, TM.run_add] at hrun
  constructor
  · intro hh
    have : M.run (1 + k) (M.run i c) = M.run i c := TM.run_of_halted M (Or.inl hh) (1 + k)
    rw [this] at hrun
    exact h1 (by rw [← hrun]; exact hh)
  · intro hh
    have : M.run (1 + k) (M.run i c) = M.run i c := TM.run_of_halted M (Or.inr hh) (1 + k)
    rw [this] at hrun
    exact h2 (by rw [← hrun]; exact hh)


/-! ## 2. 三种「可跳过」转移 -/

theorem d2_pass (x : ΓH) (h : PassThru x) : holdCfgH.δ 2 x = (2, x, Dir.right) := by
  rcases h with rfl | rfl
  · exact d2_ho
  · exact d2_ctxB

theorem mem_repl_ctxA {k : ℕ} {x : ΓH} (h : x ∈ List.replicate k ctxA) :
    holdCfgH.δ 2 x = (2, x, Dir.right) := by
  rw [List.eq_of_mem_replicate h]; exact d2_ctxA

theorem test1 (k : ℕ) (L0 reg : List ΓH) :
    True := by
  have h : holdCfgH.run (k + 1)
      ⟨2, L0, ctxA, List.replicate k ctxA ++ (hs :: reg ++ List.replicate k hw)⟩
      = ⟨2, List.replicate k ctxA ++ (ctxA :: L0), hs, reg ++ List.replicate k hw⟩ :=
    runR_gen 2 ctxA (List.replicate k ctxA) hs L0 (reg ++ List.replicate k hw) k (by simp)
      d2_ctxA mem_repl_ctxA (by decide) (by decide)
  trivial
