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


/-- 右行跨到「已写区的尽头」（右边没有符号了，落到空白 `hz`）：成本 `|l| + 1`。 -/
theorem runR_end_core (q : Fin 6) (c : ΓH) (l : List ΓH) (L : List ΓH)
    (hc : holdCfgH.δ q c = (q, c, Dir.right))
    (hl : ∀ x ∈ l, holdCfgH.δ q x = (q, x, Dir.right))
    (h0 : q ≠ 0) (h1 : q ≠ 1) :
    holdCfgH.run (l.length + 1) ⟨q, L, c, l⟩
      = ⟨q, l.reverse ++ (c :: L), hz, []⟩ := by
  induction l generalizing L c with
  | nil =>
    show holdCfgH.run 1 ⟨q, L, c, []⟩ = ⟨q, [] ++ (c :: L), hz, []⟩
    rw [step_run q h0 h1 L c [] q c Dir.right hc]
    simp [TM.move, hcfg_blank]
  | cons x xs ih =>
    have hstep : holdCfgH.run 1 ⟨q, L, c, x :: xs⟩ = ⟨q, c :: L, x, xs⟩ := by
      rw [step_run q h0 h1 L c (x :: xs) q c Dir.right hc]
      simp [TM.move]
    rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
      simp [List.length_cons]; omega]
    rw [TM.run_add, hstep]
    rw [ih x (hl x (by simp)) (L := c :: L) (fun y hy => hl y (List.mem_cons_of_mem x hy))]
    simp [List.reverse_cons]

theorem runR_end (q : Fin 6) (c : ΓH) (l : List ΓH) (L : List ΓH) (j : ℕ)
    (hj : l.length = j) (hc : holdCfgH.δ q c = (q, c, Dir.right))
    (hl : ∀ x ∈ l, holdCfgH.δ q x = (q, x, Dir.right))
    (h0 : q ≠ 0) (h1 : q ≠ 1) :
    holdCfgH.run (j + 1) ⟨q, L, c, l⟩ = ⟨q, l.reverse ++ (c :: L), hz, []⟩ := by
  rw [← hj]
  exact runR_end_core q c l L hc hl h0 h1

/-- 两步拼接（避开纯数字 `2 = 1 + 1` 的 motive 麻烦）。 -/
theorem run_two {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (a b c : Cfg Q Γ)
    (h1 : M.run 1 a = b) (h2 : M.run 1 b = c) : M.run 2 a = c := by
  have hh : (2 : ℕ) = 1 + 1 := rfl
  rw [hh, TM.run_add, h1, h2]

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

theorem d3_pass (x : ΓH) (h : PassThru x) : holdCfgH.δ 3 x = (3, x, Dir.left) := by
  rcases h with rfl | rfl
  · exact d3_ho
  · exact d3_ctxB

theorem d5_pass (x : ΓH) (h : PassThru x) : holdCfgH.δ 5 x = (5, x, Dir.right) := by
  rcases h with rfl | rfl
  · exact d5_ho
  · exact d5_ctxB

/-- `replicate n c ++ [c] = replicate (n+1) c`。 -/
theorem rep_snoc (n : ℕ) (c : ΓH) : List.replicate n c ++ [c] = List.replicate (n + 1) c := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show c :: (List.replicate k c ++ [c]) = List.replicate (k + 1 + 1) c
    rw [ih]
    rfl

theorem mem_repl_ctxA (k : ℕ) : ∀ x ∈ List.replicate k ctxA,
    holdCfgH.δ 2 x = (2, x, Dir.right) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact d2_ctxA

theorem mem_repl_ctxA4 (k : ℕ) : ∀ x ∈ List.replicate k ctxA,
    holdCfgH.δ 4 x = (4, x, Dir.left) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact d4_ctxA

/-- 混合副本区里的两个走程前提（右行 / 左行 / 收尾右行）。 -/
theorem pass_right2 {reg : List ΓH} (hreg : ∀ x ∈ reg, PassThru x) (k : ℕ) :
    ∀ x ∈ reg ++ List.replicate k hw, holdCfgH.δ 2 x = (2, x, Dir.right) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact d2_pass x (hreg x h)
  · rw [List.eq_of_mem_replicate h]; exact d2_ho

theorem pass_left3 {reg : List ΓH} (hreg : ∀ x ∈ reg, PassThru x) (k : ℕ) :
    ∀ x ∈ (reg ++ List.replicate k hw).reverse, holdCfgH.δ 3 x = (3, x, Dir.left) := by
  intro x hx
  rw [List.mem_reverse] at hx
  rcases List.mem_append.1 hx with h | h
  · exact d3_pass x (hreg x h)
  · rw [List.eq_of_mem_replicate h]; exact d3_ho

theorem pass_right5 {reg : List ΓH} (hreg : ∀ x ∈ reg, PassThru x) (k : ℕ) :
    ∀ x ∈ reg ++ List.replicate k hw, holdCfgH.δ 5 x = (5, x, Dir.right) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact d5_pass x (hreg x h)
  · rw [List.eq_of_mem_replicate h]; exact d5_ho

theorem pass_leftB {reg : List ΓH} (hreg : ∀ x ∈ reg, PassThru x) (k : ℕ) :
    ∀ x ∈ reg.reverse ++ List.replicate k hw, holdCfgH.δ 3 x = (3, x, Dir.left) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact d3_pass x (hreg x (List.mem_reverse.1 h))
  · rw [List.eq_of_mem_replicate h]; exact d3_ho

/-- `replicate` 交换引理：`|reverse|` 那一层用。 -/
theorem repl_rev (k : ℕ) (c : ΓH) : (List.replicate k c).reverse = List.replicate k c := by
  simp

theorem pass_right5hs {reg : List ΓH} (hreg : ∀ x ∈ reg, PassThru x) (k : ℕ) :
    ∀ x ∈ hs :: (reg ++ List.replicate k hw), holdCfgH.δ 5 x = (5, x, Dir.right) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | h
  · exact d5_hs
  · exact pass_right5 hreg k x h

/-! ## 3. 单子轮（混合副本区） -/

theorem roundStep_gen (a k : ℕ) (ha : 1 ≤ a) (L0 reg : List ΓH)
    (hreg : ∀ x ∈ reg, PassThru x) :
    holdCfgH.run (4 * k + 2 * reg.length + 7)
        ⟨4, List.replicate a hw ++ L0, hw,
          List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩
      = ⟨4, List.replicate (a - 1) hw ++ L0, hw,
          List.replicate (k + 1) ctxA ++ (hs :: (reg ++ List.replicate (k + 1) hw))⟩ := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [show 4 * k + 2 * reg.length + 7
      = 1 + (k + 1 + ((k + reg.length) + 1 + (1 + ((k + reg.length) + 1 + (1 + (k + 1))))))
      from by omega]
  rw [TM.run_add, st_mark]
  rw [TM.run_add, runR_gen 2 ctxA (List.replicate k ctxA) hs _ _ k (by simp)
    d2_ctxA (mem_repl_ctxA k) (by decide) (by decide)]
  rw [TM.run_add, runR_end 2 hs (reg ++ List.replicate k hw) _ (k + reg.length) (by simp [List.length_append, Nat.add_comm])
    d2_hs (pass_right2 hreg k) (by decide) (by decide)]
  rw [TM.run_add, st_write]
  rw [TM.run_add, runL_gen 3 hw (reg ++ List.replicate k hw).reverse hs _ _ (k + reg.length) (by simp [List.length_append, Nat.add_comm])
    d3_ho (pass_left3 hreg k) (by decide) (by decide)]
  rw [repl_rev]
  rw [TM.run_add, rep_head k ctxA (List.replicate (a' + 1) hw ++ L0), st_wall3]
  rw [show List.replicate (a' + 1) hw ++ L0 = hw :: (List.replicate a' hw ++ L0) from by
    rw [List.replicate_succ]; rfl]
  rw [runL_gen 4 ctxA (List.replicate k ctxA) hw _ _ k (by simp) d4_ctxA (mem_repl_ctxA4 k)
    (by decide) (by decide)]
  rw [show a' + 1 - 1 = a' from by omega]
  simp [rep_cons_append, repl_rev, rep_snoc, List.append_assoc, List.reverse_append]

/-- **最后一子轮（混合副本区）**：源侧只剩一个 `hw`，读完回到第一道墙。 -/
theorem roundLast_gen (k : ℕ) (A0 reg : List ΓH) (hreg : ∀ x ∈ reg, PassThru x) :
    holdCfgH.run (4 * k + 2 * reg.length + 7)
        ⟨4, hs :: A0, hw, List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩
      = ⟨4, A0, hs,
          List.replicate (k + 1) ctxA ++ (hs :: (reg ++ List.replicate (k + 1) hw))⟩ := by
  rw [show 4 * k + 2 * reg.length + 7
      = 1 + (k + 1 + ((k + reg.length) + 1 + (1 + ((k + reg.length) + 1 + (1 + (k + 1))))))
      from by omega]
  rw [TM.run_add, st_mark]
  rw [TM.run_add, runR_gen 2 ctxA (List.replicate k ctxA) hs _ _ k (by simp)
    d2_ctxA (mem_repl_ctxA k) (by decide) (by decide)]
  rw [TM.run_add, runR_end 2 hs (reg ++ List.replicate k hw) _ (k + reg.length) (by simp [List.length_append, Nat.add_comm])
    d2_hs (pass_right2 hreg k) (by decide) (by decide)]
  rw [TM.run_add, st_write]
  rw [TM.run_add, runL_gen 3 hw (reg ++ List.replicate k hw).reverse hs _ _ (k + reg.length) (by simp [List.length_append, Nat.add_comm])
    d3_ho (pass_left3 hreg k) (by decide) (by decide)]
  rw [repl_rev]
  rw [TM.run_add, rep_head k ctxA (hs :: A0), st_wall3]
  rw [runL_gen 4 ctxA (List.replicate k ctxA) hs _ _ k (by simp) d4_ctxA (mem_repl_ctxA4 k)
    (by decide) (by decide)]
  simp [rep_cons_append, repl_rev, rep_snoc, List.append_assoc, List.reverse_append]

/-- 跑 `k` 轮（`k ≤ n-1`）。成本 `2k² + 5k + 2·|reg|·k`。 -/
theorem loop_iter_gen (n : ℕ) : ∀ (k : ℕ), k ≤ n - 1 → 0 < n → (L0 reg : List ΓH) →
    (∀ x ∈ reg, PassThru x) →
    holdCfgH.run (2 * k ^ 2 + 5 * k + 2 * reg.length * k)
        ⟨4, List.replicate (n - 1) hw ++ L0, hw, hs :: reg⟩
      = ⟨4, List.replicate (n - 1 - k) hw ++ L0, hw,
          List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩
  | 0, _, _, _, _, _ => by simp [TM.run]
  | k + 1, hk, hn, L0, reg, hreg => by
    have hsum : (2 * k ^ 2 + 5 * k + 2 * reg.length * k) + (4 * k + 2 * reg.length + 7)
        = 2 * (k + 1) ^ 2 + 5 * (k + 1) + 2 * reg.length * (k + 1) := by ring
    rw [← hsum, TM.run_add, loop_iter_gen n k (by omega) hn L0 reg hreg]
    rw [roundStep_gen (n - 1 - k) k (by omega) L0 reg hreg]
    rw [show n - 1 - k - 1 = n - 1 - (k + 1) from by omega]

/-- **收尾右行（混合副本区）**：成本 `2n + |reg| + 3`。 -/
theorem finish_gen (n : ℕ) (A0 reg : List ΓH) (hreg : ∀ x ∈ reg, PassThru x) :
    holdCfgH.run (2 * n + reg.length + 3)
        ⟨4, A0, hs, List.replicate n ctxA ++ (hs :: (reg ++ List.replicate n hw))⟩
      = ⟨0, List.replicate n hw ++ reg.reverse ++
            (hs :: (List.replicate n hw ++ (hs :: A0))), hz, []⟩ := by
  cases n with
  | zero =>
    rw [show 2 * (0 : ℕ) + reg.length + 3 = 1 + ((reg.length + 1) + 1) from by omega]
    simp only [List.replicate_zero, List.nil_append, List.append_nil]
    have h1 : holdCfgH.run 1 ⟨4, A0, hs, hs :: reg⟩
        = ⟨5, hs :: A0, hs, reg⟩ := st_wall4 A0 hs reg
    have h2 : holdCfgH.run (reg.length + 1) ⟨5, hs :: A0, hs, reg⟩
        = ⟨5, reg.reverse ++ (hs :: hs :: A0), hz, []⟩ :=
      runR_end 5 hs reg _ reg.length (by simp) d5_hs
        (fun x hx => d5_pass x (hreg x hx)) (by decide) (by decide)
    have h3 : holdCfgH.run 1 ⟨5, reg.reverse ++ (hs :: hs :: A0), hz, []⟩
        = ⟨0, reg.reverse ++ (hs :: hs :: A0), hz, []⟩ := st_acc _ _
    rw [TM.run_add, h1, TM.run_add, h2, h3]
  | succ n' =>
    rw [show 2 * (n' + 1) + reg.length + 3
        = 1 + ((n' + 1) + ((reg.length + (n' + 1) + 1) + 1)) from by omega]
    rw [List.replicate_succ, List.cons_append]
    rw [TM.run_add, st_wall4]
    rw [TM.run_add, walkR5 n' (d := hs) (R := reg ++ List.replicate (n' + 1) hw)]
    rw [TM.run_add, runR_end 5 hs (reg ++ List.replicate (n' + 1) hw) _
      (reg.length + (n' + 1)) (by simp [List.length_append]) d5_hs (pass_right5 hreg (n' + 1))
      (by decide) (by decide)]
    rw [st_acc]
    simp [rep_cons_append]

/-- **配置搬运机主规格（混合副本区）**：副本区 `reg` 每个符号可跳过，成本
`2n² + 7n + 4 + (2n+1)|reg|`。 -/
theorem holdCfgH_spec_gen (A : List ΓH) (n : ℕ) (hn : 1 ≤ n) (reg : List ΓH)
    (hreg : ∀ x ∈ reg, PassThru x) :
    holdCfgH.run (2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * reg.length)
        ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs, reg⟩
      = ⟨0, List.replicate n hw ++ reg.reverse ++
            (hs :: (List.replicate n hw ++ (hs :: A.reverse))), hz, []⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrev : (A ++ hs :: List.replicate (m + 1) hw).reverse
      = List.replicate (m + 1) hw ++ (hs :: A.reverse) := by
    simp [List.reverse_append]
  have hsplit : List.replicate (m + 1) hw ++ (hs :: A.reverse)
      = hw :: (List.replicate m hw ++ (hs :: A.reverse)) := by
    rw [List.replicate_succ]; rfl
  rw [hrev, hsplit]
  rw [show 2 * (m + 1) ^ 2 + 7 * (m + 1) + 4 + (2 * (m + 1) + 1) * reg.length
      = 1 + ((2 * m ^ 2 + 5 * m + 2 * reg.length * m) +
          ((4 * m + 2 * reg.length + 7) + (2 * (m + 1) + reg.length + 3)))
      from by ring]
  rw [TM.run_add, st_wall3]
  have hli := loop_iter_gen (m + 1) m (by omega) (by omega) (hs :: A.reverse) reg hreg
  rw [show m + 1 - 1 = m from by omega] at hli
  rw [TM.run_add, hli]
  rw [show m - m = 0 from by omega, List.replicate_zero, List.nil_append]
  rw [TM.run_add, roundLast_gen m A.reverse reg hreg]
  rw [finish_gen (m + 1) A.reverse reg hreg]
  simp [List.replicate_succ, List.cons_append]

/-! ## 4. 全程不停机（逐相位，`seg_safe` 直接给） -/

/-- **单子轮不停机**（混合副本区）。 -/
theorem roundStep_gen_safe (a k : ℕ) (ha : 1 ≤ a) (L0 reg : List ΓH)
    (hreg : ∀ x ∈ reg, PassThru x) :
    ∀ i < 4 * k + 2 * reg.length + 7,
      (holdCfgH.run i ⟨4, List.replicate a hw ++ L0, hw,
          List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨4, List.replicate a hw ++ L0, hw,
          List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩).state ≠ 1 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have r1 : holdCfgH.run 1 ⟨4, List.replicate (a' + 1) hw ++ L0, hw,
      List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩
      = ⟨2, List.replicate (a' + 1) hw ++ L0, ctxA,
          List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩ :=
    st_mark _ _
  have r2 : holdCfgH.run (k + 1) ⟨2, List.replicate (a' + 1) hw ++ L0, ctxA,
      List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩
      = ⟨2, List.replicate k ctxA ++ (ctxA :: (List.replicate (a' + 1) hw ++ L0)), hs,
          reg ++ List.replicate k hw⟩ := by
    simpa [repl_rev] using
      runR_gen 2 ctxA (List.replicate k ctxA) hs _ _ k (by simp) d2_ctxA (mem_repl_ctxA k)
        (by decide) (by decide)
  have r3 : holdCfgH.run (k + reg.length + 1)
      ⟨2, List.replicate k ctxA ++ (ctxA :: (List.replicate (a' + 1) hw ++ L0)), hs,
        reg ++ List.replicate k hw⟩
      = ⟨2, (reg ++ List.replicate k hw).reverse ++
            (hs :: (List.replicate k ctxA ++ (ctxA :: (List.replicate (a' + 1) hw ++ L0)))),
          hz, []⟩ :=
    runR_end 2 hs (reg ++ List.replicate k hw) _ (k + reg.length)
      (by simp [List.length_append, Nat.add_comm]) d2_hs (pass_right2 hreg k) (by decide) (by decide)
  have r4 : holdCfgH.run 1 ⟨2, (reg ++ List.replicate k hw).reverse ++
      (hs :: (List.replicate k ctxA ++ (ctxA :: (List.replicate (a' + 1) hw ++ L0)))), hz, []⟩
      = ⟨3, (reg ++ List.replicate k hw).reverse ++
          (hs :: (List.replicate k ctxA ++ (ctxA :: (List.replicate (a' + 1) hw ++ L0)))), hw, []⟩ :=
    st_write _ _
  have r5 : holdCfgH.run (k + reg.length + 1)
      ⟨3, (reg ++ List.replicate k hw).reverse ++
          (hs :: (List.replicate k ctxA ++ (ctxA :: (List.replicate (a' + 1) hw ++ L0)))), hw, []⟩
      = ⟨3, List.replicate k ctxA ++ (ctxA :: (List.replicate (a' + 1) hw ++ L0)), hs,
          (reg ++ List.replicate k hw).reverse.reverse ++ [hw]⟩ :=
    runL_gen 3 hw (reg ++ List.replicate k hw).reverse hs _ _ (k + reg.length)
      (by simp [List.length_append, Nat.add_comm]) d3_ho (pass_left3 hreg k) (by decide) (by decide)
  have r6 : holdCfgH.run 1 ⟨3, List.replicate k ctxA ++ (ctxA :: (List.replicate (a' + 1) hw ++ L0)),
      hs, (reg ++ List.replicate k hw).reverse.reverse ++ [hw]⟩
      = ⟨4, List.replicate k ctxA ++ (List.replicate (a' + 1) hw ++ L0), ctxA,
          hs :: ((reg ++ List.replicate k hw).reverse.reverse ++ [hw])⟩ := by
    rw [rep_head k ctxA (List.replicate (a' + 1) hw ++ L0)]
    exact st_wall3 _ _ _
  have r7 : holdCfgH.run (k + 1) ⟨4, List.replicate k ctxA ++ (List.replicate (a' + 1) hw ++ L0),
      ctxA, hs :: ((reg ++ List.replicate k hw).reverse.reverse ++ [hw])⟩
      = ⟨4, List.replicate a' hw ++ L0, hw,
          (List.replicate k ctxA).reverse ++
            (ctxA :: (hs :: ((reg ++ List.replicate k hw).reverse.reverse ++ [hw])))⟩ := by
    rw [show List.replicate (a' + 1) hw ++ L0 = hw :: (List.replicate a' hw ++ L0) from by
      rw [List.replicate_succ]; rfl]
    exact runL_gen 4 ctxA (List.replicate k ctxA) hw _ _ k (by simp) d4_ctxA (mem_repl_ctxA4 k)
      (by decide) (by decide)
  have h := safe_append (M := holdCfgH) r1
    (seg_safe r1 (by simp) (by simp))
    (safe_append (M := holdCfgH) r2
      (seg_safe r2 (by simp) (by simp))
      (safe_append (M := holdCfgH) r3
        (seg_safe r3 (by simp) (by simp))
        (safe_append (M := holdCfgH) r4
          (seg_safe r4 (by simp) (by simp))
          (safe_append (M := holdCfgH) r5
            (seg_safe r5 (by simp) (by simp))
            (safe_append (M := holdCfgH) r6
              (seg_safe r6 (by simp) (by simp))
              (seg_safe r7 (by simp) (by simp)))))))
  intro i hi
  exact h i (by omega)


/-- **最后一子轮不停机**（混合副本区）。 -/
theorem roundLast_gen_safe (k : ℕ) (A0 reg : List ΓH) (hreg : ∀ x ∈ reg, PassThru x) :
    ∀ i < 4 * k + 2 * reg.length + 7,
      (holdCfgH.run i ⟨4, hs :: A0, hw,
          List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨4, hs :: A0, hw,
          List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩).state ≠ 1 := by
  have r1 : holdCfgH.run 1 ⟨4, hs :: A0, hw,
      List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩
      = ⟨2, hs :: A0, ctxA,
          List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩ :=
    st_mark _ _
  have r2 : holdCfgH.run (k + 1) ⟨2, hs :: A0, ctxA,
      List.replicate k ctxA ++ (hs :: (reg ++ List.replicate k hw))⟩
      = ⟨2, List.replicate k ctxA ++ (ctxA :: hs :: A0), hs, reg ++ List.replicate k hw⟩ := by
    simpa [repl_rev] using
      runR_gen 2 ctxA (List.replicate k ctxA) hs _ _ k (by simp) d2_ctxA (mem_repl_ctxA k)
        (by decide) (by decide)
  have r3 : holdCfgH.run (k + reg.length + 1)
      ⟨2, List.replicate k ctxA ++ (ctxA :: hs :: A0), hs, reg ++ List.replicate k hw⟩
      = ⟨2, (reg ++ List.replicate k hw).reverse ++
            (hs :: (List.replicate k ctxA ++ (ctxA :: hs :: A0))), hz, []⟩ :=
    runR_end 2 hs (reg ++ List.replicate k hw) _ (k + reg.length)
      (by simp [List.length_append, Nat.add_comm]) d2_hs (pass_right2 hreg k) (by decide) (by decide)
  have r4 : holdCfgH.run 1 ⟨2, (reg ++ List.replicate k hw).reverse ++
      (hs :: (List.replicate k ctxA ++ (ctxA :: hs :: A0))), hz, []⟩
      = ⟨3, (reg ++ List.replicate k hw).reverse ++
          (hs :: (List.replicate k ctxA ++ (ctxA :: hs :: A0))), hw, []⟩ :=
    st_write _ _
  have r5 : holdCfgH.run (k + reg.length + 1)
      ⟨3, (reg ++ List.replicate k hw).reverse ++
          (hs :: (List.replicate k ctxA ++ (ctxA :: hs :: A0))), hw, []⟩
      = ⟨3, List.replicate k ctxA ++ (ctxA :: hs :: A0), hs,
          (reg ++ List.replicate k hw).reverse.reverse ++ [hw]⟩ :=
    runL_gen 3 hw (reg ++ List.replicate k hw).reverse hs _ _ (k + reg.length)
      (by simp [List.length_append, Nat.add_comm]) d3_ho (pass_left3 hreg k) (by decide) (by decide)
  have r6 : holdCfgH.run 1 ⟨3, List.replicate k ctxA ++ (ctxA :: hs :: A0),
      hs, (reg ++ List.replicate k hw).reverse.reverse ++ [hw]⟩
      = ⟨4, List.replicate k ctxA ++ (hs :: A0), ctxA,
          hs :: ((reg ++ List.replicate k hw).reverse.reverse ++ [hw])⟩ := by
    rw [rep_head k ctxA (hs :: A0)]
    exact st_wall3 _ _ _
  have r7 : holdCfgH.run (k + 1) ⟨4, List.replicate k ctxA ++ (hs :: A0), ctxA,
      hs :: ((reg ++ List.replicate k hw).reverse.reverse ++ [hw])⟩
      = ⟨4, A0, hs,
          (List.replicate k ctxA).reverse ++
            (ctxA :: (hs :: ((reg ++ List.replicate k hw).reverse.reverse ++ [hw])))⟩ :=
    runL_gen 4 ctxA (List.replicate k ctxA) hs _ _ k (by simp) d4_ctxA (mem_repl_ctxA4 k)
      (by decide) (by decide)
  have h := safe_append (M := holdCfgH) r1
    (seg_safe r1 (by simp) (by simp))
    (safe_append (M := holdCfgH) r2
      (seg_safe r2 (by simp) (by simp))
      (safe_append (M := holdCfgH) r3
        (seg_safe r3 (by simp) (by simp))
        (safe_append (M := holdCfgH) r4
          (seg_safe r4 (by simp) (by simp))
          (safe_append (M := holdCfgH) r5
            (seg_safe r5 (by simp) (by simp))
            (safe_append (M := holdCfgH) r6
              (seg_safe r6 (by simp) (by simp))
              (seg_safe r7 (by simp) (by simp)))))))
  intro i hi
  exact h i (by omega)

/-- **跑 `k` 轮不停机**（混合副本区）。 -/
theorem loop_iter_gen_safe (n : ℕ) : ∀ (k : ℕ), k ≤ n - 1 → 0 < n → (L0 reg : List ΓH) →
    (∀ x ∈ reg, PassThru x) →
    ∀ i < 2 * k ^ 2 + 5 * k + 2 * reg.length * k,
      (holdCfgH.run i ⟨4, List.replicate (n - 1) hw ++ L0, hw, hs :: reg⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨4, List.replicate (n - 1) hw ++ L0, hw, hs :: reg⟩).state ≠ 1
  | 0, _, _, _, _, _, i, hi => by
    simp [TM.run] at hi
  | k + 1, hk, hn, L0, reg, hreg, i, hi => by
    have hsum : (2 * k ^ 2 + 5 * k + 2 * reg.length * k) + (4 * k + 2 * reg.length + 7)
        = 2 * (k + 1) ^ 2 + 5 * (k + 1) + 2 * reg.length * (k + 1) := by ring
    have h1 := loop_iter_gen_safe n k (by omega) hn L0 reg hreg
    have r1 := loop_iter_gen n k (by omega) hn L0 reg hreg
    have h2 := roundStep_gen_safe (n - 1 - k) k (by omega) L0 reg hreg
    have h := safe_append (M := holdCfgH) r1 h1 h2
    exact h i (by omega)

/-- **收尾右行不停机**（混合副本区）；最后一步单列。 -/
theorem finish_gen_safe (n : ℕ) (A0 reg : List ΓH) (hreg : ∀ x ∈ reg, PassThru x) :
    ∀ i < 2 * n + reg.length + 3,
      (holdCfgH.run i ⟨4, A0, hs,
          List.replicate n ctxA ++ (hs :: (reg ++ List.replicate n hw))⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨4, A0, hs,
          List.replicate n ctxA ++ (hs :: (reg ++ List.replicate n hw))⟩).state ≠ 1 := by
  cases n with
  | zero =>
    rw [show 2 * (0 : ℕ) + reg.length + 3 = 1 + ((reg.length + 1) + 1) from by omega]
    simp only [List.replicate_zero, List.nil_append, List.append_nil]
    have r1 : holdCfgH.run 1 ⟨4, A0, hs, hs :: reg⟩ = ⟨5, hs :: A0, hs, reg⟩ :=
      st_wall4 A0 hs reg
    have r2 : holdCfgH.run (reg.length + 1) ⟨5, hs :: A0, hs, reg⟩
        = ⟨5, reg.reverse ++ (hs :: hs :: A0), hz, []⟩ :=
      runR_end 5 hs reg _ reg.length (by simp) d5_hs
        (fun x hx => d5_pass x (hreg x hx)) (by decide) (by decide)
    have h := safe_append (M := holdCfgH) r1
      (seg_safe r1 (by simp) (by simp))
      (safe_append (M := holdCfgH) r2
        (seg_safe r2 (by simp) (by simp))
        (one_safe (M := holdCfgH) (c := ⟨5, reg.reverse ++ (hs :: hs :: A0), hz, []⟩)
          (by simp) (by simp)))
    intro i hi
    exact h i (by omega)
  | succ n' =>
    rw [show 2 * (n' + 1) + reg.length + 3
        = 1 + ((n' + 1) + ((reg.length + (n' + 1) + 1) + 1)) from by omega]
    rw [List.replicate_succ, List.cons_append]
    have r1 : holdCfgH.run 1 ⟨4, A0, hs, ctxA :: (List.replicate n' ctxA ++
        (hs :: (reg ++ List.replicate (n' + 1) hw)))⟩
        = ⟨5, hs :: A0, ctxA, List.replicate n' ctxA ++ (hs :: (reg ++ List.replicate (n' + 1) hw))⟩ :=
      st_wall4 A0 ctxA _
    have r2 : holdCfgH.run (n' + 1) ⟨5, hs :: A0, ctxA,
        List.replicate n' ctxA ++ (hs :: (reg ++ List.replicate (n' + 1) hw))⟩
        = ⟨5, List.replicate n' hw ++ (hw :: hs :: A0), hs, reg ++ List.replicate (n' + 1) hw⟩ :=
      walkR5 n' (L := hs :: A0) (d := hs) (R := reg ++ List.replicate (n' + 1) hw)
    have r3 : holdCfgH.run (reg.length + (n' + 1) + 1)
        ⟨5, List.replicate n' hw ++ (hw :: hs :: A0), hs, reg ++ List.replicate (n' + 1) hw⟩
        = ⟨5, (reg ++ List.replicate (n' + 1) hw).reverse ++
            (hs :: (List.replicate n' hw ++ (hw :: hs :: A0))), hz, []⟩ :=
      runR_end 5 hs (reg ++ List.replicate (n' + 1) hw) _
        (reg.length + (n' + 1)) (by simp [List.length_append]) d5_hs (pass_right5 hreg (n' + 1))
        (by decide) (by decide)
    have h := safe_append (M := holdCfgH) r1
      (seg_safe r1 (by simp) (by simp))
      (safe_append (M := holdCfgH) r2
        (seg_safe r2 (by simp) (by simp))
        (safe_append (M := holdCfgH) r3
          (seg_safe r3 (by simp) (by simp))
          (one_safe (M := holdCfgH) (c := ⟨5, (reg ++ List.replicate (n' + 1) hw).reverse ++
            (hs :: (List.replicate n' hw ++ (hw :: hs :: A0))), hz, []⟩) (by simp) (by simp))))
    intro i hi
    exact h i (by omega)

/-- **配置搬运机全程不停机**（混合副本区）：把 `hHsafe` 封闭掉。 -/
theorem holdCfgH_spec_gen_safe (A : List ΓH) (n : ℕ) (hn : 1 ≤ n) (reg : List ΓH)
    (hreg : ∀ x ∈ reg, PassThru x) :
    ∀ i < 2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * reg.length,
      (holdCfgH.run i ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs, reg⟩).state ≠ 0
      ∧ (holdCfgH.run i ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs, reg⟩).state ≠ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrev : (A ++ hs :: List.replicate (m + 1) hw).reverse
      = List.replicate (m + 1) hw ++ (hs :: A.reverse) := by
    simp [List.reverse_append]
  have hsplit : List.replicate (m + 1) hw ++ (hs :: A.reverse)
      = hw :: (List.replicate m hw ++ (hs :: A.reverse)) := by
    rw [List.replicate_succ]; rfl
  rw [hrev, hsplit]
  rw [show 2 * (m + 1) ^ 2 + 7 * (m + 1) + 4 + (2 * (m + 1) + 1) * reg.length
      = 1 + ((2 * m ^ 2 + 5 * m + 2 * reg.length * m) +
          ((4 * m + 2 * reg.length + 7) + (2 * (m + 1) + reg.length + 3)))
      from by ring]
  have r1 : holdCfgH.run 1 ⟨3, hw :: (List.replicate m hw ++ (hs :: A.reverse)), hs, reg⟩
      = ⟨4, List.replicate m hw ++ (hs :: A.reverse), hw, hs :: reg⟩ :=
    st_wall3 _ _ _
  have r2 := loop_iter_gen (m + 1) m (by omega) (by omega) (hs :: A.reverse) reg hreg
  have r2s := loop_iter_gen_safe (m + 1) m (by omega) (by omega) (hs :: A.reverse) reg hreg
  rw [show m + 1 - 1 = m from by omega] at r2 r2s
  rw [show m - m = 0 from by omega, List.replicate_zero, List.nil_append] at r2
  have r3 := roundLast_gen m A.reverse reg hreg
  have r3s := roundLast_gen_safe m A.reverse reg hreg
  have r4 := finish_gen (m + 1) A.reverse reg hreg
  have r4s := finish_gen_safe (m + 1) A.reverse reg hreg
  have h := safe_append (M := holdCfgH) r1
    (seg_safe r1 (by simp) (by simp))
    (safe_append (M := holdCfgH) r2 r2s
      (safe_append (M := holdCfgH) r3 r3s r4s))
  intro i hi
  exact h i (by omega)

/-! ## 5. 写 `ctxB` 分隔符的机器（`emitSepTM` 的 `ctxB` 版） -/

/-- 读任何符号，在当前位置写 `ctxB`，原地不动，接受（1 步）。 -/
def markTM : TM (Fin 3) ΓH where
  start := 1
  accept := 0
  reject := 2
  blank := hz
  inp := fun _ => hw
  δ := fun _ _ => (0, ctxB, Dir.stay)

theorem mk_blank : markTM.blank = hz := rfl

@[simp] theorem mk_accept_eq : markTM.accept = 0 := rfl

@[simp] theorem mk_reject_eq : markTM.reject = 2 := rfl

theorem mk_step (L : List ΓH) (a : ΓH) (R : List ΓH) :
    markTM.run 1 ⟨1, L, a, R⟩ = ⟨0, L, ctxB, R⟩ := by
  have hh : ¬ markTM.halted ⟨1, L, a, R⟩ := by
    show ¬((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2)
    simp
  rw [show markTM.run 1 ⟨1, L, a, R⟩ = markTM.step ⟨1, L, a, R⟩ from rfl]
  unfold TM.step
  rw [if_neg hh]
  rfl

theorem mk_safe (L : List ΓH) (a : ΓH) (R : List ΓH) :
    ∀ i < 1, (markTM.run i ⟨1, L, a, R⟩).state ≠ markTM.accept
      ∧ (markTM.run i ⟨1, L, a, R⟩).state ≠ markTM.reject :=
  one_safe (M := markTM) (c := ⟨1, L, a, R⟩) (by simp) (by simp)

/-! ## 6. 回墙（任意可跳过列表） -/

@[simp] theorem tw_accept_eq : toWallTM.accept = (0 : Fin 3) := rfl

@[simp] theorem tw_reject_eq : toWallTM.reject = (2 : Fin 3) := rfl

/-- 左行跨过 `l`（读头先吃掉自己的符号 `c`），落到墙上（仍在状态 `1`）：成本 `|l| + 1`。 -/
theorem twL_walk (l : List ΓH) (c : ΓH) (A' : List ΓH) (R : List ΓH)
    (hc : toWallTM.δ 1 c = (1, c, Dir.left))
    (hl : ∀ x ∈ l, toWallTM.δ 1 x = (1, x, Dir.left)) :
    toWallTM.run (l.length + 1) ⟨1, l ++ (hs :: A'), c, R⟩
      = ⟨1, A', hs, l.reverse ++ (c :: R)⟩ := by
  induction l generalizing R c with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
    rw [tw_step 1 1 c c Dir.left (by decide) (by decide) hc (hs :: A') R]
    simp [TM.move]
  | cons x xs ih =>
    rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
      simp [List.length_cons]; omega]
    rw [TM.run_add (M := toWallTM) 1 (xs.length + 1)]
    rw [tw_step 1 1 c c Dir.left (by decide) (by decide) hc (x :: xs ++ (hs :: A')) R]
    rw [show toWallTM.move 1 (x :: xs ++ (hs :: A')) c R Dir.left
        = ⟨1, xs ++ (hs :: A'), x, c :: R⟩ from by simp [TM.move]]
    rw [ih x (c :: R) (hl x (by simp)) (fun y hy => hl y (List.mem_cons_of_mem x hy))]
    simp [List.reverse_cons]

/-- 左行跨过 `l`，再落到墙上进接受态：成本 `|l| + 2`。 -/
theorem twL_gen (l : List ΓH) (c : ΓH) (A' : List ΓH) (R : List ΓH)
    (hc : toWallTM.δ 1 c = (1, c, Dir.left))
    (hl : ∀ x ∈ l, toWallTM.δ 1 x = (1, x, Dir.left)) :
    toWallTM.run (l.length + 2) ⟨1, l ++ (hs :: A'), c, R⟩
      = ⟨0, A', hs, l.reverse ++ (c :: R)⟩ := by
  rw [show l.length + 2 = l.length + 1 + 1 from by omega,
    TM.run_add (M := toWallTM) (l.length + 1) 1]
  rw [twL_walk l c A' R hc hl, tw_hs A' (l.reverse ++ (c :: R))]

/-- 同一条引理的长度参数化版。 -/
theorem twL_gen' (j : ℕ) (l : List ΓH) (c : ΓH) (A' : List ΓH) (R : List ΓH)
    (hj : l.length = j)
    (hc : toWallTM.δ 1 c = (1, c, Dir.left))
    (hl : ∀ x ∈ l, toWallTM.δ 1 x = (1, x, Dir.left)) :
    toWallTM.run (j + 2) ⟨1, l ++ (hs :: A'), c, R⟩
      = ⟨0, A', hs, l.reverse ++ (c :: R)⟩ := by
  rw [← hj]
  exact twL_gen l c A' R hc hl

theorem d_hw' : toWallTM.δ 1 hw = (1, hw, Dir.left) := d_hw

theorem tw_pass_hw (k : ℕ) : ∀ x ∈ List.replicate k hw, toWallTM.δ 1 x = (1, x, Dir.left) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact d_hw

theorem tw_pass_reg {l : List ΓH} (hreg : ∀ x ∈ l, PassThru x) :
    ∀ x ∈ l, toWallTM.δ 1 x = (1, x, Dir.left) := by
  intro x hx
  rcases hreg x hx with rfl | rfl
  · exact d_hw
  · exact d_ctxB

theorem tw_pass_append {l₁ l₂ : List ΓH}
    (h₁ : ∀ x ∈ l₁, toWallTM.δ 1 x = (1, x, Dir.left))
    (h₂ : ∀ x ∈ l₂, toWallTM.δ 1 x = (1, x, Dir.left)) :
    ∀ x ∈ l₁ ++ l₂, toWallTM.δ 1 x = (1, x, Dir.left) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact h₁ x h
  · exact h₂ x h

/-- 回墙全程不停机（`l` 可跳过）：前 `|l|+1` 步在状态 `1`，最后一步进 `0`。 -/
theorem twL_safe (l : List ΓH) (c : ΓH) (A' : List ΓH) (R : List ΓH)
    (hc : toWallTM.δ 1 c = (1, c, Dir.left))
    (hl : ∀ x ∈ l, toWallTM.δ 1 x = (1, x, Dir.left)) :
    ∀ i < l.length + 2, (toWallTM.run i ⟨1, l ++ (hs :: A'), c, R⟩).state ≠ 0
      ∧ (toWallTM.run i ⟨1, l ++ (hs :: A'), c, R⟩).state ≠ 2 := by
  have hw := twL_walk l c A' R hc hl
  have h := safe_append (M := toWallTM) hw (seg_safe hw (by simp) (by simp))
    (one_safe (M := toWallTM) (c := ⟨1, A', hs, l.reverse ++ (c :: R)⟩) (by simp) (by simp))
  intro i hi
  exact h i (by omega)

/-! ## 7. 一回合机（`ctxB` 分隔符版） -/

/-- 一回合机：复制 ▸ 写 `ctxB` ▸ 回墙。深度固定为 3。 -/
def roundTM2 : TM (Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ΓH :=
  holdCfgH.seq (markTM.seq toWallTM)

theorem roundTM2_blank : roundTM2.blank = hz := rfl

/-- **一回合（混合副本区）**：落回墙、左边一字未动、副本区多出 `hw^n ctxB`，全程不停机。 -/
theorem round_run_gen (A : List ΓH) (n : ℕ) (hn : 1 ≤ n) (reg : List ΓH)
    (hreg : ∀ x ∈ reg, PassThru x) :
    roundTM2.run ((2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * reg.length) + 1
        + (1 + 1 + ((reg.length + n) + 2)))
        ⟨Sum.inl 3, (A ++ hs :: List.replicate n hw).reverse, hs, reg⟩
      = ⟨Sum.inr (Sum.inr (0 : Fin 3)), (A ++ hs :: List.replicate n hw).reverse, hs,
          reg ++ List.replicate n hw ++ [ctxB]⟩
    ∧ ∀ i < (2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * reg.length) + 1
        + (1 + 1 + ((reg.length + n) + 2)),
        (roundTM2.run i ⟨Sum.inl 3, (A ++ hs :: List.replicate n hw).reverse, hs, reg⟩).state
            ≠ roundTM2.accept
        ∧ (roundTM2.run i ⟨Sum.inl 3, (A ++ hs :: List.replicate n hw).reverse, hs, reg⟩).state
            ≠ roundTM2.reject := by
  let l₀ : List ΓH := List.replicate n hw ++ reg.reverse
  let A' : List ΓH := List.replicate n hw ++ (hs :: A.reverse)
  have hHrun : holdCfgH.run (2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * reg.length)
      ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs, reg⟩ = ⟨0, l₀ ++ (hs :: A'), hz, []⟩ := by
    simpa only [l₀, A', List.append_assoc] using holdCfgH_spec_gen A n hn reg hreg
  have hHsafe := holdCfgH_spec_gen_safe A n hn reg hreg
  have hPass : ∀ x ∈ l₀, toWallTM.δ 1 x = (1, x, Dir.left) := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · rw [List.eq_of_mem_replicate h]; exact d_hw
    · rcases hreg x (List.mem_reverse.1 h) with rfl | rfl
      · exact d_hw
      · exact d_ctxB
  have hEm : markTM.run 1 ⟨1, l₀ ++ (hs :: A'), hz, []⟩
      = ⟨0, l₀ ++ (hs :: A'), ctxB, []⟩ :=
    mk_step _ _ _
  have hTw : toWallTM.run (l₀.length + 2) ⟨1, l₀ ++ (hs :: A'), ctxB, []⟩
      = ⟨0, A', hs, l₀.reverse ++ [ctxB]⟩ :=
    twL_gen' l₀.length l₀ ctxB A' [] rfl d_ctxB hPass
  have hInner := seq_round_gen markTM toWallTM (rfl : markTM.blank = toWallTM.blank)
    ⟨(1 : Fin 3), l₀ ++ (hs :: A'), hz, ([] : List ΓH)⟩
    1 ⟨0, l₀ ++ (hs :: A'), ctxB, []⟩ hEm (mk_safe _ _ _) rfl
    (l₀.length + 2) ⟨0, A', hs, l₀.reverse ++ [ctxB]⟩ hTw
    (twL_safe l₀ ctxB A' [] d_ctxB hPass)
  have hOuter := seq_round_gen holdCfgH (markTM.seq toWallTM)
    (rfl : holdCfgH.blank = (markTM.seq toWallTM).blank)
    ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs, reg⟩
    (2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * reg.length)
    ⟨0, l₀ ++ (hs :: A'), hz, []⟩ hHrun hHsafe rfl
    (1 + 1 + (l₀.length + 2))
    ⟨Sum.inr (0 : Fin 3), A', hs, l₀.reverse ++ [ctxB]⟩ hInner.1 hInner.2
  have hlen : (List.replicate n hw ++ reg.reverse).length + 2 = reg.length + n + 2 := by
    simp [List.length_append, List.length_reverse, List.length_replicate]
    omega
  constructor
  · rw [hlen] at hOuter
    simpa only [roundTM2, l₀, A', List.reverse_append, List.reverse_cons, List.reverse_reverse,
      repl_rev, List.append_assoc, List.singleton_append] using hOuter.1
  · rw [hlen] at hOuter
    intro i hi
    exact hOuter.2 i hi

/-! ## 8. 两条 `decide` 实例（`n = 1`，`reg = ctxB`） -/

/-- `n = 1`、副本区 `[ctxB]`：13+2+1+1+1+4 = 22 步（`holdCfgH` 段 15，其余 7）。 -/
example : roundTM2.run 23
    ⟨Sum.inl 3, [hw, hs], hs, [ctxB]⟩
    = ⟨Sum.inr (Sum.inr 0), [hw, hs], hs, [ctxB, hw, ctxB]⟩ := by
  decide

end RoundCtx
end PvsNP
