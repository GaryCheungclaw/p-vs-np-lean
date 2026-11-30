import PvsNP.MulVarBlockSim
import PvsNP.MulVarBits

/-!
# L141 · 空白块规范化：让 `blockSim` 全通用（不再需要「内部安全」）

L134 的 `blockSim_run` 只对**内部安全**的配置成立（`Safe`：`move right` 时 `right ≠ []`）。
本文件把这道缺口补上，做法**不是**改编码，而是把空白补在**被模拟机 `M` 自己的带上**：

* 物理事实：`M` 的带子两端的未写区**本来就是空白 `M.blank`**。所以在 `M` 的配置里
  显式补 `i` 格 `M.blank`（接在 `left` / `right` 的**尾**——`left` 是最近格在前，远端在尾），
  与真实带子**完全等价**，一点也不虚构。
* 于是 `blockSim` 从 `bz (padCfg c n n)` 出发，`n` 步内**永远不会走出已写区**
  （每步最多吃掉 1 格补白），`Safe` 自动成立，L134 的 `bz_step_c` 直接可用。
* 结论 `blockSim_run_full`：`11*n` 步后得到 `bz (padCfg (M.run n c) i' j')`，
  `i' j'` 是**剩余**补白（`i' ≤ n`、`j' ≤ n`）。因为补白全是 `M.blank`、且
  `dec (e M.blank) = M.blank`（就是 `hdec` 取 `g = M.blank`），解码后与 `M.run n c` 同带。

**对 L134 §4 判决的修正（诚实）**：L134 认为必须 `enc M.blank = none⁴`。
那条要求来自「让 `blockSim` 自己把尾巴一格格补出来」的路线；**本路线不需要它**。
`enc10`（`hz ↦ some false ×4`）**原样可用**，见 §6 的 `encBlk / decBlk` 实例化。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace BlankNorm

open PvsNP.TM
open PvsNP.BlockSim

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-! ## 0. `TM.step` 的两种展开 -/

theorem step_halted (M : TM Q Γ) {c : Cfg Q Γ} (hc : M.halted c) : M.step c = c := by
  rw [TM.step, if_pos hc]

theorem step_eq_move (M : TM Q Γ) {q : Q} {l : List Γ} {a : Γ} {r : List Γ}
    {q' : Q} {a' : Γ} {d : Dir} (hδ : M.δ q a = (q', a', d))
    (hc : ¬ M.halted ⟨q, l, a, r⟩) :
    M.step ⟨q, l, a, r⟩ = M.move q' l a' r d := by
  rw [TM.step, if_neg hc, hδ]

/-! ## 1. 补白配置 -/

/-- 在 `M` 的配置两端各补 `i` / `j` 格 `M.blank`。 -/
def padCfg (M : TM Q Γ) (c : Cfg Q Γ) (i j : ℕ) : Cfg Q Γ :=
  ⟨c.state, c.left ++ List.replicate i M.blank, c.head,
   c.right ++ List.replicate j M.blank⟩

@[simp] theorem padCfg_state (M : TM Q Γ) (c : Cfg Q Γ) (i j : ℕ) :
    (padCfg M c i j).state = c.state := rfl

@[simp] theorem padCfg_left (M : TM Q Γ) (c : Cfg Q Γ) (i j : ℕ) :
    (padCfg M c i j).left = c.left ++ List.replicate i M.blank := rfl

@[simp] theorem padCfg_head (M : TM Q Γ) (c : Cfg Q Γ) (i j : ℕ) :
    (padCfg M c i j).head = c.head := rfl

@[simp] theorem padCfg_right (M : TM Q Γ) (c : Cfg Q Γ) (i j : ℕ) :
    (padCfg M c i j).right = c.right ++ List.replicate j M.blank := rfl

/-- 不补白就是它自己。 -/
theorem padCfg_zero (M : TM Q Γ) (c : Cfg Q Γ) : padCfg M c 0 0 = c := by
  obtain ⟨q, l, a, r⟩ := c
  simp [padCfg]

/-- 停机只看状态，补白不改状态。 -/
theorem padCfg_halted (M : TM Q Γ) (c : Cfg Q Γ) (i j : ℕ) :
    M.halted (padCfg M c i j) ↔ M.halted c := by
  simp [TM.halted, padCfg]

/-! ## 2. 补白每步最多吃一格：`pad_step` -/

theorem pad_step (M : TM Q Γ) (c : Cfg Q Γ) (i j : ℕ) :
    ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i ≤ i' + 1 ∧ j ≤ j' + 1 ∧
      M.step (padCfg M c i j) = padCfg M (M.step c) i' j' := by
  obtain ⟨q, l, a, r⟩ := c
  have hpad : padCfg M ⟨q, l, a, r⟩ i j
      = ⟨q, l ++ List.replicate i M.blank, a, r ++ List.replicate j M.blank⟩ := rfl
  by_cases hc : M.halted ⟨q, l, a, r⟩
  · have hcp : M.halted ⟨q, l ++ List.replicate i M.blank, a,
        r ++ List.replicate j M.blank⟩ := by simpa [TM.halted] using hc
    refine ⟨i, j, le_rfl, le_rfl, by omega, by omega, ?_⟩
    rw [hpad, step_halted M hcp, step_halted M hc, hpad]
  · rcases hδ : M.δ q a with ⟨q', a', d⟩
    have hcp : ¬ M.halted ⟨q, l ++ List.replicate i M.blank, a,
        r ++ List.replicate j M.blank⟩ := by simpa [TM.halted] using hc
    rw [hpad, step_eq_move M hδ hcp, step_eq_move M hδ hc]
    cases d
    · rcases l with _ | ⟨b, l'⟩
      · -- l = []
        cases i with
        | zero =>
          refine ⟨0, j, by omega, le_rfl, by omega, by omega, ?_⟩
          simp [TM.move, padCfg]
        | succ k =>
          refine ⟨k, j, by omega, le_rfl, by omega, by omega, ?_⟩
          simp [TM.move, padCfg, List.replicate_succ]
      · -- l = b :: l'
        refine ⟨i, j, le_rfl, le_rfl, by omega, by omega, ?_⟩
        simp [TM.move, padCfg]
    · rcases r with _ | ⟨b, r'⟩
      · -- r = []
        cases j with
        | zero =>
          refine ⟨i, 0, le_rfl, by omega, by omega, by omega, ?_⟩
          simp [TM.move, padCfg]
        | succ k =>
          refine ⟨i, k, le_rfl, by omega, by omega, by omega, ?_⟩
          simp [TM.move, padCfg, List.replicate_succ]
      · refine ⟨i, j, le_rfl, le_rfl, by omega, by omega, ?_⟩
        simp [TM.move, padCfg]
    · -- stay
      refine ⟨i, j, le_rfl, le_rfl, by omega, by omega, ?_⟩
      simp [TM.move, padCfg]

/-! ## 3. 补白 ≥ 1 就是「安全」的 -/

theorem safe_padCfg (M : TM Q Γ) (c : Cfg Q Γ) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Safe M (padCfg M c i j) := by
  obtain ⟨q, l, a, r⟩ := c
  refine ⟨?_, ?_⟩
  · intro _
    simp only [padCfg]
    intro h
    have hlen : (l ++ List.replicate i M.blank).length = l.length + i := by simp
    rw [h] at hlen
    simp at hlen
    omega
  · intro _
    simp only [padCfg]
    intro h
    have hlen : (r ++ List.replicate j M.blank).length = r.length + j := by simp
    rw [h] at hlen
    simp at hlen
    omega

/-! ## 4. 一步 `M` = 11 步块机（含补白） -/

theorem bz_step_pad (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (i j : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hc : ¬ M.halted c) :
    ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i ≤ i' + 1 ∧ j ≤ j' + 1 ∧
      (blockSim M e dec).run 11 (bz M e (padCfg M c i j))
        = bz M e (padCfg M (M.step c) i' j') := by
  obtain ⟨i', j', hi', hj', hi2, hj2, hstep⟩ := pad_step M c i j
  refine ⟨i', j', hi', hj', hi2, hj2, ?_⟩
  have hsafe := safe_padCfg M c i j hi hj
  have hc' : ¬ M.halted (padCfg M c i j) := by
    rw [padCfg_halted]; exact hc
  rw [bz_step_c M e dec hdec (padCfg M c i j) hc' hsafe, hstep]

/-! ## 5. 主定理：`n` 步全通用模拟（不再需要 `Safe` 前提） -/

/-- `n+1` 步 = 先走 `n` 步再一步。 -/
theorem run_succ (M : TM Q Γ) (c : Cfg Q Γ) (n : ℕ) :
    M.run (n + 1) c = M.step (M.run n c) := by
  rw [TM.run_add]; rfl

/-- 归纳芯：`k ≤ n` 步内，补白从 `n, n` 单调递减，剩 `i, j` 且 `i + k ≥ n`。 -/
theorem blockSim_run_aux (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (n : ℕ) :
    ∀ (k : ℕ) (c : Cfg Q Γ), k ≤ n → (∀ m, m < k → ¬ M.halted (M.run m c)) →
      ∃ i j, i ≤ n ∧ j ≤ n ∧ i + k ≥ n ∧ j + k ≥ n ∧
        (blockSim M e dec).run (11 * k) (bz M e (padCfg M c n n))
          = bz M e (padCfg M (M.run k c) i j) := by
  intro k
  induction k with
  | zero =>
    intro c _ _
    exact ⟨n, n, le_rfl, le_rfl, by omega, by omega, rfl⟩
  | succ k ih =>
    intro c hk hhalt
    obtain ⟨i, j, hiN, hjN, hik, hjk, hrun⟩ :=
      ih c (by omega) (fun m hm => hhalt m (by omega))
    have hi1 : 1 ≤ i := by omega
    have hj1 : 1 ≤ j := by omega
    have hc : ¬ M.halted (M.run k c) := hhalt k (by omega)
    obtain ⟨i', j', hi', hj', hi2, hj2, hstep⟩ :=
      bz_step_pad M e dec hdec (M.run k c) i j hi1 hj1 hc
    refine ⟨i', j', by omega, by omega, by omega, by omega, ?_⟩
    rw [Nat.mul_succ, TM.run_add, hrun, hstep, ← run_succ M c k]

/-- **`blockSim_run_full`**：起点两侧各补 `n` 格空白，`11*n` 个块机步后
得到 `M.run n c` 的编码，**再带 `i', j'` 格剩余补白**（`i' ≤ n`, `j' ≤ n`）。
不需要任何「内部安全」前提，也不需要对 `blank` 的编码作要求。 -/
theorem blockSim_run_full (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (n : ℕ) (c : Cfg Q Γ)
    (hhalt : ∀ k, k < n → ¬ M.halted (M.run k c)) :
    ∃ i' j', i' ≤ n ∧ j' ≤ n ∧
      (blockSim M e dec).run (11 * n) (bz M e (padCfg M c n n))
        = bz M e (padCfg M (M.run n c) i' j') := by
  obtain ⟨i, j, hiN, hjN, _, _, hrun⟩ :=
    blockSim_run_aux M e dec hdec n n c le_rfl hhalt
  exact ⟨i, j, hiN, hjN, hrun⟩

/-! ## 6. 实例化：`enc10` 原样可用（一个字都不用改） -/

namespace Enc10

open PvsNP.HeadTM3
open PvsNP.MulVarBits

/-- 空白块（4 格 `none`）。本路线**不要求**它等于 `enc10 hz`。 -/
def blankBlk : Blk4 := ⟨none, none, none, none⟩

/-- `enc10`（4 格定长码）提升成 `Blk4`。**编码本身一字未改**。 -/
def encBlk (g : ΓH) : Blk4 :=
  match enc10 g with
  | [c0, c1, c2, c3] => ⟨c0, c1, c2, c3⟩
  | _ => blankBlk

/-- `Blk4 → ΓH` 解码：`dec10` 失败时退到空白 `hz`。 -/
def decBlk (b : Blk4) : ΓH :=
  (dec10 [b.c0, b.c1, b.c2, b.c3]).getD hz

/-- **回读**：`decBlk ∘ encBlk = id`（沿用 MulVarBits 的 `dec10_enc10`）。 -/
theorem decBlk_encBlk (g : ΓH) : decBlk (encBlk g) = g := by
  revert g; decide

/-- 单射（下游要把编码带还原成符号序列）。 -/
theorem encBlk_injective : Function.Injective encBlk := by
  intro g1 g2 h
  have := congrArg decBlk h
  rwa [decBlk_encBlk, decBlk_encBlk] at this

/-- `enc10` 把空白 `hz` 编成 `some false ×4`（**不是** `none ×4`）——
L134 §4.3 说的「冲突」；本路线证明**它不碍事**。 -/
theorem encBlk_hz : encBlk hz = ⟨some false, some false, some false, some false⟩ := by
  decide

/-- 空白符号解码回空白（解码忠实性的关键一步）。 -/
theorem decBlk_hz : decBlk (encBlk hz) = hz := decBlk_encBlk hz

/-- **`mulU` 实例化**：`enc10` 原样作块编码，一步 `M` 顶 11 步块机，全通用。 -/
theorem mulU_blockSim_full (n : ℕ) (c : Cfg ℕ ΓH)
    (hhalt : ∀ k, k < n → ¬ PvsNP.MulU.mulU.halted (PvsNP.MulU.mulU.run k c)) :
    ∃ i' j', i' ≤ n ∧ j' ≤ n ∧
      (blockSim PvsNP.MulU.mulU encBlk decBlk).run (11 * n)
          (bz PvsNP.MulU.mulU encBlk (padCfg PvsNP.MulU.mulU c n n))
        = bz PvsNP.MulU.mulU encBlk
            (padCfg PvsNP.MulU.mulU (PvsNP.MulU.mulU.run n c) i' j') :=
  blockSim_run_full PvsNP.MulU.mulU encBlk decBlk decBlk_encBlk n c hhalt

end Enc10

end BlankNorm
end PvsNP
