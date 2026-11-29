import PvsNP.UnaryPrinter
import PvsNP.RoundMove

/-!
# L31b · 有限状态资格判定（`OracleP` 成员的入口闸）

两条前端机的**语义**都已证成（`writeTM_run` / `evalPolyTM_run`），但 `OracleP` 要求
状态集是**有限**的、且大小只许依赖**码**（`coeffs` / `tab` / `m` / `l`），
**不许依赖输入长度 `n = |x|`**（否则每换长度换一台机，等于没造机）。

本文件不写新机器，只做**判定**（可机检的那一半）：

## 交付

| 名字 | 内容 |
|---|---|
| `reachable` / `reachCfg` | 「可达状态集」定义 |
| `reach_below_of` | 若所有时刻状态 `< K`，则可达集 ⊆ `{q | q < K}` |
| `not_bounded_of_unbounded` | 状态无界 ⇒ 没有任何 `K` 装得下可达集 |
| `fin_form_of_fintype` | **过闸工具**：状态类型是 `Fintype` ⇒ 存在 `Fin (card Q)` 的等价机（跑动逐字一致）|
| `St.erase_inj` | `erase` 单射（不同计数 = 不同状态）|
| `writeTM_erase_reach` | `UnaryPrinter`：`erase k` 对所有 `k ≤ |x|` 可达 |
| `writeTM_needs_input_length` | ⇒ 该机**过不了闸**（K 必须 ≥ `|x|+1`）|
| `writeTM_writeR_reach` | **好消息**：`writeR` 只出现在 `W.reverse.drop k`（`k ≤ |W|`）⇒ 码依赖，无需改 |
| `roundMove_emit_state` | `roundMove c` 发射相里第 `k` 步状态 = `i + k`（`i ≥ 10`，`i+k ≤ 10+c`）|
| `roundMove_needs_c_states` / `_unbounded` | ⇒ 状态数 `= c+3`，`c = n` 时**依赖 n** |
| `roundMove_machine_dep` | `n ≠ n'` ⇒ `roundMove n ≠ roundMove n'`（同一内态上 `δ` 不同）|

## 判定的口径

**没有**「障碍定理」：一台状态数固定（常数！）的 TM 完全可以算 `q.eval n`——
把计数器放在带子上就行，标准做法。状态数从来不是计算能力的瓶颈，**空间**才是。
所以「任何 `Fin K`（K 与 n 无关）机器都算不出 `q.eval n`」是**假命题**，本文件不证
（也证不出）。真正的限制形状是「有限状态 + 空间 S ⇒ 步数 ≤ 配置数
`configCount k m S`」（`SpaceSim.configCount`），且它对本链无害。

判据：零 sorry / 零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace FiniteState

open PvsNP.UnaryPrinter (St writeTM mid_erase mid_writeR)
open PvsNP.HeadTM3 (ΓH cfH hw hz)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 1. 可达状态集 -/

/-- 从**输入** `x` 出发能到达的状态集。 -/
def reachable {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) : Set Q :=
  {q | ∃ t : ℕ, (M.run t (M.init x)).state = q}

/-- 从**任意配置** `c` 出发能到达的状态集（相内分析用）。 -/
def reachCfg {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) : Set Q :=
  {q | ∃ t : ℕ, (M.run t c).state = q}

/-- 时刻状态恒 `< K` ⇒ 可达集落在 `{q | q < K}` 里。 -/
theorem reach_below_of {Γ : Type} (M : TM ℕ Γ) (x : List Bool) (K : ℕ)
    (h : ∀ t : ℕ, (M.run t (M.init x)).state < K) :
    reachable M x ⊆ {q : ℕ | q < K} := by
  rintro q ⟨t, ht⟩
  rw [← ht]
  exact h t

/-- 可达集不落任何 `{q | q < K}` ⇒ 不存在与码无关的状态上界。 -/
theorem not_bounded_of_unbounded {Γ : Type} (M : TM ℕ Γ) (c : Cfg ℕ Γ)
    (h : ∀ K : ℕ, ∃ t : ℕ, K ≤ (M.run t c).state) :
    ∀ K : ℕ, ¬ reachCfg M c ⊆ {q : ℕ | q < K} := by
  intro K hsub
  obtain ⟨t, ht⟩ := h K
  have hlt : (M.run t c).state < K := hsub ⟨t, rfl⟩
  omega

/-! ## 2. 过闸工具：`Fintype` 状态 ⇒ `Fin K` 形态 -/

/-- **过闸工具**：状态类型是 `Fintype` 时，换名字到 `Fin (card Q)` 跑动逐字一致
（这就是 `CollapseFinal.exists_fin_form` 用的那一步，单独抽出来做判据闸口）。 -/
theorem fin_form_of_fintype {Q Γ : Type} [Fintype Q] [DecidableEq Q] (M : TM Q Γ) :
    ∃ N : TM (Fin (Fintype.card Q)) Γ, ∀ (x : List Bool) (t : ℕ),
      N.run t (N.init x) = (M.run t (M.init x)).reindex (Fintype.equivFin Q) :=
  ⟨M.reindex (Fintype.equivFin Q), fun x t => by
    rw [TM.reindex_init]
    exact TM.reindex_run (Fintype.equivFin Q) M t (M.init x)⟩

/-! ## 3. 判定 A：`UnaryPrinter` 的 `erase` 计数依赖输入长度 -/

/-- `erase` 单射：不同计数是不同状态。 -/
theorem St.erase_inj {k k' : ℕ} (h : St.erase k = St.erase k') : k = k' := by
  cases h
  rfl

/-- `erase k` 对所有 `k ≤ |x|` 可达（第 `k` 步正好在 `erase k`）。 -/
theorem writeTM_erase_reach (W x : List Bool) (k : ℕ) (hk : k ≤ x.length) :
    ∃ j : ℕ, ((writeTM W).run j ((writeTM W).init x)).state = St.erase k := by
  refine ⟨k, ?_⟩
  rw [mid_erase W x k hk]

/-- **判定 A（不合格）**：任意 `K`，都存在输入 `x`（`|x| = K`）与时刻，使状态
是 `erase k` 且 `k ≥ K`；这些状态两两不同（`St.erase_inj`）⇒ 重标定所需的状态数
≥ `|x| + 1`，**依赖输入长度**。 -/
theorem writeTM_needs_input_length (K : ℕ) :
    ∃ (W x : List Bool) (j k : ℕ), K ≤ k ∧
      ((writeTM W).run j ((writeTM W).init x)).state = St.erase k := by
  refine ⟨[], List.replicate K false, K, K, le_rfl, ?_⟩
  show ((writeTM []).run K ((writeTM []).init (List.replicate K false))).state = St.erase K
  rw [mid_erase [] (List.replicate K false) K (by simp)]

/-- **好消息（`writeR` 不用改）**：`writeR` 只以 `W.reverse.drop k`（`k ≤ |W|`）出现，
即「`W` 的后缀」——`W = encWord m tab` 是**码**的函数，不依赖 `|x|`。 -/
theorem writeTM_writeR_reach (W : List Bool) (hW : W ≠ []) (x : List Bool) (k : ℕ)
    (hk : k ≤ W.length) :
    ∃ j : ℕ,
      ((writeTM W).run j ((writeTM W).init x)).state = St.writeR (W.reverse.drop k) := by
  refine ⟨2 * x.length + 2 + (W.length - 1) + 1 + k, ?_⟩
  rw [mid_writeR W hW x k hk]

/-- `left ≠ right`（`δ` 不同时的判别器）。 -/
theorem dir_left_ne_right : (Dir.left : Dir) ≠ Dir.right := by decide
theorem dir_right_ne_left : (Dir.right : Dir) ≠ Dir.left := fun h => dir_left_ne_right h.symm

/-! ## 4. 判定 B：`roundMove c` 的发射计数住在状态里（`phReemit n` 的病灶） -/

/-- 发射相：从 `cfH i L []`（`10 ≤ i`）走 `k` 步，状态正好 `i + k`（`i + k ≤ 10 + c`）。 -/
theorem roundMove_emit_state (c : ℕ) :
    ∀ (k i : ℕ) (L : List ΓH), 10 ≤ i → i + k ≤ 10 + c →
      ((RoundMove.roundMove c).run k (cfH i L [])).state = i + k := by
  intro k
  induction k with
  | zero =>
    intro i L _ _
    show i = i + 0
    omega
  | succ k ih =>
    intro i L hi hik
    show ((RoundMove.roundMove c).run k
      ((RoundMove.roundMove c).step (cfH i L ([] : List ΓH)))).state = i + (k + 1)
    have hb : cfH i L ([] : List ΓH) = cfH i L ([hz] : List ΓH) := rfl
    rw [hb, RoundMove.step_right c i (i + 1) hz hw (by omega) (by omega)
      (RoundMove.d_emit c i hi (by omega)) L []]
    rw [ih (i + 1) (hw :: L) (by omega) (by omega)]
    omega

/-- **判定 B（不合格）**：`roundMove c` 在发射相的 `c + 1` 个状态 `10, …, 10+c`
全部可达（第 `j` 步 = 状态 `10 + j`）。⇒ 相位机的状态数 `= c + 3`，`c = n` 时
**依赖输入长度**。 -/
theorem roundMove_needs_c_states (c : ℕ) (j : ℕ) (hj : j ≤ c) (L : List ΓH) :
    ((RoundMove.roundMove c).run j (cfH 10 L [])).state = 10 + j :=
  roundMove_emit_state c j 10 L (by omega) (by omega)

/-- ⇒ 不存在与 `c` 无关的上界：`c = K` 时第 `K` 步状态 `= 10 + K`。 -/
theorem roundMove_unbounded (K : ℕ) :
    ∃ (c j : ℕ) (L : List ΓH), K ≤ c ∧
      K + 10 ≤ ((RoundMove.roundMove c).run j (cfH 10 L [])).state := by
  refine ⟨K, K, [], le_rfl, ?_⟩
  rw [roundMove_needs_c_states K K le_rfl []]
  omega

/-- **判定 B（机器面）**：`n ≠ n'` ⇒ `roundMove n ≠ roundMove n'`。
两个「同一台机换一个参数」在**同一个内态** `10+n` 上的 `δ` 就不同：
`n` 那台在收尾（`hz` 左移），`n'` 那台还在发射（`hw` 右移）。 -/
theorem roundMove_machine_dep (n n' : ℕ) (h : n ≠ n') :
    RoundMove.roundMove n ≠ RoundMove.roundMove n' := by
  intro heq
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · have h1 := congrFun (congrFun (congrArg TM.δ heq) (10 + n)) hz
    rw [RoundMove.d_fin, RoundMove.d_emit n' (10 + n) (by omega) (by omega)] at h1
    exact absurd (congrArg (fun t : ℕ × ΓH × Dir => t.2.2) h1) dir_left_ne_right
  · have h1 := congrFun (congrFun (congrArg TM.δ heq) (10 + n')) hz
    rw [RoundMove.d_emit n (10 + n') (by omega) (by omega), RoundMove.d_fin] at h1
    exact absurd (congrArg (fun t : ℕ × ΓH × Dir => t.2.2) h1) dir_right_ne_left

/-! ## 5. 判据输出（公理白名单） -/

#print axioms reach_below_of
#print axioms not_bounded_of_unbounded
#print axioms fin_form_of_fintype
#print axioms writeTM_erase_reach
#print axioms writeTM_needs_input_length
#print axioms writeTM_writeR_reach
#print axioms roundMove_needs_c_states
#print axioms roundMove_unbounded
#print axioms roundMove_machine_dep

end FiniteState
end PvsNP
