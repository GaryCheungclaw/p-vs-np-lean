import PvsNP.SpaceMono
import PvsNP.BudgetMono
import PvsNP.Growth

/-!
# 参数化的空间账（T8）：从「单步空间 + 步数」折算成 `n ^ d + d`

解释器（`PvsNP/SpaceSim.lean` 的 `acceptsInSpace`）的用法永远是同一个三段式：

1. **单步账**：模拟机每一步只用不超过 `b` 格（这一条由具体机器给出，例如 T6 的复制机
   只把带上内容变成两份，`space ≤ 2n + 3`）；
2. **步数账**：它在 `t` 步内停机，且 `t` 塞得进 `configCount k m S`；
3. **结论**：那么 `acceptsInSpace M x S`（预算 `S ≥ b`）就是这台机器真实的判定结果。

本文件把 2、3 两段做成**与具体机器无关**的参数化引理，再把「`b`、`t` 都是多项式」折算成
`PSPACE` 口径的单一指数 `n ^ D + D`（复用 `Growth.space_plan` / `Growth.eval_le_pow_add`，
以及 `SpaceMono` 的 `acceptsInSpace_mono`、`BudgetMono` 的
`acceptsInSpaceBound_true_of_le`）。

## 主交付

* `TM.acceptsInSpace_of_run`：**核心**。若 `t` 步内空间 ≤ `b ≤ S`、`t ≤ configCount k m S`，
  则 `acceptsInSpace M x S = decide (c.state = M.accept)`（`c` 是 `t` 步后的格局）。
* `acceptsInSpace_true_of_le`：预算调大不改变已经成立的「接受」。
* `space_account_poly`：`q`（单步空间）、`p`（步数）都是多项式 ⇒ 存在**单一**指数 `D`，
  使 `acceptsInSpace M x (n ^ D + D)` 给出同一答案。
* `space_account_pspace`：`Growth.space_plan` 形状（证书枚举 + 内层 `m ^ d + d` + 常数）的版本。

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP

open Polynomial

/-! ## 一、带子内容 ↔ 空间 -/

/-- 格局的「带子内容」（从左到右，含读写头格）。 -/
def Cfg.content {Q Γ : Type} (c : Cfg Q Γ) : List Γ :=
  c.left.reverse ++ c.head :: c.right

theorem Cfg.length_content {Q Γ : Type} (c : Cfg Q Γ) :
    c.content.length = c.space := by
  simp only [Cfg.content, Cfg.space, List.length_append, List.length_reverse, List.length_cons]
  omega

/-- **内容长度即空间上界**：内容装得进 `m` 格 ⇒ 空间 ≤ `m`。
（复制机、打印机的「长度界」都从这里接进 `acceptsInSpace`。） -/
theorem Cfg.space_le_of_content_le {Q Γ : Type} (c : Cfg Q Γ) {m : ℕ}
    (h : c.content.length ≤ m) : c.space ≤ m := by
  rw [← Cfg.length_content]; exact h

/-! ## 二、核心：`t` 步内不超空间 + 步数够 ⇒ `acceptsInSpace` 就是真跑的结果 -/

/-- 步数够到 `configCount` 的粗判据：`t ≤ k * (S+1)` 就够（`configCount` 的 `(m+1)^S` 因子 ≥ 1）。 -/
theorem le_configCount_of_le_mul {k m S t : ℕ} (h : t ≤ k * (S + 1)) :
    t ≤ configCount k m S := by
  unfold configCount
  have hpow : 0 < (m + 1) ^ S := Nat.pow_pos (a := m + 1) (n := S) (by omega)
  have h1 : k * (S + 1) ≤ k * (S + 1) * (m + 1) ^ S :=
    Nat.le_mul_of_pos_right (k * (S + 1)) hpow
  omega

/-- 停机后格局不再变（`t` 步已停机，则 `configCount` 步时还是它）。 -/
theorem run_eq_of_le_of_halted {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {t : ℕ} {c : Cfg (Fin k) (Fin m)} (hrun : M.run t (M.init x) = c) (hh : M.halted c)
    {i : ℕ} (hi : t ≤ i) : M.run i (M.init x) = c := by
  have hstab : M.haltsWithin x t := by rw [TM.haltsWithin, hrun]; exact hh
  rw [← hrun]; exact TM.run_stable M hstab hi

/-- **核心引理**：`t` 步内每步只用 ≤ `b` 格、`b ≤ S`、`t ≤ configCount k m S`
⇒ `acceptsInSpace M x S` 等于「`t` 步后是否在 accept」。

这是所有「模拟 + 空间预算」证明的收口处：机器层只要给
「单步空间界 `b`」和「步数界 `t`」，`acceptsInSpace` 的语义就自动对上。 -/
theorem TM.acceptsInSpace_of_run {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {b S t : ℕ} {c : Cfg (Fin k) (Fin m)}
    (hbS : b ≤ S) (hspace : ∀ i ≤ t, (M.run i (M.init x)).space ≤ b)
    (hrun : M.run t (M.init x) = c) (hh : M.halted c) (ht : t ≤ configCount k m S) :
    acceptsInSpace M x S = decide (c.state = M.accept) := by
  have hspace' : ∀ i ≤ configCount k m S, (M.run i (M.init x)).space ≤ S := by
    intro i hi
    rcases Nat.lt_or_ge i t with hit | hit
    · exact le_trans (hspace i (le_of_lt hit)) hbS
    · rw [run_eq_of_le_of_halted M x hrun hh hit]
      exact le_trans (hrun ▸ hspace t le_rfl) hbS
  unfold acceptsInSpace TM.acceptsInSpaceBound
  rw [TM.runInSpace_eq_run M S (configCount k m S) (M.init x) hspace']
  rw [run_eq_of_le_of_halted M x hrun hh ht]

/-- 接受版。 -/
theorem TM.acceptsInSpace_of_run_accept {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {b S t : ℕ} {c : Cfg (Fin k) (Fin m)}
    (hbS : b ≤ S) (hspace : ∀ i ≤ t, (M.run i (M.init x)).space ≤ b)
    (hrun : M.run t (M.init x) = c) (hh : M.halted c) (ht : t ≤ configCount k m S)
    (hacc : c.state = M.accept) : acceptsInSpace M x S = true := by
  rw [TM.acceptsInSpace_of_run M x hbS hspace hrun hh ht, hacc]
  simp

/-- 拒绝版。 -/
theorem TM.acceptsInSpace_of_run_reject {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {b S t : ℕ} {c : Cfg (Fin k) (Fin m)}
    (hbS : b ≤ S) (hspace : ∀ i ≤ t, (M.run i (M.init x)).space ≤ b)
    (hrun : M.run t (M.init x) = c) (hh : M.halted c) (ht : t ≤ configCount k m S)
    (hrej : c.state ≠ M.accept) : acceptsInSpace M x S = false := by
  rw [TM.acceptsInSpace_of_run M x hbS hspace hrun hh ht]
  simp [hrej]

/-! ## 三、预算只升不降 -/

/-- **预算调大不改变接受**：小预算 `S` 够用（`configCount k m S` 步内不超 `S`）、
答案是 `true`，那么大预算 `S'` 的答案还是 `true`。

（`SpaceMono.acceptsInSpace_mono` 给同一组步数下的等价，`BudgetMono.acceptsInSpaceBound_true_of_le`
负责把步数预算 `configCount k m S` 抬到 `configCount k m S'`。） -/
theorem acceptsInSpace_true_of_le {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {S S' : ℕ} (hSS : S ≤ S')
    (hspace : ∀ i ≤ configCount k m S, (M.run i (M.init x)).space ≤ S)
    (h : acceptsInSpace M x S = true) : acceptsInSpace M x S' = true := by
  have heq : M.acceptsInSpaceBound x S' (configCount k m S) =
      M.acceptsInSpaceBound x S (configCount k m S) :=
    acceptsInSpace_mono M x hSS hspace
  have hm : M.acceptsInSpaceBound x S' (configCount k m S) = true := by
    rw [heq]; exact h
  exact acceptsInSpaceBound_true_of_le M x (configCount_mono hSS) hm

/-! ## 四、多项式的单步账 / 步数账 → 单一指数 `n ^ D + D` -/

/-- 算术：`A ≤ D`、`D ≥ 1` ⇒ `n^A + A ≤ n^D + D`（`n = 0` 时 `0^0 = 1` 那点被 `D ≥ 1` 吞掉）。 -/
theorem pow_add_le {A D n : ℕ} (hAD : A ≤ D) (hD : 1 ≤ D) : n ^ A + A ≤ n ^ D + D := by
  have h0D : (0:ℕ) ^ D = 0 := by
    cases D with
    | zero => omega
    | succ k => simp [pow_succ]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    cases A with
    | zero =>
      have e : (0:ℕ) ^ 0 + 0 = 1 := by simp
      rw [e, h0D]
      omega
    | succ j =>
      have e : (0:ℕ) ^ (j + 1) = 0 := by simp [pow_succ]
      rw [e, h0D]
      omega
  · have h := Nat.pow_le_pow_right hn hAD
    omega

/-- 两个多项式预算合成**一个**指数：`∃ D, ∀ n, q.eval n ≤ n^D + D ∧ p.eval n ≤ n^D + D`。 -/
theorem exists_plan_two (q p : ℕ[X]) :
    ∃ D : ℕ, ∀ n : ℕ, q.eval n ≤ n ^ D + D ∧ p.eval n ≤ n ^ D + D := by
  set A := q.eval 1 + q.natDegree with hA
  set B := p.eval 1 + p.natDegree with hB
  refine ⟨max A B + 1, ?_⟩
  intro n
  have hD1 : 1 ≤ max A B + 1 := by omega
  have hDA : A ≤ max A B + 1 := by omega
  have hDB : B ≤ max A B + 1 := by omega
  have hq := Growth.eval_le_pow_add q n
  have hp := Growth.eval_le_pow_add p n
  exact ⟨le_trans hq (pow_add_le hDA hD1), le_trans hp (pow_add_le hDB hD1)⟩

/-- **T8 主定理**：单步空间 ≤ `q.eval n`、步数 ≤ `p.eval n`（`n = |x|`）⇒
存在**单一**指数 `D`，使 `acceptsInSpace M x (n ^ D + D)` 就是真跑的结果。

`p.eval n ≤ k * (S+1)` 是「步数塞得进 `configCount`」的显式充分条件
（外层机器的状态数 `k` 给得够大就成立）。 -/
theorem space_account_poly (q p : ℕ[X]) :
    ∃ D : ℕ, ∀ (n k m : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
      (c : Cfg (Fin k) (Fin m)) (t : ℕ),
      x.length = n →
      (∀ i ≤ t, (M.run i (M.init x)).space ≤ q.eval n) →
      M.run t (M.init x) = c → M.halted c → t ≤ p.eval n →
      p.eval n ≤ k * (n ^ D + D + 1) →
      acceptsInSpace M x (n ^ D + D) = decide (c.state = M.accept) := by
  obtain ⟨D, hD⟩ := exists_plan_two q p
  refine ⟨D, ?_⟩
  intro n k m M x c t hxn hspace hrun hh ht hp
  refine TM.acceptsInSpace_of_run (b := q.eval n) M x ?_ ?_ hrun hh ?_
  · have := (hD n).1; omega
  · simpa [hxn] using hspace
  · have h1 : t ≤ k * (n ^ D + D + 1) := le_trans ht hp
    exact le_configCount_of_le_mul h1

/-- 接受版：外层只要在「多项式空间 + 多项式步数」内跑到 accept，`acceptsInSpace` 即 `true`。 -/
theorem space_account_poly_accept (q p : ℕ[X]) :
    ∃ D : ℕ, ∀ (n k m : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
      (c : Cfg (Fin k) (Fin m)) (t : ℕ),
      x.length = n →
      (∀ i ≤ t, (M.run i (M.init x)).space ≤ q.eval n) →
      M.run t (M.init x) = c → M.halted c → t ≤ p.eval n →
      p.eval n ≤ k * (n ^ D + D + 1) → c.state = M.accept →
      acceptsInSpace M x (n ^ D + D) = true := by
  obtain ⟨D, hD⟩ := space_account_poly q p
  refine ⟨D, ?_⟩
  intro n k m M x c t hxn hspace hrun hh ht hp hacc
  rw [hD n k m M x c t hxn hspace hrun hh ht hp, hacc]
  simp

/-! ## 五、`Growth.space_plan` 形状（证书枚举 + 内层 `m ^ d + d` + 常数开销） -/

/-- `Growth.space_plan` 的一个拆包形式：证书长 `q.eval n`、内层 `q.eval n ^ d + d` 都被
**同一个** `n ^ D + D` 压住。 -/
theorem exists_plan_of_space_plan (q : ℕ[X]) (d : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ, q.eval n ≤ n ^ D + D ∧ q.eval n ^ d + d ≤ n ^ D + D := by
  obtain ⟨D, hD⟩ := Growth.space_plan q d
  exact ⟨D, fun n => by
    have := hD n
    constructor <;> omega⟩

/-- `PSPACE` 口径的版本：预算写成 `n ^ d + d`（`acceptsInSpace` 的既定形状）。 -/
theorem space_account_pspace (q p : ℕ[X]) (d : ℕ) :
    ∃ D : ℕ, ∀ (n k m : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
      (c : Cfg (Fin k) (Fin m)) (t : ℕ),
      x.length = n → d ≤ n ^ D + D →
      (∀ i ≤ t, (M.run i (M.init x)).space ≤ q.eval n) →
      M.run t (M.init x) = c → M.halted c → t ≤ p.eval n →
      p.eval n + d ≤ k * (n ^ D + D + 1) →
      acceptsInSpace M x (n ^ D + D) = decide (c.state = M.accept) := by
  obtain ⟨D, hD⟩ := space_account_poly q p
  refine ⟨D, ?_⟩
  intro n k m M x c t hxn hd hspace hrun hh ht hp
  exact hD n k m M x c t hxn hspace hrun hh ht (by omega)

end PvsNP

#print axioms PvsNP.pow_add_le
#print axioms PvsNP.Cfg.space_le_of_content_le
#print axioms PvsNP.le_configCount_of_le_mul
#print axioms PvsNP.TM.acceptsInSpace_of_run
#print axioms PvsNP.acceptsInSpace_true_of_le
#print axioms PvsNP.exists_plan_two
#print axioms PvsNP.space_account_poly
#print axioms PvsNP.space_account_poly_accept
#print axioms PvsNP.exists_plan_of_space_plan
#print axioms PvsNP.space_account_pspace
