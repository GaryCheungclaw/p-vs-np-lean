/-
  PvsNP/PRFSparse.lean — §C1 给屏障假设加稀疏约束（把退化的口径 C 修好）

  背景：`PRFStrength.lean`（commit 6873d33）机检了 `PRFExists` 的口径 C
  （对均匀随机函数不可区分）。问题：C 在没有稀疏约束时**退化** —— `G = 全集`
  时优势恒 0，C 平凡真（`versionC_univ`），于是 `C ⇏ A` 的退化路径让屏障前提
  「可能被平凡满足」而不携带熵。

  本卡加入**代理稀疏性**：
  * `Sparse G := ∀ n, (G n).card ≤ 2 ^ n`（每层函数数 ≤ 2^n；**代理**，不是
    真多项式时间，也不表达「可由短种子算出」—— 见诚实条款）。
  * `PRFExistsSparse s G δ := Sparse G ∧ ∀ n, VersionC (s n) δ (G n)`。
  * `prf_sparse s δ := ∃ G, PRFExistsSparse s G δ`（存在版，任务书要求的形状）。

  机检结论：
  1. `sparse_nonvacuous`：`s=1, δ=1/2, G n = {constFalse n}` 满足 `PRFExistsSparse`
     ⇒ 前提非空真（注意只在边界 δ=1/2 上，见 `sparse_singleton_needs_half`）。
  2. `sparse_exists_fails_fullset`：全集族不满足 `Sparse`
     （`n=1` 时 card = 4 > 2^1 = 2）⇒ 把 `C ⇏ A` 的退化路径堵死。
  3. `barrier_sparse`：把 `barrier_minimal_gap` 的 `PRFExists` 换成
     `PRFExistsSparse`，骨架**仍成立**（因 `PRFExistsSparse ⇒ PRFExists`）。
  4. `gap_after_sparse`：缺口**没有缩小** —— 仍是有没有真 PRF；`Sparse` 只是规模
     代理，δ<1/2 时连单点族都不行，真正的难点原封不动。

  ⚠️ 零 sorry / admit / 新 axiom；不用 native_decide。
-/
import PvsNP.PRFStrength
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

set_option linter.style.haveILetI false

namespace PvsNP.Advantage
open Classical PvsNP.NatMech PvsNP.Natural
open scoped BigOperators

noncomputable section

/-! ## C1.1 稀疏性的代理定义 -/

/-- **代理稀疏性**：每层至多 `2^n` 个函数。
    ⚠️ 这是「规模」约束，**不是**「族可由短种子在多项式时间内算出」——
    真 PRF 需要后者，而本仓库无法表达真正的复杂度类，故这里只能当代理。 -/
def Sparse (G : ∀ n, Finset (Fn n)) : Prop := ∀ n, (G n).card ≤ 2 ^ n

/-- **稀疏 PRF 前提**（口径 C + 稀疏代理）。 -/
def PRFExistsSparse (s : ℕ → ℕ) (G : ∀ n, Finset (Fn n)) (δ : ℚ) : Prop :=
  Sparse G ∧ ∀ n, VersionC (s n) δ (G n)

/-- 存在版（任务书里的 `PRFExistsSparse`）：存在一个稀疏族满足逐层 C。 -/
def prf_sparse (s : ℕ → ℕ) (δ : ℚ) : Prop :=
  ∃ G : ∀ n, Finset (Fn n), PRFExistsSparse s G δ

/-- 稀疏前提蕴含原 `PRFExists`（口径 C）—— 屏障只消费 C 这一半。 -/
theorem sparse_implies_prf {s : ℕ → ℕ} {G : ∀ n, Finset (Fn n)} {δ : ℚ}
    (h : PRFExistsSparse s G δ) : PRFExists s G δ :=
  PRFExists_iff_forall_versionC.mpr h.2

/-- 存在版与逐族版一致。 -/
theorem prf_sparse_iff {s : ℕ → ℕ} {δ : ℚ} :
    prf_sparse s δ ↔ ∃ G : ∀ n, Finset (Fn n), PRFExistsSparse s G δ :=
  Iff.rfl

/-! ## C1.2 全集族的基数：用来堵退化路径 -/

/-- 全集族的每层大小是 `2^(2^n)`。 -/
lemma univ_card_fn (n : ℕ) :
    (Finset.univ : Finset (Fn n)).card = 2 ^ (2 ^ n) := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_Fn]

/-- **退化路径被堵死**：`versionC_univ` 里那个「全集族」不满足 `Sparse`。
    具体数字：`n=1` 时全集 4 个函数，而 `Sparse` 只允许 `2^1 = 2` 个 ⇒ 4 > 2。 -/
theorem sparse_exists_fails_fullset :
    ¬ Sparse (fun n => (Finset.univ : Finset (Fn n))) := by
  intro h
  have h1 := h 1
  rw [univ_card_fn] at h1
  norm_num at h1

/-! ## C1.3 非空真：一个真满足稀疏前提的小实例 -/

/-- **`sparse_nonvacuous`**：`s = 1, δ = 1/2, G n = {constFalse n}` 满足
    `PRFExistsSparse`。
    * 稀疏：`{constFalse n}` 只有 1 个函数，`1 ≤ 2^n`。
    * 口径 C：单点族的优势就是 `prfAdvAt`；`s=1` 时所有函数都 `GoodAt 1 (1/2)`
      （变量电路优势 1/2、常值电路 0），故 `VersionC 1 (1/2) {constFalse n}`。 -/
theorem sparse_nonvacuous :
    PRFExistsSparse (fun _ => 1) (fun n => ({constFalse n} : Finset (Fn n))) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · intro n
    rw [Finset.card_singleton]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  · intro n D hD
    exact versionA_to_versionC (goodAt_half_one (n := n) (constFalse n)) D hD

/-- 存在版非空真。 -/
theorem prf_sparse_nonvacuous : prf_sparse (fun _ => 1) (1 / 2) :=
  ⟨_, sparse_nonvacuous⟩

/-- **边界是锐的**：`s = 1` 时单点族在任意 `δ < 1/2` 都**不**满足稀疏前提
    （`var` 电路在单点上优势恒 1/2）。所以 δ=1/2 是非空真的**边界**，不是随便能降。 -/
theorem sparse_singleton_needs_half {δ : ℚ} (hδ : δ < 1 / 2) :
    ¬ PRFExistsSparse (fun _ => 1) (fun n => ({constFalse n} : Finset (Fn n))) δ := by
  intro h
  have hC : VersionC (n := 1) 1 δ ({constFalse 1} : Finset (Fn 1)) := h.2 1
  exact goodAt_false_of_lt_half (n := 1) hδ (constFalse 1)
    ((versionC_singleton_iff (constFalse 1)).mp hC)

/-! ## C1.4 骨架在稀疏前提下仍然成立 -/

/-- **`barrier_sparse`**：把 `barrier_minimal_gap` 的唯一假设从 `PRFExists`
    换成更强的 `PRFExistsSparse`，屏障骨架仍推出 `False`。
    ⇒ 骨架**不依赖**「全集族」那个退化口径；稀疏化不会拆掉它。 -/
theorem barrier_sparse (s : ℕ → ℕ) {G : ∀ n, Finset (Fn n)} {δ ε : ℚ}
    (hPRF : PRFExistsSparse s G δ) (hδε : δ < ε) (n : ℕ) {P : Property n}
    (hL : Large P ε) (hOut : OutsideFamily P (G n))
    (hCirc : DecidedByCircuitSize (s n) P) : False :=
  barrier_minimal_gap s (sparse_implies_prf hPRF) hδε n hL hOut hCirc

/-- 同理的「没有免费午餐」稀疏版。 -/
theorem no_free_lunch_sparse (s : ℕ → ℕ) {G : ∀ n, Finset (Fn n)} {δ ε : ℚ}
    (hδε : δ < ε) (n : ℕ) {P : Property n}
    (hL : Large P ε) (hOut : OutsideFamily P (G n))
    (hCirc : DecidedByCircuitSize (s n) P) : ¬ PRFExistsSparse s G δ := fun hPRF =>
  barrier_sparse s hPRF hδε n hL hOut hCirc

/-! ## C1.5 缺口：加稀疏后到底变了什么 -/

/-- **`gap_after_sparse`**：三句话说清当前缺口。
    1. 全集族（`C ⇏ A` 的退化见证）不稀疏 ⇒ 那条路被排除。
    2. δ < 1/2 时单点族也不稀疏可用（`s=1`）⇒ 非空真只在边界 δ=1/2。
    3. 但非空真已达（δ=1/2）⇒ 前提不是空真。
    **缺口本身没动**：`PRFExistsSparse` 在小 δ / 增长 `s` 上是否成立，就是原来的
    「真 PRF 存在」难题；`Sparse` 只是规模代理，不表达可计算性。 -/
theorem gap_after_sparse :
    (¬ Sparse (fun n => (Finset.univ : Finset (Fn n)))) ∧
    (∀ δ : ℚ, δ < 1 / 2 →
      ¬ PRFExistsSparse (fun _ => 1) (fun n => ({constFalse n} : Finset (Fn n))) δ) ∧
    PRFExistsSparse (fun _ => 1) (fun n => ({constFalse n} : Finset (Fn n))) (1 / 2) :=
  ⟨sparse_exists_fails_fullset, fun _ hδ => sparse_singleton_needs_half hδ,
   sparse_nonvacuous⟩

/-- **具体数字**：`n=1` 时全集有 4 个函数，而稀疏界 `2^1 = 2` ⇒ `4 ≠ 2`，
    退化族被排除在这条硬数字上。 -/
theorem sparse_bound_numbers :
    (Finset.univ : Finset (Fn 1)).card = 4 ∧ (2 : ℕ) ^ 1 = 2 := by
  refine ⟨?_, by norm_num⟩
  rw [univ_card_fn]
  norm_num

-- 编译期实际打印：全集 n=1 的基数（期望 4，稀疏界是 2）
#eval (Finset.univ : Finset (Fn 1)).card

/-- 「退化见证」的真值对照（数字版）：`n=2` 上全集族在 δ=1/4 满足 C，但它不稀疏。
    即 `C ⇏ A` 的机检见证**不在**本卡的稀疏类里。 -/
theorem sparse_blocks_trivial_witness :
    VersionC (n := 2) 1 (1 / 4) (Finset.univ : Finset (Fn 2)) ∧
    ¬ Sparse (fun n => (Finset.univ : Finset (Fn n))) :=
  ⟨versionC_univ (n := 2) 1 (by norm_num), sparse_exists_fails_fullset⟩

end
end PvsNP.Advantage
