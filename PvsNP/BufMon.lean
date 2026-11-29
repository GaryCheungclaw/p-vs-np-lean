/-
# L24 · 监视机 `BufMon`：把「往查询缓冲里写了几位」记在带上

（出口规格见 `NOTES_L24_BUFMON.md`）

## 问题

L20（`PSPACEWithB.lean`）的新口径要求 `cfg.space + cfg.buf.length ≤ S`；
旧口径 `OAcceptsInSpace`（`OracleInline.lean`）只卡 `cfg.space ≤ S`。
差的正好是「查询串也记账」。L20 NOTES §5 说：要一台**监视机** ——
把「往 `buf` 写了几位」记在带上，超界就进拒绝死循环。

## 本文件交付什么（诚实清单）

| 条目 | 内容 | 状态 |
|---|---|---|
| §1 `MonCfg` / `monStep` / `monRun` | 监视机配置 = 被监视机 `OCfg` + 计数器 `cnt` + 溢出旗 `ovf` | ✅ 定义 |
| §1 字母表方案 | 计数器按 **unary 刻度**（`cnt` 格）记账（二进制只要 `O(log)` 格，见 NOTES §2） | ✅ 说明 |
| §2 `monStep_spec` | 未溢出时单步 = `ostep`，且 `cnt` = `buf.length` | ✅ 无条件 |
| §3 `mon_run` | 被监视机 `t` 步 ↔ 监视机**恰好** `t` 步（常数 `C = 1`）；溢出后冻结 | ✅（在「不溢出」下） |
| §3 `mon_space` | 监视机账 `space + buf.length + cnt ≤ 2S`；`2S ≤ n^e + e`（`e` 显式） | ✅（在「被监视机全程 ≤ S」下） |
| §4 `monLang_eq` | **只要接受的那次运行不超预算**，监视机的语言 = 原语言 | ✅ 条件版 |
| §5 `PSPACEWithBdd` | 「带预算的旧口径」**= `PSPACEWithB`**（无条件），且 `⊆ PSPACEWith` | ✅ 无条件 |
| §5 `mem_spaceWithB_of_bufBudget` | 单机级：`BufBudgetRun` + 旧口径接受 ⟹ `∈ PSPACEWithB A` | ✅（机器参数显式） |
| §6 **`PSPACEWith A ⊆ PSPACEWithB A`（无条件）** | ❌ **没证；按本模型很可能为假**（§6 见证 + NOTES §4） | ❌ |
| §6 `mon_rejects_accepted_witness` | 溢出闸门**会**改变语言（具体机器 + 具体输入，机检） | ✅ 无条件 |
| §6 `not_bufBudgetRun_spamOTM` | `BufBudgetRun` 前提**不自动成立**（由 L19b 的 `hQ` 见证转来） | ✅ 无条件 |

零 sorry / 零假定理；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
本文件不改任何已存在的 `.lean`。
-/
import PvsNP.PSPACEWithB
import PvsNP.Growth

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PvsNP

open Polynomial

/-! ## §1 监视机的配置、单步、多步

**字母表方案**（写在前面，免得含糊）：

* 监视机的带子**就是**被监视机的带子（不做任何编码）：`inner : OCfg (Fin k) (Fin m)`。
* 计数器 `cnt` 记「自上次 `ask` 以来往 `buf` 写了几位」。物理实现有二：
  - **unary 刻度**：`cnt` 格额外刻度（本文件的记账口径 `space + cnt`）；
  - **二进制**：只需 `⌈log₂(cnt+1)⌉ ≤ cnt` 格（**永不比 unary 贵**，见 NOTES §2）。
* `ovf : Bool`：溢出旗。一旦为 `true`，`monStep` 把它当吸收态，且 `monAcc` 永不成立
  —— 这就是规格里的「拒绝死循环」。
-/

/-- 监视机配置：被监视机格局 + 已写位数 + 溢出旗。 -/
structure MonCfg (k m : ℕ) where
  /-- 被监视机（含查询缓冲）的格局。 -/
  inner : OCfg (Fin k) (Fin m)
  /-- 自上次 `ask` 起往 `buf` 写入的位数。 -/
  cnt : ℕ
  /-- 溢出旗：`true` = 已超预算，进拒绝吸收态。 -/
  ovf : Bool

/-- 单步会往 `buf` 写几位（`0` 或 `1`，由 `wr` 的 `Option` 决定）。 -/
def wrBits {k m : ℕ} (M : OTM (Fin k) (Fin m)) (c : OCfg (Fin k) (Fin m)) : ℕ :=
  (M.wr c.cfg.state c.cfg.head).toList.length

/-- **监视机单步**：四个闸门依次是「已溢出 / 已停机 / 到 `ask` / 写超预算」。

* 已溢出 → 不动（吸收态）；
* 已停机 → 不动（与 `ostep` 一致）；
* `ask` → 照 `ostep` 清空 `buf`，计数器**清零**；
* 其余（plain）：计数 `+wrBits`；若超过 `S` → 置 `ovf`（**不写**，冻结），否则照 `plain`。 -/
def monStep {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool) (S : ℕ)
    (σ : MonCfg k m) : MonCfg k m :=
  if σ.ovf = true then σ
  else if M.toTM.halted σ.inner.cfg then σ
  else if σ.inner.cfg.state = M.ask then ⟨M.answer σ.inner (A σ.inner.buf), 0, false⟩
  else if S < σ.cnt + wrBits M σ.inner then ⟨σ.inner, σ.cnt, true⟩
  else ⟨M.plain σ.inner, σ.cnt + wrBits M σ.inner, false⟩

/-- 监视机从输入 `x` 起步：计数器 0、未溢出。 -/
def monInit {k m : ℕ} (M : OTM (Fin k) (Fin m)) (x : List Bool) : MonCfg k m :=
  ⟨M.oinit x, 0, false⟩

/-- 监视机跑 `n` 步。 -/
def monRun {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool) (S : ℕ) :
    ℕ → MonCfg k m → MonCfg k m
  | 0, σ => σ
  | n + 1, σ => monRun M A S n (monStep M A S σ)

/-- `0` 步 = 原格局（定义方程）。 -/
@[simp] theorem monRun_zero {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (S : ℕ) (σ : MonCfg k m) : monRun M A S 0 σ = σ := rfl

/-- `1` 步 = 单步（定义方程）。 -/
@[simp] theorem monRun_one {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (S : ℕ) (σ : MonCfg k m) : monRun M A S 1 σ = monStep M A S σ := rfl

/-- 递推方向（定义方程）：`s+1` 步 = 先走一步再走 `s` 步。 -/
@[simp] theorem monRun_succ' {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (S : ℕ) (s : ℕ) (σ : MonCfg k m) :
    monRun M A S (s + 1) σ = monRun M A S s (monStep M A S σ) := rfl

/-- 监视机「接受」：**没溢出**且被监视机状态是 `accept`（溢出永不接受）。 -/
def monAcc {k m : ℕ} (M : OTM (Fin k) (Fin m)) (σ : MonCfg k m) : Prop :=
  σ.ovf = false ∧ σ.inner.cfg.state = M.accept

/-- 监视机（预算 `S`、步数 `T`）判定的语言。 -/
def monLang {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (S T : List Bool → ℕ) : Language :=
  {x | monAcc M (monRun M A (S x) (T x) (monInit M x))}

/-! ## §2 单步规格 -/

/-- `wrBits ≤ 1`。 -/
theorem wrBits_le_one {k m : ℕ} (M : OTM (Fin k) (Fin m)) (c : OCfg (Fin k) (Fin m)) :
    wrBits M c ≤ 1 := by
  unfold wrBits
  cases M.wr c.cfg.state c.cfg.head <;> simp

/-- `plain` 之后缓冲长度 = 之前 + 写入位数。 -/
theorem plain_buf_length {k m : ℕ} (M : OTM (Fin k) (Fin m)) (c : OCfg (Fin k) (Fin m)) :
    (M.plain c).buf.length = c.buf.length + wrBits M c := by
  simp [OTM.plain, wrBits, List.length_append]

/-- 溢出旗**单调**：一旦 `true`，再走一步还是 `true`。 -/
theorem monStep_over_true {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (S : ℕ) {σ : MonCfg k m} (h : σ.ovf = true) : (monStep M A S σ).ovf = true := by
  unfold monStep
  rw [if_pos h]
  exact h

/-- **溢出判据**（`σ` 未溢出时）：监视机进入溢出态 ⟺
「不停机 ∧ 状态不是 `ask` ∧ 计数 + 本次写入位数 > 预算」。 -/
theorem monStep_over_iff {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (S : ℕ) {σ : MonCfg k m} (h : σ.ovf = false) :
    (monStep M A S σ).ovf = true ↔
      (¬ M.toTM.halted σ.inner.cfg ∧ σ.inner.cfg.state ≠ M.ask
        ∧ S < σ.cnt + wrBits M σ.inner) := by
  unfold monStep
  rw [if_neg (by simp [h])]
  by_cases hh : M.toTM.halted σ.inner.cfg
  · rw [if_pos hh]; simp [hh, h]
  · rw [if_neg hh]
    by_cases ha : σ.inner.cfg.state = M.ask
    · rw [if_pos ha]; simp [ha, h]
    · rw [if_neg ha]
      by_cases hb : S < σ.cnt + wrBits M σ.inner
      · rw [if_pos hb]; simp [hh, ha, hb]
      · rw [if_neg hb]; simp [hh, ha, hb]

/-- **单步规格**（核心）：若 `σ` 未溢出、计数与缓冲长度对齐，且走一步后仍未溢出，
则 ① 内层格局 = `ostep`，② 计数 = 新缓冲长度。 -/
theorem monStep_spec {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool) (S : ℕ)
    {σ : MonCfg k m} (h : σ.ovf = false) (hcnt : σ.cnt = σ.inner.buf.length)
    (h2 : (monStep M A S σ).ovf = false) :
    (monStep M A S σ).inner = M.ostep A σ.inner ∧
      (monStep M A S σ).cnt = (M.ostep A σ.inner).buf.length := by
  unfold monStep at h2 ⊢
  rw [if_neg (by simp [h])] at h2 ⊢
  by_cases hh : M.toTM.halted σ.inner.cfg
  · rw [if_pos hh] at h2 ⊢
    have hostep : M.ostep A σ.inner = σ.inner := by
      unfold OTM.ostep; rw [if_pos hh]
    exact ⟨by simp [hostep], by rw [hostep]; exact hcnt⟩
  · rw [if_neg hh] at h2 ⊢
    by_cases ha : σ.inner.cfg.state = M.ask
    · rw [if_pos ha] at h2 ⊢
      have hostep : M.ostep A σ.inner = M.answer σ.inner (A σ.inner.buf) := by
        unfold OTM.ostep; rw [if_neg hh, if_pos ha]
      exact ⟨by simp [hostep], by simp [hostep, OTM.answer]⟩
    · rw [if_neg ha] at h2 ⊢
      by_cases hb : S < σ.cnt + wrBits M σ.inner
      · rw [if_pos hb] at h2
        exact absurd h2 (by simp)
      · rw [if_neg hb] at h2 ⊢
        have hostep : M.ostep A σ.inner = M.plain σ.inner := by
          unfold OTM.ostep; rw [if_neg hh, if_neg ha]
        refine ⟨by simp [hostep], ?_⟩
        rw [hostep, plain_buf_length, hcnt]

/-! ## §3 `mon_run`：步数与空间 -/

/-- `monRun (s+1) = monStep ∘ monRun s`（首步与余下交换）。 -/
theorem monRun_succ {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool) (S : ℕ) :
    ∀ (s : ℕ) (σ : MonCfg k m),
      monRun M A S (s + 1) σ = monStep M A S (monRun M A S s σ)
  | 0, σ => rfl
  | s + 1, σ => monRun_succ M A S s (monStep M A S σ)

/-- `orun` 的同一条交换律（首步移到末尾）。 -/
theorem orun_succ_comm {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool) :
    ∀ (s : ℕ) (c : OCfg (Fin k) (Fin m)),
      M.orun A (s + 1) c = M.ostep A (M.orun A s c)
  | 0, c => rfl
  | s + 1, c => by
      show M.orun A (s + 1) (M.ostep A c) = M.ostep A (M.orun A (s + 1) c)
      rw [orun_succ_comm (s := s) (c := M.ostep A c)]
      rfl

/-- 溢出旗沿轨迹单调：`t` 步溢出 ⟹ 任意更晚都溢出。 -/
theorem monRun_over_persist {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (S : ℕ) (σ : MonCfg k m) (t : ℕ) :
    ∀ j : ℕ, (monRun M A S t σ).ovf = true → (monRun M A S (t + j) σ).ovf = true
  | 0, h => by simpa using h
  | j + 1, h => by
      have h1 : t + (j + 1) = (t + j) + 1 := by omega
      rw [h1, monRun_succ M A S (t + j) σ]
      exact monStep_over_true M A S (monRun_over_persist M A S σ t j h)

/-- **不溢出下轨迹一致**：`monRun` 的内层就是 `orun`，且计数 = 缓冲长度。 -/
theorem monRun_inv {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool) (S : ℕ)
    (σ : MonCfg k m) (hcnt : σ.cnt = σ.inner.buf.length) :
    ∀ (t : ℕ), (∀ s ≤ t, (monRun M A S s σ).ovf = false) →
      (monRun M A S t σ).inner = M.orun A t σ.inner ∧
        (monRun M A S t σ).cnt = (M.orun A t σ.inner).buf.length
  | 0, _ => ⟨rfl, hcnt⟩
  | t + 1, hov => by
      have h0 : σ.ovf = false := hov 0 (by omega)
      have h1 : (monStep M A S σ).ovf = false := by
        have h2 := hov 1 (by omega)
        simpa using h2
      obtain ⟨hin, hcnt'⟩ := monStep_spec M A S h0 hcnt h1
      have hcnt'' : (monStep M A S σ).cnt = (monStep M A S σ).inner.buf.length := by
        rw [hin, hcnt']
      have hov' : ∀ s ≤ t, (monRun M A S s (monStep M A S σ)).ovf = false := by
        intro s hs
        have h2 := hov (s + 1) (by omega)
        simpa using h2
      obtain ⟨hin2, hcnt2⟩ := monRun_inv M A S (monStep M A S σ) hcnt'' t hov'
      refine ⟨?_, ?_⟩
      · show (monRun M A S t (monStep M A S σ)).inner = M.orun A (t + 1) σ.inner
        rw [hin2, hin]
        rfl
      · show (monRun M A S t (monStep M A S σ)).cnt = (M.orun A (t + 1) σ.inner).buf.length
        rw [hcnt2, hin]
        rfl

/-- **预算 ⇒ 不溢出**：若被监视机在输入 `x` 上全程 `space + buf ≤ S`，监视机永不溢出。 -/
theorem monRun_noOver {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (S T : ℕ) (x : List Bool)
    (hbud : ∀ t ≤ T, (M.orun A t (M.oinit x)).cfg.space
      + (M.orun A t (M.oinit x)).buf.length ≤ S) :
    ∀ s ≤ T, (monRun M A S s (monInit M x)).ovf = false := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hsT
    match s with
    | 0 => rfl
    | k + 1 =>
        have hk : k ≤ T := by omega
        have hsm : ∀ s' ≤ k, (monRun M A S s' (monInit M x)).ovf = false :=
          fun s' h' => ih s' (by omega) (by omega)
        have hov : (monRun M A S k (monInit M x)).ovf = false := hsm k le_rfl
        by_contra hnot
        have htrue : (monRun M A S (k + 1) (monInit M x)).ovf = true := by
          cases h : (monRun M A S (k + 1) (monInit M x)).ovf
          · exact absurd h hnot
          · rfl
        rw [monRun_succ M A S k (monInit M x)] at htrue
        obtain ⟨h1, h2, h3⟩ := (monStep_over_iff M A S hov).1 htrue
        obtain ⟨hin, hcnt⟩ := monRun_inv M A S (monInit M x) rfl k hsm
        have hbase : (monInit M x).inner = M.oinit x := rfl
        rw [hbase] at hin hcnt
        rw [hin] at h1 h2 h3
        rw [hcnt] at h3
        have hstep : M.ostep A (M.orun A k (M.oinit x)) = M.plain (M.orun A k (M.oinit x)) := by
          unfold OTM.ostep; rw [if_neg h1, if_neg h2]
        have hlen : (M.orun A k (M.oinit x)).buf.length
              + wrBits M (M.orun A k (M.oinit x))
            = (M.ostep A (M.orun A k (M.oinit x))).buf.length := by
          rw [hstep, plain_buf_length]
        have hS := hbud (k + 1) hsT
        rw [orun_succ_comm M A k (M.oinit x)] at hS
        omega

/-- **`mon_run`（条目 3）**：不溢出时，监视机 `t` 步 = 被监视机 `t` 步，
**常数 `C = 1`**（一步对一步）。 -/
theorem mon_run {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (S T : ℕ) (x : List Bool)
    (hbud : ∀ t ≤ T, (M.orun A t (M.oinit x)).cfg.space
      + (M.orun A t (M.oinit x)).buf.length ≤ S) :
    ∀ t ≤ T, (monRun M A S t (monInit M x)).inner = M.orun A t (M.oinit x) := by
  intro t ht
  exact (monRun_inv M A S (monInit M x) rfl t
    (fun s hs => monRun_noOver M A S T x hbud s (le_trans hs ht))).1

/-- **`mon_space`（条目 4，记账版）**：全程 `space + buf ≤ S` 时，监视机的
「带格 + 缓冲 + 计数器刻度」≤ `2S`（unary 刻度口径；二进制更省，见 NOTES §2）。 -/
theorem mon_space {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (S T : ℕ) (x : List Bool)
    (hbud : ∀ t ≤ T, (M.orun A t (M.oinit x)).cfg.space
      + (M.orun A t (M.oinit x)).buf.length ≤ S) :
    ∀ t ≤ T, (monRun M A S t (monInit M x)).inner.cfg.space
        + (monRun M A S t (monInit M x)).inner.buf.length
        + (monRun M A S t (monInit M x)).cnt ≤ 2 * S := by
  intro t ht
  obtain ⟨hin, hcnt⟩ := monRun_inv M A S (monInit M x) rfl t
    (fun s hs => monRun_noOver M A S T x hbud s (le_trans hs ht))
  have hbase : (monInit M x).inner = M.oinit x := rfl
  rw [hbase] at hin hcnt
  have hb := hbud t ht
  rw [hin, hcnt]
  omega

/-- 把 `2(n^d + d)` 收成单一指数：`∃ e, ∀ n, 2(n^d+d) ≤ n^e + e`。 -/
theorem mon_space_poly (d : ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, 2 * (n ^ d + d) ≤ n ^ e + e := by
  obtain ⟨e, he⟩ := Growth.exists_pow_add_bound (C 2 * ((X : ℕ[X]) ^ d + C d))
  refine ⟨e, fun n => ?_⟩
  have hq : (C 2 * ((X : ℕ[X]) ^ d + C d)).eval n = 2 * (n ^ d + d) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
  have h := he n
  rw [hq] at h
  exact h

/-- **`mon_space`（条目 4，多项式版）**：给定预算 `|x|^d + d`，只要被监视机全程
`space + buf ≤ |x|^d + d`，监视机全程 ≤ `|x|^e + e`（`e` 显式存在）。 -/
theorem mon_space_budget {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (x : List Bool) (d T : ℕ)
    (hbud : ∀ t ≤ T, (M.orun A t (M.oinit x)).cfg.space
        + (M.orun A t (M.oinit x)).buf.length ≤ x.length ^ d + d) :
    ∃ e : ℕ, ∀ t ≤ T, (monRun M A (x.length ^ d + d) t (monInit M x)).inner.cfg.space
        + (monRun M A (x.length ^ d + d) t (monInit M x)).inner.buf.length
        + (monRun M A (x.length ^ d + d) t (monInit M x)).cnt ≤ x.length ^ e + e := by
  obtain ⟨e, he⟩ := mon_space_poly d
  refine ⟨e, fun t ht => ?_⟩
  have h1 : (monRun M A (x.length ^ d + d) t (monInit M x)).inner.cfg.space
      + (monRun M A (x.length ^ d + d) t (monInit M x)).inner.buf.length
      + (monRun M A (x.length ^ d + d) t (monInit M x)).cnt
      ≤ 2 * (x.length ^ d + d) :=
    mon_space M A (x.length ^ d + d) T x hbud t ht
  have h2 : 2 * (x.length ^ d + d) ≤ x.length ^ e + e := he x.length
  omega

/-! ## §4 监视机判定的语言

**这是监视机能做到的最好**：只要「接受的那次运行」没顶穿预算，语言不变。 -/

/-- **`monLang_eq`（条目 5 的可证形式）**：若对 `x ∈ L` 的接受运行全程
`space + buf ≤ S x`，则监视机判定的语言**恰好**是 `L`。

（`x ∉ L` 方向不需要预算：溢出只导致拒绝，本来就对。） -/
theorem monLang_eq {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (S T : List Bool → ℕ) (L : Language)
    (hL : ∀ x : List Bool, x ∈ L ↔
      (M.orun A (T x) (M.oinit x)).cfg.state = M.accept)
    (hbud : ∀ x : List Bool, x ∈ L → ∀ t ≤ T x,
      (M.orun A t (M.oinit x)).cfg.space + (M.orun A t (M.oinit x)).buf.length ≤ S x) :
    monLang M A S T = L := by
  ext x
  simp only [monLang, monAcc, Set.mem_setOf_eq]
  constructor
  · -- 监视机接受 ⟹ 被监视机接受（无需预算：溢出旗不会从 false 变回 false）
    rintro ⟨hovT, haccT⟩
    have hnoOver : ∀ s ≤ T x,
        (monRun M A (S x) s (monInit M x)).ovf = false := by
      intro s hs
      by_contra hc
      have htrue : (monRun M A (S x) s (monInit M x)).ovf = true := by
        cases h : (monRun M A (S x) s (monInit M x)).ovf
        · exact absurd h hc
        · rfl
      have hpers := monRun_over_persist M A (S x) (monInit M x) s (T x - s) htrue
      rw [Nat.add_sub_of_le hs] at hpers
      rw [hpers] at hovT
      exact absurd hovT (by simp)
    obtain ⟨hin, -⟩ := monRun_inv M A (S x) (monInit M x) rfl (T x) hnoOver
    have hbase : (monInit M x).inner = M.oinit x := rfl
    rw [hbase] at hin
    exact (hL x).mpr (by rw [← hin]; exact haccT)
  · -- 被监视机接受 + 预算 ⟹ 监视机接受
    intro hx
    have hnoOver := monRun_noOver M A (S x) (T x) x (hbud x hx)
    obtain ⟨hin, -⟩ := monRun_inv M A (S x) (monInit M x) rfl (T x)
      (fun s hs => hnoOver s hs)
    have hbase : (monInit M x).inner = M.oinit x := rfl
    rw [hbase] at hin
    refine ⟨hnoOver (T x) le_rfl, ?_⟩
    rw [hin]
    exact (hL x).mp hx

/-! ## §5 桥接类：`PSPACEWithBdd`（= `PSPACEWithB`，无条件）

监视机能给的就是这条：**「旧口径 + 被监视机带预算」**。把它收成一个类，证明它
**就是** `PSPACEWithB`（两条包含都无条件），并且它无条件落在 `PSPACEWith` 里。
缺的那一条（`PSPACEWith ⊆ PSPACEWithBdd`）见 §6。 -/

/-- **带预算的旧口径**：`PSPACEWith` 的定义体 + `BufBudgetRun` 的全程记账。 -/
def PSPACEWithBdd (A : List Bool → Bool) : Set Language :=
  {L | ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ),
    BufBudgetRun M A d ∧
      ∀ x : List Bool, x ∈ L ↔
        OAcceptsInSpace M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))}

/-- `PSPACEWithBdd A ⊆ PSPACEWithB A`（无条件）：预算把 `space ≤ S` 补齐。 -/
theorem bdd_subset_spaceWithB (A : List Bool → Bool) :
    PSPACEWithBdd A ⊆ PSPACEWithB A := by
  rintro L ⟨k, m, M, d, hB, hL⟩
  refine ⟨k, m, M, d, hB, fun x => ?_⟩
  constructor
  · intro hx
    exact ((hL x).mp hx).1
  · intro hacc
    exact (hL x).mpr ⟨hacc, fun t ht => le_trans (Nat.le_add_right _ _) (hB x t ht)⟩

/-- `PSPACEWithB A ⊆ PSPACEWithBdd A`（无条件）：新口径的接受本身就是旧口径接受。 -/
theorem spaceWithB_subset_bdd (A : List Bool → Bool) :
    PSPACEWithB A ⊆ PSPACEWithBdd A := by
  rintro L ⟨k, m, M, d, hB, hL⟩
  refine ⟨k, m, M, d, hB, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨(hL x).mp hx, fun t ht => le_trans (Nat.le_add_right _ _) (hB x t ht)⟩
  · rintro ⟨hacc, -⟩
    exact (hL x).mpr hacc

/-- **`PSPACEWithBdd A = PSPACEWithB A`**（无条件，两条包含都机检）。 -/
theorem bdd_eq_spaceWithB (A : List Bool → Bool) :
    PSPACEWithBdd A = PSPACEWithB A :=
  Set.Subset.antisymm (bdd_subset_spaceWithB A) (spaceWithB_subset_bdd A)

/-- `PSPACEWithBdd A ⊆ PSPACEWith A`（无条件，经 L20 的 `subsetB_subset`）。 -/
theorem bdd_subset_spaceWith (A : List Bool → Bool) :
    PSPACEWithBdd A ⊆ PSPACEWith A :=
  fun _ h => subsetB_subset A (bdd_subset_spaceWithB A h)

/-- **条目 5 的可证形式（单机级，机器参数显式）**：若见证机 `M` 全程
`space + buf ≤ |x|^d + d`（`BufBudgetRun`），则它旧口径判定的语言 ∈ `PSPACEWithB A`。
**没有任何别的假设**；`M` 与 `d` 是显式参数。 -/
theorem mem_spaceWithB_of_bufBudget {A : List Bool → Bool} {L : Language} {k m : ℕ}
    (M : OTM (Fin k) (Fin m)) (d : ℕ) (hB : BufBudgetRun M A d)
    (hL : ∀ x : List Bool, x ∈ L ↔
      OAcceptsInSpace M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))) :
    L ∈ PSPACEWithB A :=
  bdd_subset_spaceWithB A ⟨k, m, M, d, hB, hL⟩

/-! ## §6 为什么「无条件」那一条拿不到（机检的见证）

两条见证：

1. **闸门会改变语言**：`spamAcceptOTM`（L20 里那台「一步写一位就接受」的机器）
   在预算 `0` 下的监视机**拒绝** `[]`，而机器本身接受 `[]`。
   所以「监视机 + 任意预算」**不**是原语言 —— 无条件的桥接必须额外知道
   「接受运行不超预算」。
2. **`BufBudgetRun` 不自动成立**：L19b 的 `spamOTM`（空间恒 `|x|+1`、缓冲每步 +1）
   在步数预算 `configCount ≥ 2^S` 内就把缓冲顶穿 `S`。所以前提不能白送。 -/

/-- 具体见证：`spamAcceptOTM` 一步接受 `[]`，而它预算 `0` 的监视机**不接受** `[]`。 -/
theorem mon_rejects_accepted_witness :
    (spamAcceptOTM.orun (fun _ => false) 1 (spamAcceptOTM.oinit [])).cfg.state
        = spamAcceptOTM.accept
      ∧ ¬ monAcc spamAcceptOTM
          (monRun spamAcceptOTM (fun _ => false) 0 1 (monInit spamAcceptOTM [])) := by
  refine ⟨?_, ?_⟩
  · rw [spamAccept_orun_one (fun _ => false) (spamAcceptOTM.oinit []) rfl]
    rfl
  · rintro ⟨hov, -⟩
    have h0 : (monInit spamAcceptOTM ([] : List Bool) : MonCfg 2 2).ovf = false := rfl
    have hovt : (monRun spamAcceptOTM (fun _ => false) 0 1
        (monInit spamAcceptOTM ([] : List Bool))).ovf
        = (monStep spamAcceptOTM (fun _ => false) 0
          (monInit spamAcceptOTM ([] : List Bool))).ovf := rfl
    rw [hovt] at hov
    have hstep : (monStep spamAcceptOTM (fun _ => false) 0
        (monInit spamAcceptOTM ([] : List Bool))).ovf = true := by
      refine (monStep_over_iff spamAcceptOTM (fun _ => false) 0 h0).2 ⟨?_, ?_, ?_⟩
      · intro hh
        exact spamAccept_not_halted _ rfl hh
      · intro hcon
        exact fin2_zero_ne_one hcon
      · simp [monInit, wrBits, spamAcceptOTM]
    rw [hstep] at hov
    exact absurd hov (by simp)

/-- **`BufBudgetRun` 不自动成立**：`spamOTM` 对任何 `d` 都违反它
（由 L19b 的 `not_queryBoundedRun_spamOTM` 转来）。 -/
theorem not_bufBudgetRun_spamOTM (A : List Bool → Bool) (d : ℕ) :
    ¬ BufBudgetRun spamOTM A d := by
  intro h
  exact not_queryBoundedRun_spamOTM A d (queryBoundedRun_of_bufBudget h)

/-! ## §7 结论（诚实版）

* 条目 1–4（`MonCfg` / `monStep` / `mon_run` / `mon_space`）：✅ 全部机检。
* 条目 5：**可行的最强形式**是 `monLang_eq`（§4，需「接受运行不超预算」）
  与 `mem_spaceWithB_of_bufBudget` / `bdd_eq_spaceWithB`（§5，机器参数显式）。
* **无条件的 `PSPACEWith A ⊆ PSPACEWithB A`：没证，按本模型很可能为假。**
  理由（NOTES §4）：旧口径允许机器在空间 `n+1` 里问长度 `2^n` 的查询
  （`spamOTM`），新口径连**命名**这种查询都不行（`buf ≤ S`）；语言
  `{x | A(0^{2^{|x|}}) = true}` 因此是旧类里的候选反例。
  要真的分开需要「对每台带预算的机器 + 每个 `d` 的对抗论证」（对角化），
  不在本文件范围。§6 的两条见证说明：监视机这条路**必须**带预算前提，
  而预算前提**不**由定义白送。 -/

end PvsNP

#print axioms PvsNP.wrBits_le_one
#print axioms PvsNP.plain_buf_length
#print axioms PvsNP.monStep_over_true
#print axioms PvsNP.monStep_over_iff
#print axioms PvsNP.monStep_spec
#print axioms PvsNP.monRun_succ
#print axioms PvsNP.orun_succ_comm
#print axioms PvsNP.monRun_over_persist
#print axioms PvsNP.monRun_inv
#print axioms PvsNP.monRun_noOver
#print axioms PvsNP.mon_run
#print axioms PvsNP.mon_space
#print axioms PvsNP.mon_space_poly
#print axioms PvsNP.mon_space_budget
#print axioms PvsNP.monLang_eq
#print axioms PvsNP.bdd_subset_spaceWithB
#print axioms PvsNP.spaceWithB_subset_bdd
#print axioms PvsNP.bdd_eq_spaceWithB
#print axioms PvsNP.bdd_subset_spaceWith
#print axioms PvsNP.mem_spaceWithB_of_bufBudget
#print axioms PvsNP.mon_rejects_accepted_witness
#print axioms PvsNP.not_bufBudgetRun_spamOTM
