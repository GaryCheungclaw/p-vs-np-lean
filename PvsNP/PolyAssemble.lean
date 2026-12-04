import PvsNP.SpaceAccount
import PvsNP.PolyBound
import PvsNP.StepA
import PvsNP.StepOneStep
import PvsNP.ChainJoin
import PvsNP.StepBFree
import PvsNP.BranchMirror
import PvsNP.EnumLoop
import PvsNP.SeqLift

/-!
# 步数合成：从「每段是一个多项式」到「整趟是一个多项式」

T9 要填 `SpaceDecider`（`PvsNP/SpaceSim.lean`）的四个字段。`k` / `m` / `M` 是装配层的活；
本文件只管 `d` 那一条上界的**算术骨架**：把各段的步数公式统一成同一个口径、证明它们
在串联下封闭、最后接上 `SpaceAccount.space_account_poly` 给出单个指数。

## 口径（唯一的口径，避免另造一套）

```lean
def PolyStep (f : ℕ → ℕ) : Prop := ∃ C D : ℕ, ∀ n, f n ≤ C * (n + 1) ^ D
```

* 选 `(n+1)^D` 而不是 `n^D`：`n = 0` 时不掉底，合成时不用分情况；
* 这不是新的多项式理论 —— 它与仓库既有的 `ℕ[X]` 口径**等价**：
  `polyStep_iff_exists_poly`（`PolyStep f ↔ ∃ p : ℕ[X], ∀ n, f n ≤ p.eval n`），
  桥梁由 `Growth.eval_le_eval_one_mul_pow` 提供，因此 `SpaceAccount` 的
  `space_account_poly`（吃 `q p : ℕ[X]`）可以原样吃这里的结果。

## 三件交付

1. **合成**：`PolyStep` 对 `+`、`*`、有限和、复合封闭（`PolyStep.add` / `PolyStep.mul` /
   `PolyStep.finset_sum` / `PolyStep.comp`）；有限多段共用**同一个** `(C, D)`（`PolyStep.uniform`）；
   `seq` 层面的直接套用形 `seq_run_polyStep`（步数按 `k + 1 + n` 拼，交接 1 步）。
2. **逐段**：`StepA.stepAsteps`、`StepB.oneStepSteps`、`ChainJoin.phase12Steps`、
   `StepB.tail3steps`、`BranchMirror.tail3Lsteps`、`Carry.csteps`、`EnumLoop` 的轮数账，
   全部写成「参数的多项式」；参数含义与它和 `|x|` 的关系在 §2 抬头逐条写清楚，
   **没有证的关系不假设**（见 §2 末尾与 §3 的缺口清单）。
3. **T9 接口**：见 `PvsNP/PolyInterface.lean` 的 `exists_d_of_polyStep` / `spaceDecider_d_of_polyStep`——
   段步数多项式 + 单步空间多项式 ⇒ 存在单个 `d` 使 `acceptsInSpace M x (n^d + d)` 等于真跑结果；
   以及 `not_polyStep_two_pow`——枚举循环的 `2^m` **不是**多项式，这条负结果把缺口钉死。

判据：零 sorry / 零 admit，公理只有 propext / Classical.choice / Quot.sound。
-/

namespace PvsNP

open Polynomial

/-! ## 0. 口径 -/

/-- 步数函数有显式多项式上界 `C · (n+1)^D`。`C`、`D` 都是**一个数**（不随 `n` 变）。 -/
def PolyStep (f : ℕ → ℕ) : Prop := ∃ C D : ℕ, ∀ n, f n ≤ C * (n + 1) ^ D

namespace PolyStep

/-- 常数。 -/
theorem const (c : ℕ) : PolyStep (fun _ => c) := ⟨c, 0, by intro n; simp⟩

/-- `n` 本身。 -/
theorem id : PolyStep (fun n => n) := ⟨1, 1, by intro n; simp⟩

/-- `n + 1`。 -/
theorem succ : PolyStep (fun n => n + 1) := ⟨1, 1, by intro n; simp⟩

/-- 逐点上界封闭。 -/
theorem mono {f g : ℕ → ℕ} (h : PolyStep g) (hfg : ∀ n, f n ≤ g n) : PolyStep f := by
  obtain ⟨C, D, hCD⟩ := h
  exact ⟨C, D, fun n => le_trans (hfg n) (hCD n)⟩

/-- 加法封闭：指数取 `max`，系数相加。 -/
theorem add {f g : ℕ → ℕ} (hf : PolyStep f) (hg : PolyStep g) :
    PolyStep (fun n => f n + g n) := by
  obtain ⟨C₁, D₁, h₁⟩ := hf
  obtain ⟨C₂, D₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, max D₁ D₂, fun n => ?_⟩
  have hbase : 1 ≤ n + 1 := by omega
  have h1' : C₁ * (n + 1) ^ D₁ ≤ C₁ * (n + 1) ^ max D₁ D₂ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbase (le_max_left _ _))
  have h2' : C₂ * (n + 1) ^ D₂ ≤ C₂ * (n + 1) ^ max D₁ D₂ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbase (le_max_right _ _))
  calc f n + g n ≤ C₁ * (n + 1) ^ D₁ + C₂ * (n + 1) ^ D₂ := Nat.add_le_add (h₁ n) (h₂ n)
    _ ≤ C₁ * (n + 1) ^ max D₁ D₂ + C₂ * (n + 1) ^ max D₁ D₂ := Nat.add_le_add h1' h2'
    _ = (C₁ + C₂) * (n + 1) ^ max D₁ D₂ := by ring

/-- 乘法封闭：系数相乘，指数相加。 -/
theorem mul {f g : ℕ → ℕ} (hf : PolyStep f) (hg : PolyStep g) :
    PolyStep (fun n => f n * g n) := by
  obtain ⟨C₁, D₁, h₁⟩ := hf
  obtain ⟨C₂, D₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, D₁ + D₂, fun n => ?_⟩
  calc f n * g n ≤ (C₁ * (n + 1) ^ D₁) * (C₂ * (n + 1) ^ D₂) :=
        Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = (C₁ * C₂) * (n + 1) ^ (D₁ + D₂) := by rw [pow_add]; ring

/-- 复合封闭（外层多一项加一，保证内层值不越界）。 -/
theorem comp {f g : ℕ → ℕ} (hf : PolyStep f) (hg : PolyStep g) :
    PolyStep (fun n => f (g n)) := by
  obtain ⟨C₁, D₁, h₁⟩ := hf
  obtain ⟨C₂, D₂, h₂⟩ := hg
  refine ⟨C₁ * (C₂ + 1) ^ D₁, D₁ * D₂, fun n => ?_⟩
  have hgn : g n ≤ (C₂ + 1) * (n + 1) ^ D₂ := by
    have := h₂ n
    calc g n ≤ C₂ * (n + 1) ^ D₂ := this
      _ ≤ (C₂ + 1) * (n + 1) ^ D₂ := Nat.mul_le_mul_right _ (Nat.le_succ C₂)
  have hgn1 : g n + 1 ≤ (C₂ + 1) * (n + 1) ^ D₂ := by
    have hp : 0 < (n + 1) ^ D₂ := pow_pos (by omega : (0:ℕ) < n + 1) D₂
    have h2 := h₂ n
    calc g n + 1 ≤ C₂ * (n + 1) ^ D₂ + (n + 1) ^ D₂ := by omega
      _ = (C₂ + 1) * (n + 1) ^ D₂ := by ring
  calc f (g n) ≤ C₁ * (g n + 1) ^ D₁ := h₁ (g n)
    _ ≤ C₁ * (((C₂ + 1) * (n + 1) ^ D₂)) ^ D₁ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgn1 D₁)
    _ = C₁ * (C₂ + 1) ^ D₁ * (n + 1) ^ (D₁ * D₂) := by
          rw [Nat.mul_pow, ← pow_mul]; ring

/-- 有限和封闭（指数取各段指数之和，系数也取和）。 -/
theorem finset_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℕ)
    (h : ∀ i ∈ s, PolyStep (f i)) :
    PolyStep (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyStep.const 0
  | insert a s ha ih =>
    have h1 : PolyStep (fun n => f a n) := h a (Finset.mem_insert_self a s)
    have h2 : PolyStep (fun n => ∑ i ∈ s, f i n) :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 : PolyStep (fun n => f a n + ∑ i ∈ s, f i n) := PolyStep.add h1 h2
    simpa only [Finset.sum_insert ha] using h3

/-- **统一口径**：有限多段 ⇒ 存在**同一组** `(C, D)` 同时压住所有段。 -/
theorem uniform {ι : Type} (s : Finset ι) (f : ι → ℕ → ℕ)
    (h : ∀ i ∈ s, PolyStep (f i)) :
    ∃ C D : ℕ, ∀ i ∈ s, ∀ n, f i n ≤ C * (n + 1) ^ D := by
  classical
  have h' : ∀ i, ∃ C D : ℕ, i ∈ s → ∀ n, f i n ≤ C * (n + 1) ^ D := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨C, D, hCD⟩ := h i hi
      exact ⟨C, D, fun _ => hCD⟩
    · exact ⟨0, 0, fun hmem => absurd hmem hi⟩
  choose C D hCD using h'
  refine ⟨∑ i ∈ s, C i, ∑ i ∈ s, D i, fun i hi n => ?_⟩
  have hbase : 1 ≤ n + 1 := by omega
  have hDi : D i ≤ ∑ j ∈ s, D j :=
    Finset.single_le_sum (f := D) (fun j _ => Nat.zero_le _) hi
  have hCi : C i ≤ ∑ j ∈ s, C j :=
    Finset.single_le_sum (f := C) (fun j _ => Nat.zero_le _) hi
  calc f i n ≤ C i * (n + 1) ^ D i := hCD i hi n
    _ ≤ C i * (n + 1) ^ (∑ j ∈ s, D j) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbase hDi)
    _ ≤ (∑ j ∈ s, C j) * (n + 1) ^ (∑ j ∈ s, D j) := Nat.mul_le_mul_right _ hCi

end PolyStep

/-! ## 1. 与 `ℕ[X]` 口径等价（不另造一套） -/

/-- `PolyStep` ⇒ 有多项式 `p` 使 `f ≤ p.eval`（`SpaceAccount` 吃这个形状）。 -/
theorem polyStep_to_poly {f : ℕ → ℕ} (h : PolyStep f) :
    ∃ p : ℕ[X], ∀ n, f n ≤ p.eval n := by
  obtain ⟨C, D, hCD⟩ := h
  refine ⟨Polynomial.C C * (Polynomial.X + 1) ^ D, fun n => ?_⟩
  refine le_trans (hCD n) (le_of_eq ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]

/-- 有 `p` 使 `f ≤ p.eval` ⇒ `PolyStep`（用 `Growth` 的系数和估计）。 -/
theorem poly_to_polyStep {f : ℕ → ℕ} (h : ∃ p : ℕ[X], ∀ n, f n ≤ p.eval n) : PolyStep f := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.eval 1 + 1, p.natDegree + 1, fun n => ?_⟩
  have h1 : f n ≤ p.eval n := hp n
  have h2 : p.eval n ≤ (p.eval 1 + 1) * (n + 1) ^ (p.natDegree + 1) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hz : p.eval 0 = p.coeff 0 := Growth.eval_zero_eq_coeff p
      have hle : p.coeff 0 ≤ p.eval 1 := Growth.coeff_zero_le_eval_one p
      rw [hz]
      calc p.coeff 0 ≤ p.eval 1 := hle
        _ ≤ (p.eval 1 + 1) * 1 := by
              rw [Nat.mul_one]; omega
        _ = (p.eval 1 + 1) * (0 + 1) ^ (p.natDegree + 1) := by simp
    · have := Growth.eval_le_eval_one_mul_pow p (n := n) (by omega)
      have hmono : n ^ p.natDegree ≤ (n + 1) ^ (p.natDegree + 1) := by
        calc n ^ p.natDegree ≤ (n + 1) ^ p.natDegree :=
              Nat.pow_le_pow_left (by omega) _
          _ ≤ (n + 1) ^ (p.natDegree + 1) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      calc p.eval n ≤ p.eval 1 * n ^ p.natDegree := this
        _ ≤ (p.eval 1 + 1) * (n + 1) ^ (p.natDegree + 1) := by
              apply Nat.mul_le_mul
              · omega
              · exact hmono
  exact le_trans h1 h2

/-- 两种口径完全等价。 -/
theorem polyStep_iff_exists_poly (f : ℕ → ℕ) :
    PolyStep f ↔ ∃ p : ℕ[X], ∀ n, f n ≤ p.eval n :=
  ⟨polyStep_to_poly, poly_to_polyStep⟩

/-! ## 2. `seq` 层面的直接套用形 -/

/-- 三段 `run` 拼（纯 `run_add`，给「总步数 = 和」提供落点）。 -/
theorem run_add3 {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (a b c : ℕ) (c0 : Cfg Q Γ) :
    M.run (a + b + c) c0 = M.run c (M.run b (M.run a c0)) := by
  rw [Nat.add_assoc, TM.run_add, TM.run_add]

/-- **`seq` 步数合成（两段，直接套用）**：
若 `M` 在 `kf n` 步内跑到接受（沿途不停机）、`N` 再跑 `nf n` 步，
则复合机在 `kf n + 1 + nf n` 步内到达同一出口格局，且总步数是 `PolyStep`。

这是「每段是多项式 ⇒ 串联是多项式」在机器层的样子：结论的第一项就是可继续往上拼的
`PolyStep` 事实，第二项就是 `seq_run_append_cfg_free` 的 `run` 等式（步数完全显式）。 -/
theorem seq_run_polyStep {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ Γ) (N : TM Q₂ Γ) (hbl : M.blank = N.blank)
    (c0 : Cfg Q₁ Γ) (kf nf : ℕ → ℕ)
    (hk : PolyStep kf) (hn : PolyStep nf)
    (h1 : ∀ n j, j < kf n → ¬ M.halted (M.run j c0))
    (hacc : ∀ n, (M.run (kf n) c0).state = M.accept) :
    PolyStep (fun n => kf n + 1 + nf n) ∧
      ∀ n, (M.seq N).run (kf n + 1 + nf n)
          ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩ =
        ⟨Sum.inr (N.run (nf n) ⟨N.start, (M.run (kf n) c0).left, (M.run (kf n) c0).head,
            (M.run (kf n) c0).right⟩).state,
          (N.run (nf n) ⟨N.start, (M.run (kf n) c0).left, (M.run (kf n) c0).head,
            (M.run (kf n) c0).right⟩).left,
          (N.run (nf n) ⟨N.start, (M.run (kf n) c0).left, (M.run (kf n) c0).head,
            (M.run (kf n) c0).right⟩).head,
          (N.run (nf n) ⟨N.start, (M.run (kf n) c0).left, (M.run (kf n) c0).head,
            (M.run (kf n) c0).right⟩).right⟩ := by
  have hpoly : PolyStep (fun n => kf n + 1 + nf n) := by
    have h1' : PolyStep (fun n => (fun n => kf n) n + (fun n => 1 + nf n) n) :=
      PolyStep.add hk (PolyStep.add (PolyStep.const 1) hn)
    refine PolyStep.mono h1' (fun n => ?_)
    rw [Nat.add_assoc]
  refine ⟨hpoly, fun n => ?_⟩
  exact TM.seq_run_append_cfg_free M N hbl c0 (kf n) (nf n) (fun j hj => h1 n j hj) (hacc n)

/-- **`n` 段串联的总步数**（`ι` 段，每段 `kf i` 步，段间各 1 步交接）：
`∑ i, kf i n + card ι` 上界 `Σ(kf i + 1)`，仍是一个 `PolyStep`。 -/
theorem polyStep_seqChain {ι : Type} [Fintype ι] (kf : ι → ℕ → ℕ)
    (h : ∀ i, PolyStep (kf i)) :
    PolyStep (fun n => ∑ i, kf i n + Fintype.card ι) := by
  classical
  have hsum : PolyStep (fun n => ∑ i, kf i n) :=
    PolyStep.finset_sum Finset.univ kf (fun i _ => h i)
  have hc : PolyStep (fun _ : ℕ => Fintype.card ι) := PolyStep.const _
  exact PolyStep.add hsum hc

/-! ## 3. 负结果：`2^m` **不是**多项式 -/

/-- **`2^n` 不是 `PolyStep`**。枚举循环 `2^m` 次模拟的时间账因此**不可能**写成
`C · (输入长度)^D`；这不是疏忽，是事实（证明用 `PolyBound` 的
`exists_forall_mul_pow_lt_two_pow`：多项式最终被指数甩开）。 -/
theorem not_polyStep_two_pow : ¬ PolyStep (fun n => 2 ^ n) := by
  rintro ⟨C, D, hCD⟩
  -- 取 `N` 使 `4C · (n+1)^D < 2^(n+1)`，即 `2C · (n+1)^D < 2^n`
  obtain ⟨N, hN⟩ := exists_forall_mul_pow_lt_two_pow (4 * C) D
  set X : ℕ := C * (N + 1) ^ D with hX
  have hbig : 2 ^ N ≤ X := by rw [hX]; exact hCD N
  have hsmall : 4 * X < 2 ^ (N + 1) := by
    have := hN (N + 1) (by omega)
    calc 4 * X = 4 * C * (N + 1) ^ D := by rw [hX]; ring
      _ < 2 ^ (N + 1) := this
  have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ]; ring
  have hmono : 2 * 2 ^ N ≤ 2 * X := Nat.mul_le_mul_left _ hbig
  rw [hpow] at hsmall
  omega

end PvsNP

/-!
## §2 逐段化为多项式

### 规模记号（这一段是「口径」的一部分，必须说清楚）

下面每一条的规模都用**一个整数 `N`** 压住，`N` 的含义按各段说明；调用方负责证明
`N` 与输入长度 `|x|` 的关系。具体地：

| 记号 | 含义 | 与 `|x|` 的关系 |
|---|---|---|
| `W` | 模拟带的**格宽**（每个被编码的格局格用 `W` 个物理格） | **未证**；应由 codec/装配层给 `W ≤ |x|^c` |
| `\|A\|` | 已编码的**格数**（`A : List (ℕ × Bool)` 的长度） | **未证**；同上 |
| `m` | 候选证书长度（`m = q.eval |x|` 量级） | 由 `Growth.eval_le_pow_add`：`m ≤ |x|^D + D`（若 `q` 给定） |
| `k`（小写） | 枚举循环的**轮序号**（`< 2^m`） | **指数**：`2^m`，见 §3 的负结果 |
| `q` | 读写头在格内的偏移 | 由 `q + 2 ≤ W` 得 `q ≤ W` |
| `a` / `v` | 头格的左右填充长 | 由 `a + 2 = W`、`v + 2 ≤ W` 得 `≤ W` |
| `kk` / `pad2` / `npad` / `u` | 抄写段的源长 / 目标格宽 / 填充长 | 调用方按格宽给界 |

**关键点**：本节的定理全部只把「参数之间的代数关系」写成多项式，**没有**假设
`W`、`|A|` 与 `|x|` 的任何关系（那一层是 codec 的义务，这里如实留成缺口）。
每条的假设里都只有「谁压住谁」这种可直接由调用方提供的不等式。
-/

namespace PvsNP

/-! ### 2.0 通用升级：点态二次界 + 规模是 `PolyStep` ⇒ `PolyStep` -/

/-- 若 `f n ≤ C · (Nf n + 1)²` 且规模函数 `Nf` 本身是 `PolyStep`，则 `f` 是 `PolyStep`。
这是「逐段代数界 ⇒ 多项式口径」的**唯一**入口，避免为每段重复证明。 -/
theorem polyStep_of_le_quad {f Nf : ℕ → ℕ} (C : ℕ) (hN : PolyStep Nf)
    (h : ∀ n, f n ≤ C * (Nf n + 1) * (Nf n + 1)) : PolyStep f := by
  have hs : PolyStep (fun n => Nf n + 1) := PolyStep.add hN (PolyStep.const 1)
  have h2 : PolyStep (fun n => (Nf n + 1) * (Nf n + 1)) := PolyStep.mul hs hs
  have h3 : PolyStep (fun n => C * ((Nf n + 1) * (Nf n + 1))) :=
    PolyStep.mul (PolyStep.const C) h2
  refine PolyStep.mono h3 (fun n => ?_)
  calc f n ≤ C * (Nf n + 1) * (Nf n + 1) := h n
    _ = C * ((Nf n + 1) * (Nf n + 1)) := by ring

/-! ### 2.1 `Carry.csteps`（抄一段的步数，对目标格宽**二次**） -/

/-- 通用双参数界：`kk` 段、目标格宽 `pad`，`kk ≤ N`、`pad ≤ M`。 -/
theorem csteps_le (kk pad N M : ℕ) (hk : kk ≤ N) (hp : pad ≤ M) :
    Carry.csteps kk pad ≤ (N + 1) * (2 * M + 8) + (M + 2 * N + 8) := by
  unfold Carry.csteps
  have h1 : (kk + 1) * (2 * pad + 8) ≤ (N + 1) * (2 * M + 8) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- `pad ≤ N` 时是 `6(N+1)²` 量级。 -/
theorem csteps_le_quad (kk pad N : ℕ) (hk : kk ≤ N) (hp : pad ≤ N) (hN : 3 ≤ N) :
    Carry.csteps kk pad ≤ 6 * (N + 1) * (N + 1) := by
  have h := csteps_le kk pad N N hk hp
  nlinarith

/-- `pad ≤ 2N`（如 `v + npad`）时是 `10(N+1)²` 量级。 -/
theorem csteps_le_quad' (kk pad N : ℕ) (hk : kk ≤ N) (hp : pad ≤ 2 * N) (hN : 3 ≤ N) :
    Carry.csteps kk pad ≤ 10 * (N + 1) * (N + 1) := by
  have h := csteps_le kk pad N (2 * N) hk hp
  nlinarith

/-! ### 2.2 `StepA.stepAsteps`（阶段 1–6，对 `W`、`|A|` 二次） -/

/-- `stepAsteps` 的二次界。假设即 `stepA_run_aux` 的那四条几何约束，加「`N` 压住格宽与格数」。 -/
theorem stepAsteps_le_quad (W q k a v : ℕ) (A : List (ℕ × Bool)) (N : ℕ)
    (_hq : q + 2 ≤ W) (ha : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hWN : W ≤ N) (hAN : A.length ≤ N) :
    StepA.stepAsteps W q k a v A ≤ 8 * (N + 1) * (N + 1) := by
  have hN : 3 ≤ N := by omega
  have hA2 : W - (a + 2) = 0 := by omega
  have h1 : W + 1 ≤ N + 1 := by omega
  have h3 : A.length * W + a + 3 ≤ N * N + N + 1 := by
    have hm : A.length * W ≤ N * N := Nat.mul_le_mul hAN hWN
    omega
  have h5 : W - (a + 2) + v + 3 ≤ N + 3 := by omega
  have h7 : 2 * v + 5 ≤ 2 * N + 5 := by omega
  have h9 : 4 * (v + 1) + 2 ≤ 4 * N + 6 := by omega
  have h11 : (k + 1) * (2 * (W - 1) + 8) + ((W - 1) + 2 * k + 8)
      ≤ (N + 1) * (2 * N + 6) + (3 * N + 7) := by
    have hk1 : k + 1 ≤ N + 1 := by omega
    have hW1 : 2 * (W - 1) + 8 ≤ 2 * N + 6 := by omega
    have hm : (k + 1) * (2 * (W - 1) + 8) ≤ (N + 1) * (2 * N + 6) :=
      Nat.mul_le_mul hk1 hW1
    omega
  unfold StepA.stepAsteps
  rw [hA2]
  nlinarith

/-! ### 2.3 `StepB.swsSteps`（擦头格 + 抄，二次） -/

theorem swsSteps_le_quad (v k W N : ℕ) (hvN : v ≤ N) (hkN : k ≤ N) (hWN : W ≤ N)
    (hN : 3 ≤ N) :
    StepB.swsSteps v k W ≤ 12 * (N + 1) * (N + 1) := by
  have h1 : 2 * v + 5 ≤ 2 * N + 5 := by omega
  have h3 : 4 * (v + 1) + 2 ≤ 4 * N + 6 := by omega
  have hc : Carry.csteps k (W - 1) ≤ 6 * (N + 1) * (N + 1) :=
    csteps_le_quad k (W - 1) N hkN (by omega) hN
  unfold StepB.swsSteps
  nlinarith

/-! ### 2.4 `StepB.oneStepSteps`（试一个候选：`stepA` + 擦写 + 抄，二次） -/

theorem oneStepSteps_le_quad (W q m k a v : ℕ) (A : List (ℕ × Bool)) (N : ℕ)
    (hq : q + 2 ≤ W) (ha : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hWN : W ≤ N) (hA1N : A.length + 1 ≤ N) (hmN : m ≤ N) :
    StepB.oneStepSteps W q m k a v A ≤ 24 * (N + 1) * (N + 1) := by
  have hN : 3 ≤ N := by omega
  have hsa : StepA.stepAsteps W q k a v ((m, false) :: A) ≤ 8 * (N + 1) * (N + 1) :=
    stepAsteps_le_quad W q k a v ((m, false) :: A) N hq ha hv hk hWN (by simpa using hA1N)
  have hsw : StepB.swsSteps q m W ≤ 12 * (N + 1) * (N + 1) :=
    swsSteps_le_quad q m W N (by omega) hmN hWN hN
  have hlen : A.length + 3 ≤ N + 3 := by omega
  have hmul : W * (A.length + 3) ≤ N * (N + 3) := Nat.mul_le_mul hWN hlen
  have hmid : k + 1 + W * (A.length + 3) + W + 4 ≤ N * N + 5 * N + 5 := by
    have hk1 : k + 1 ≤ N + 1 := by omega
    nlinarith
  have htail : q + 3 + 1 + (StepB.swsSteps q m W + 1 + (W + 2 + 1 + (m + 3)))
      ≤ 12 * (N + 1) * (N + 1) + 3 * N + 11 := by
    have hqN : q ≤ N := by omega
    nlinarith
  unfold StepB.oneStepSteps
  nlinarith

/-! ### 2.5 `ChainJoin.phase12Steps`（阶段 12，二次） -/

theorem phase12Steps_le_quad (W k : ℕ) (A : List (ℕ × Bool)) (N : ℕ)
    (hWN : W ≤ N) (hkN : k ≤ N) (hA2N : A.length + 2 ≤ N) (hN : 3 ≤ N) :
    ChainJoin.phase12Steps W k A ≤ 4 * (N + 1) * (N + 1) := by
  have hm : (A.length + 2) * W ≤ N * N := Nat.mul_le_mul hA2N hWN
  unfold ChainJoin.phase12Steps
  nlinarith

/-! ### 2.6 整链 `oneStep ▸ phase12`（263 步那条，二次） -/

/-- `ChainJoin.oneStepSteps + 1 + phase12Steps = 263` 那一条的多项式形。 -/
theorem joinSteps_le_quad (W q m k a v : ℕ) (A : List (ℕ × Bool)) (N : ℕ)
    (hq : q + 2 ≤ W) (ha : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hWN : W ≤ N) (hA2N : A.length + 2 ≤ N) (hmN : m ≤ N):
    StepB.oneStepSteps W q m k a v A + 1 + ChainJoin.phase12Steps W k A
      ≤ 30 * (N + 1) * (N + 1) := by
  have hN : 3 ≤ N := by omega
  have h1 : StepB.oneStepSteps W q m k a v A ≤ 24 * (N + 1) * (N + 1) :=
    oneStepSteps_le_quad W q m k a v A N hq ha hv hk hWN (by omega) hmN
  have h2 : ChainJoin.phase12Steps W k A ≤ 4 * (N + 1) * (N + 1) :=
    phase12Steps_le_quad W k A N hWN (by omega) hA2N hN
  nlinarith

/-! ### 2.7 `StepB.tail3steps`（阶段 9▸10▸11，二次） -/

theorem tail3steps_le_quad (npad u pad2 kk N : ℕ)
    (hn : npad ≤ N) (hu : u ≤ N) (hp : pad2 ≤ N) (hk : kk ≤ N) (hN : 3 ≤ N) :
    StepB.tail3steps npad u pad2 kk ≤ 10 * (N + 1) * (N + 1) := by
  have hc : Carry.csteps kk pad2 ≤ 6 * (N + 1) * (N + 1) := csteps_le_quad kk pad2 N hk hp hN
  unfold StepB.tail3steps
  nlinarith

/-! ### 2.8 `BranchMirror.tail3Lsteps`（左分支镜像，二次） -/

theorem tail3Lsteps_le_quad (npad u v N : ℕ)
    (hn : npad ≤ N) (hu : u ≤ N) (hv : v ≤ N) (hN : 3 ≤ N) :
    BranchMirror.tail3Lsteps npad u v ≤ 16 * (N + 1) * (N + 1) := by
  have hd : StepB.dirStepLsteps npad u v ≤ 8 * N + 16 := by
    unfold StepB.dirStepLsteps
    nlinarith
  have hsl : BranchMirror.slotSepsteps (v + 1 + npad) ≤ 4 * N + 5 := by
    unfold BranchMirror.slotSepsteps
    nlinarith
  have hc : Carry.csteps u (v + npad) ≤ 10 * (N + 1) * (N + 1) :=
    csteps_le_quad' u (v + npad) N hu (by omega) hN
  unfold BranchMirror.tail3Lsteps
  nlinarith

/-! ### 2.9 枚举循环：轮数账是**双线性**，不是多项式 -/

/-- `k` 轮、每轮 `b + 2m + 7` ⇒ 总步数 `k · (b + 2m + 7)`。
**这是双线性**：只要 `k`（轮数）本身是多项式界，整段就是多项式；但枚举循环取
`k = 2^m`，于是掉出多项式（`not_polyStep_enum_loop`）。 -/
theorem loop_steps_polyStep {kf bf mf : ℕ → ℕ}
    (hk : PolyStep kf) (hb : PolyStep bf) (hm : PolyStep mf) :
    PolyStep (fun n => kf n * (bf n + 2 * mf n + 7)) := by
  have h : PolyStep (fun n => bf n + 2 * mf n + 7) := by
    have h2m : PolyStep (fun n => 2 * mf n) := by
      simpa [Nat.mul_comm] using PolyStep.mul (PolyStep.const 2) hm
    have := PolyStep.add (PolyStep.add hb h2m) (PolyStep.const 7)
    refine PolyStep.mono this (fun n => ?_)
    omega
  exact PolyStep.mul hk h

/-- **负结果（钉死缺口）**：枚举循环的实际步数界 `2^m · (b + 2m + 7)` **不是**多项式。 -/
theorem not_polyStep_enum_loop (b : ℕ) :
    ¬ PolyStep (fun m => 2 ^ m * (b + 2 * m + 7)) := by
  intro h
  apply not_polyStep_two_pow
  refine PolyStep.mono h (fun m => ?_)
  have : 1 ≤ b + 2 * m + 7 := by omega
  calc 2 ^ m = 2 ^ m * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ m * (b + 2 * m + 7) := Nat.mul_le_mul_left _ this

end PvsNP
