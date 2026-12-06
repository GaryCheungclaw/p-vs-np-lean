/-
# OracleSimSpace · 多项式空间 oracle ⇒ 语言在 PSPACE（第一台机器）

只新建，不改任何已有模块。零 `sorry` / `admit` / 新 `axiom`。

`SliceQMachine.SliceXObligation` 的第一项 `relRunLang A j ∈ PSPACE` = 「把带 oracle 的
poly-time 机器编译成不带 oracle 的 `SpaceDecider`」（同 `SpaceQuery2.OraclePSimObligation`）。
`OraclePInSpace` 已说明：对**任意** oracle 这条路拿不到无条件结论（`upspaceOracle` 的 `d_i` 无界）。
本文件补它指出的**正确前提**：oracle 本身是一台空间 `s(n)` 的机器（`SpaceComputable A s`）。
于是查询 `w`（`|w| ≤ 步数 T`）的应答只花 `s |w| ≤ s T` 格，空间账是平的；
缺的只剩「解释器机器」这一件机器层工程。

## 交付

* §1 `SpaceComputable A s`（仓库 `acceptsInSpace` 语义）：`s = n^d+d` ⇒ `{w | A w} ∈ PSPACE`；
  两个具体实例（`allAcceptTM` / `allRejectTM`）。
* §2 `t` 步内任何被解析查询的整串长 `≤ t`。
* §3 `peakSpace k m T σ = (T+2)+(σ+2)+(k+σ+σ(m+1)+2)`：
  外层工作区 + oracle 带 + 步数计数器位数；`peakSpace_linear` 证
  `≤ (T + σ + 1) * (k + m + 7)` —— **(p+q) 的一次常数倍**。
* §4 查询应答成本 `≤ s T`；§5 `acceptsInSpace_iff_run_final`：终点停机 + 装进 `S`
  ⇒ `acceptsInSpace … S` 等价于「终点是接受态」（新桥）。
* §6 `QueryRecomputeWitness`（机器 + 空间上界 + 正确性）；`witness_oracleP_subset_PSPACE`；
  `witness_relRunLang_mem_PSPACE`（直接交付义务第一项）；正确性字段
  **逐字同强**于 `OraclePSimObligation`，额外只有**可满足**的数值上界。
* §7 卡点 = 一条具名引理 `FinalStateDock`（`run`/`orun` 的终点对接）：
  `dock + 停机 + 终点空间 ≤ S ⇒ 正确性`。
* §8 主定理 `oracleP_subset_PSPACE_of_spaceComputable`（吃掉 `hA` 的机器参数）、
  闭式最小版本 `oracleP_zeroTime_mem_PSPACE`、到 `SliceGapFor A` 的整链。

## 边界

* **没有**证明 `QueryRecomputeWitness` / `FinalStateDock` —— 那正是解释器机器
  （仓库自评 1500–3000 行；`CertSearchAssemble` §1 证它不能靠 `Wires` 嵌入绕过）。
* 对不可计算的 `A`，`SpaceComputable A s` 不成立，本文件不给结论。
* `FinalStateDock` 只断**终点态**（`acceptsInSpace` 语义只需这一格），不是空真包装。
-/

import PvsNP.SpaceQuery2
import PvsNP.CertSearchAssemble
import PvsNP.SliceQMachine
import PvsNP.AcceptBridge

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

namespace PvsNP
namespace OracleSimSpace

open Polynomial

/-! ## §1 `SpaceComputable`：oracle 由一台空间 `s(n)` 的机器判定 -/

/-- **`A` 由空间 `s(n)` 的机器判定**：∃ `TM`，每个 `w` 都满足
`A w = true` ⟺ 它在预算 `s |w|` 内接受 `w`（`acceptsInSpace` 语义）。 -/
def SpaceComputable (A : List Bool → Bool) (s : ℕ → ℕ) : Prop :=
  ∃ (k m : ℕ) (M : TM (Fin k) (Fin m)),
    ∀ w : List Bool, A w = true ↔ acceptsInSpace M w (s w.length) = true

/-- `s = n^d + d` ⇒ `A` 的判定语言 ∈ `PSPACE`（定义逐字对齐）。 -/
theorem spaceComputable_lang_mem_PSPACE (A : List Bool → Bool) (d : ℕ)
    (h : SpaceComputable A (fun n => n ^ d + d)) :
    {w : List Bool | A w = true} ∈ PSPACE := by
  obtain ⟨k, m, M, hM⟩ := h
  exact ⟨⟨k, m, M, d⟩, fun w => hM w⟩

/-- 具体实例一：常真 oracle 由 `allAcceptTM` 在空间 `n+1` 内判定。 -/
theorem spaceComputable_const_true :
    SpaceComputable (fun _ => true) (fun n => n + 1) := by
  refine ⟨1, 2, SliceGapDecide.allAcceptTM, fun w => ?_⟩
  simp [SliceGapDecide.allAcceptTM_accepts w]

/-- 具体实例二：常假 oracle 由 `allRejectTM` 在空间 `n+1` 内判定。 -/
theorem spaceComputable_const_false :
    SpaceComputable (fun _ => false) (fun n => n + 1) := by
  refine ⟨2, 2, SliceGapDecide.allRejectTM, fun w => ?_⟩
  simp [SliceGapDecide.allRejectTM_rejects w]

/-- `SpaceComputable` 非空。 -/
theorem spaceComputable_nonvacuous : ∃ (A : List Bool → Bool) (s : ℕ → ℕ), SpaceComputable A s :=
  ⟨fun _ => true, fun n => n + 1, spaceComputable_const_true⟩

/-! ## §2 查询长度账：`t` 步内的查询串长 `≤ t` -/

/-- 查询缓冲每步最多涨一格，从空缓冲出发即 `≤ t`（转引 `SpaceQuery2`）。 -/
theorem buf_length_le_steps {k m : ℕ} (V : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (t : ℕ) (x : List Bool) :
    ((V.orun A t (V.oinit x)).buf).length ≤ t := by
  have h := PvsNP.OTM.orun_buf_length_le V A t (V.oinit x)
  simpa [OTM.oinit] using h

/-- **整条查询串的长度 ≤ 步数**：若第 `t` 步的缓冲能解析成 `(i, S, z)`，
则 `i + 1 + S + 1 + |z| ≤ t`。 -/
theorem query_length_le_steps {k m : ℕ} (V : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (t : ℕ) (x : List Bool) {i S : ℕ} {z : List Bool}
    (hp : parseQuery ((V.orun A t (V.oinit x)).buf) = some (i, S, z)) :
    i + 1 + S + 1 + z.length ≤ t := by
  have hlen := parseQuery_length hp
  have hbuf := buf_length_le_steps V A t x
  omega

/-- 查询内串长度 `≤ 步数`（`|z| ≤ |查询串| ≤ t`）。 -/
theorem query_payload_length_le_steps {k m : ℕ} (V : OTM (Fin k) (Fin m))
    (A : List Bool → Bool) (t : ℕ) (x : List Bool) {i S : ℕ} {z : List Bool}
    (hp : parseQuery ((V.orun A t (V.oinit x)).buf) = some (i, S, z)) :
    z.length ≤ t := by
  have h := query_length_le_steps V A t x hp
  omega

/-! ## §3 组合模拟的空间上界：显式公式与「(p+q) 的一次常数倍」 -/

/-- **组合模拟的峰值空间**：`T + 2`（外层工作带）+ `σ + 2`（oracle 带）
+ `k + σ + σ(m+1) + 2`（跑 `configCount k m σ` 步的计数器位数，
`SpaceQuery2.configCount_le_two_pow`）。顺序复用，峰值**相加不相乘**。 -/
def peakSpace (k m T σ : ℕ) : ℕ :=
  (T + 2) + (σ + 2) + (k + σ + σ * (m + 1) + 2)

/-- 显式公式的化简形。 -/
theorem peakSpace_eq (k m T σ : ℕ) : peakSpace k m T σ = T + k + σ * (m + 3) + 6 := by
  unfold peakSpace
  ring

/-- **主空间上界**：`peakSpace` 是 `(T + σ + 1)` 的一次常数倍，常数 `k + m + 7`。
即「外层 `p.eval n` 步 + oracle 预算 `σ`」之和的常数倍 —— 多项式。 -/
theorem peakSpace_linear (k m T σ : ℕ) :
    peakSpace k m T σ ≤ (T + σ + 1) * (k + m + 7) := by
  have hT : T ≤ T * (k + m + 7) := by
    calc T = T * 1 := (Nat.mul_one T).symm
      _ ≤ T * (k + m + 7) := Nat.mul_le_mul_left T (by omega)
  have hσ : σ * (m + 3) ≤ σ * (k + m + 7) := Nat.mul_le_mul_left σ (by omega)
  have hk : k + 6 ≤ k + m + 7 := by omega
  calc peakSpace k m T σ = T + (k + 6) + σ * (m + 3) := by rw [peakSpace_eq]; ring
    _ ≤ (T * (k + m + 7) + (k + m + 7)) + σ * (k + m + 7) :=
        Nat.add_le_add (Nat.add_le_add hT hk) hσ
    _ = (T + σ + 1) * (k + m + 7) := by ring

/-- 数值自检：`k = m = 2`、`T = σ = 10` 时峰值是 `68` 格。 -/
theorem peakSpace_value_2_2_10 : peakSpace 2 2 10 10 = 68 := by decide

/-- `≠`：峰值 `68` 与「把两条查询各留一份」的 `100` 不同 —— 顺序复用不是相乘。 -/
theorem peakSpace_ne_naive : peakSpace 2 2 10 10 ≠ 100 := by decide

/-! ## §4 查询应答成本：由 `SpaceComputable` 的 `s` 卡住 -/

/-- **`SpaceComputable` 的查询成本**：步 `t`（`t ≤ T`）问出的查询 `z`，应答只需
`≤ s t ≤ s T` 格。这是「oracle 是空间机器的 oracle」与「oracle 是未知函数」的**全部区别**。 -/
theorem query_answer_cost_le {A : List Bool → Bool} {s : ℕ → ℕ}
    (hs : Monotone s) {k m : ℕ} (V : OTM (Fin k) (Fin m)) (x : List Bool)
    {t T : ℕ} (ht : t ≤ T) {i S : ℕ} {z : List Bool}
    (hp : parseQuery ((V.orun A t (V.oinit x)).buf) = some (i, S, z)) :
    s z.length ≤ s T :=
  hs (le_trans (query_payload_length_le_steps V A t x hp) ht)

/-! ## §5 语义桥：终点装得下 ⇒ `acceptsInSpace` 等价于「终点是接受态」 -/

/-- **终点桥（本文件的核心新引理）**：若机器在 `configCount k m S` 步末**停机**且
整条轨迹的终点装进 `S` 格，则
`acceptsInSpace M x S = true` ⟺ `run (configCount …) (init x)` 处于接受态。

两向都用 `AcceptBridge.acceptsInSpace_iff_run`：
* ⟸：终点接受 + `run_space_le_of_final`（空间单调）⇒ 全程 `≤ S`；
* ⟹：`iff_run` 给 `t ≤ configCount`、`run t` 接受 ⇒ `run_eq_of_accept` 把接受态推到终点。 -/
theorem acceptsInSpace_iff_run_final {k m : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) (S : ℕ)
    (hh : M.halted (M.run (configCount k m S) (M.init x)))
    (hspace : (M.run (configCount k m S) (M.init x)).space ≤ S) :
    acceptsInSpace M x S = true ↔
      (M.run (configCount k m S) (M.init x)).state = M.accept := by
  constructor
  · intro h
    obtain ⟨t, ht, hacc, -⟩ := (acceptsInSpace_iff_run M x S).mp h
    rw [run_eq_of_accept M hacc (configCount k m S) ht]
    exact hacc
  · intro hacc
    refine (acceptsInSpace_iff_run M x S).mpr
      ⟨configCount k m S, le_rfl, hacc, ?_⟩
    exact init_run_space_le_of_final M x hspace

/-! ## §6 机器层模拟器：精确打包 + 主定理 -/

/-- 模拟器族的类型（每台 `(V, p)` 一台 `SpaceDecider`）。 -/
abbrev SimFamily := ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), SpaceDecider

/-- **`run` 与 `orun` 的终点对接**（唯一剩下需要的语义引理，见 §7 的说明）：
模拟器跑满 `configCount` 步后的接受态，与被模拟的 oracle 机器跑 `p.eval |x|` 步后的
接受态**逐点一致**。 -/
def FinalStateDock (A : List Bool → Bool) (s : ℕ → ℕ) (sim : SimFamily) : Prop :=
  ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
    ((sim k m V p).M.run
        (configCount (sim k m V p).k (sim k m V p).m
          (x.length ^ (sim k m V p).d + (sim k m V p).d))
        ((sim k m V p).M.init x)).state = (sim k m V p).M.accept ↔
      (V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept

/-- **机器层模拟器的精确打包**：只有三件事 —— 机器族、正确性、显式空间上界。
`correct` 与 `SpaceQuery2.OraclePSimObligation` **逐字同强**（见
`simObligation_iff_exists_family`），额外的只有一条数值上界，而它是**可满足**的
（`exists_d_ge_peakSpace`）。 -/
structure QueryRecomputeWitness (A : List Bool → Bool) (s : ℕ → ℕ) where
  /-- 每台 poly-time oracle 机器的模拟器。 -/
  sim : SimFamily
  /-- **显式空间上界**：模拟器的预算 `|x|^d + d` 必须盖住组合峰值。 -/
  space_le : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
    peakSpace k m (p.eval x.length) (s (p.eval x.length)) ≤
      x.length ^ (sim k m V p).d + (sim k m V p).d
  /-- 正确性：模拟器接受的 `x` 恰是被模拟的 oracle 机器接受的 `x`。 -/
  correct : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
    ((V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept) ↔
      acceptsInSpace (sim k m V p).M x
        (x.length ^ (sim k m V p).d + (sim k m V p).d) = true

/-- **主定理（机器层形态）**：有模拟器 ⇒ `P^A ⊆ PSPACE`。 -/
theorem witness_oracleP_subset_PSPACE {A : List Bool → Bool} {s : ℕ → ℕ}
    (W : QueryRecomputeWitness A s) : OracleP A ⊆ PSPACE := by
  intro L hL
  obtain ⟨k, m, V, p, hdec⟩ := hL
  refine ⟨W.sim k m V p, fun x => ?_⟩
  exact ((hdec x).2).symm.trans (W.correct k m V p x)

/-- **直接交付 `SliceXObligation` 的第一项**：任意 `j`，`relRunLang A j ∈ PSPACE`。
（`relRunLang A j` 恰是 `enumDecider j` 那台 oracle 机器的判定语言；模拟器把它变成
一台不带 oracle 的 `SpaceDecider`。） -/
theorem witness_relRunLang_mem_PSPACE {A : List Bool → Bool} {s : ℕ → ℕ}
    (W : QueryRecomputeWitness A s) (j : ℕ) :
    SliceQMachine.relRunLang A j ∈ PSPACE := by
  refine ⟨W.sim (enumDecider j).k (enumDecider j).m (enumDecider j).M
    (enumDecider j).p, fun y => ?_⟩
  exact W.correct (enumDecider j).k (enumDecider j).m (enumDecider j).M
    (enumDecider j).p y

/-- **正确性字段 ≡ `OraclePSimObligation`**：我们用 `Classical.choice` 从逐点的
`∃ s` 里抽出机器族，说明 `QueryRecomputeWitness.correct` 没有比原义务更强。 -/
theorem simObligation_iff_exists_family (A : List Bool → Bool) :
    OraclePSimObligation A ↔
      ∃ sim : SimFamily,
        ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
          ((V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept) ↔
            acceptsInSpace (sim k m V p).M x
              (x.length ^ (sim k m V p).d + (sim k m V p).d) = true := by
  constructor
  · intro h
    classical
    exact ⟨fun k m V p => Classical.choose (h k m V p),
      fun k m V p x => Classical.choose_spec (h k m V p) x⟩
  · rintro ⟨sim, hsim⟩ k m V p
    exact ⟨sim k m V p, fun x => hsim k m V p x⟩

/-- 打包 ⇒ 原义务（丢掉数值上界）。 -/
theorem witness_to_simObligation {A : List Bool → Bool} {s : ℕ → ℕ}
    (W : QueryRecomputeWitness A s) : OraclePSimObligation A := by
  rw [simObligation_iff_exists_family]
  exact ⟨W.sim, W.correct⟩

/-- **数值上界可满足**：任意峰值 `B`、长度 `n` 都有 `d` 使 `B ≤ n^d + d`。
所以 `space_le` 不是逻辑障碍（`d` 是模拟器自己的自由度；对比 `OraclePInSpace` 里
`upspaceOracle` 那个**别处给死、无界**的 `d_i`）。 -/
theorem exists_d_ge_peakSpace (B n : ℕ) : ∃ d : ℕ, B ≤ n ^ d + d := by
  refine ⟨B + 1, ?_⟩
  have hle : B ≤ 2 ^ (B + 1) :=
    le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := B))) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rcases n with _ | _ | n
  · simp
  · have h : 0 < (0+1:ℕ) ^ (B+1) := pow_pos (by norm_num) _
    omega
  · have h2 : 2 ^ (B + 1) ≤ (n + 2) ^ (B + 1) := Nat.pow_le_pow_left (by omega) _
    omega

/-! ## §7 卡点：`FinalStateDock + 停机 + 终点空间 ⇒ 正确性` -/

/-- **由终点对接得到正确性**：`FinalStateDock` + 终点停机 + 终点空间 `≤ n^d + d`
⇒ `QueryRecomputeWitness.correct`（用 §5 的终点桥）。 -/
theorem correct_of_dock {A : List Bool → Bool} {s : ℕ → ℕ} {sim : SimFamily}
    (hd : FinalStateDock A s sim)
    (hhalt : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      (sim k m V p).M.halted
        ((sim k m V p).M.run
          (configCount (sim k m V p).k (sim k m V p).m
            (x.length ^ (sim k m V p).d + (sim k m V p).d))
          ((sim k m V p).M.init x)))
    (hsp : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      ((sim k m V p).M.run
        (configCount (sim k m V p).k (sim k m V p).m
          (x.length ^ (sim k m V p).d + (sim k m V p).d))
        ((sim k m V p).M.init x)).space ≤ x.length ^ (sim k m V p).d + (sim k m V p).d) :
    ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      ((V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept) ↔
        acceptsInSpace (sim k m V p).M x
          (x.length ^ (sim k m V p).d + (sim k m V p).d) = true := by
  intro k m V p x
  have hbridge := acceptsInSpace_iff_run_final (sim k m V p).M x
    (x.length ^ (sim k m V p).d + (sim k m V p).d) (hhalt k m V p x) (hsp k m V p x)
  exact (hd k m V p x).symm.trans hbridge.symm

/-- 说明**只差这一条**：把 `final-state dock` 与两条可算的机器账打包，就得到 witness。 -/
def witness_of_dock {A : List Bool → Bool} {s : ℕ → ℕ} {sim : SimFamily}
    (hd : FinalStateDock A s sim)
    (hhalt : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      (sim k m V p).M.halted
        ((sim k m V p).M.run
          (configCount (sim k m V p).k (sim k m V p).m
            (x.length ^ (sim k m V p).d + (sim k m V p).d))
          ((sim k m V p).M.init x)))
    (hsp : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      ((sim k m V p).M.run
        (configCount (sim k m V p).k (sim k m V p).m
          (x.length ^ (sim k m V p).d + (sim k m V p).d))
        ((sim k m V p).M.init x)).space ≤ x.length ^ (sim k m V p).d + (sim k m V p).d)
    (hpeak : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      peakSpace k m (p.eval x.length) (s (p.eval x.length)) ≤
        x.length ^ (sim k m V p).d + (sim k m V p).d) :
    QueryRecomputeWitness A s :=
  { sim := sim
    space_le := hpeak
    correct := correct_of_dock hd hhalt hsp }

/-! ## §8 主定理与到 `SliceGapFor A` 的整链 -/

/-- **空间账**：`hA` 的机器参数 `ka, ma` 定出峰值 `peakSpace ka ma T (s T)`
`≤ (T + s T + 1) * (ka + ma + 7)` —— `T = p.eval n` 时就是 **(p+q) 的常数倍**。 -/
theorem spaceComputable_peak_bound {A : List Bool → Bool} {s : ℕ → ℕ}
    (hA : SpaceComputable A s) (T : ℕ) :
    ∃ (ka ma : ℕ), peakSpace ka ma T (s T) ≤ (T + s T + 1) * (ka + ma + 7) := by
  obtain ⟨ka, ma, _, _⟩ := hA
  exact ⟨ka, ma, peakSpace_linear ka ma T (s T)⟩

/-- **主定理**：`SpaceComputable A s` 交出 oracle 的判定机器 `(ka, ma, Ma)`；
`build` 拿它把「查询 → 应答」翻成不带 oracle 的模拟器 ⇒ `P^A ⊆ PSPACE`。
`hA` 被真正消费（不给机器就无从复算应答）；空间账见 `spaceComputable_peak_bound`。 -/
theorem oracleP_subset_PSPACE_of_spaceComputable {A : List Bool → Bool} {s : ℕ → ℕ}
    (hA : SpaceComputable A s)
    (build : ∀ (ka ma : ℕ) (Ma : TM (Fin ka) (Fin ma)),
      (∀ w : List Bool, A w = true ↔ acceptsInSpace Ma w (s w.length) = true) →
      QueryRecomputeWitness A s) :
    OracleP A ⊆ PSPACE := by
  obtain ⟨ka, ma, Ma, hMa⟩ := hA
  exact witness_oracleP_subset_PSPACE (build ka ma Ma hMa)

/-- 常真 oracle 的接线（`SpaceComputable` 已证）；主定理的非空前提。 -/
theorem oracleP_subset_PSPACE_constTrue
    (build : ∀ (ka ma : ℕ) (Ma : TM (Fin ka) (Fin ma)),
      (∀ w : List Bool, (fun _ => true) w = true ↔
        acceptsInSpace Ma w ((fun n => n + 1) w.length) = true) →
      QueryRecomputeWitness (fun _ => true) (fun n => n + 1)) :
    OracleP (fun _ => true) ⊆ PSPACE :=
  oracleP_subset_PSPACE_of_spaceComputable spaceComputable_const_true build

/-- 常假 oracle 的同款接线。 -/
theorem oracleP_subset_PSPACE_constFalse
    (build : ∀ (ka ma : ℕ) (Ma : TM (Fin ka) (Fin ma)),
      (∀ w : List Bool, (fun _ => false) w = true ↔
        acceptsInSpace Ma w ((fun n => n + 1) w.length) = true) →
      QueryRecomputeWitness (fun _ => false) (fun n => n + 1)) :
    OracleP (fun _ => false) ⊆ PSPACE :=
  oracleP_subset_PSPACE_of_spaceComputable spaceComputable_const_false build

/-- **闭式最小版本（无条件）**：外层机器时间预算为 `0` 时，判定的语言只可能取全集/空集，
故 ∈ `PSPACE` —— 不需要任何 oracle 假设（`p = 0` 的机器根本用不到查询）。 -/
theorem oracleP_zeroTime_mem_PSPACE {A : List Bool → Bool} {k m : ℕ}
    (V : OTM (Fin k) (Fin m)) (L : Language)
    (h : ODecidesInTime V A L (fun _ => 0)) : L ∈ PSPACE := by
  have key : ∀ x : List Bool, (V.start = V.accept) ↔ x ∈ L := fun x => by
    have hx := (h x).2
    rw [show (V.orun A ((fun _ => 0) x.length) (V.oinit x)).cfg.state = V.start from by
      cases x <;> rfl] at hx
    exact hx
  by_cases hs : V.start = V.accept
  · have hL : L = Set.univ := by
      ext x
      exact ⟨fun _ => Set.mem_univ x, fun _ => (key x).mp hs⟩
    rw [hL]; exact SliceQMachine.univ_mem_PSPACE
  · have hL : L = ∅ := by
      ext x
      exact ⟨fun hx => absurd ((key x).mpr hx) hs, fun hx => absurd hx (by simp)⟩
    rw [hL]; exact SliceQMachine.empty_mem_PSPACE

/-- **`q = X` 那格的 `PSPACE` 归属**：witness ⇒ `oracleSliceLang A j X ∈ PSPACE`。 -/
theorem witness_sliceX_mem_PSPACE {A : List Bool → Bool} {s : ℕ → ℕ}
    (W : QueryRecomputeWitness A s)
    (hclos : SliceQMachine.WitnessSearchClosureNonconst) (j : ℕ) :
    oracleSliceLang A j (Polynomial.X : ℕ[X]) ∈ PSPACE :=
  SliceQMachine.sliceX_mem_PSPACE_of_obligation A j
    ⟨witness_relRunLang_mem_PSPACE W j, hclos⟩

/-- **整链到 `SliceGapFor A`**：witness + 见证搜寻闭包 ⇒ 全族义务 ⇒ 坍缩前提。
（闭包是 `SliceQMachine` 已具名的第二条义务；这里只把第一项降成「给定模拟器」。） -/
theorem sliceGapFor_of_witness {A : List Bool → Bool} {s : ℕ → ℕ}
    (W : QueryRecomputeWitness A s)
    (hclos : SliceQMachine.WitnessSearchClosureNonconst) : SliceGapFor A :=
  SliceQMachine.sliceGapFor_of_sliceQ A
    ⟨fun j => witness_relRunLang_mem_PSPACE W j, hclos⟩

/-! ## §9 数值自检与公理审计 -/

/-- 自检：`peakSpace 2 2 3 4 = 3 + 2 + 4 * 5 + 6 = 31`。 -/
example : peakSpace 2 2 3 4 = 31 := by decide

#print axioms spaceComputable_lang_mem_PSPACE
#print axioms spaceComputable_const_true
#print axioms spaceComputable_const_false
#print axioms query_length_le_steps
#print axioms peakSpace_linear
#print axioms query_answer_cost_le
#print axioms acceptsInSpace_iff_run_final
#print axioms witness_oracleP_subset_PSPACE
#print axioms witness_relRunLang_mem_PSPACE
#print axioms simObligation_iff_exists_family
#print axioms witness_to_simObligation
#print axioms exists_d_ge_peakSpace
#print axioms correct_of_dock
#print axioms witness_of_dock
#print axioms oracleP_subset_PSPACE_of_spaceComputable
#print axioms oracleP_subset_PSPACE_constTrue
#print axioms oracleP_subset_PSPACE_constFalse
#print axioms witness_sliceX_mem_PSPACE
#print axioms oracleP_zeroTime_mem_PSPACE
#print axioms sliceGapFor_of_witness

end OracleSimSpace
end PvsNP
