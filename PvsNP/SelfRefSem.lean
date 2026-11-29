import PvsNP.EnumLoop
import PvsNP.SelfRef
import PvsNP.EvalPolyTM
import PvsNP.OracleAsk

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

/-!
# T7 · `hsem` 的语义拆分（框架最后一条账）

## 0. 结论先说

`VerifierSimulation.hsem`（`CollapseFinal.lean:221` 逐字）

```
hsem : ∀ x, ((M.run (T x) (M.init x)).state = M.accept) ↔ x ∈ sliceLang j q
```

**没有被证出来**，但被拆成 4 块，其中 2 块本文件证死、1 块引已有定理、1 块（`m` 上台）
带形式化反例。本文件交付：

| 块 | 内容 | 状态 |
|---|---|---|
| §1 | `hsem` ⟺ **枚举语义**（`∃ y, |y| = q.eval|x| ∧ 内层 OTM 接受 y`）| ✅ 证（双向，一分不丢）|
| §2 | 枚举 ↔ 证书：`{incN k 0^m}` 恰好走遍 `{y : |y| = m}` | ✅ 证（新引理 `incN_complete`）|
| §3 | 枚举机语义：接受 ⟺ **存在**被内层机拒绝的候选（引 `EnumLoop.loop_decides`）| ✅ 引 + 拼 |
| §3 | 装配：`hsem` ⟸（设备 ↔ 枚举语义）+（逐候选符号翻转）+（内层机束）| ✅ 证 |
| §4 | lane `i0` 的答案落点：设备**接受 ⟺ 子机退出 lane 恰为 `i0`**，写回符号是 `v i0` | ✅ 证 |
| §5 | 真正缺的两件：① `m = q.eval|x|` 上台（`EvalPolyTM` 机器本体未绿）② lane 语义 = 忠实 oracle 答案（固定指数子机**不可能**忠实：`query_space_unbounded`）| ❌ 缺件 + 形式化反例 |

判据：零 sorry / 零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`；
本文件不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace SelfRefSem

open TM
open Polynomial
open PvsNP.CollapseFinal

/-! ## 0'. `hsem` 的逐字写法（数据 + 命题，原样抄） -/

/-- `VerifierSimulation.hsem` 的逐字形状（`M`、`T` 是数据，其余是这句话本身）。 -/
def HSem (j : ℕ) (q : ℕ[X]) {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) : Prop :=
  ∀ x, ((M.run (T x) (M.init x)).state = M.accept) ↔ x ∈ sliceLang j q

/-- 机器核对：这就是 `VerifierSimulation.hsem` 那个字段的类型。 -/
example (j : ℕ) (q : ℕ[X]) {k K : ℕ} (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ) :
    HSem j q M T
      ↔ ∀ x, ((M.run (T x) (M.init x)).state = M.accept) ↔ x ∈ sliceLang j q :=
  Iff.rfl

/-! ## 1. 第一块：`hsem` ⟺ 枚举语义（一分不丢的双向翻译）

`sliceLang j q` 按定义是「存在长度 `q.eval |x|` 的证书，被 `enumDecider j` 在
`upspaceOracle` 下接受」。把 `hsem` 里的 `x ∈ sliceLang j q` 换成这个**显式**的
`∃ y` 形态，就是设备要满足的全部语义。这一步**不改内容、只换写法**。 -/

/-- 内层 OTM（`enumDecider j`）在证书 `y` 上**接受**（oracle 取 `upspaceOracle`）。 -/
def OtmAccept (j : ℕ) (y : List Bool) : Prop :=
  ((enumDecider j).M.orun upspaceOracle ((enumDecider j).p.eval y.length)
    ((enumDecider j).M.oinit y)).cfg.state = (enumDecider j).M.accept

/-- **枚举语义**（设备层，`hsem` 的等价写法）：
接受 ⟺ 存在长度恰为 `q.eval |x|` 的证书，被内层 OTM 接受。 -/
def EnumSem (j : ℕ) (q : ℕ[X]) {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) : Prop :=
  ∀ x, ((M.run (T x) (M.init x)).state = M.accept) ↔
    ∃ y, y.length = q.eval x.length ∧ OtmAccept j y

/-- `sliceLang` 的 `∃ 证书` 展开（引 `Collapse.mem_sliceLang_iff_exists_relative`）。 -/
theorem mem_sliceLang_iff_exists_otm (j : ℕ) (q : ℕ[X]) (x : List Bool) :
    x ∈ sliceLang j q ↔ ∃ y, y.length = q.eval x.length ∧ OtmAccept j y := by
  rw [mem_sliceLang_iff_exists_relative]
  exact ⟨fun ⟨y, hy, hrel⟩ => ⟨y, hy, (mem_relativeLang_iff j y).1 hrel⟩,
    fun ⟨y, hy, hacc⟩ => ⟨y, hy, (mem_relativeLang_iff j y).2 hacc⟩⟩

/-- **第一块（双向）**：`hsem` ⟺ 枚举语义。 -/
theorem hsem_iff_enumSem (j : ℕ) (q : ℕ[X]) {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) : HSem j q M T ↔ EnumSem j q M T := by
  constructor
  · intro h x
    rw [h x, mem_sliceLang_iff_exists_otm]
  · intro h x
    rw [h x, mem_sliceLang_iff_exists_otm]

/-! ## 2. 第二块：枚举 ↔ 证书（`{incN k 0^m}` 走遍 `{y : |y| = m}`）

`EnumLoop.loop_decides` 只给「第 `k` 个候选」（`k < 2^m`，`incN k 0^m`）。
`hsem` 要的是「**所有**长度 `m` 的 `y`」。两者之间差一条**满射性**：
每个 `|y| = m` 都恰好是某个 `k < 2^m` 的第 `k` 个候选。这条以前没写，本文件补上。 -/

/-- **枚举满射**：任意长度 `m` 的位串都是第 `k` 个候选（`k < 2^m`）。 -/
theorem incN_complete {m : ℕ} {y : List Bool} (hy : y.length = m) :
    ∃ k : ℕ, k < 2 ^ m ∧ Count.incN k (List.replicate m false) = some y := by
  have hk : Count.b2n y < 2 ^ m := by
    have h := Count.b2n_lt y
    rw [hy] at h
    exact h
  obtain ⟨s, hinc, hval, hlen⟩ := Count.enum_candidates m (Count.b2n y) hk
  have hs : s = y := Count.b2n_inj s y (by rw [hlen, hy]) hval
  rw [hs] at hinc
  exact ⟨Count.b2n y, hk, hinc⟩

/-- **枚举 ↔ 证书**（一般 `P`）：`∃ k < 2^m` 的第 `k` 个候选 ⟺ `∃ y, |y| = m`。 -/
theorem exists_candidate_iff (m : ℕ) (P : List Bool → Prop) :
    (∃ k : ℕ, k < 2 ^ m ∧ ∃ s : List Bool,
        Count.incN k (List.replicate m false) = some s ∧ P s)
      ↔ (∃ y : List Bool, y.length = m ∧ P y) := by
  constructor
  · rintro ⟨k, hk, s, hinc, hP⟩
    exact ⟨s, by have := Count.incN_length k _ s hinc; simpa using this, hP⟩
  · rintro ⟨y, hy, hP⟩
    obtain ⟨k, hk, hinc⟩ := incN_complete hy
    exact ⟨k, hk, y, hinc, hP⟩

/-! ## 3. 第三块：枚举机的语义（引 `EnumLoop`）+ **装配**

`EnumLoop.loopTM B` 的语义（`loop_decides`，已证）：接受 ⟺ **存在**某个候选上内层机 `B` **拒绝**。
注意符号：`loopTM` 的接受态 `inr 4` 对应内层机**拒绝**（拒绝 = 找到见证），
而 `hsem` 要的是内层机（OTM）**接受**。这一「符号翻转」是 `hsem` 里唯一可以写成
一句话的语义前提（`hflip` 下文）。 -/

/-- 枚举机在 `m` 位枚举里**接受**（停在拒绝出口 `inr 4`）。 -/
def LoopSem {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (m : ℕ) : Prop :=
  ∃ (K : ℕ) (s : List Bool),
    (EnumLoop.loopTM B).run K
        (EnumLoop.homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false))
      = EnumLoop.homeAt (Sum.inr 4 : Qb ⊕ Fin 6) s

/-- **块 3a（引）**：枚举机语义，逐字搬 `EnumLoop.loop_decides` 的结论形状。 -/
theorem loopSem_iff_exists_reject_candidate {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) {m b : ℕ} (h : EnumLoop.InnerOK B m b) :
    LoopSem B m ↔ ∃ (k t : ℕ) (s : List Bool), k < 2 ^ m ∧
      Count.incN k (List.replicate m false) = some s ∧
      B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s :=
  EnumLoop.loop_decides B h

/-- **块 3b（拼）**：把「第 `k` 个候选」换成「所有长度 `m` 的 `y`」，
并把「内层机拒绝」换成「内层 OTM 接受」（符号翻转 `hflip`）。 -/
theorem loopSem_iff_exists_otm {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (j m : ℕ) (hb : ∃ b : ℕ, EnumLoop.InnerOK B m b)
    (hflip : ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s)
        ↔ OtmAccept j s)) :
    LoopSem B m ↔ ∃ y : List Bool, y.length = m ∧ OtmAccept j y := by
  obtain ⟨b, h⟩ := hb
  rw [loopSem_iff_exists_reject_candidate B h]
  constructor
  · rintro ⟨k, t, s, hk, hinc, hbody⟩
    have hlen : s.length = m := by
      have := Count.incN_length k (List.replicate m false) s hinc
      simpa using this
    exact ⟨s, hlen, (hflip s hlen).1 ⟨t, hbody⟩⟩
  · rintro ⟨y, hy, hacc⟩
    obtain ⟨t, ht⟩ := (hflip y hy).2 hacc
    obtain ⟨k, hk, hinc⟩ := incN_complete hy
    exact ⟨k, t, y, hk, hinc, ht⟩

/-- **装配定理**：设备若「接受 ⟺ 以 `m := q.eval |x|` 起跑的枚举机接受」，
且内层机在每位长上满足接口束与符号翻转，则 `hsem` **成立**。

于是 `hsem` 的全部剩余内容 = 三条**明确**的机器层事实：
`hdev`（算 `m` + 接线）、`hbnd`（内层机每候选干净停机有界）、`hflip`（符号/答案正确）。 -/
theorem hsem_of_loop_layer {j : ℕ} {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (hdev : ∀ x, ((M.run (T x) (M.init x)).state = M.accept)
      ↔ LoopSem B (q.eval x.length))
    (hbnd : ∀ m : ℕ, ∃ b : ℕ, EnumLoop.InnerOK B m b)
    (hflip : ∀ m : ℕ, ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s)
        ↔ OtmAccept j s)) :
    HSem j q M T := by
  rw [hsem_iff_enumSem]
  intro x
  rw [hdev x]
  exact loopSem_iff_exists_otm B j (q.eval x.length) (hbnd _) (hflip _)

/-! ## 4. 第四块：lane `i0` 的答案落点（`askRoundBK` 层，已证）

设备跑满 `t + k + b + 7` 步后状态是 `inr (i, inr pending)`，`i` 是**子机退出时被
`nout` 分到的那条 lane**。于是：

> 设备**接受 ⟺ 子机退出 lane 恰为 `i0`**，且此时头上写回的答案符号就是 `v i0`。

这就是「lane `i0` 的答案落点」的全部形式内容：接受不看别的，只看 lane 下标。
再配 `AskFaithful`（lane `i0` ⟺ 真答案 `O w = true`），就得到
「设备接受 ⟺ 该次查询的真答案是 `true`」。 -/

section Lane

open PvsNP.AskRoundK PvsNP.AskRoundKStart PvsNP.SeqBranchK PvsNP.SeqBranchK.OutWire

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (nout : Qs → Option (Fin k))
variable (v : Fin k → Γ) (i0 : Fin k)

/-- **lane 落点**：设备接受 ⟺ 子机第 `b` 步退出时的 lane 恰为 `i0`。 -/
theorem askRoundBK_run_accept_iff_lane (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    {b : ℕ} {i : Fin k}
    (hnone : ∀ j, j < b →
      nout ((S.run j (AskRoundKStart.c0 M S (AskRoundKStart.zOf M x t))).state) = none)
    (hsome : nout ((S.run b (AskRoundKStart.c0 M S (AskRoundKStart.zOf M x t))).state) = some i) :
    ((askRoundBK k M ask S nout v i0).run (t + k + b + 7)
        ((askRoundBK k M ask S nout v i0).init x)).state
      = (askRoundBK k M ask S nout v i0).accept ↔ i = i0 := by
  rw [AskRoundKStart.askRoundBK_from_init k M ask S nout v i0 hbl x t h hask hacc hrej hbuf hlen
    hhead hnA hnR b i hnone hsome, SelfRef.askRoundBK_accept]
  simp only [Sum.inr.injEq, Prod.mk.injEq, and_true]

/-- **写回符号落点**：同一时刻头上的符号就是 `v i`（lane `i` 的写回符号）。 -/
theorem askRoundBK_run_head_eq (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    {b : ℕ} {i : Fin k}
    (hnone : ∀ j, j < b →
      nout ((S.run j (AskRoundKStart.c0 M S (AskRoundKStart.zOf M x t))).state) = none)
    (hsome : nout ((S.run b (AskRoundKStart.c0 M S (AskRoundKStart.zOf M x t))).state) = some i) :
    ((askRoundBK k M ask S nout v i0).run (t + k + b + 7)
        ((askRoundBK k M ask S nout v i0).init x)).head = v i := by
  rw [AskRoundKStart.askRoundBK_from_init k M ask S nout v i0 hbl x t h hask hacc hrej hbuf hlen
    hhead hnA hnR b i hnone hsome]

/-- 「lane `i0` 在第 `b` 步首次退出」——`hsem` 里「lane 的答案落点」的判定式。 -/
def LaneYes {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Qs] (k : ℕ) (M : TM Q Γ) (S : TM Qs Γ)
    (nout : Qs → Option (Fin k)) (i0 : Fin k) (w : List Γ) : Prop :=
  ∃ b : ℕ,
    (∀ j, j < b → nout ((S.run j (AskRoundKStart.c0 M S w)).state) = none) ∧
      nout ((S.run b (AskRoundKStart.c0 M S w)).state) = some i0

/-- **设备接受 ⟺ 该次查询的 lane 落点成立**（`b` 的首次性由 `hnone`/`hsome` 自动唯一）。 -/
theorem askRoundBK_run_accept_iff_laneYes (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    {b : ℕ} {i : Fin k}
    (hnone : ∀ j, j < b →
      nout ((S.run j (AskRoundKStart.c0 M S (AskRoundKStart.zOf M x t))).state) = none)
    (hsome : nout ((S.run b (AskRoundKStart.c0 M S (AskRoundKStart.zOf M x t))).state) = some i) :
    ((askRoundBK k M ask S nout v i0).run (t + k + b + 7)
        ((askRoundBK k M ask S nout v i0).init x)).state
      = (askRoundBK k M ask S nout v i0).accept
      ↔ LaneYes k M S nout i0 (AskRoundKStart.zOf M x t) := by
  constructor
  · intro hacc'
    have hi : i = i0 := (askRoundBK_run_accept_iff_lane k M ask S nout v i0 hbl x t h hask
      hacc hrej hbuf hlen hhead hnA hnR hnone hsome).1 hacc'
    exact ⟨b, hnone, by rw [← hi]; exact hsome⟩
  · rintro ⟨b', hnone', hsome'⟩
    have hbb : b' = b := by
      rcases lt_trichotomy b' b with hlt | heq | hgt
      · have h1 := hnone b' hlt
        rw [h1] at hsome'
        exact absurd hsome' (by simp)
      · exact heq
      · have h1 := hnone' b hgt
        rw [h1] at hsome
        exact absurd hsome (by simp)
    subst hbb
    exact (askRoundBK_run_accept_iff_lane k M ask S nout v i0 hbl x t h hask hacc hrej
      hbuf hlen hhead hnA hnR hnone' hsome').2 rfl

/-- **忠实子机假设**：lane `i0` 退出 ⟺ 真答案 `O w = true`。这就是 `hsem` 里
「答案落点」要给的那条语义（T5 记作「要求 C」，见 `OracleAsk.query_truth`）。 -/
def AskFaithful {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Qs] (k : ℕ) (M : TM Q Γ) (S : TM Qs Γ)
    (nout : Qs → Option (Fin k)) (i0 : Fin k) (O : List Γ → Bool) : Prop :=
  ∀ w, LaneYes k M S nout i0 w ↔ O w = true

/-- **等价于 oracle 答案**：忠实子机下，设备接受 ⟺ 该次查询的真答案是 `true`。 -/
theorem askRoundBK_run_accept_iff_oracle {O : List Γ → Bool}
    (hfaith : AskFaithful k M S nout i0 O)
    (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    {b : ℕ} {i : Fin k}
    (hnone : ∀ j, j < b →
      nout ((S.run j (AskRoundKStart.c0 M S (AskRoundKStart.zOf M x t))).state) = none)
    (hsome : nout ((S.run b (AskRoundKStart.c0 M S (AskRoundKStart.zOf M x t))).state) = some i) :
    ((askRoundBK k M ask S nout v i0).run (t + k + b + 7)
        ((askRoundBK k M ask S nout v i0).init x)).state
      = (askRoundBK k M ask S nout v i0).accept
      ↔ O (AskRoundKStart.zOf M x t) = true := by
  rw [askRoundBK_run_accept_iff_laneYes k M ask S nout v i0 hbl x t h hask hacc hrej hbuf
    hlen hhead hnA hnR hnone hsome]
  exact hfaith (AskRoundKStart.zOf M x t)

end Lane

/-! ## 5. 真正缺的两件（逐条写清 + **已证反例**）

### 缺件 1：`m = q.eval |x|` 上台

设备要枚举 `2^{q.eval n}` 个候选，就必须先在带上算出 `m = q.eval |x|`（一元块）。
现有零件只有 **语义**（`EvalPolyTM.polyEval`，Horner `foldr`）与**步数/空间闭式**
（`polyEvalSteps` / `polyEvalSpace`）；`EvalPolyTM.lean` 文件头自己写着「机器本体未绿」，
卡点是「把一元块 materialize 成 `k` 份」的机器不存在。
下面把「上台」这件事写成 `Prop`（缺口），并给**形式化反例**说明它不能靠 `TM.init` 免费得到。 -/

/-- **缺件 1（缺口）**：一台机器把 `m = q.eval |x|` 以一整段 `some true` 写进带子。 -/
def ComputesMLayer (q : ℕ[X]) : Prop :=
  ∃ (k : ℕ) (M : TM (Fin k) (Option Bool)) (tp : ℕ[X]) (T : List Bool → ℕ),
    (∀ x, T x ≤ tp.eval x.length) ∧
      (∀ x, M.halted (M.run (T x) (M.init x))) ∧
        ∀ x, ∃ (tab rest : List (Option Bool)),
          (M.run (T x) (M.init x)).content
            = List.replicate (q.eval x.length) (some true) ++ tab ++ rest

/-- **反例 1（形式化）**：枚举机**拿不到** `TM.init` 给的「在家」初值 ——
`TM.init` 的左文恒空，而枚举起点要求左文 `[none]`。⇒ 初值必须由前置机造，
「枚举初值免费」是错的（`EnumLoop.init_ne_home`，逐字引用）。 -/
theorem no_free_init {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (x bs : List Bool) :
    (EnumLoop.loopTM B).init x ≠ EnumLoop.homeAt (Sum.inl B.start : Qb ⊕ Fin 6) bs :=
  EnumLoop.init_ne_home B x bs

/-- **枚举初值就是候选 0**：全 `false` 的 `m` 位串读作自然数 `0`（引 `Count.b2n_replicate_false`）。 -/
theorem enum_starts_at_zero (m : ℕ) : Count.b2n (List.replicate m false) = 0 :=
  Count.b2n_replicate_false m

/-! ### 缺件 2：lane 语义 = 忠实 oracle 答案（**不可用固定指数子机实现**）

`AskFaithful k M S nout i0 O` 里的 `S` 必须复现真答案
`upspaceOracle (tagEncode i z) = acceptsInSpace (enumSpaceDecider i).M z (|z|^{d_i}+d_i)`（`query_truth`），
而 `S` 的预算是**固定的** `|z|^D + D`。下面两条**已证**反例说明这条路走不通： -/

/-- **反例 2a（形式化）**：把指数截到常数 `D` 得到的是**另一个 oracle**
（`OracleAsk.upspaceOracleTrunc_ne`）。⇒ 「截断后照抄」不是忠实答复。 -/
theorem trunc_not_faithful (D : ℕ) :
    upspaceOracleTrunc D ≠ upspaceOracle :=
  upspaceOracleTrunc_ne D

/-- **反例 2b（形式化）**：对任何固定指数 `D`，都存在一台 `SpaceDecider`（带 `d`）
与一个长度 `≥ 2` 的 `z`，使真答案所需空间 `|z|^d + d` **严格超过** `|z|^D + D`。
也就是说：**单一固定预算的子机不可能忠实回答全部 tag**（这正是 `query_space_unbounded` 的内容，
本文件把它改写成「子机自己的预算」形态）。 -/
theorem no_fixed_budget_faithful (D : ℕ) :
    ∃ s : SpaceDecider, ∃ z : List Bool, 2 ≤ z.length ∧
      z.length ^ D + D < z.length ^ s.d + s.d := by
  obtain ⟨i, hi⟩ := enumSpaceDecider_d_unbounded D
  refine ⟨enumSpaceDecider i, [true, true], by simp, ?_⟩
  have hpow : (2 : ℕ) ^ D < 2 ^ (enumSpaceDecider i).d :=
    Nat.pow_lt_pow_right (by norm_num) hi
  have hlen : ([true, true] : List Bool).length = 2 := rfl
  rw [hlen]
  exact Nat.add_lt_add hpow hi

/-- **缺口 2 的精确结论**：若「固定指数子机」路线要忠实，则必须存在一个 `D`
使所有 tag 的答案都落在 `|z|^D + D` 内 —— 反例 2b 说这**对每个 `D` 都假**。 -/
theorem no_single_D_suffices : ¬ ∃ D : ℕ, ∀ (s : SpaceDecider) (z : List Bool),
    2 ≤ z.length → z.length ^ s.d + s.d ≤ z.length ^ D + D := by
  rintro ⟨D, hD⟩
  obtain ⟨s, z, hz, hlt⟩ := no_fixed_budget_faithful D
  exact absurd (hD s z hz) (by omega)

/-! ## 6. 独立性：`hsem` **不能**由 `hspace` / `hstep` / `hhalt` 推出

反例机：1 状态 1 字母、`start = accept`、一步不动就停（`acceptTM`）。
它的三条账全部平凡成立（`sp := C 1 + X`、`tp := 0`、`T := 0`），
但只要内层 OTM 是「一律拒绝」的那台（`enumDecider j = ⟨2,3,rejectOTM,0⟩`），
`sliceLang j q = ∅`，于是 `hsem` 必假（`[]` 是反例）。

⇒ `hsem` 是真数学内容，不是其余三条的推论。 -/

/-- 一律接受的 1 状态 1 字母机器：`start = accept`，停下来不动。 -/
def acceptTM : TM (Fin 1) (Fin 1) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

theorem acceptTM_init_state (x : List Bool) : (acceptTM.init x).state = acceptTM.accept := by
  cases x <;> rfl

/-- 内层 OTM 一律拒绝 ⇒ `sliceLang` 为空。 -/
theorem sliceLang_reject_eq_empty (j : ℕ) (q : ℕ[X])
    (hj : enumDecider j = ⟨2, 3, rejectOTM, 0⟩) : sliceLang j q = ∅ := by
  have hrel := relativeLang_reject_eq_empty j hj
  ext x
  rw [mem_sliceLang_iff_exists_relative]
  constructor
  · rintro ⟨y, -, hy⟩
    rw [hrel] at hy
    exact hy
  · intro h
    exact absurd h (by simp)

/-- **独立性定理**：三条账可同时成立，而 `hsem` 假。 -/
theorem hsem_not_implied (j : ℕ) (q : ℕ[X])
    (hj : enumDecider j = ⟨2, 3, rejectOTM, 0⟩) :
    ∃ (k K : ℕ) (M : TM (Fin k) (Fin K)) (sp tp : ℕ[X]) (T : List Bool → ℕ),
      1 ≤ k ∧ 1 ≤ K ∧
      (∀ x, ∀ i ≤ T x, (M.run i (M.init x)).space ≤ sp.eval x.length) ∧
      (∀ x, T x ≤ tp.eval x.length) ∧
      (∀ x, M.halted (M.run (T x) (M.init x))) ∧
      ¬ HSem j q M T := by
  refine ⟨1, 1, acceptTM, Polynomial.C 1 + Polynomial.X, 0, fun _ => 0,
    le_refl 1, le_refl 1, ?_, ?_, ?_, ?_⟩
  · intro x i hi
    have hi0 : i = 0 := by
      have hiz : i ≤ 0 := hi
      omega
    subst hi0
    have h1 : (acceptTM.init x).space ≤ x.length + 1 := by
      cases x with
      | nil => simp [TM.init, Cfg.space]
      | cons b bs => simp [TM.init, Cfg.space]; omega
    have he : (Polynomial.C 1 + Polynomial.X).eval x.length = 1 + x.length := by
      simp [Polynomial.eval_add]
    rw [he]
    show (acceptTM.init x).space ≤ 1 + x.length
    omega
  · intro x
    show 0 ≤ (0 : ℕ[X]).eval x.length
    simp
  · intro x
    exact Or.inl (acceptTM_init_state x)
  · intro hsem
    have hempty : sliceLang j q = ∅ := sliceLang_reject_eq_empty j q hj
    have hmem : ([] : List Bool) ∈ sliceLang j q := (hsem []).1 (acceptTM_init_state [])
    rw [hempty] at hmem
    exact hmem

end SelfRefSem
end PvsNP

/-! ## 7. 公理审计 -/

#print axioms PvsNP.SelfRefSem.mem_sliceLang_iff_exists_otm
#print axioms PvsNP.SelfRefSem.hsem_iff_enumSem
#print axioms PvsNP.SelfRefSem.incN_complete
#print axioms PvsNP.SelfRefSem.exists_candidate_iff
#print axioms PvsNP.SelfRefSem.loopSem_iff_exists_reject_candidate
#print axioms PvsNP.SelfRefSem.loopSem_iff_exists_otm
#print axioms PvsNP.SelfRefSem.hsem_of_loop_layer
#print axioms PvsNP.SelfRefSem.askRoundBK_run_accept_iff_lane
#print axioms PvsNP.SelfRefSem.askRoundBK_run_head_eq
#print axioms PvsNP.SelfRefSem.askRoundBK_run_accept_iff_laneYes
#print axioms PvsNP.SelfRefSem.askRoundBK_run_accept_iff_oracle
#print axioms PvsNP.SelfRefSem.no_free_init
#print axioms PvsNP.SelfRefSem.enum_starts_at_zero
#print axioms PvsNP.SelfRefSem.trunc_not_faithful
#print axioms PvsNP.SelfRefSem.no_fixed_budget_faithful
#print axioms PvsNP.SelfRefSem.no_single_D_suffices
#print axioms PvsNP.SelfRefSem.sliceLang_reject_eq_empty
#print axioms PvsNP.SelfRefSem.hsem_not_implied
