/-
# L6：`PSPACE ⊆ OracleP codeOracle2` —— 拆成两段，缺口钉在一台机器上

链路：`PSPACE ⊆ OracleP codeOracle2`

  = `PSPACE ⊆ DSPACEStrict`（**未证，本文件 §4 把它等价成一条机器义务**）
    ∘ `DSPACEStrict ⊆ OracleP codeOracle2`（`CodeOracleStrict.DSPACEStrict_subset_OracleP_codeOracle2` 已绿）

本文件**不含新机器**，也不假装证了缺口。交付的是：

## §1 接受侧本来就停机

`haltsInSpace_of_accepts`：`acceptsInSpace M x S = true` ⇒ `HaltsInSpace M x S`。
（弱口径缺的那条只在**拒绝侧**：`x ∉ L` 时允许永不停机。）

## §2 严格口径 = 弱口径 + 全停机

`inSpaceStrictly_iff`：`InSpaceStrictly M L S ↔ InSpaceWeakly M L S ∧ ∀ x, HaltsInSpace M x (S x.length)`。
这条把 `ClockStrict` 的两种口径写成「语义 + 一条停机义务」，便于单独攻击停机那半。

## §3 空间指数可以随便抬

`pow_add_le_pow_add` + `dspaceStrict_raise_index`：严格见证的指数 `d` 换成更大的 `d'`
**判定完全不变**（`HaltsInSpace` 单调 + `acceptsInSpace_eq_of_le_of_halts`）。
所以缺口那一头不欠任何「指数正好」的账 —— `OracleP` 只关心时间多项式。

## §4 缺口定位（本文件的核心判断）

`pspace_subset_dspaceStrict_iff`：`PSPACE ⊆ DSPACEStrict` ⟺ `PSPACEHalting`，
即「每个 PSPACE 语言都有一台**在全输入上真停机**的见证机」。
`mem_dspaceStrict_of_halting` / `pspace_subset_oracleP_codeOracle2_of_clockedMachine`
把这条义务写成最好下手的形式：只要给出一台 `TM (Fin k) (Fin m)` 与一个 `d`，
使它在 `|x|^d + d` 空间内**处处停机**且判 `L`，主定理就落地。

`PSPACEHalting` **本文件没有证**（也不可能靠语义搬运证出来：这是一个真实的
「clocked 解释器」机器缺口，见 `../NOTES_L6_PSPACE.md` §缺口清单）。
所以主定理的两个版本都把它作为**显式前提**，绝不 sorry、绝不造假定理。

## §5 另一条同价路线（`BudgetGap` 的修法 (i)）

`ExactQueryPrinter s`：打印机吐**精确**预算 `|x|^s.d + s.d` 的查询（而不是链上的
`padLen` 超预算）。对每台 `SpaceDecider` 有它 ⇒ 主定理，且**完全绕开停机口径**
（`codeOracle2` 拿到的预算正是语言定义里的那个预算，弱语义即可）。
见 `pspace_subset_oracleP_codeOracle2_of_exactPrinter`。

判据：零 sorry / 零 admit；公理 ⊆ {propext, Classical.choice, Quot.sound}。
-/

import PvsNP.CodeOracleStrict
import PvsNP.ClockStrict
import PvsNP.SpaceAccount
import PvsNP.SpaceMono2

namespace PvsNP

open Polynomial

/-! ## §1 接受 ⇒ 停机 -/

/-- **弱口径的接受侧已经停了**：`acceptsInSpace = true` 就是「`runInSpace` 在预算内
走到接受态」，那本身就是一个 halted 格局。缺的只是拒绝侧。 -/
theorem haltsInSpace_of_accepts {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (S : ℕ)
    (h : acceptsInSpace M x S = true) : HaltsInSpace M x S := by
  unfold acceptsInSpace TM.acceptsInSpaceBound at h
  cases hrun : M.runInSpace S (configCount k m S) (M.init x) with
  | none => simp [hrun] at h
  | some c =>
    refine ⟨c, hrun, Or.inl ?_⟩
    exact of_decide_eq_true (by simpa [hrun] using h)

/-! ## §2 两种口径的分解 -/

/-- **严格 = 弱 + 处处停机**：把 `InSpaceStrictly` 拆成「语言判据」与「停机义务」两半。 -/
theorem inSpaceStrictly_iff {k m : ℕ} {M : TM (Fin k) (Fin m)} {L : Language}
    {S : ℕ → ℕ} :
    InSpaceStrictly M L S ↔
      InSpaceWeakly M L S ∧ ∀ x : List Bool, HaltsInSpace M x (S x.length) := by
  constructor
  · intro h
    exact ⟨fun x => (h x).2, fun x => (h x).1⟩
  · rintro ⟨hw, hh⟩ x
    exact ⟨hh x, hw x⟩

/-! ## §3 指数可以抬 -/

/-- 预算函数逐点单调：`a ≤ b ⇒ n^a + a ≤ n^b + b`（含 `n = 0` 的 `0^0 = 1` 边界）。 -/
theorem pow_add_le_pow_add {n a b : ℕ} (h : a ≤ b) : n ^ a + a ≤ n ^ b + b := by
  rcases Nat.eq_or_lt_of_le h with heq | hlt
  · rw [heq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- 底数 0
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · -- `a = 0`：左边 `0^0 + 0 = 1`
      have hb : 0 < b := by omega
      rw [Nat.pow_zero, Nat.zero_pow hb]
      omega
    · have h1 : (0 : ℕ) ^ a = 0 := Nat.zero_pow (by omega : 0 < a)
      have h2 : (0 : ℕ) ^ b = 0 := Nat.zero_pow (by omega : 0 < b)
      rw [h1, h2]
      omega
  · exact Nat.add_le_add (Nat.pow_le_pow_right hn h) h

/-- **指数可抬**：严格判定器的空间指数 `d` 换成更大的 `d'`，语言一字不变。 -/
theorem dspaceStrict_raise_index {s : SpaceDecider} {L : Language}
    (hs : InSpaceStrictly s.M L (fun n => n ^ s.d + s.d)) {d' : ℕ} (hd : s.d ≤ d') :
    InSpaceStrictly s.M L (fun n => n ^ d' + d') := by
  intro x
  have hS : x.length ^ s.d + s.d ≤ x.length ^ d' + d' := pow_add_le_pow_add hd
  obtain ⟨hhalt, hiff⟩ := hs x
  obtain ⟨c, hrun, hh⟩ := hhalt
  refine ⟨haltsInSpace_mono s.M x hS ⟨c, hrun, hh⟩, ?_⟩
  rw [acceptsInSpace_eq_of_le_of_halts s.M x hS hrun hh]
  exact hiff

/-! ## §4 缺口的精确形式 -/

/-- **缺口义务（语义版）**：每个 PSPACE 语言都有一台在整个输入空间上**真停机**的见证机。 -/
def PSPACEHalting : Prop :=
  ∀ L ∈ PSPACE, ∃ s : SpaceDecider,
    (∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) ∧
      InSpaceWeakly s.M L (fun n => n ^ s.d + s.d)

/-- **`PSPACE ⊆ DSPACEStrict` ⟺ 有全停机见证**：把缺口钉在停机那一条上。 -/
theorem pspace_subset_dspaceStrict_iff :
    PSPACE ⊆ DSPACEStrict ↔ PSPACEHalting := by
  constructor
  · intro h L hL
    obtain ⟨s, hs⟩ := h hL
    exact ⟨s, fun x => (hs x).1, strictly_imp_weakly hs⟩
  · intro h L hL
    obtain ⟨s, hhal, hw⟩ := h L hL
    exact ⟨s, fun x => ⟨hhal x, hw x⟩⟩

/-- **最好下手的机器形状**：给一台机 + 一个指数，只要它「在 `n^d+d` 内处处停机」且判 `L`，
就落进 `DSPACEStrict`（`SpaceDecider` 的 `d` 就是随手选的那个）。 -/
theorem mem_dspaceStrict_of_halting {k m : ℕ} (M : TM (Fin k) (Fin m)) (L : Language)
    (d : ℕ) (hhal : ∀ x : List Bool, HaltsInSpace M x (x.length ^ d + d))
    (hw : InSpaceWeakly M L (fun n => n ^ d + d)) : L ∈ DSPACEStrict :=
  ⟨⟨k, m, M, d⟩, fun x => ⟨hhal x, hw x⟩⟩

/-- **clocked 运行 ⇒ `DSPACEStrict`**：缺口那头最好下手的形式 ——
不必自己算 `d`、不必自己对齐 `configCount`；只要给出

* 空间账：`steps` 步内每步格数 `≤ |x|^d + d`；
* 停机：`steps |x|` 步后已 halted；
* 预算：`steps |x| ≤ configCount k m (|x|^d + d)`（限时版天然成立）；
* 判定：那一刻的接受态 ⟺ `x ∈ L`；

就有 `L ∈ DSPACEStrict`。语义全由 `SpaceAccount.acceptsInSpace_of_run` 与
`Clock.haltsInSpace_of_haltsInTime` 供给。 -/
theorem mem_dspaceStrict_of_clockedRun {k m : ℕ} (M : TM (Fin k) (Fin m)) (L : Language)
    (steps : ℕ → ℕ) (d : ℕ)
    (hspace : ∀ x : List Bool, ∀ i ≤ steps x.length,
      (M.run i (M.init x)).space ≤ x.length ^ d + d)
    (hhalt : ∀ x : List Bool, M.halted (M.run (steps x.length) (M.init x)))
    (hfit : ∀ x : List Bool, steps x.length ≤ configCount k m (x.length ^ d + d))
    (hdec : ∀ x : List Bool,
      ((M.run (steps x.length) (M.init x)).state = M.accept ↔ x ∈ L)) :
    L ∈ DSPACEStrict := by
  refine mem_dspaceStrict_of_halting M L d (fun x => ?_) (fun x => ?_)
  · exact haltsInSpace_of_haltsInTime M x (hfit x) (hhalt x) (hspace x)
  · rw [TM.acceptsInSpace_of_run M x (b := x.length ^ d + d) (S := x.length ^ d + d)
      (t := steps x.length) le_rfl (hspace x) rfl (hhalt x) (hfit x)]
    exact (hdec x).symm.trans (by simp)

/-- **主定理（前提 = 上面的机器义务）**：只要有「会停机的见证机」，整条链就通。 -/
theorem pspace_subset_oracleP_codeOracle2_of_dspaceStrict
    (h : PSPACE ⊆ DSPACEStrict) : PSPACE ⊆ OracleP codeOracle2 :=
  fun _ hL => DSPACEStrict_subset_OracleP_codeOracle2 (h hL)

/-- 主定理的语义版（前提写成 `PSPACEHalting`）。 -/
theorem pspace_subset_oracleP_codeOracle2_of_haltingWitness (h : PSPACEHalting) :
    PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_oracleP_codeOracle2_of_dspaceStrict (pspace_subset_dspaceStrict_iff.2 h)

/-- 主定理的机器版：**唯一剩的活**是造一台（任取指数 `d` 的）全停机判定机。 -/
theorem pspace_subset_oracleP_codeOracle2_of_clockedMachine
    (h : ∀ L ∈ PSPACE, ∃ (k m : ℕ) (M : TM (Fin k) (Fin m)) (d : ℕ),
      (∀ x : List Bool, HaltsInSpace M x (x.length ^ d + d)) ∧
        InSpaceWeakly M L (fun n => n ^ d + d)) :
    PSPACE ⊆ OracleP codeOracle2 := by
  refine pspace_subset_oracleP_codeOracle2_of_dspaceStrict ?_
  intro L hL
  obtain ⟨k, m, M, d, hhal, hw⟩ := h L hL
  exact mem_dspaceStrict_of_halting M L d hhal hw

/-- 主定理的 **clocked 机**版：义务直接写成「一台限步仿真机 + 四条账面」，
不需要拍脑袋找 `SpaceDecider` 的 `d`，也不需要预设 `HaltsInSpace`。 -/
theorem pspace_subset_oracleP_codeOracle2_of_clockedRun
    (h : ∀ L ∈ PSPACE, ∃ (k m : ℕ) (M : TM (Fin k) (Fin m)) (d : ℕ) (steps : ℕ → ℕ),
      (∀ x : List Bool, ∀ i ≤ steps x.length,
        (M.run i (M.init x)).space ≤ x.length ^ d + d) ∧
      (∀ x : List Bool, M.halted (M.run (steps x.length) (M.init x))) ∧
      (∀ x : List Bool, steps x.length ≤ configCount k m (x.length ^ d + d)) ∧
      (∀ x : List Bool, ((M.run (steps x.length) (M.init x)).state = M.accept ↔ x ∈ L))) :
    PSPACE ⊆ OracleP codeOracle2 := by
  refine pspace_subset_oracleP_codeOracle2_of_dspaceStrict ?_
  intro L hL
  obtain ⟨k, m, M, d, steps, hspace, hhalt, hfit, hdec⟩ := h L hL
  exact mem_dspaceStrict_of_clockedRun M L steps d hspace hhalt hfit hdec

/-! ## §5 另一条同价路线：精确预算打印机

`BudgetGap.naive_padLen_bridge_fails` 说明链上预算 `padLen` 接不到 `PSPACE` 口径
（大预算会把「拒绝」变「接受」）。修法 (i)：**改吐精确预算** `|x|^s.d + s.d`。
只要对每台 `SpaceDecider` 都有这样一台多项式时间 oracle 机，主定理即成立，
而且**完全不需要停机口径**（`codeOracle2` 点值等式给的就是语言定义里那个预算）。 -/

/-- **精确预算打印义务**：对 `SpaceDecider s`，存在多项式时间 oracle 机，
在 `codeOracle2` 下判定 `{x | acc(s.M, x, |x|^s.d + s.d)}`（查询自带同一台机器的代码
与**精确**预算）。 -/
def ExactQueryPrinter (s : SpaceDecider) : Prop :=
  ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (p : ℕ[X]),
    ODecidesInTime M codeOracle2
      {x : List Bool | acceptsInSpace s.M x (x.length ^ s.d + s.d) = true}
      (fun n => p.eval n)

/-- **主定理（精确预算路线）**：打印机义务 ⇒ `PSPACE ⊆ OracleP codeOracle2`。 -/
theorem pspace_subset_oracleP_codeOracle2_of_exactPrinter
    (h : ∀ s : SpaceDecider, ExactQueryPrinter s) :
    PSPACE ⊆ OracleP codeOracle2 := by
  rintro L ⟨s, hs⟩
  obtain ⟨k, m, M, p, hdec⟩ := h s
  refine ⟨k, m, M, p, fun x => ?_⟩
  obtain ⟨hhal, hiff⟩ := hdec x
  refine ⟨hhal, ?_⟩
  have h2 : (M.orun codeOracle2 (p.eval x.length) (M.oinit x)).cfg.state = M.accept ↔
      acceptsInSpace s.M x (x.length ^ s.d + s.d) = true := by
    simpa only [Set.mem_ofPred_eq] using hiff
  exact h2.trans (hs x).symm

/-- **整条 BGS 坍缩路线只剩两条具名义务**：把 `CodeOracleRoute.codeOracle_route_of_slice`
的 `hPS`（原本就是 `PSPACE ⊆ OracleP codeOracle2`）换成严格口径。 -/
theorem codeOracle_collapse_of_strict
    (hStrict : PSPACE ⊆ DSPACEStrict) (hSlice : SliceGapFor codeOracle2) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  codeOracle_route_of_slice (pspace_subset_oracleP_codeOracle2_of_dspaceStrict hStrict) hSlice

end PvsNP

#print axioms PvsNP.haltsInSpace_of_accepts
#print axioms PvsNP.inSpaceStrictly_iff
#print axioms PvsNP.pow_add_le_pow_add
#print axioms PvsNP.dspaceStrict_raise_index
#print axioms PvsNP.pspace_subset_dspaceStrict_iff
#print axioms PvsNP.mem_dspaceStrict_of_halting
#print axioms PvsNP.mem_dspaceStrict_of_clockedRun
#print axioms PvsNP.pspace_subset_oracleP_codeOracle2_of_dspaceStrict
#print axioms PvsNP.pspace_subset_oracleP_codeOracle2_of_haltingWitness
#print axioms PvsNP.pspace_subset_oracleP_codeOracle2_of_clockedMachine
#print axioms PvsNP.pspace_subset_oracleP_codeOracle2_of_clockedRun
#print axioms PvsNP.pspace_subset_oracleP_codeOracle2_of_exactPrinter
#print axioms PvsNP.codeOracle_collapse_of_strict
