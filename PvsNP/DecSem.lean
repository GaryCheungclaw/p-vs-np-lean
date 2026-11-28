import PvsNP.DecPad

/-!
# E7 判定语义：`decPTM` 落 accept ↔ `M` 在 `n` 步内接受

E6 交付了 `decP_acc` / `decP_rej`：**给定时钟点**（`M.run n` 恰在 `accept` / `reject`）时
`decPTM` 的落点。本文件把它升成语义等价：

* §0 `AcceptsWithin M c n := ∃ i ≤ n, (M.run i c).state = M.accept`——「`n` 步内接受」的
  真实语义；`acceptsWithin_iff_run` 说明它等价于「第 `n` 步在 `accept`」，用的是
  **`M` 的停机吸收性**（`TM.run_of_halted`），不是偷换。
* §1 `stepOk_geom`：把 `decP_acc` / `decP_rej` 的几何前提 `hok`（`∀ i < n, StepOk …`）
  从「`c = initPadR M j x`、`j ≥ n+1`、`M` 前 `n` 步没停」自动推出来。
* §2 `decP_accept_of_accepts`（⟸）：`M` 在 `n` 步内接受 ⇒ `decPTM` 落 accept。
  走「首次接受时刻 `i₀`」+ `decP_acc` + 停在接受后的吸收（把 `Σ_{i<i₀}` 补到 `Σ_{i<n}`）。
* §3 `decP_accept_imp`（⟹）：`decPTM` 落 accept ⇒ `M` 在 `n` 步内接受。反证：
  若前 `n` 步都不接受，则分「`n` 步内有停机」「没有停机」两支——
  前者首个停机点必是 `reject`（`sim_rej` 进 `Sum.inr 1` 后吸收），
  后者 `sim_iterate_acc` 给出镜像态 `Sum.inl (entry q v)`，再走一步也进不了 `Sum.inr 0`。
* §4 `decP_accept_iff`：两条合起来。
* §5 默认垫数 `j = n+3` 的两个 corollary（E6 的 `j = n+1` 在 `n < 2` 时不够 `3 ≤ j`）。

## ⚠ 空输入 `x = []`（E7 的 ④）：**未交付**，且不能靠现有链子

本条只覆盖 `x = b :: bs`。空输入不是「加个 `cases x`」就能补的：
`SetupTMRun.setupTM_run_syms` / `phaseA` 的前提是输入非空（`h₀ :: A`，`(h₀::A).length = m`），
而 `m = 0` 时 `setupTM` 走的是另一条路（实测推演）：

* 空输入的 `init [] = ⟨goL, [], hz, []⟩`；`inpB false = hz` 使它在带子上与「长度 1 的 `false`」同形，
  但机器参数是 `m = 0`，`rk (m+1) = rk 1` 只走一格、`lk (m+1) = lk 1` 直接落到内墙，
  于是 `mg 2` 时内墙与尾墙**相邻**（`Cf (mg 2) preP hs [hs]`，被搬段是**空表**），
  而 `margin_one` / `margin_one_cons` 都要求被搬段是 `s :: ss`。
* 之后 `rk (2W+1)` 把**尾墙**当第一个「输入格」读过去，`.exH 0` 走 `dExHZero`
  （写 `headcell W M.blank.val`）——终点带子确实等于 `TOut M W M.blank.val []`，语义上是对的；
* 但 `TOut` 里「格区」长度是 `3W`（`cellP cellP headcell`），而 `setupSteps` 的账按 `W*(m+2) = 2W` 算，
  所以 **`setupSteps M dflt W 0` 不等于空输入的实际路径步数**，整条 `decP_run_split` 的步数账都要重算。

补 ④ 需要新写：空段版的 margin（尾墙贴在头格上、被搬段是空表）、不依赖 `C.length = W*(m+2)` 的收尾段
（`phaseE` 的证明其实只用 `C.length + 4`，可机械地抽成一般版）、一个空输入的 `setupSteps` 与 setup 段运行定理，
再拼 `padL`/`padR`/`sim`（后三段本身对 `vs = []` 是全参数的，可直接复用）。
这属于新的机器级开发（估 2–3 小时），不是本文件的收尾工作。

零 sorry、零 admit。
-/

namespace PvsNP
namespace DecSem

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.SetupTM
open PvsNP.PadGrow
open PvsNP.SimRel
open PvsNP.SimBound
open PvsNP.SimInit
open PvsNP.RoundDyn
open PvsNP.StepAcc
open PvsNP.DecTM
open PvsNP.ShiftTM
open PvsNP.SimIterate
open PvsNP.DecPad

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {k K : ℕ}

/-! ## 0. 语义：`n` 步内接受 -/

/-- **「`M` 在 `n` 步内接受 `c`」**（真实语义：存在 `i ≤ n`，`M.run i c` 停在 `M.accept`）。 -/
def AcceptsWithin (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K)) (n : ℕ) : Prop :=
  ∃ i, i ≤ n ∧ (M.run i c).state = M.accept

/-- 接受态是停机态 ⇒ 走过接受点之后一直停在接受。 -/
theorem acceptsWithin_run_of_le {M : TM (Fin k) (Fin K)} {c : Cfg (Fin k) (Fin K)}
    {i j : ℕ} (hi : i ≤ j) (h : (M.run i c).state = M.accept) :
    (M.run j c).state = M.accept := by
  have hhalt : M.halted (M.run i c) := Or.inl h
  rw [show j = i + (j - i) from by omega, TM.run_add, TM.run_of_halted M hhalt]
  exact h

/-- **语义正规化**：「`n` 步内接受」⟺ 「第 `n` 步在 `M.accept`」。
（⟸ 取 `i = n`；⟹ 靠停机吸收性 `TM.run_of_halted`。不是偷换：两个方向都证了。） -/
theorem acceptsWithin_iff_run (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K)) (n : ℕ) :
    AcceptsWithin M c n ↔ (M.run n c).state = M.accept := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact acceptsWithin_run_of_le hi h
  · intro h
    exact ⟨n, le_rfl, h⟩

/-- 把「`M.init x` 上的语义」抬到「垫过的 `initPadR M j x` 上」（状态逐步相同）。 -/
theorem acceptsWithin_pad_iff (M : TM (Fin k) (Fin K)) (j n : ℕ) (x : List Bool) :
    AcceptsWithin M (M.init x) n ↔ AcceptsWithin M (initPadR M j x) n := by
  have hbase : Pad2 M j j (initPadR M j x) (M.init x) := pad2_initPadR M j x
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, ((pad2_run_info M hbase i).1).trans h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, ((pad2_run_info M hbase i).1).symm.trans h⟩

/-- `decPTM` 的总步数（`setup ▸ padL ▸ padR ▸ sim`；`sim` 段 `n` 轮 + 进出口一步）。 -/
def decPSteps (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n : ℕ) (b : Bool)
    (bs : List Bool) : ℕ :=
  setupSteps M dflt W m
    + (padLSteps M W j (M.inp b).val (bs.map fun c => (M.inp c).val)
      + (padRGSteps k W j
          (cellRegionL M W j (M.inp b).val (bs.map fun c => (M.inp c).val)).length
        + ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
            (M.run i (initPadR M j (b :: bs)))) + 1)))

/-! ## 1. 前提打包：`StepOk` 的几何自动成立 -/

/-- **`stepOk_geom`**：`j ≥ n+1`、`c_i = M.run i (initPadR M j x)`、`2k+1` 状态段、
`M` 前 `n` 步没停机 ⇒ 前 `n` 步每一步都满足 `StepOk`。

逐条几何前提为什么成立：
* `hj' : 2 ≤ jl'`：`pad2_run_info` 给出 `jl' ≥ j - i`；`j ≥ n+1`、`i < n` ⇒ `j - i ≥ 2`。
* `hjr : 1 ≤ jr'`：同理 `jr' ≥ j - i ≥ 2`。
* 左右带非空：`jl' ≥ 2` 给出左边至少两格、`jr' ≥ 1` 给出右边至少一格
  （`stepOk_pad2` 自己从 `Pad2` 的 `left/right` 等式拆出来）。
* `hq1/hq2`（不停在接受/拒绝）：`hnh` 逐点给。
* 符号与状态宽度：`hWg`/`hv` 用 `Fin K`/`Fin k` 的 `isLt`（`stepOk_pad2` 内部做）。
* `he`（状态段够长）：`P = 2k+1`、`q' < k ≤ 2k+1 - q`（`hP : 2k ≤ P`）。 -/
theorem stepOk_geom (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n j : ℕ) (x : List Bool)
    (hjn : n + 1 ≤ j) (hW : 3 ≤ W) (hK : K + 3 ≤ W)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x))) :
    ∀ i < n, StepOk M W (2 * k + 1) (M.run i (initPadR M j x)) := by
  intro i hi
  have hbase : Pad2 M j j (initPadR M j x) (M.init x) := pad2_initPadR M j x
  obtain ⟨hst, hhd, jl', jr', hb1, hb2, hb3, hb4, hlf, hrt⟩ := pad2_run_info M hbase i
  have hpad : Pad2 M jl' jr' (M.run i (initPadR M j x)) (M.run i (M.init x)) :=
    ⟨hst, hhd, hlf, hrt⟩
  exact stepOk_pad2 M W (2 * k + 1) hpad (by omega) (by omega) (by omega) hK (by omega)
    (hnh i hi)

/-! ## 2. 接受方向（⟸） -/

/-- **`decP_accept_of_accepts`**：`M` 在 `n` 步内接受输入 `b :: bs` ⇒ `decPTM` 落 accept。

证明走「首次接受时刻」`i₀`（`Nat.find`）：`i₀` 之前 `M` 没停过 ⇒ 几何全对（`stepOk_geom`）⇒
`decP_acc` 给出 `Σ_{i<i₀} costOf + 1` 步进 accept；接受态是 `decPTM` 的停机态，
再走到 `Σ_{i<n} costOf + 1` 步还是同一配置（`TM.run_of_halted`）。 -/
theorem decP_accept_of_accepts (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j) (hjn : n + 1 ≤ j)
    (hacc : AcceptsWithin M (M.init (b :: bs)) n) :
    ∃ T_final : List ΓH,
      (decPTM M dflt W m j).run (decPSteps M dflt W m j n b bs)
        ((decPTM M dflt W m j).init (b :: bs))
      = ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩ := by
  classical
  have hacc' : AcceptsWithin M (initPadR M j (b :: bs)) n :=
    (acceptsWithin_pad_iff M j n (b :: bs)).mp hacc
  simp only [AcceptsWithin] at hacc'
  obtain ⟨i₁, hi₁le, hi₁P⟩ := hacc'
  -- 首次接受时刻（`Nat.find` 直接作用在状态等式上）
  have hex : ∃ t, (M.run t (initPadR M j (b :: bs))).state = M.accept := ⟨i₁, hi₁P⟩
  set i₀ : ℕ := Nat.find hex with hi₀def
  have hPi₀ : (M.run i₀ (initPadR M j (b :: bs))).state = M.accept := Nat.find_spec hex
  have hi₀le : i₀ ≤ n := le_trans (Nat.find_min' hex hi₁P) hi₁le
  have hmin : ∀ t < i₀, (M.run t (initPadR M j (b :: bs))).state ≠ M.accept :=
    fun t ht => Nat.find_min hex ht
  -- `i₀` 之前没停机（否则吸收性把它拖到 `i₀`，与 `hmin` / 不接受矛盾）
  have hnh : ∀ t < i₀, ¬ M.halted (M.run t (M.init (b :: bs))) := by
    intro t ht hhalt
    rcases hhalt with ha | hr
    · have hpad : (M.run t (initPadR M j (b :: bs))).state = M.accept :=
        ((pad2_run_info M (pad2_initPadR M j (b :: bs)) t).1).trans ha
      exact hmin t ht hpad
    · have hfix : M.run i₀ (M.init (b :: bs)) = M.run t (M.init (b :: bs)) := by
        rw [show i₀ = t + (i₀ - t) from by omega, TM.run_add, TM.run_of_halted M (Or.inr hr)]
      -- `hPi₀` 在垫过的带上；搬到 `M.init` 带上
      have hacc_i : (M.run i₀ (M.init (b :: bs))).state = M.accept :=
        ((pad2_run_info M (pad2_initPadR M j (b :: bs)) i₀).1).symm.trans hPi₀
      -- 于是 `M.accept = M.reject`，反向推出 `t` 也是接受，与 `hmin` 矛盾
      have heq : M.accept = M.reject := by
        rw [← hacc_i, hfix]
        exact hr
      have hpad : (M.run t (initPadR M j (b :: bs))).state = M.accept :=
        ((pad2_run_info M (pad2_initPadR M j (b :: bs)) t).1).trans (hr.trans heq.symm)
      exact hmin t ht hpad
  have hok : ∀ t < i₀, StepOk M W (2 * k + 1) (M.run t (initPadR M j (b :: bs))) :=
    stepOk_geom M dflt W i₀ j (b :: bs) (by omega) hW hK hnh
  obtain ⟨T_final, hT⟩ :=
    decP_acc M dflt W m j i₀ b bs hlen hW hK hj hok hPi₀
  refine ⟨T_final, ?_⟩
  -- 把步数从 `Σ_{i<i₀} + 1` 补到 `Σ_{i<n} + 1`（接受态吸收）
  have hle : (∑ i ∈ Finset.range i₀, costOf W (2 * k + 1) M
        (M.run i (initPadR M j (b :: bs))))
      ≤ (∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
        (M.run i (initPadR M j (b :: bs)))) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · exact Finset.range_subset_range.mpr hi₀le
    · intro x _ _; exact Nat.zero_le _
  have hsplit : decPSteps M dflt W m j n b bs
      = (setupSteps M dflt W m
          + (padLSteps M W j (M.inp b).val (bs.map fun c => (M.inp c).val)
            + (padRGSteps k W j
                (cellRegionL M W j (M.inp b).val (bs.map fun c => (M.inp c).val)).length
              + ((∑ i ∈ Finset.range i₀, costOf W (2 * k + 1) M
                  (M.run i (initPadR M j (b :: bs)))) + 1))))
        + (decPSteps M dflt W m j n b bs
          - (setupSteps M dflt W m
            + (padLSteps M W j (M.inp b).val (bs.map fun c => (M.inp c).val)
              + (padRGSteps k W j
                  (cellRegionL M W j (M.inp b).val (bs.map fun c => (M.inp c).val)).length
                + ((∑ i ∈ Finset.range i₀, costOf W (2 * k + 1) M
                    (M.run i (initPadR M j (b :: bs)))) + 1))))) := by
    simp only [decPSteps]; omega
  rw [hsplit, TM.run_add, hT]
  exact TM.run_of_halted _ (Or.inl (show (Sum.inl (Sum.inr (Sum.inr (0 : Fin 2)))
      : StT k K) = (decPTM M dflt W m j).accept from (decPTM_accept M dflt W m j).symm)) _

/-! ## 3. 排他方向（⟹） -/

/-- 从 `entry q v`（`q ≠ M.accept`）走一步进不了 `stepAccTM` 的接受态 `Sum.inr 0`。 -/
theorem stepAcc_step_not_acc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (L1 T : List ΓH) (hq : q ≠ M.accept) :
    ((stepAccTM M dflt W n').step
        (⟨Sum.inl (StR.entry q v), L1, hs, T⟩ : Cfg (StA k K) ΓH)).state ≠ Sum.inr 0 := by
  have hnh : ¬ (stepAccTM M dflt W n').halted
      (⟨Sum.inl (StR.entry q v), L1, hs, T⟩ : Cfg (StA k K) ΓH) := by
    unfold TM.halted
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  rw [stepAccTM_step_eq M dflt W n' _ hnh]
  by_cases h2 : q = M.reject
  · rw [stepAccδ_rej M dflt W q v hs hq h2]
    intro hc
    exact absurd (Sum.inr.inj hc) (by decide)
  · rw [stepAccδ_entry_go M dflt W q v hs hq h2]
    intro hc
    exact Sum.inl_ne_inr hc

/-- **`decP_accept_imp`**：`decPTM` 落 accept ⇒ `M` 在 `n` 步内接受（逆否形式）。 -/
theorem decP_accept_imp (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j) (hjn : n + 1 ≤ j)
    (hdec : M.accept ≠ M.reject)
    (hnacc : ¬ AcceptsWithin M (M.init (b :: bs)) n) :
    ∀ T_final : List ΓH,
      (decPTM M dflt W m j).run (decPSteps M dflt W m j n b bs)
        ((decPTM M dflt W m j).init (b :: bs))
      ≠ ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩ := by
  classical
  intro T_final hcontra
  have hbase : Pad2 M j j (initPadR M j (b :: bs)) (M.init (b :: bs)) :=
    pad2_initPadR M j (b :: bs)
  -- 语义搬到垫过的配置上
  have hnacc' : ∀ i ≤ n, (M.run i (initPadR M j (b :: bs))).state ≠ M.accept := by
    intro i hi h
    exact hnacc ⟨i, hi, ((pad2_run_info M hbase i).1).symm.trans h⟩
  -- 拆开 `decPTM` 的运行：剩下的是 `stepAccTM` 跑 `Σ_{i<n} + 1` 步
  have hsplit := decP_run_split M dflt W m j
    (2 * k + 1 - (initPadR M j (b :: bs)).state.val) b bs hlen hW hK hj
    ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M (M.run i (initPadR M j (b :: bs)))) + 1)
  have hstate : ((stepAccTM M dflt W (2 * k + 1 - (initPadR M j (b :: bs)).state.val)).run
        ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
          (M.run i (initPadR M j (b :: bs)))) + 1)
        (⟨Sum.inl (StR.entry M.start (M.inp b)), [], hs,
          TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)⟩
            : Cfg (StA k K) ΓH)).state = Sum.inr 0 := by
    set S : ℕ := setupSteps M dflt W m
        + (padLSteps M W j (M.inp b).val (bs.map fun c => (M.inp c).val)
          + (padRGSteps k W j
              (cellRegionL M W j (M.inp b).val (bs.map fun c => (M.inp c).val)).length
            + ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
                (M.run i (initPadR M j (b :: bs)))) + 1))) with hSdef
    have hrun : (decPTM M dflt W m j).run S ((decPTM M dflt W m j).init (b :: bs))
        = ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩ := by
      rw [show S = decPSteps M dflt W m j n b bs from by simp only [decPSteps, hSdef]]
      exact hcontra
    rw [hsplit] at hrun
    have hst := congrArg Cfg.state hrun
    simp only [upA] at hst
    exact Sum.inr.inj (Sum.inl.inj hst)
  -- 反证：前 `n` 步都不接受 ⇒ 模拟态不可能是 `Sum.inr 0`
  -- 关键准备：`Rep` 与 `entry` 入口对齐（同 `decP_acc`）
  have hright : (M.init (b :: bs)).right.map Fin.val = bs.map (fun c => (M.inp c).val) := by
    show (List.map M.inp bs).map Fin.val = bs.map (fun c => (M.inp c).val)
    rw [List.map_map]; rfl
  have hrep : Rep W (2 * k + 1 - (initPadR M j (b :: bs)).state.val)
      (initPadR M j (b :: bs)) []
      (TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)) := by
    have h := rep_after_pad M W j (b :: bs)
    rw [hright, show (M.init (b :: bs)).head.val = (M.inp b).val from rfl] at h
    exact h
  by_cases hhalt : ∃ t, t ≤ n ∧ M.halted (M.run t (M.init (b :: bs)))
  · -- 支 ①：`n` 步内停过机。首个停机点必是 reject（否则早接受）。
    -- 首个停机点（用 `Nat.find` 直接作用在 `halted` 上，不包一层 `P`）
    have hex : ∃ t, M.halted (M.run t (M.init (b :: bs))) := by
      obtain ⟨t, htle, ht⟩ := hhalt; exact ⟨t, ht⟩
    set t₀ : ℕ := Nat.find hex with ht₀def
    have ht₀P : M.halted (M.run t₀ (M.init (b :: bs))) := Nat.find_spec hex
    have ht₀le : t₀ ≤ n := by
      obtain ⟨t, htle, ht⟩ := hhalt
      exact le_trans (Nat.find_min' hex ht) htle
    have ht₀min : ∀ t < t₀, ¬ M.halted (M.run t (M.init (b :: bs))) :=
      fun t ht => Nat.find_min hex ht
    have hrej : (M.run t₀ (M.init (b :: bs))).state = M.reject := by
      unfold TM.halted at ht₀P
      rcases ht₀P with ha | hr
      · exact absurd ((pad2_run_info M hbase t₀).1.trans ha) (hnacc' t₀ ht₀le)
      · exact hr
    have hnh : ∀ t < t₀, ¬ M.halted (M.run t (M.init (b :: bs))) := ht₀min
    have hok : ∀ t < t₀, StepOk M W (2 * k + 1) (M.run t (initPadR M j (b :: bs))) :=
      stepOk_geom M dflt W t₀ j (b :: bs) (by omega) hW hK hnh
    have hstop : (M.run t₀ (initPadR M j (b :: bs))).state = M.reject := by
      rw [(pad2_run_info M hbase t₀).1]; exact hrej
    obtain ⟨Tj, hTj⟩ := decP_rej M dflt W m j t₀ b bs hlen hW hK hj hdec hok hstop
    -- 拒绝态吸收：`t₀` 之后的步数不改变状态
    have hle : (∑ i ∈ Finset.range t₀, costOf W (2 * k + 1) M
          (M.run i (initPadR M j (b :: bs))))
        ≤ (∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
          (M.run i (initPadR M j (b :: bs)))) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact Finset.range_subset_range.mpr ht₀le
      · intro x _ _; exact Nat.zero_le _
    set Sj : ℕ := setupSteps M dflt W m
        + (padLSteps M W j (M.inp b).val (bs.map fun c => (M.inp c).val)
          + (padRGSteps k W j
              (cellRegionL M W j (M.inp b).val (bs.map fun c => (M.inp c).val)).length
            + ((∑ i ∈ Finset.range t₀, costOf W (2 * k + 1) M
                (M.run i (initPadR M j (b :: bs)))) + 1))) with hSjdef
    have hsplitj : decPSteps M dflt W m j n b bs = Sj + (decPSteps M dflt W m j n b bs - Sj) := by
      simp only [decPSteps, hSjdef]; omega
    have hrun : (decPTM M dflt W m j).run (decPSteps M dflt W m j n b bs)
        ((decPTM M dflt W m j).init (b :: bs)) = ⟨Sum.inl (Sum.inr (Sum.inr 1)), [], hs, Tj⟩ := by
      rw [hsplitj, TM.run_add, hTj]
      exact TM.run_of_halted _ (Or.inr (show (Sum.inl (Sum.inr (Sum.inr (1 : Fin 2)))
        : StT k K) = (decPTM M dflt W m j).reject from (decPTM_reject M dflt W m j).symm)) _
    rw [hrun] at hcontra
    -- `Sum.inl (Sum.inr (Sum.inr 1)) ≠ Sum.inl (Sum.inr (Sum.inr 0))`（`Fin 2` 里 `1 ≠ 0`）
    have hst := congrArg Cfg.state hcontra
    exact absurd (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hst))) (by decide)
  · -- 支 ②：前 `n` 步都没停机 ⇒ 模拟态是镜像 `Sum.inl (entry q v)`，`q ≠ accept`。
    have hnh : ∀ t < n, ¬ M.halted (M.run t (M.init (b :: bs))) := by
      intro t ht hcon
      exact hhalt ⟨t, by omega, hcon⟩
    have hok : ∀ t < n, StepOk M W (2 * k + 1) (M.run t (initPadR M j (b :: bs))) :=
      stepOk_geom M dflt W n j (b :: bs) (by omega) hW hK hnh
    -- 一步之遥：先跑到 `Σ_{i<n}`（镜像态），再走一步
    have hsplit2 : (∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
          (M.run i (initPadR M j (b :: bs)))) + 1
        = (∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
            (M.run i (initPadR M j (b :: bs)))) + 1 := rfl
    obtain ⟨Tn, hrepn, heqn⟩ :=
      sim_iterate_acc M dflt W (2 * k + 1) (initPadR M j (b :: bs)) []
        (TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)) n hrep
        (by omega) hok
    rw [show (⟨Sum.inl (StR.entry M.start (M.inp b)), [], hs,
          TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)⟩ : Cfg (StA k K) ΓH)
        = ⟨Sum.inl (StR.entry (initPadR M j (b :: bs)).state (initPadR M j (b :: bs)).head), [], hs,
            TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)⟩ from rfl] at hstate
    rw [hsplit2, TM.run_add, heqn] at hstate
    have hqn : (M.run n (initPadR M j (b :: bs))).state ≠ M.accept := hnacc' n le_rfl
    exact stepAcc_step_not_acc M dflt W (2 * k + 1 - (initPadR M j (b :: bs)).state.val)
      (M.run n (initPadR M j (b :: bs))).state (M.run n (initPadR M j (b :: bs))).head
      [] Tn hqn hstate

/-- **`decP_accept_iff`**：`decPTM` 落 accept ⟺ `M` 在 `n` 步内接受（同一时钟 `n`、同一总步数）。 -/
theorem decP_accept_iff (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j) (hjn : n + 1 ≤ j)
    (hdec : M.accept ≠ M.reject) :
    (∃ T_final : List ΓH,
        (decPTM M dflt W m j).run (decPSteps M dflt W m j n b bs)
          ((decPTM M dflt W m j).init (b :: bs))
        = ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩)
      ↔ AcceptsWithin M (M.init (b :: bs)) n := by
  constructor
  · rintro ⟨T, hT⟩
    by_contra hno
    exact decP_accept_imp M dflt W m j n b bs hlen hW hK hj hjn hdec hno T hT
  · exact decP_accept_of_accepts M dflt W m j n b bs hlen hW hK hj hjn

/-! ## 4. 默认垫数：`j = n + 3`（保证 `3 ≤ j` 且 `n + 1 ≤ j`） -/

/-- 垫数取 `j = n+3` 时的接受方向（E6 的 `j = n+1` 在 `n < 2` 时不够 `3 ≤ j`，故取 `n+3`）。 -/
theorem decP_accept_of_accepts_default (M : TM (Fin k) (Fin K)) (dflt : Fin K)
    (W m n : ℕ) (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W)
    (hacc : AcceptsWithin M (M.init (b :: bs)) n) :
    ∃ T_final : List ΓH,
      (decPTM M dflt W m (n + 3)).run (decPSteps M dflt W m (n + 3) n b bs)
        ((decPTM M dflt W m (n + 3)).init (b :: bs))
      = ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩ :=
  decP_accept_of_accepts M dflt W m (n + 3) n b bs hlen hW hK (by omega) (by omega) hacc

/-- 垫数取 `j = n+3` 时的完整语义等价。 -/
theorem decP_accept_iff_default (M : TM (Fin k) (Fin K)) (dflt : Fin K)
    (W m n : ℕ) (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hdec : M.accept ≠ M.reject) :
    (∃ T_final : List ΓH,
        (decPTM M dflt W m (n + 3)).run (decPSteps M dflt W m (n + 3) n b bs)
          ((decPTM M dflt W m (n + 3)).init (b :: bs))
        = ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩)
      ↔ AcceptsWithin M (M.init (b :: bs)) n :=
  decP_accept_iff M dflt W m (n + 3) n b bs hlen hW hK (by omega) (by omega) hdec

end DecSem
end PvsNP
