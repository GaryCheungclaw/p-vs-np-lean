/-
# E4 · 打印义务：**结论是「早已关闭」**（本轮复核 + 一个新角落）

## 先纠正前提（这条比任何新定理重要）
E3 审计写「唯一诚实缺口 = `PrintsExactQueryAt` 打印义务尚未对每个 `SpaceDecider` 构造」。
**这句是过期的。** 仓库里这条义务已经无条件关闭，连最终定理都早就躺在那里：

* `CollapseExactSmallRun.lean`：`smallOTM`（常数串发射器），`small_run_nil` / `small_run_one`
  专门覆盖 `|x| ≤ 1`；
* `CollapseExactBigDSmall.lean`：`bigOTM` 是派发机，`big_prints_nil` / `big_prints_one` /
  `big_prints_cons` 覆盖三种输入长；`:704` `printsExactQueryAt_big` 直接给出
  `PrintsExactQueryAt s (·^s.d + s.d)`（对每个 `x`，`cases x` 三分）；
  `:750` `ExactGapBigD_uncond : ExactGapBigD`（**零假设**）；
* `CollapseExactD0Final.lean:384` `ExactGapSmallD_final : ExactGapSmallD`（零假设）；
  `:388` `pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2`。

本轮实测（尊重锁，单文件）：
`lake env lean PvsNP/CollapseExactD0Final.lean` → **RC=0，1.84 s**；
`#print axioms pspace_subset_OracleP_unconditional_final` 只有
`[propext, Classical.choice, Quot.sound]`（见 `/tmp/pnp3/e4_d0final.log`）。

所以 E4 **没有缺口可补**。本文件只做两件仍然成立的事（都不冒充「补缺口」）：

1. `printsExactQueryAt_odo_nil`：**只靠 `odo` 机自己**把 `x = []` 跑通（`d ≥ 1`）——
   独立于 `smallOTM` 的第二条路，是新增事实。
2. `OneBitResidual → ExactGapBigD`（`exactGapBigD_of_oneBit`）：一条**真**条件式，
   「若 `odo` 机在两个一位输入上也正确，就不需要派发机」。
   ⚠️ `OneBitResidual` **不是当前缺口**（当前没有缺口），本文件也**不声称**它成立：
   `odoTM` 在 `n = 1` 时块内没有可翻转的 `1`（`tickL` 的 `k ∈ {0,…,n-1}` 退化），
   仓库为此另造 `smallOTM` —— 这本身就是它可能**不成立**的证据。

判据：零 sorry / 零 admit / 零新 axiom；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
未改任何已有 `.lean`。
-/

import PvsNP.CollapsePrinterExact
import PvsNP.CollapseExactD0Final

set_option maxHeartbeats 800000

namespace PvsNP

/-! ## §1 打印机本体（后面所有义务都用这一台） -/

/-- 里程表打印机：`odoTM d` 交出 `unary|x| ++ x ++ unary S`，`codeEmitOTM` 续上常数尾。 -/
abbrev odoPrinter (s : SpaceDecider) :
    OTM (Fin (2 * s.d + 31) ⊕ Fin ((codeTail s).length + 3)) Γ₅ :=
  (odoTM s.d).oseq (codeEmitOTM (codeTail s))

/-! ## §2 空输入：`x = []`（`d ≥ 1` 就够，不碰 `2 ≤ |x|` 那条链） -/

/-- **`x = []` 的精确打印**：`odoPrinter s` 在 `d + 2 + 1 + |codeTail s|` 步后停在询问态，
缓冲逐字 `codeQuery s [] (0^d + d)`。

证明只调 `odo_empty_run`（只要求 `1 ≤ d`）与 `odo_oseq_query`（只要求终点在询问态）。 -/
theorem printsExactQueryAt_odo_nil (s : SpaceDecider) (hd : 1 ≤ s.d) :
    ∃ (l : List Γ₅) (a : Γ₅) (r : List Γ₅),
      (odoPrinter s).orun codeOracle2 (s.d + 2 + 1 + (codeTail s).length)
          ((odoPrinter s).oinit ([] : List Bool)) =
        ⟨⟨(odoPrinter s).ask, l, a, r⟩, codeQuery s [] (0 ^ s.d + s.d)⟩ := by
  -- `0^d + d = d`（`d ≥ 1`）
  have hzero : 0 ^ s.d + s.d = s.d := by
    have h0 : 0 ^ s.d = 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : s.d ≠ 0) with ⟨k, hk⟩
      rw [hk]
      simp
    omega
  -- 核心 run：`odo_empty_run` 的缓冲正好是 `unary 0 ++ unary d`
  have hcore : (odoTM s.d).orun codeOracle2 (s.d + 2) ((odoTM s.d).oinit ([] : List Bool)) =
      ⟨⟨(odoTM s.d).ask, [], c0, []⟩,
        CodeBits.unary ([] : List Bool).length ++ ([] : List Bool)
          ++ CodeBits.unary (([] : List Bool).length ^ s.d + s.d)⟩ := by
    rw [show (odoTM s.d).oinit ([] : List Bool) = ⟨⟨oQ0 s.d, [], c0, []⟩, []⟩ from rfl]
    rw [show ([] : List Bool).length = 0 from rfl]
    rw [hzero]
    rw [odo_empty_run (d := s.d) hd codeOracle2]
    simp only [CodeBits.unary, List.nil_append, List.replicate, List.cons_append]
    rfl
  obtain ⟨l, a, r, hrun⟩ := odo_oseq_query (d := s.d) s ([] : List Bool) (s.d + 2) [] c0 [] hcore
  exact ⟨l, a, r, hrun⟩

/-! ## §3 剩余缺口：只差「两个一位输入」 -/

/-- 一位输入 `[b]` 在 `odoPrinter s` 上的**目标 run**（同一步数函数、同一台机器）。 -/
def OdoOneBitRun (s : SpaceDecider) (T₁ : ℕ → ℕ) (b : Bool) : Prop :=
  ∃ (l : List Γ₅) (a : Γ₅) (r : List Γ₅),
    (odoPrinter s).orun codeOracle2 (T₁ 1) ((odoPrinter s).oinit [b]) =
      ⟨⟨(odoPrinter s).ask, l, a, r⟩, codeQuery s [b] (1 ^ s.d + s.d)⟩

/-- **一个问题，不是缺口**：`d ≥ 3` 时 `odoPrinter s` 在两个一位输入上是否也停在询问态。

⚠️ 当前仓库**不需要**它（`ExactGapBigDSmall` 用 `smallOTM` 派发绕开了 `|x| ≤ 1`）；
本文件不声称它成立。若它成立，§5 就给出一个不用派发机的 `ExactGapBigD` 证明。 -/
def OneBitResidual : Prop :=
  ∀ s : SpaceDecider, 3 ≤ s.d → ∃ T₁ : ℕ → ℕ,
    PolyBoundedSteps T₁ ∧ OdoOneBitRun s T₁ false ∧ OdoOneBitRun s T₁ true

/-! ## §4 分段步数 + 组装 -/

/-- 分段步数：`n = 0`（空串）用 `d+2+1+|tail|`，`n = 1` 用 `T₁ 1`，
`n ≥ 2` 用里程表闭式 `odoTotalSteps d n + 1 + |tail|`。
（`0` 支写成 `d+2+1+…` 是为了与 `odo_oseq_query` 的步数字面一致。） -/
def odoPiecewiseSteps (s : SpaceDecider) (T₁ : ℕ → ℕ) : ℕ → ℕ :=
  fun n => if n = 0 then s.d + 2 + 1 + (codeTail s).length
           else if n = 1 then T₁ 1
           else odoTotalSteps s.d n + 1 + (codeTail s).length

@[simp] theorem odoPiecewiseSteps_zero (s : SpaceDecider) (T₁ : ℕ → ℕ) :
    odoPiecewiseSteps s T₁ 0 = s.d + 2 + 1 + (codeTail s).length := by
  simp [odoPiecewiseSteps]

@[simp] theorem odoPiecewiseSteps_one (s : SpaceDecider) (T₁ : ℕ → ℕ) :
    odoPiecewiseSteps s T₁ 1 = T₁ 1 := by
  simp [odoPiecewiseSteps]

theorem odoPiecewiseSteps_of_two {s : SpaceDecider} {T₁ : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n) :
    odoPiecewiseSteps s T₁ n = odoTotalSteps s.d n + 1 + (codeTail s).length := by
  unfold odoPiecewiseSteps
  split_ifs with h0 h1
  · omega
  · omega
  · rfl

/-- 分段步数仍是多项式（`n = 0, 1` 是常数，`n ≥ 2` 用 `printer_exact_steps_poly`）。 -/
theorem polyBoundedSteps_odoPiecewise (s : SpaceDecider) (T₁ : ℕ → ℕ)
    (hd : 3 ≤ s.d) (h₁ : PolyBoundedSteps T₁) :
    PolyBoundedSteps (odoPiecewiseSteps s T₁) := by
  obtain ⟨C₁, D₁, hC₁⟩ := h₁
  obtain ⟨CL, DL, hCL⟩ := printer_exact_steps_poly s hd
  refine ⟨max (s.d + 2 + 1 + (codeTail s).length) (max C₁ CL), max D₁ DL, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · rw [hn0, odoPiecewiseSteps_zero]
    simp only [Nat.zero_add, Nat.one_pow, Nat.mul_one]
    exact le_max_left _ _
  · rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [odoPiecewiseSteps_one]
      have hp : (1 + 1) ^ D₁ ≤ (1 + 1) ^ max D₁ DL :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have hCle : C₁ ≤ max (s.d + 2 + 1 + (codeTail s).length) (max C₁ CL) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      calc T₁ 1 ≤ C₁ * (1 + 1) ^ D₁ := hC₁ 1
        _ ≤ max (s.d + 2 + 1 + (codeTail s).length) (max C₁ CL)
              * (1 + 1) ^ max D₁ DL := Nat.mul_le_mul hCle hp
    · rw [odoPiecewiseSteps_of_two hge]
      have hp : (n + 1) ^ DL ≤ (n + 1) ^ max D₁ DL :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hCle : CL ≤ max (s.d + 2 + 1 + (codeTail s).length) (max C₁ CL) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      calc odoTotalSteps s.d n + 1 + (codeTail s).length ≤ CL * (n + 1) ^ DL := hCL n
        _ ≤ max (s.d + 2 + 1 + (codeTail s).length) (max C₁ CL)
              * (n + 1) ^ max D₁ DL := Nat.mul_le_mul hCle hp

/-! ### 复合机的接口事实（`ask/accept/reject` 全在右边那一半） -/

theorem odoPrinter_ask_ne_accept (s : SpaceDecider) :
    (odoPrinter s).ask ≠ (odoPrinter s).accept := by
  intro h
  have h2 : (codeEmitOTM (codeTail s)).ask = (codeEmitOTM (codeTail s)).accept := by
    have := congrArg (fun q : Fin (2 * s.d + 31) ⊕ Fin ((codeTail s).length + 3) =>
      match q with | Sum.inl _ => (codeEmitOTM (codeTail s)).ask | Sum.inr y => y) h
    simpa only [odoPrinter, OTM.oseq] using this
  have h3 : ((codeEmitOTM (codeTail s)).ask).val
      = ((codeEmitOTM (codeTail s)).accept).val := congrArg Fin.val h2
  have h4 : (codeTail s).length = (codeTail s).length + 1 := h3
  omega

theorem odoPrinter_ask_ne_reject (s : SpaceDecider) :
    (odoPrinter s).ask ≠ (odoPrinter s).reject := by
  intro h
  have h2 : (codeEmitOTM (codeTail s)).ask = (codeEmitOTM (codeTail s)).reject := by
    have := congrArg (fun q : Fin (2 * s.d + 31) ⊕ Fin ((codeTail s).length + 3) =>
      match q with | Sum.inl _ => (codeEmitOTM (codeTail s)).ask | Sum.inr y => y) h
    simpa only [odoPrinter, OTM.oseq] using this
  have h3 : ((codeEmitOTM (codeTail s)).ask).val
      = ((codeEmitOTM (codeTail s)).reject).val := congrArg Fin.val h2
  have h4 : (codeTail s).length = (codeTail s).length + 2 := h3
  omega

theorem odoPrinter_accept_ne_reject (s : SpaceDecider) :
    (odoPrinter s).accept ≠ (odoPrinter s).reject := by
  intro h
  have h2 : (codeEmitOTM (codeTail s)).accept = (codeEmitOTM (codeTail s)).reject := by
    have := congrArg (fun q : Fin (2 * s.d + 31) ⊕ Fin ((codeTail s).length + 3) =>
      match q with | Sum.inl _ => (codeEmitOTM (codeTail s)).accept | Sum.inr y => y) h
    simpa only [odoPrinter, OTM.oseq] using this
  have h3 : ((codeEmitOTM (codeTail s)).accept).val
      = ((codeEmitOTM (codeTail s)).reject).val := congrArg Fin.val h2
  have h4 : (codeTail s).length + 1 = (codeTail s).length + 2 := h3
  omega

/-! ## §5 主定理：一位缺口 ⇒ `ExactGapBigD` -/

/-- **`ExactGapBigD` 的替代拼法**（只对 `odo` 机成立的条件式）。

⚠️ 标签：这是**真**条件式，但**不是**当前缺口 —— 当前缺口为零
（`CollapseExactBigDSmall.ExactGapBigD_uncond` 已无条件）。本定理的用处只是记录一个
「不用派发机」的充分条件；`OneBitResidual` 是否成立未验证（见文件头）。

构造：同一台 `odoPrinter s`，状态重标定到 `Fin K`；步数取分段函数
`odoPiecewiseSteps s T₁`。三个输入分支分别用
`printsExactQueryAt_odo_nil`（`|x| = 0`）、`OneBitResidual`（`|x| = 1`）、
`printsExactQueryAt_odo`（`|x| ≥ 2`）。 -/
theorem exactGapBigD_of_oneBit (h : OneBitResidual) : ExactGapBigD := by
  intro s hd
  show PrintsExactQueryAt s (fun n => n ^ s.d + s.d)
  obtain ⟨T₁, hpoly₁, hfalse, htrue⟩ := h s hd
  let K : ℕ := Fintype.card (Fin (2 * s.d + 31) ⊕ Fin ((codeTail s).length + 3))
  let e : (Fin (2 * s.d + 31) ⊕ Fin ((codeTail s).length + 3)) ≃ Fin K := Fintype.equivFin _
  let M : OTM (Fin K) (Fin 5) := (odoPrinter s).reindex e
  refine ⟨K, 5, M, odoPiecewiseSteps s T₁,
    polyBoundedSteps_odoPiecewise s T₁ hd hpoly₁, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro hh
    exact odoPrinter_ask_ne_accept s (e.injective hh)
  · intro hh
    exact odoPrinter_ask_ne_reject s (e.injective hh)
  · intro hh
    exact odoPrinter_accept_ne_reject s (e.injective hh)
  · intro x
    -- 重标定搬运：机器与原机的 run 只差 `OCfg.reindex`
    have hstep : ∀ (y : List Bool) (t : ℕ) (l : List Γ₅) (a : Γ₅) (r : List Γ₅),
        t = odoPiecewiseSteps s T₁ y.length →
        (odoPrinter s).orun codeOracle2 t ((odoPrinter s).oinit y) =
          ⟨⟨(odoPrinter s).ask, l, a, r⟩, codeQuery s y (y.length ^ s.d + s.d)⟩ →
        (M.orun codeOracle2 (odoPiecewiseSteps s T₁ y.length) (M.oinit y)).cfg.state
            = M.ask ∧
        (M.orun codeOracle2 (odoPiecewiseSteps s T₁ y.length) (M.oinit y)).buf
            = codeQuery s y (y.length ^ s.d + s.d) := by
      intro y t l a r ht hrun
      have h1 : M.orun codeOracle2 t (M.oinit y) =
          OCfg.reindex e ⟨⟨(odoPrinter s).ask, l, a, r⟩,
            codeQuery s y (y.length ^ s.d + s.d)⟩ := by
        rw [OTMProof.reindex_oinit, OTMProof.reindex_orun, hrun]
      rw [← ht]
      exact ⟨by rw [h1]; rfl, by rw [h1]; rfl⟩
    rcases x with _ | ⟨b, bs⟩
    · -- `x = []`：新定理（`d ≥ 1` 足够）
      obtain ⟨l, a, r, hrun⟩ := printsExactQueryAt_odo_nil s (by omega)
      exact hstep [] (s.d + 2 + 1 + (codeTail s).length) l a r rfl hrun
    · rcases bs with _ | ⟨b', bs'⟩
      · -- `x = [b]`：这就是 `OneBitResidual` 的两个串
        cases b with
        | false =>
            obtain ⟨l, a, r, hrun⟩ := hfalse
            exact hstep [false] (T₁ 1) l a r rfl hrun
        | true =>
            obtain ⟨l, a, r, hrun⟩ := htrue
            exact hstep [true] (T₁ 1) l a r rfl hrun
      · -- `|x| ≥ 2`：现成 `printsExactQueryAt_odo`
        have hx2 : 2 ≤ (b :: b' :: bs').length := by simp
        obtain ⟨l, a, r, hrun⟩ := printsExactQueryAt_odo (d := s.d) hd s hx2
        refine hstep (b :: b' :: bs') (odoTotalSteps s.d (b :: b' :: bs').length
          + 1 + (codeTail s).length) l a r (odoPiecewiseSteps_of_two (T₁ := T₁) hx2) ?_
        simpa only [odoTotalSteps, Nat.add_assoc] using hrun

/-! ## §6 接到坍缩线 -/

/-- **条件版入口（历史形态，已被仓库超越）**：`ExactGapSmallD` + `OneBitResidual`
⇒ `PSPACE ⊆ P^{codeOracle2}`。现在两边都已有零假设版本，这条只留作对照。 -/
theorem pspace_subset_OracleP_of_oneBit (hA : ExactGapSmallD) (h : OneBitResidual) :
    PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_OracleP_unconditional hA (exactGapBigD_of_oneBit h)

/-! ## §6 机器收据：义务确实已经关闭 -/

/-- **E4 的收据**：`CollapseExactD0Final.lean:388` 的原定理原样重述——
`PSPACE ⊆ OracleP codeOracle2`，**零假设**。这不是本文件的新数学，是复核用的入口：
编译本文件即可同时打印它的公理足迹。 -/
theorem printObligation_closed : PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_OracleP_unconditional_final

end PvsNP

#print axioms PvsNP.printsExactQueryAt_odo_nil
#print axioms PvsNP.exactGapBigD_of_oneBit
#print axioms PvsNP.printObligation_closed
