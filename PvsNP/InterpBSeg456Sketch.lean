import PvsNP.InterpBSeg3
import PvsNP.InterpBStep1
import PvsNP.Interp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# L190 · 段 4–6 判定卡 + 骨架（**不是**证明交付）

详见 `NOTES_L190_SEG456.md`。本文件只做三件事：

1. **判定用的两本账**（都在仓库里已无条件可得，这里给成可直接引用的形状）：
   * 空间：`budget_forces_space_slack`（接口的预算前提本身蕴含 `d < e`，即峰值界里
     有多项式级余量，常数开销放得下）＋ `glueCfg_space`（三区布局的空间开销是
     **常数 2 格**，不是 `Θ(L)`）；
   * 步数：`step_budget_closed`（外层 `T` 步 × 每步成本 `C` 被同一空间界下常数放大的
     `configCount` 吸收，逐字是 `InterpBStep1.budget_absorb`）；
     `saturation_closed`（反方向 iff 的唯一数学输入：配置计数饱和）。
2. **判定结论**（NOTES §2–§3）：段 4–6 的原划分**不成立**；剩余义务只剩**一件**——
   `Seg2MachinePending`（整机 `s.M`）。`InitPhaseSpec` / `AnswerPhaseSpec` 是它的
   分解辅助，不是接口以外的额外字段。**单带模型够用**，不需要换多带模型。
3. **骨架**：剩余义务写成 `def … : Prop`（`Residual`），并真证
   「第一件 ⇒ `InlineSimSpecB_weak`」。

零 `sorry` / zero `admit`；未证的东西一律写成 `Prop`，不冒充定理。
-/

namespace PvsNP
namespace InterpBSeg456

/-! ## §1 空间账：预算前提强制 `d < e`（余量存在） -/

/-- `askCells` 恒有常数下界 4（来自 `simCells` 定义里的 `+ 4` 项，与 `k, m, S` 无关）。 -/
theorem askCells_ge_four (sA : SpaceDecider) (ℓ : ℕ) : 4 ≤ askCells sA ℓ := by
  unfold askCells
  unfold simCells
  exact Nat.le_add_left 4 _

/-- **接口前提强制严格余量**：若 `(n^d+d) + askCells sA (n^d+d) ≤ n^e+e` 对所有 `n`
成立，则 `d < e`。
证明只看 `n = 0`：左边至少 `d + 4`（`0^d` 只可能是 `0` 或 `1`），右边最多 `max 1 e`。
用途：段 5 的「每步多项式成本」需要 `e > d` 才能被 `(Γ+1)^{n^e}` 这类指数项吃掉。 -/
theorem budget_forces_space_slack (sA : SpaceDecider) (d e : ℕ)
    (h : ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) ≤ n ^ e + e) : d < e := by
  have h0 := h 0
  have h4 : 4 ≤ askCells sA (0 ^ d + d) := askCells_ge_four sA _
  have hleft : d + 4 ≤ (0 ^ d + d) + askCells sA (0 ^ d + d) := by
    calc d + 4 ≤ d + askCells sA (0 ^ d + d) := Nat.add_le_add_left h4 d
      _ ≤ (0 ^ d + d) + askCells sA (0 ^ d + d) := by
          exact Nat.add_le_add_right (Nat.le_add_left d (0 ^ d)) _
  have hright : (0 : ℕ) ^ e + e ≤ max 1 e := by
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; simp
    · rw [Nat.zero_pow he]; omega
  have hkey : d + 4 ≤ max 1 e := le_trans (le_trans hleft h0) hright
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    have h1 : max 1 (0 : ℕ) = 1 := by decide
    rw [h1] at hkey
    omega
  · omega

/-! ## §2 空间账：三区布局的常数开销（单带够用的空间侧证据） -/

/-- **三区布局**：`a`（区 1）· 分隔 `x` · `b`（区 2）· 分隔 `y` · `c`（区 3），读头在 `x`。
模拟器的带就是这种形状：外层区 / 内层（位打包）区 / 应答区，区之间用标记隔开。 -/
def glueCfg {K Γ : Type} (q : K) (a : List Γ) (x : Γ) (b : List Γ) (y : Γ)
    (c : List Γ) : Cfg K Γ where
  state := q
  left := a
  head := x
  right := b ++ y :: c

/-- **常数开销**：三区布局的空间 = 三段长 + 2（两个分隔格），**与段长无关**。
⇒ 「两区/三区同时可见」不需要多带：单带上并排摆，空间只多 2 格。 -/
theorem glueCfg_space {K Γ : Type} (q : K) (a : List Γ) (x : Γ) (b : List Γ) (y : Γ)
    (c : List Γ) :
    (glueCfg q a x b y c).space = a.length + b.length + c.length + 2 := by
  unfold glueCfg Cfg.space
  simp [List.length_append]
  omega

/-! ## §3 步数账：多项式/指数成本被同一空间界的 `configCount` 吸收 -/

/-- **步数账已无条件闭合**（逐字是 `InterpBStep1.budget_absorb`，此处给成判定卡口径）：
外层至多 `configCount k m S` 步，每步成本 `C` 满足 `C+1 ≤ configCount kA mA S`，
则总步数 `≤ configCount K M S`，且 `K, M` 只放大**常数倍**、`S` **不变**。
关键读法：`acceptsInSpace` 的步预算是指数级的 `configCount`，所以 `Θ(L·n)` 的搬运成本
**本来就不构成障碍**——「线性步数」从来不是 `InlineSimSpecB_weak` 的要求。 -/
theorem step_budget_closed {k m kA mA S T C : ℕ}
    (hT : T ≤ configCount k m S) (hC : C + 1 ≤ configCount kA mA S) :
    T * (C + 1) ≤ configCount ((k + 1) * (kA + 1)) (4 * (m + 1) * (mA + 1)) S :=
  budget_absorb hT hC

/-- **反方向 iff 的唯一数学输入**：跑满 `configCount` 步未接受就永不再接受。
（已无条件存在于 `Interp.acceptsInSpaceBound_configCount`；此处重述以便骨架直接引用。） -/
theorem saturation_closed {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (S t' : ℕ)
    (ht : configCount k m S ≤ t') :
    M.acceptsInSpaceBound x S t' = M.acceptsInSpaceBound x S (configCount k m S) :=
  acceptsInSpaceBound_configCount M x S t' ht

/-- 空间峰值预算（松量版，无条件）：`(n^d+d)+askCells+C ≤ n^e+e` 恒可满足。 -/
theorem space_peak_closed (sA : SpaceDecider) (d C : ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) + C ≤ n ^ e + e :=
  peak_space_poly_slack sA d C

/-! ## §4 剩余义务（三件，写 `def … : Prop`；**均未兑现**）

段 4–6 的原划分（4=初始化/5=单步/6=写回）作为**工程分期**仍可用，作为**义务划分**不成立：
真正的接口义务是「一台机 + 两个方向」。下面三件里只有第一件是接口硬需求。 -/

/-- **段 4 的实质**（= `Seg1InitPending` 的别名）：`s.init x` 在 `O(|x|)` 步内走到编码配置。
它是整机 `s.M` 的**初始化相**，不是接口以外的字段（接口只谈 `s.M.init x`）。 -/
def InitPhaseSpec : Prop := InterpBSeg2Assemble.Seg1InitPending

/-- **段 5 的实质**（= `Seg2Machine` 的别名）：整机 `s.M` —— 逐位模拟 + 询问当场跑 `sA`
+ 相位记账，声明空间**恰**取 `E`（不能放松成 `≤ E`，理由见 `BudgetGap` 的反例）。
这是段 4–6 唯一挡在接口前面的东西。 -/
def StepPhaseSpec (k m : ℕ) (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider)
    (d C E : ℕ) : Prop :=
  InterpBSeg2Assemble.Seg2Machine k m M sA d C E

/-- **段 6 的实质**（内容层）：写回后区段内容能解码回内层纸带、且预算线性。
状态层已由 L187（`seg3WritebackPending_holds`）无条件兑现。 -/
def AnswerPhaseSpec (m B : ℕ) : Prop := InterpBSeg3.Seg3ContentRelocateSpec m B

/-- **剩余工作一览**：三件合取。
⚠️ `Residual` **不是**「接口的最小前提」——它比接口强（多要了初始化/写回两条分解命题）。
接口只需第一件（见 `inlineWeak_of_residual`）。 -/
def Residual : Prop :=
  InterpBSeg2Assemble.Seg2MachinePending
    ∧ InterpBSeg2Assemble.Seg1InitPending
    ∧ InterpBSeg3.Seg3AssemblePending

/-! ## §5 骨架的收口（真证） -/

/-- 第一件（整机义务）⇒ 接口。**真证**，一行引用 L185 的总装。 -/
theorem inlineWeak_of_machine (h : InterpBSeg2Assemble.Seg2MachinePending) :
    InlineSimSpecB_weak :=
  InterpBSeg2Assemble.inlineWeak_of_pending h

/-- `Residual` ⇒ 接口（丢掉两件分解辅助，只用第一件）。 -/
theorem inlineWeak_of_residual (h : Residual) : InlineSimSpecB_weak :=
  inlineWeak_of_machine h.1

/-- 接口 ⇒ `SpaceInterpB`（下游消费，逐字引用；`s.d = e` 在上游已被丢弃）。 -/
theorem spaceInterpB_of_residual {A : List Bool → Bool} (hA : oracleLang A ∈ PSPACE)
    (h : Residual) : SpaceInterpB A :=
  spaceInterpB_of_memPSPACE_weak hA (inlineWeak_of_residual h)

end InterpBSeg456
end PvsNP

#print axioms PvsNP.InterpBSeg456.askCells_ge_four
#print axioms PvsNP.InterpBSeg456.budget_forces_space_slack
#print axioms PvsNP.InterpBSeg456.glueCfg_space
#print axioms PvsNP.InterpBSeg456.step_budget_closed
#print axioms PvsNP.InterpBSeg456.saturation_closed
#print axioms PvsNP.InterpBSeg456.space_peak_closed
#print axioms PvsNP.InterpBSeg456.inlineWeak_of_machine
#print axioms PvsNP.InterpBSeg456.inlineWeak_of_residual
#print axioms PvsNP.InterpBSeg456.spaceInterpB_of_residual
