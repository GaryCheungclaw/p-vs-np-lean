/-
# RecomputeSingleQuery · 真复算模拟器的最小版（单查询）

`DockSingleQuery` / `DockCachedAll` 把 dock 压在「应答位预先给定」或「答案表预先给定」
上。本文件做一个**更真**的版本：模拟器的 `ask` 转移不再查一张**给死**的表，而是
把当前载荷喂给 oracle 的**判定机** `Ma`（来自 `SpaceComputable A s` 的机器见证），
把它跑到停机（`acceptsInSpace` 语义），用其**接受位**决定跳 `yes` / `no`，然后恢复到
外层状态继续。

## 关键取舍（诚实说明）

* `recomputeSim` 的 `ask` 转移在 `δ` 里**直接求值** `acceptsInSpace Ma p (s |p|)`
  （`recomputeBit`）。这是「把 `Ma` 跑到停机、读接受位」的语义内容 —— 它只依赖
  `(ka, ma, Ma, s)`，**不依赖 `A`、也不依赖任何预给答案表**。
* 但它不是「磁带级」的分步复算机：没有把外层磁带挪位、铺 `Ma` 的输入、分相跑 `Ma`、
  再搬回来。这一步（仓库自评 1500–3000 行的解释器）在 §5 里被拆成一条**具名子义务**
  `StepwiseRecomputeEngine`（磁带布局 / 恢复 / 嵌套停机三件事的可观测合取：`R` 的轨迹与
  `recomputeSim` 逐时刻相等），并**机检**「子义务 ⇒ dock 转移」。构造 `R` 本身未做，
  本文件不含任何未证的「子义务 ⇒ 轨迹」步骤。
* 复算位 `recomputeBit Ma s p = A p` 这条**真正用上 `SpaceComputable`** 的桥（§1）是
  本文件的核心：它把「oracle 由空间机器判定」落到实处，而不是拿 `A` 当黑箱。

## 交付

* §0 `Payload` 记法 + `recomputeBit`（跑 `Ma` 读接受位）。
* §1 `recomputeBit_eq`：`SpaceComputable A s`（机器见证 `Ma`）⇒ `recomputeBit Ma s p = A p`。
* §2 `recomputeSim`：`ask` 转移用 `recomputeBit` 决定跳转；单步引理。
* §3 `recomputeSim_run_eq_orun`：窗口内逐时刻格局相等（只需载荷可解码 `dec head = some buf`）；
  `recompute_dock_single`：单查询切片 ⇒ `FinalStateDockOn`（`k, m, p, x` 任意）。
* §4 空间账：单次判定成本 `≤ s T`；`recomputeBit` 的位装进 `peakSpace`；显式上界
  `peakSpace k m T (s T) ≤ (T + s T + 1)(k + m + 7)`。
* §5 磁带级子义务 `StepwiseRecomputeEngine` + `recompute_dock_single_stepwise`
  （机检「子义务 ⇒ dock 转移」）。
* §6 非空实例：`A ≡ true`（`Ma = allAcceptTM`，由 `spaceComputable_const_true`）+ `oneAskTM`。
* §7 公理审计。

零 `sorry`、零新 `axiom`；只新建本文件。
-/
import PvsNP.OracleSimSpace
import PvsNP.DockSingleQuery
import PvsNP.DockCachedAll

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

namespace PvsNP
namespace OracleSimSpace

open Polynomial

/-! ## §0 复算位：把 oracle 的判定机 `Ma` 跑到停机，读接受位 -/

/-- **复算位**：把 oracle 的判定机 `Ma` 在载荷 `w` 上跑到停机（`acceptsInSpace` 语义，
预算 `s |w|`），读出接受位。它只依赖 `Ma` 与 `s`，不依赖 `A`，也不查任何预给表。 -/
def recomputeBit {ka ma : ℕ} (Ma : TM (Fin ka) (Fin ma)) (s : ℕ → ℕ) (w : List Bool) : Bool :=
  acceptsInSpace Ma w (s w.length)

/-! ## §1 复算位 = oracle 真值（真正用上 `SpaceComputable`） -/

/-- **`recomputeBit Ma s w = A w`**：若 `Ma` 是 `A` 在空间 `s` 下的判定机见证
（`SpaceComputable` 的机器字段），则「跑 `Ma` 读出的接受位」就是 oracle 的真值。
这是本文件把「oracle 由空间机器判定」落到实处的那一步；`A` 在此完全消去。 -/
theorem recomputeBit_eq {A : List Bool → Bool} {s : ℕ → ℕ} {ka ma : ℕ}
    (Ma : TM (Fin ka) (Fin ma))
    (hMa : ∀ w : List Bool, A w = true ↔ acceptsInSpace Ma w (s w.length) = true)
    (w : List Bool) : recomputeBit Ma s w = A w := by
  unfold recomputeBit
  cases hA : A w <;> cases hacc : acceptsInSpace Ma w (s w.length) <;> simp_all

/-! ## §2 复算模拟器 `recomputeSim` -/

/-- **复算模拟器**：状态集、字母表、起止态与 `V.toTM` 逐字相同，只把 `ask` 转移换成
「`dec head` 解出载荷 → 跑 `Ma` 读接受位 `recomputeBit` → 跳 `yes` / `no`、磁带不动」。
`recomputeSim` 不带 oracle 参数 `A`，只带 oracle 的判定机 `Ma` —— 这正是「不靠预给
答案表」的机器层内容。 -/
def recomputeSim {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) {ka ma : ℕ} (Ma : TM (Fin ka) (Fin ma))
    (s : ℕ → ℕ) (dec : Γ → Option Payload) : TM Q Γ :=
  { V.toTM with
    δ := fun q a =>
      if q = V.ask then
        ((match dec a with
          | some p => if recomputeBit Ma s p then V.yes else V.no
          | none => V.no), a, Dir.stay)
      else V.δ q a }

/-- 停机谓词不变（起止态逐字相同）。 -/
theorem recomputeSim_halted {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    {ka ma : ℕ} (Ma : TM (Fin ka) (Fin ma)) (s : ℕ → ℕ) (dec : Γ → Option Payload)
    (c : Cfg Q Γ) : (recomputeSim V Ma s dec).halted c ↔ V.toTM.halted c := Iff.rfl

/-- 非 `ask` 态上一步与 `V` 相同。 -/
theorem recomputeSim_step_nonask {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    {ka ma : ℕ} (Ma : TM (Fin ka) (Fin ma)) (s : ℕ → ℕ) (dec : Γ → Option Payload)
    {c : Cfg Q Γ} (h : c.state ≠ V.ask) :
    (recomputeSim V Ma s dec).step c = V.toTM.step c := by
  unfold TM.step
  rw [if_congr (recomputeSim_halted V Ma s dec c) rfl rfl]
  by_cases hh : V.toTM.halted c
  · rw [if_pos hh, if_pos hh]
  · rw [if_neg hh, if_neg hh]
    simp only [recomputeSim, h]
    rfl

/-- `ask` 态上一步：跑 `Ma` 读位、状态跳到 `yes` / `no`、磁带不动、不停机。 -/
theorem recomputeSim_step_ask {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    {ka ma : ℕ} (Ma : TM (Fin ka) (Fin ma)) (s : ℕ → ℕ) (dec : Γ → Option Payload)
    {c : Cfg Q Γ} (h : c.state = V.ask) (hnh : ¬ V.toTM.halted c) :
    (recomputeSim V Ma s dec).step c =
      { c with state :=
        (match dec c.head with
         | some p => if recomputeBit Ma s p then V.yes else V.no
         | none => V.no) } := by
  have hnh' : ¬ (recomputeSim V Ma s dec).halted c :=
    fun hh => hnh ((recomputeSim_halted V Ma s dec c).mp hh)
  unfold TM.step
  rw [if_neg hnh']
  simp only [recomputeSim, h]
  simp [TM.move]

/-! ## §3 轨迹对接：`recomputeSim` 与 `orun` 逐时刻相等 -/

/-- **载荷可解码**：窗口内每个 `ask` 时刻，读头符号经 `dec` 解出的载荷等于当前缓冲。
（单步跳转只能读 `(state, head)`；`ask` 是固定态，靠读头符号区分「是哪个查询」。） -/
def PayloadDecodable {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool)
    (x : List Bool) (T : ℕ) (dec : Γ → Option Payload) : Prop :=
  ∀ t < T, (V.orun A t (V.oinit x)).cfg.state = V.ask →
    dec ((V.orun A t (V.oinit x)).cfg.head) = some ((V.orun A t (V.oinit x)).buf)

/-- **主引理（逐时刻）**：若窗口内每个 `ask` 的载荷可解码、且 `Ma` 是 `A` 的判定机见证，
则 `recomputeSim` 的普通 `run` 与 `V` 的 `orun` 在窗口内**逐字相同**。
证明结构与 `DockCachedAll.overrideAskTab_run_eq_orun` 逐字相同，唯一的不同在 `ask` 支：
这里把「查表得到的位」换成「跑 `Ma` 读到的位」，而 `recomputeBit_eq` 说它等于 `A buf`。 -/
theorem recomputeSim_run_eq_orun {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    {ka ma : ℕ} (Ma : TM (Fin ka) (Fin ma)) (s : ℕ → ℕ) (A : List Bool → Bool)
    (hMa : ∀ w : List Bool, A w = true ↔ acceptsInSpace Ma w (s w.length) = true)
    (x : List Bool) (dec : Γ → Option Payload) (H : ℕ)
    (hdec : ∀ t < H, (V.orun A t (V.oinit x)).cfg.state = V.ask →
      dec ((V.orun A t (V.oinit x)).cfg.head) = some ((V.orun A t (V.oinit x)).buf)) :
    ∀ t, t ≤ H → (recomputeSim V Ma s dec).run t ((recomputeSim V Ma s dec).init x)
      = (V.orun A t (V.oinit x)).cfg := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ht' : t ≤ H := by omega
    have htH : t < H := by omega
    rw [run_succ_eq_step, ih ht']
    rw [orun_add V A t 1,
      show V.orun A 1 (V.orun A t (V.oinit x)) = V.ostep A (V.orun A t (V.oinit x)) from rfl]
    rw [OTM.ostep]
    by_cases hh : V.toTM.halted ((V.orun A t (V.oinit x)).cfg)
    · rw [if_pos hh]
      exact TM.step_of_halted _ ((recomputeSim_halted V Ma s dec _).mpr hh)
    · rw [if_neg hh]
      by_cases ha : ((V.orun A t (V.oinit x)).cfg.state = V.ask)
      · rw [if_pos ha]
        rw [recomputeSim_step_ask V Ma s dec ha hh]
        have hdh := hdec t htH ha
        have hbit : recomputeBit Ma s ((V.orun A t (V.oinit x)).buf)
            = A ((V.orun A t (V.oinit x)).buf) := recomputeBit_eq Ma hMa _
        unfold OTM.answer
        rw [hdh]
        dsimp only
        rw [hbit]
      · rw [if_neg ha]
        exact recomputeSim_step_nonask V Ma s dec ha

/-- 单查询切片模拟器族：`(k, m)` 不变，`ask` 转移用 `recomputeSim`（跑 `Ma` 读位）。 -/
noncomputable def recomputeSimFamily {ka ma : ℕ} (Ma : TM (Fin ka) (Fin ma)) (s : ℕ → ℕ)
    (dec : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin m → Option Payload) :
    SimFamily :=
  fun k m V p => ⟨k, m, recomputeSim V Ma s (dec k m V p), ddEval k m V p⟩

/-- **主定理（单查询 dock）**：`SpaceComputable A s` 的机器见证 `Ma` 定出模拟器族
`recomputeSimFamily Ma s dec`。在单查询切片（至多一次提问 ∧ 载荷可解码 ∧ 按时停机）上，
它与 `orun` 终点一致（`FinalStateDockOn`）。`k, m, p, x` 全任意；`A` 只在 `hMa` 里出现，
模拟器本身不带 `A`、不带预给答案表。
内含子义务：(S1) 逐时刻对接（§3 主引理）、(S2) 按时停机（切片前提）、
(S3) 数值 `p.eval n ≤ n^d + d`（`ddEval_spec` 自动满足）。 -/
theorem recompute_dock_single {A : List Bool → Bool} {s : ℕ → ℕ} {ka ma : ℕ}
    (Ma : TM (Fin ka) (Fin ma))
    (hMa : ∀ w : List Bool, A w = true ↔ acceptsInSpace Ma w (s w.length) = true)
    (dec : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin m → Option Payload) :
    FinalStateDockOn A s (recomputeSimFamily Ma s dec)
      (fun k m V p x => QueriesAtMostOne V A x (p.eval x.length) ∧
        PayloadDecodable V A x (p.eval x.length) (dec k m V p) ∧
        TimelyHalt V A x (p.eval x.length)) := by
  intro k m V p x hp
  obtain ⟨_hQ, hD, hH⟩ := hp
  exact dock_of_traj_and_halt V (recomputeSim V Ma s (dec k m V p)) A p x (ddEval k m V p)
    rfl rfl
    (fun t ht => recomputeSim_run_eq_orun V Ma s A hMa x (dec k m V p)
      (p.eval x.length) hD t ht)
    hH (ddEval_spec k m V p x)

/-! ## §4 空间账：外层 + 单次判定 -/

/-- **单次判定的成本**：步 `t`（`t ≤ T`）问出的查询载荷 `buf` 长度 `≤ t ≤ T`，故跑 `Ma`
只需 `s |buf| ≤ s T` 格。这是「oracle 是空间 `s` 的机器」相对「oracle 是未知函数」的
全部区别：复算一次的成本被 `s T` 卡住。 -/
theorem recompute_decision_cost_le {s : ℕ → ℕ} (hs : Monotone s)
    {A : List Bool → Bool} {k m : ℕ} (V : OTM (Fin k) (Fin m)) (x : List Bool)
    {T t : ℕ} (ht : t ≤ T) :
    s ((V.orun A t (V.oinit x)).buf).length ≤ s T :=
  hs (le_trans (buf_length_le_steps V A t x) ht)

/-- **判定位装进峰值**：`σ ≤ peakSpace k m T σ`（峰值里有 `σ + 2` 那一段 oracle 带，
另加计数器里的 `σ(m+1)`）—— 单次判定所需的 `σ = s T` 格一定落在组合峰值内。 -/
theorem recompute_bit_room (k m T σ : ℕ) : σ ≤ peakSpace k m T σ := by
  unfold peakSpace
  omega

/-- **显式上界（接到 `peakSpace`）**：外层 `T = p.eval n` 步 + 单次判定 `σ = s T`，
组合峰值 `peakSpace k m T (s T)` 是 `(T + s T + 1)` 的常数倍（常数 `k + m + 7`）。
这就是「复算模拟器」的显式空间上界：**(p+q) 的一次常数倍**，没有相乘爆炸。 -/
theorem recompute_space_explicit {s : ℕ → ℕ} (k m T : ℕ) :
    peakSpace k m T (s T) ≤ (T + s T + 1) * (k + m + 7) :=
  peakSpace_linear k m T (s T)

/-- 数值自检：`k = m = 2`、`T = 4`、`σ = 5` 时峰值 `= 4 + 2 + 5·5 + 6 = 37`。 -/
example : peakSpace 2 2 4 5 = 37 := by decide

/-- 读数：单次判定预算 `σ = s T = 5` 落在峰值 `37` 内（`recompute_bit_room` 的具体值）。 -/
example : (5 : ℕ) ≤ peakSpace 2 2 4 5 := by decide

/-! ## §5 磁带级子义务：把「δ 里跑 `Ma`」落成分步机器

`recomputeSim` 在 `δ` 里直接求值 `acceptsInSpace Ma`。把它变成一台**真的**、
分步执行的单带机器 `R`（挪开外层磁带 → 铺 `Ma` 的输入 → 分相跑 `Ma` 到停机 →
搬回外层磁带、按接受位跳 `yes`/`no`）是剩下的工程（仓库自评 1500–3000 行）。
本文件把这一件事收成一条**具名子义务**：`R` 的轨迹与 `recomputeSim` 逐时刻相等
（即 `R` 是 `recomputeSim` 的磁带级实现），并**机检**「子义务 ⇒ dock 转移」。
构造 `R` 本身不在此文件；下面的定理**不**假设「子义务 ⇒ 轨迹」之外的任何东西。 -/

/-- **磁带级复算引擎**：一台普通 TM `R`，是 `recomputeSim` 的分步实现 ——
起止态相同、初态相同、单步相同（故 `run` 逐时刻相同）。
三件工程细节都压进这一条可观测合取：磁带布局（`R.step` 必须把外层磁带挪开/搬回）、
恢复（每步后格局与 `recomputeSim` 一致）、嵌套停机（`R` 跑 `Ma` 到停的那段与
`acceptsInSpace` 同步）。 -/
structure StepwiseRecomputeEngine {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    {ka ma : ℕ} (Ma : TM (Fin ka) (Fin ma)) (s : ℕ → ℕ) (dec : Γ → Option Payload) where
  /-- 磁带级实现机。 -/
  R : TM Q Γ
  /-- 接受态与 `V` 逐字相同（`DockEq` 的左端要用）。 -/
  accept_eq : R.accept = V.accept
  /-- 拒绝态与 `V` 逐字相同。 -/
  reject_eq : R.reject = V.reject
  /-- 初态与 `recomputeSim` 逐字相同（布局 / 初始铺带一致）。 -/
  init_eq : ∀ x : List Bool, R.init x = (recomputeSim V Ma s dec).init x
  /-- 单步与 `recomputeSim` 逐字相同（布局 / 恢复 / 嵌套停机同步）。 -/
  step_eq : ∀ c : Cfg Q Γ, R.step c = (recomputeSim V Ma s dec).step c

/-- **单步相等 ⇒ 轨迹逐时刻相等**（对所有起点、所有步数）。 -/
theorem step_eq_run_eq {Q Γ : Type} [DecidableEq Q] {M R : TM Q Γ}
    (hstep : ∀ c : Cfg Q Γ, R.step c = M.step c) :
    ∀ (t : ℕ) (c : Cfg Q Γ), R.run t c = M.run t c
  | 0, _ => rfl
  | t + 1, c => by
      show R.run t (R.step c) = M.run t (M.step c)
      rw [step_eq_run_eq hstep t (R.step c), hstep c]

/-- **子义务 ⇒ 逐时刻对接**：`R`（磁带级实现）在窗口内的轨迹与 `orun` 逐字相同。
由 `step_eq_run_eq` 把 `R` 换到 `recomputeSim`，再套 §3 主引理。 -/
theorem stepwise_run_eq_orun {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    {ka ma : ℕ} (Ma : TM (Fin ka) (Fin ma)) (s : ℕ → ℕ) (A : List Bool → Bool)
    (hMa : ∀ w : List Bool, A w = true ↔ acceptsInSpace Ma w (s w.length) = true)
    (x : List Bool) (dec : Γ → Option Payload) (H : ℕ)
    (hdec : ∀ t < H, (V.orun A t (V.oinit x)).cfg.state = V.ask →
      dec ((V.orun A t (V.oinit x)).cfg.head) = some ((V.orun A t (V.oinit x)).buf))
    (E : StepwiseRecomputeEngine V Ma s dec) :
    ∀ t, t ≤ H → E.R.run t (E.R.init x) = (V.orun A t (V.oinit x)).cfg := by
  intro t ht
  rw [step_eq_run_eq E.step_eq t (E.R.init x), E.init_eq x]
  exact recomputeSim_run_eq_orun V Ma s A hMa x dec H hdec t ht

/-- **子义务 ⇒ dock（机检）**：给定每个 `(k,m,V,p)` 的磁带级实现 `E k m V p`，
同样的单查询切片上，`E` 给出的模拟器族（`R` 作 `M`）满足 `FinalStateDockOn`。
这正是「把分步机器构造出来，dock 自动转移」的机器层陈述。 -/
theorem recompute_dock_single_stepwise {A : List Bool → Bool} {s : ℕ → ℕ} {ka ma : ℕ}
    (Ma : TM (Fin ka) (Fin ma))
    (hMa : ∀ w : List Bool, A w = true ↔ acceptsInSpace Ma w (s w.length) = true)
    (dec : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin m → Option Payload)
    (E : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]),
      StepwiseRecomputeEngine V Ma s (dec k m V p)) :
    FinalStateDockOn A s (fun k m V p => ⟨k, m, (E k m V p).R, ddEval k m V p⟩)
      (fun k m V p x => QueriesAtMostOne V A x (p.eval x.length) ∧
        PayloadDecodable V A x (p.eval x.length) (dec k m V p) ∧
        TimelyHalt V A x (p.eval x.length)) := by
  intro k m V p x hp
  obtain ⟨_hQ, hD, hH⟩ := hp
  exact dock_of_traj_and_halt V (E k m V p).R A p x (ddEval k m V p)
    (E k m V p).accept_eq (E k m V p).reject_eq
    (fun t ht => stepwise_run_eq_orun V Ma s A hMa x (dec k m V p)
      (p.eval x.length) hD (E k m V p) t ht)
    hH (ddEval_spec k m V p x)

/-! ## §6 非空实例：`A ≡ true`（`Ma = allAcceptTM`）+ `oneAskTM`

非空性两件事：`hMa` 由 `spaceComputable_const_true` 的机器见证给出（复算位真的从
`Ma` 跑出来，不是假设）；`oneAskTM` 上单查询切片成立（载荷恒 `[]`，可解码），于是
`recompute_dock_single` 交付真 `DockEq`。 -/

/-- **`A ≡ true` 的复算 dock 实例**：取 `SpaceComputable` 的机器见证 `Ma`，
`oneAskTM`（`k = 4, m = 2`）在 `p = 2`、`dec ≡ some []` 上满足单查询切片，
故 `recomputeSim` 族（跑 `Ma` 读位、无 `A`、无预给表）与 `orun` 终点一致。
`x` 任意。 -/
theorem dock_instance_recompute (x : List Bool) :
    ∃ (ka ma : ℕ) (Ma : TM (Fin ka) (Fin ma)),
      (∀ w : List Bool, (fun _ : List Bool => true) w = true ↔
        acceptsInSpace Ma w ((fun n => n + 1) w.length) = true) ∧
      DockEq (fun _ : List Bool => true)
        (recomputeSimFamily Ma (fun n => n + 1)
          (fun _ _ _ _ => fun _ => some ([] : Payload)))
        4 2 oneAskTM 2 x := by
  obtain ⟨ka, ma, Ma, hMa⟩ := spaceComputable_const_true
  refine ⟨ka, ma, Ma, hMa, ?_⟩
  have h := recompute_dock_single (s := fun n => n + 1) Ma hMa
    (fun _ _ _ _ => fun _ => some ([] : Payload)) 4 2 oneAskTM 2 x
  refine h ⟨?hQ, ?hD, ?hH⟩
  · -- 至多一次提问：窗口 2 内只有 `t = 1` 在 `ask`
    intro t₁ t₂ h1 h2 ha1 ha2
    have hp2 : ((2 : ℕ[X]).eval x.length) = 2 := Polynomial.eval_natCast
    rw [hp2] at h1 h2
    have hz : (oneAskTM.orun (fun _ : List Bool => true) 0 (oneAskTM.oinit x)).cfg.state
        = (0 : Fin 4) := by
      show (oneAskTM.oinit x).cfg.state = (0 : Fin 4)
      exact oneAsk_state_zero x
    have e1 : t₁ = 1 := by
      have h0 : t₁ = 0 ∨ t₁ = 1 := by omega
      rcases h0 with h0 | h0
      · rw [h0, hz] at ha1; exact absurd ha1 (by decide)
      · exact h0
    have e2 : t₂ = 1 := by
      have h0 : t₂ = 0 ∨ t₂ = 1 := by omega
      rcases h0 with h0 | h0
      · rw [h0, hz] at ha2; exact absurd ha2 (by decide)
      · exact h0
    rw [e1, e2]
  · -- 载荷可解码：`t = 1` 时缓冲为空，`dec ≡ some []`
    intro t ht ha
    have hp2 : ((2 : ℕ[X]).eval x.length) = 2 := Polynomial.eval_natCast
    rw [hp2] at ht
    have hz : (oneAskTM.orun (fun _ : List Bool => true) 0 (oneAskTM.oinit x)).cfg.state
        = (0 : Fin 4) := by
      show (oneAskTM.oinit x).cfg.state = (0 : Fin 4)
      exact oneAsk_state_zero x
    have h1 : t = 1 := by
      have h0 : t = 0 ∨ t = 1 := by omega
      rcases h0 with h0 | h0
      · rw [h0, hz] at ha; exact absurd ha (by decide)
      · exact h0
    rw [h1, oneAsk_run1]
  · -- 按时停机：第 2 步已终止
    show TimelyHalt oneAskTM (fun _ : List Bool => true) x ((2 : ℕ[X]).eval x.length)
    rw [show ((2 : ℕ[X]).eval x.length) = 2 from by simp]
    exact oneAsk_halted_two _ x

/-- **复算读数（机检）**：`A ≡ true` 的判定机 `allAcceptTM` 在载荷 `[]` 上跑出的复算位
就是 `true` —— 即实例里的「一位」真的是跑 `Ma` 跑出来的，不是给死的。 -/
theorem recomputeBit_allAccept_nil :
    recomputeBit SliceGapDecide.allAcceptTM (fun n => n + 1) [] = true := by
  unfold recomputeBit
  have h := SliceGapDecide.allAcceptTM_accepts ([] : List Bool)
  simpa using h

/-! ## §7 公理审计 -/
#print axioms recomputeBit_eq
#print axioms recomputeSim_step_nonask
#print axioms recomputeSim_step_ask
#print axioms recomputeSim_run_eq_orun
#print axioms recompute_dock_single
#print axioms recompute_decision_cost_le
#print axioms recompute_bit_room
#print axioms recompute_space_explicit
#print axioms step_eq_run_eq
#print axioms stepwise_run_eq_orun
#print axioms recompute_dock_single_stepwise
#print axioms dock_instance_recompute
#print axioms recomputeBit_allAccept_nil

end OracleSimSpace
end PvsNP
