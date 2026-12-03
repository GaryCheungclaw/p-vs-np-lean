import PvsNP.FinalAssembly49

/-!
# N50 初始化机：`inp` 保留输入、第一趟建定宽带面的**接口**与**精确数字账**

## 先说结论（不藏）

**没做到"无条件 `PSPACE ⊆ DSPACEStrict`"，而且我证否了"初始化装不下"这个说法。**

卡上给的难点是"`d = 0` 时初始化需要 30 步，而 `lapCost = 31` 格，第一趟装不下完整的
定宽布局"。本节把这句话拆成三个可机检的断言，逐条核实：

1. **`lapCost` 在 `d = 0` 时是 30（不是 31）**：`bandWidth = 0^0·|x|^0 + 0 + 2 = 3`，
   `lapCost = 4·3 + 18 = 30`（`lapCost_d0`）。卡上的 31 是 `2·14+3`，那是一个
   14 格输入的指针布局长度，不是趟价 —— 两个数被混在一起了。
2. **`d = 0`、`|x| = 14` 根本不需要初始化**：预算 `Mbudget = |x|^0 = 1`，而
   `s.M.init x` 自己就占 14 格 > 1，`i = 0` 时已超预算 ⇒ 走
   `StepTracePoly.overflowKill`（真值 `false`）这条分支，`N` 只要**不接受**即可
   （`overflow_at_init`、`d0_14_overflows`）。所以"14 格布局装不进 3 格带面"
   不是时间问题，是"被模拟机自己溢出"，不需要摆布局。
3. **`d ≥ 1` 时，布局的**空间**增长远小于任何候选趟价**：第一趟结束时若落在
   指针布局（数据格数 `S`、带长 `2S+3`），由"每步最多长一格"得
   `趟价 ≥ 2S+3 − (|x|+1)`（`lap1_band_lower`）；而归一化的趟价
   `lapL = 10·|x|^d + (10d+48)` 满足 `2S+3 ≤ |x|+1+lapL` 对所有 `S ≤ Mbudget`
   （`band_fits_lapL`，精确余量 `≥ 8·|x|^d + |x| + 8d + 45 > 0`）。

所以剩下的缺口**不是数字级别的不可能**，而是"真造出这台机器"：`|x|^d` 的算术、
相位复合、每趟恰好 `L` 步的计数 —— 工程问题（与 `SpaceCounter` 同量级的几千行），
本文件 4 小时内做不完，故**不宣称**无条件结论。

## 本文件实际交付（全部机检、零 sorry / 零 admit / 零新增 axiom）

* **§1** 空间基本律：`space_move_bounds`（一步最多长 1 格、永不变短）、
  `space_step_bounds`、`space_run_ge` / `space_run_le`、`init_space_*`
  （`inp` 逐位铺开 ⇒ 初始带长恰是 `|x|`；这就是"`inp` 保留输入"的精确含义）。
* **§2** 初始化趟的代价模型：`initLapCost = 6W+10`（设计上界）与其闭式
  `6|x|^d + (6d+22)`；统一趟价 `lapL = initLapCost + lapCost`
  `= 10|x|^d + (10d+48)`，同时 `≥` 两者、恒正（`lapL_*`）。
* **§3** 第一趟的**必要性下界** `lap1_band_lower`（空间增长下界）+
  `band_fits_lapL`（该下界被 `lapL` 满足，给出精确余量）+
  `space_never_shrinks`（带面只能长长，不能压缩回去）。
* **§4** `d = 0` 的真实情况：`Mbudget_d0 = 1`、`overflow_at_init`、
  `d0_14_overflows`（14 格输入在 `d=0` 下 `i=0` 即超预算）。
* **§5** 接口 `InitLapData`（第一趟 = 初始化、其余每趟 = 一步、每趟恰好 `L` 步）
  与 `StepLap` 的**双向等价**（`initLapData_iff_stepLap`），及
  `pspace_subset_dspaceStrict_of_initLapData`；非平凡实例由
  `stepTracePoly_of_halting`（既有）转来（`initLapData_of_halting`）——
  接口不是空的。
* **§6** `#print axioms` 与 `#eval` 数字表。

零 sorry / 零 admit / 零新增 axiom；只新建本文件（未改任何已有文件）。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace PvsNP

noncomputable section

/-! ## §1 空间基本律：一步最多长一格，且永不变短

`Cfg.space c = |left| + 1 + |right|`。`move` 的三种方向逐条核：

* `stay`：不变；
* `left`：`left = []` 时把头格推到 `right` 前（+1），否则左右各挪一格（不变）；
* `right`：`right = []` 时把新格写到 `left`（+1），否则不变。

所以 `c.space ≤ (M.step c).space ≤ c.space + 1`，跑 `t` 步后
`c.space ≤ (M.run t c).space ≤ c.space + t`。这是 §3 全部数字的来源。 -/

variable {Q Γ : Type} [DecidableEq Q]

/-- `move` 的空间变化：不低于原带长，至多 `+1`。 -/
theorem space_move_bounds (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    l.length + 1 + r.length ≤ (M.move s l a r d).space ∧
      (M.move s l a r d).space ≤ l.length + 1 + r.length + 1 := by
  cases d with
  | stay => simp only [TM.move, Cfg.space]; omega
  | left =>
    cases l with
    | nil => simp only [TM.move, Cfg.space, List.length_cons, List.length_nil]; omega
    | cons b l' => simp only [TM.move, Cfg.space, List.length_cons]; omega
  | right =>
    cases r with
    | nil => simp only [TM.move, Cfg.space, List.length_cons, List.length_nil]; omega
    | cons b r' => simp only [TM.move, Cfg.space, List.length_cons]; omega

/-- 一步的空间变化：`c.space ≤ (step c).space ≤ c.space + 1`。 -/
theorem space_step_bounds (M : TM Q Γ) (c : Cfg Q Γ) :
    c.space ≤ (M.step c).space ∧ (M.step c).space ≤ c.space + 1 := by
  obtain ⟨q, l, a, r⟩ := c
  have h := space_move_bounds M (M.δ q a).1 l (M.δ q a).2.1 r (M.δ q a).2.2
  unfold TM.step
  by_cases hh : M.halted (⟨q, l, a, r⟩ : Cfg Q Γ)
  · rw [ite_eq_left hh]; exact ⟨le_rfl, by omega⟩
  · rw [ite_eq_right hh]; exact ⟨h.1, h.2⟩

/-- **空间单调不减**（带面永远不会被压缩回去）。 -/
theorem space_run_ge (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) : c.space ≤ (M.run t c).space := by
  induction t generalizing c with
  | zero => exact le_rfl
  | succ t ih => exact le_trans (space_step_bounds M c).1 (ih (M.step c))

/-- **跑 `t` 步最多长 `t` 格**。 -/
theorem space_run_le (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (M.run t c).space ≤ c.space + t := by
  induction t generalizing c with
  | zero => simp [TM.run]
  | succ t ih =>
    have h1 : (M.run t (M.step c)).space ≤ (M.step c).space + t := ih (M.step c)
    have h2 := (space_step_bounds M c).2
    show (M.run t (M.step c)).space ≤ c.space + (t + 1)
    omega

/-- 空串的初始带长是 1（只有空白格）。 -/
theorem init_space_nil (M : TM Q Γ) : (M.init ([] : List Bool)).space = 1 := by
  simp [TM.init, Cfg.space]

/-- **`inp` 保留输入**：非空输入 `x` 的初始带长恰是 `|x|` —— `inp` 逐位铺在带上，
一位一格，所以输入的**内容**（在 `inp` 单射时）与**长度**都进了初始格局。 -/
theorem init_space_cons (M : TM Q Γ) (b : Bool) (bs : List Bool) :
    (M.init (b :: bs)).space = (b :: bs).length := by
  simp only [TM.init, Cfg.space, List.length_cons, List.length_map, List.length_nil]
  omega

theorem init_space_le (M : TM Q Γ) (x : List Bool) : (M.init x).space ≤ x.length + 1 := by
  cases x with
  | nil => rw [init_space_nil]; simp
  | cons b bs => rw [init_space_cons]; simp

/-- 空间轴上的一个推论（§3 用）：带长只长不缩，所以"先压缩再重排"的编码不可能。 -/
theorem space_mono_between (M : TM Q Γ) {t t' : ℕ} (h : t ≤ t') (c : Cfg Q Γ) :
    (M.run t c).space ≤ (M.run t' c).space := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [TM.run_add]
  exact space_run_ge M d (M.run t c)

/-! ## §2 初始化趟的代价模型与统一趟价

`SpaceCounter` 的 `bandWidth = |x|^d + d + 2`、`lapCost = 4·bandWidth + 18`
（一趟 = 一步模拟）。初始化趟（把 `|x|` 格的平铺输入铺成 `bandWidth` 格的
指针布局）按设计取上界 `initLapCost = 6·bandWidth + 10`（两遍扫描 + 写满 + 收尾）。
两者都随 `|x|` 按 `|x|^d` 涨，统一趟价取**两者之和**即可同时容纳两个程序，
且仍保持 `a·|x|^c + b` 的形状。 -/

/-- 初始化趟的步数上界（设计模型）：`6·bandWidth + 10`。 -/
def initLapCost (s : SpaceDecider) (x : List Bool) : ℕ := 6 * bandWidth s x + 10

/-- **初始化趟步数闭式**：`6·|x|^d + (6d + 22)`（`a = 6, c = d, b = 6d+22`）。 -/
theorem initLapCost_poly (s : SpaceDecider) (x : List Bool) :
    initLapCost s x = 6 * x.length ^ s.d + (6 * s.d + 22) := by
  unfold initLapCost bandWidth
  ring

/-- **统一趟价**：`initLapCost + lapCost`（第一趟跑初始化，其余每趟跑一步；
两个程序各自的步数都 `≤` 它，多出的部分用作固定点/计数器收尾）。 -/
def lapL (s : SpaceDecider) (x : List Bool) : ℕ := initLapCost s x + lapCost s x

/-- **统一趟价也是 `a·|x|^c + b`**：`10·|x|^d + (10d + 48)`。 -/
theorem lapL_poly (s : SpaceDecider) (x : List Bool) :
    lapL s x = 10 * x.length ^ s.d + (10 * s.d + 48) := by
  unfold lapL initLapCost lapCost bandWidth
  ring

theorem lapL_pos (s : SpaceDecider) (x : List Bool) : 0 < lapL s x := by
  unfold lapL initLapCost lapCost bandWidth
  have := Nat.zero_le (x.length ^ s.d)
  omega

/-- 一步模拟的趟价装得进统一趟价。 -/
theorem lapCost_le_lapL (s : SpaceDecider) (x : List Bool) : lapCost s x ≤ lapL s x := by
  unfold lapL; omega

/-- 初始化趟的趟价装得进统一趟价。 -/
theorem initLapCost_le_lapL (s : SpaceDecider) (x : List Bool) :
    initLapCost s x ≤ lapL s x := by
  unfold lapL; omega

/-- 两者都不超过 `带长 × 常数 + 常数` 的量级 —— 顺手记下带面宽度与趟价的关系。 -/
theorem bandWidth_le_lapL (s : SpaceDecider) (x : List Bool) :
    bandWidth s x ≤ lapL s x := by
  unfold lapL initLapCost lapCost
  omega

/-! ## §3 第一趟的必要性下界（以及它为什么**不**构成矛盾）

第一趟从 `N.init x`（带长 `|x|`）出发，跑 `L` 步落在编码上。候选编码都含指针布局，
数据格数 `S`、带长 `2S+3`。由 `space_run_le`：

  `2S + 3 ≤ (N.run L (N.init x)).space ≤ (N.init x).space + L ≤ |x| + 1 + L`

即 **`L ≥ 2S+3 − (|x|+1)`**。这是任何"第一趟落在 `2S+3` 带面上"的机器都必须付的账。
它**不是**矛盾：统一趟价 `lapL` 满足它，且余量很大（`band_fits_lapL`）。 -/

/-- **第一趟带面增长下界**：落在 `2S+3` 带面上 ⇒ `L ≥ 2S+3 − (初始带长)`。 -/
theorem lap1_band_lower {K M' : ℕ} (N : TM (Fin K) (Fin M')) (x : List Bool)
    (L S : ℕ) (hspan : 2 * S + 3 ≤ (N.run L (N.init x)).space) :
    2 * S + 3 ≤ (N.init x).space + L :=
  le_trans hspan (space_run_le N L (N.init x))

/-- 用 `init_space_cons` 的显式形状（`x ≠ []`）。 -/
theorem lap1_band_lower_cons {K M' : ℕ} (N : TM (Fin K) (Fin M')) (b : Bool) (bs : List Bool)
    (L S : ℕ) (hspan : 2 * S + 3 ≤ (N.run L (N.init (b :: bs))).space) :
    2 * S + 3 ≤ (b :: bs).length + 1 + L := by
  have h := lap1_band_lower N (b :: bs) L S hspan
  rw [init_space_cons] at h
  omega

/-- **该下界被统一趟价满足**：`S ≤ Mbudget` 时 `2S+3 ≤ |x|+1+lapL`。

精确余量：`(|x|+1+lapL) − (2S+3) ≥ 8·|x|^d + |x| + 8d + 46 > 0`。 -/
theorem band_fits_lapL (s : SpaceDecider) (x : List Bool) (S : ℕ)
    (hS : S ≤ Mbudget s x) :
    2 * S + 3 ≤ x.length + 1 + lapL s x := by
  unfold Mbudget at hS
  rw [lapL_poly]
  have hpow : 0 ≤ x.length ^ s.d := Nat.zero_le _
  omega

/-- **具体余量（精确等式）**：`S = Mbudget` 时
`|x|+1+lapL = (2·Mbudget+3) + (8·|x|^d + |x| + 8d + 46)`。 -/
theorem band_slack_lapL (s : SpaceDecider) (x : List Bool) :
    x.length + 1 + lapL s x
      = (2 * Mbudget s x + 3) + (8 * x.length ^ s.d + x.length + 8 * s.d + 46) := by
  unfold Mbudget
  rw [lapL_poly]
  ring

/-! ## §4 `d = 0` 的真实情况：是"被模拟机自己溢出"，不是"初始化差格"

`d = 0` ⇒ 预算 `Mbudget = |x|^0 + 0 = 1`。任何 `|x| ≥ 2` 的输入，`s.M.init x`
自己就占 `|x| ≥ 2` 格，`i = 0` 时已超预算。于是 `StepTracePoly` 只需要
`overflowKill` 那一条（终局不接受），**不需要**摆任何布局。 -/

/-- `d = 0` 时预算恒为 1（`0^0 = 1`）。 -/
theorem Mbudget_d0 (s : SpaceDecider) (hd : s.d = 0) (x : List Bool) :
    Mbudget s x = 1 := by
  unfold Mbudget
  rw [hd, Nat.pow_zero, Nat.add_zero]

/-- **任一时刻超预算 ⇒ 整条"预算内"断言为假**；`i = 0` 一格就够。 -/
theorem overflow_at_init (s : SpaceDecider) (x : List Bool)
    (h : Mbudget s x < (s.M.init x).space) :
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) := by
  intro hall
  have h0 := hall 0 (Nat.zero_le _)
  simp only [TM.run] at h0
  omega

/-- **具体：`d = 0`、`|x| = 14` ⇒ `i = 0` 即超预算**（预算 1 < 初始带长 14）。 -/
theorem d0_14_overflows (s : SpaceDecider) (hd : s.d = 0) (x : List Bool)
    (hx : x.length = 14) :
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) := by
  refine overflow_at_init s x ?_
  rw [Mbudget_d0 s hd]
  cases x with
  | nil => simp at hx
  | cons b bs =>
    rw [init_space_cons, hx]
    omega

/-- **`d = 0` 时趟价恰是 30**（不是 31）：`bandWidth = 3`、`4·3+18 = 30`。 -/
theorem lapCost_d0 (s : SpaceDecider) (hd : s.d = 0) (x : List Bool) :
    lapCost s x = 30 := lapCost_of_d_zero s hd x

/-- `d = 0` 时带面数据格数恒为 3。 -/
theorem bandWidth_d0 (s : SpaceDecider) (hd : s.d = 0) (x : List Bool) :
    bandWidth s x = 3 := by unfold bandWidth; rw [hd, Nat.pow_zero, Nat.add_zero]

/-- 那个 31 是**14 格输入的指针布局长度** `2·14+3`，与趟价不是一个东西。 -/
theorem input_layout_14 : 2 * (14 : ℕ) + 3 = 31 := by norm_num

/-- 精确对照：14 格输入的布局（31 格）**大于** `d=0` 的整个带面（3 格）——
  这正是"被模拟机自己溢出"（§4 上一段），而不是"趟价少一格"。 -/
theorem d0_14_layout_gt_band (s : SpaceDecider) (hd : s.d = 0) :
    2 * (14 : ℕ) + 3 > bandWidth s (List.replicate 14 true) := by
  rw [bandWidth_d0 s hd]; norm_num

/-- 反过来：`d = 0` 时只有 `|x| ≤ 1` 才可能不溢出（预算 1）。这些输入至多 1 格，
初始化是**常数**工作，30 步绰绰有余。 -/
theorem d0_small_input (s : SpaceDecider) (hd : s.d = 0) (x : List Bool)
    (hx : x.length ≤ 1) : (s.M.init x).space ≤ Mbudget s x := by
  rw [Mbudget_d0 s hd]
  cases x with
  | nil => rw [init_space_nil]
  | cons b bs =>
    rw [init_space_cons]
    simp only [List.length_cons] at hx
    omega

/-! ## §5 接口 `InitLapData`：第一趟 = 初始化，其余每趟 = 一步

这是唯一没被本文件补上的东西：**真的造出 `N`** 并证明以下字段。接口本身与
`StepLap`（`FinalAssembly49`）**双向等价**（`initLapData_iff_stepLap`），
即：拆出来只是把"第一趟"与"其余趟"分开写，强度不变，没有便宜可占。

字段含义（逐条对应卡上的三项）：

* `hinit`：第 0 格就是机器自己的初始格局（`inp` 保留输入，见 §1）；
* `hinitLap`：第一趟跑满 `L` 步，落到第 1 格（= 初始化 + 一步）；
* `hstepLap`：第 `t ≥ 1` 趟跑满 `L` 步，是把第 `t` 格推到第 `t+1` 格（一步）；
* `hhaltEnc` / `hspaceEnc` / `hspaceLap`：**自己停机** + **空间界**；
* `hstateEnc` / `hoverEnc`：**判定等价**（预算内 `accept ⟺ s.M accept`；超预算 ⇒ 不接受）。 -/

/-- **初始化机接口**。`N` 的 `inp` 不受限（要保留输入就取单射，见 `init_space_cons`）。 -/
structure InitLapData (s : SpaceDecider) where
  /-- 模拟器状态数 -/
  K : ℕ
  /-- 模拟器字母表大小 -/
  M' : ℕ
  /-- 模拟器本体 -/
  N : TM (Fin K) (Fin M')
  /-- 统一趟价的线性系数（`|x|^c` 的系数） -/
  a : ℕ
  /-- 统一趟价的常数项 -/
  b : ℕ
  /-- 统一趟价的次数 -/
  c : ℕ
  /-- 统一趟价：第一趟与其余每趟**都是**它 -/
  L : List Bool → ℕ
  hL : ∀ x : List Bool, L x = a * x.length ^ c + b
  hLpos : ∀ x : List Bool, 0 < L x
  /-- 按时刻的编码 -/
  f : ℕ → Cfg (Fin s.k) (Fin s.m) → Cfg (Fin K) (Fin M')
  d' : ℕ
  hfit : ∀ x : List Bool, Tbudget s x * L x ≤ configCount K M' (x.length ^ d' + d')
  hm : s.m ≤ M'
  hd : s.d ≤ d'
  /-- **第 0 格**：机器自己的初始格局（平铺输入，不是布局） -/
  hinit : ∀ x : List Bool, N.init x = f 0 (s.M.init x)
  /-- **第一趟 = 初始化**：跑满 `L` 步落到第 1 格 -/
  hinitLap : ∀ x : List Bool,
    N.run (L x) (f 0 (s.M.init x)) = f 1 (s.M.run 1 (s.M.init x))
  /-- **其余每趟 = 一步** -/
  hstepLap : ∀ (x : List Bool) (t : ℕ), 1 ≤ t → t < Tbudget s x →
    N.run (L x) (f t (s.M.run t (s.M.init x))) = f (t + 1) (s.M.run (t + 1) (s.M.init x))
  /-- 每趟内部每步都在空间内 -/
  hspaceLap : ∀ (x : List Bool) (t : ℕ), t < Tbudget s x → ∀ j ≤ L x,
    (N.run j (f t (s.M.run t (s.M.init x)))).space ≤ x.length ^ d' + d'
  /-- 终局带面在空间内 -/
  hspaceEnc : ∀ x : List Bool,
    (f (Tbudget s x) (s.M.run (Tbudget s x) (s.M.init x))).space ≤ x.length ^ d' + d'
  /-- **自己停机** -/
  hhaltEnc : ∀ x : List Bool,
    N.halted (f (Tbudget s x) (s.M.run (Tbudget s x) (s.M.init x)))
  /-- **判定等价**（预算内） -/
  hstateEnc : ∀ x : List Bool,
    (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      ((f (Tbudget s x) (s.M.run (Tbudget s x) (s.M.init x))).state = N.accept ↔
        (s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept)
  /-- **超预算 ⇒ 不接受** -/
  hoverEnc : ∀ x : List Bool,
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      (f (Tbudget s x) (s.M.run (Tbudget s x) (s.M.init x))).state ≠ N.accept

/-- **接口 ⇒ `StepLap`**（逐字段；`t = 0` 用 `hinit + hinitLap`，`t ≥ 1` 用 `hstepLap`）。 -/
def stepLap_of_initLapData {s : SpaceDecider} (h : InitLapData s) : StepLap s where
  K := h.K
  M' := h.M'
  N := h.N
  a := h.a
  b := h.b
  c := h.c
  L := h.L
  hL := h.hL
  hLpos := h.hLpos
  f := h.f
  d' := h.d'
  hfit := h.hfit
  hm := h.hm
  hd := h.hd
  hinit := h.hinit
  hlap := by
    intro x t ht
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      have hr : s.M.run 0 (s.M.init x) = s.M.init x := rfl
      rw [show (s.M.run (0 + 1) (s.M.init x)) = s.M.run 1 (s.M.init x) from rfl, hr]
      simpa using h.hinitLap x
    · exact h.hstepLap x t hpos ht
  hspaceLap := h.hspaceLap
  hspaceEnc := h.hspaceEnc
  hhaltEnc := h.hhaltEnc
  hstateEnc := h.hstateEnc
  hoverEnc := h.hoverEnc

/-- **`StepLap` ⇒ 接口**（反向；把 `t = 0` 的一趟记为"第一趟"）。 -/
def initLapData_of_stepLap {s : SpaceDecider} (h : StepLap s) : InitLapData s where
  K := h.K
  M' := h.M'
  N := h.N
  a := h.a
  b := h.b
  c := h.c
  L := h.L
  hL := h.hL
  hLpos := h.hLpos
  f := h.f
  d' := h.d'
  hfit := h.hfit
  hm := h.hm
  hd := h.hd
  hinit := h.hinit
  hinitLap := by
    intro x
    have hh := h.hlap x 0 (by unfold Tbudget; exact configCount_pos _ _ _)
    have hr : s.M.run 0 (s.M.init x) = s.M.init x := rfl
    rw [hr] at hh
    exact hh
  hstepLap := by
    intro x t _ ht
    exact h.hlap x t ht
  hspaceLap := h.hspaceLap
  hspaceEnc := h.hspaceEnc
  hhaltEnc := h.hhaltEnc
  hstateEnc := h.hstateEnc
  hoverEnc := h.hoverEnc

/-- **强度不变**：接口与 `StepLap` 逐点等价。 -/
theorem initLapData_iff_stepLap (s : SpaceDecider) :
    Nonempty (InitLapData s) ↔ Nonempty (StepLap s) := by
  constructor
  · rintro ⟨h⟩; exact ⟨stepLap_of_initLapData h⟩
  · rintro ⟨h⟩; exact ⟨initLapData_of_stepLap h⟩

/-- **接口 ⇒ `StepTracePoly`**（把 `trace`/`halts`/`spaceLe`/判定面全导出）。 -/
def stepTracePoly_of_initLapData {s : SpaceDecider} (h : InitLapData s) : StepTracePoly s :=
  stepTracePoly_of_stepLap (stepLap_of_initLapData h)

/-- **接口 ⇔ `StepTracePoly`**（两座桥接上）：接口与旧缺口同强。 -/
theorem initLapData_iff_stepTracePoly (s : SpaceDecider) :
    Nonempty (InitLapData s) ↔ Nonempty (StepTracePoly s) := by
  constructor
  · rintro ⟨h⟩; exact ⟨stepTracePoly_of_initLapData h⟩
  · rintro ⟨h⟩; exact ⟨initLapData_of_stepLap (stepLap_of_stepTracePoly h)⟩

/-- **`StepSimGapPoly`**（多项式缺口）：每个判定器都有初始化机即得。 -/
theorem stepSimGapPoly_of_initLapData
    (h : ∀ s : SpaceDecider, Nonempty (InitLapData s)) : StepSimGapPoly :=
  fun s => (initLapData_iff_stepTracePoly s).mp (h s)

/-- **条件式收口**：每个判定器都有初始化机 ⇒ `PSPACE ⊆ DSPACEStrict`。 -/
theorem pspace_subset_dspaceStrict_of_initLapData
    (h : ∀ s : SpaceDecider, Nonempty (InitLapData s)) : PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_stepLap
    (fun s => (initLapData_iff_stepLap s).mp (h s))

/-- **非平凡实例**：真停机的判定器上接口可满足（由既有的 `stepTracePoly_of_halting`
转来）。即接口不是空的，缺口全在"任意判定器"的构造侧。 -/
theorem initLapData_of_halting (s : SpaceDecider)
    (h : ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    Nonempty (InitLapData s) :=
  (stepTracePoly_of_halting s h).elim fun hp =>
    ⟨initLapData_of_stepLap (stepLap_of_stepTracePoly hp)⟩

/-- **非平凡实例的实体**：`3` 状态 `2` 字母，`start = accept = 0`、`δ` 全 `stay`，
一步就停；`inp := fun b => if b then 1 else 0` **保留输入**（`false ↦ 0`、`true ↦ 1`）。 -/
def tinyM : TM (Fin 3) (Fin 2) where
  start := 0
  accept := 0
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ a => (0, a, Dir.stay)

/-- 具体判定器：空间界 `|x|^1 + 1`（`d = 1`，够装 `|x|` 格输入）。 -/
def tinyDec : SpaceDecider := ⟨3, 2, tinyM, 1⟩

/-- `tinyM` 在每个输入上都「在界内停机」（第 0 步就停在 `accept`）。 -/
theorem tinyM_haltsInSpace : ∀ x : List Bool, HaltsInSpace tinyM x (x.length ^ 1 + 1) := by
  intro x
  refine haltsInSpace_of_haltsInTime tinyM x (t := 0) (S := x.length ^ 1 + 1)
    (Nat.zero_le _) ?_ ?_
  · left
    show (tinyM.run 0 (tinyM.init x)).state = tinyM.accept
    rw [show tinyM.run 0 (tinyM.init x) = tinyM.init x from by simp [TM.run]]
    cases x <;> rfl
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    show (tinyM.run 0 (tinyM.init x)).space ≤ x.length ^ 1 + 1
    rw [show tinyM.run 0 (tinyM.init x) = tinyM.init x from by simp [TM.run], Nat.pow_one]
    exact init_space_le tinyM x

/-- **非平凡实例（具体机器 + 保留输入）**：`tinyDec` 上接口可满足。
这就把 `initLapData_of_halting` 从"抽象条件句"落到一台真机器上。 -/
theorem initLapData_tinyDec : Nonempty (InitLapData tinyDec) :=
  initLapData_of_halting tinyDec tinyM_haltsInSpace

/-- 推论：`tinyDec` 上 `StepTracePoly`、`StepLap` 都可满足（接口不是空的）。 -/
theorem stepTracePoly_tinyDec : Nonempty (StepTracePoly tinyDec) :=
  (initLapData_iff_stepTracePoly tinyDec).mp initLapData_tinyDec

/-! ## §6 数字自检

下面把 §2–§4 的闭式在具体判定器上 `#eval` 出来（`d = 0, 1, 2` 与 `|x| = 1, 2, 14`），
核对"初始化 ≤ lapL"、"2·Mbudget+3 ≤ |x|+1+lapL"、"d=0 时预算 = 1"。
这些都是 `#eval`/定理，不是描述。 -/

section Numbers

/-- 实例判定器：`3` 状态 `3` 字母，`δ` 全 `stay`（`d` 取不同值看数字）。 -/
def instDec (dd : ℕ) : SpaceDecider :=
  ⟨3, 3, demoM, dd⟩

-- `d = 0`：bandWidth = 3、lapCost = 30、initLapCost = 28、lapL = 58、Mbudget = 1
#eval (bandWidth (instDec 0) [true, true], lapCost (instDec 0) [true, true],
       initLapCost (instDec 0) [true, true], lapL (instDec 0) [true, true],
       Mbudget (instDec 0) [true, true])

-- `d = 1`、`|x| = 2`：bandWidth = 5、lapCost = 38、initLapCost = 40、lapL = 78、Mbudget = 3
#eval (bandWidth (instDec 1) [true, true], lapCost (instDec 1) [true, true],
       initLapCost (instDec 1) [true, true], lapL (instDec 1) [true, true],
       Mbudget (instDec 1) [true, true])

-- `d = 2`、`|x| = 14`：bandWidth = 200、lapCost = 818、initLapCost = 1210、lapL = 2028、Mbudget = 198
#eval (bandWidth (instDec 2) (List.replicate 14 true), lapCost (instDec 2) (List.replicate 14 true),
       initLapCost (instDec 2) (List.replicate 14 true), lapL (instDec 2) (List.replicate 14 true),
       Mbudget (instDec 2) (List.replicate 14 true))

-- §3 余量：`|x|+1+lapL − (2·Mbudget+3)`，应等于 `8n^d+n+8d+45`
#eval (let x : List Bool := [true, true]
       let s := instDec 1
       (x.length + 1 + lapL s x) - (2 * Mbudget s x + 3))          -- 期望 8·2+2+8+46 = 72
#eval (let x : List Bool := List.replicate 14 true
       let s := instDec 2
       (x.length + 1 + lapL s x) - (2 * Mbudget s x + 3))          -- 期望 8·196+14+16+46 = 1644

-- §4：`d = 0`、`|x| = 14` 时初始带长 14 > 预算 1（溢出分支）
#eval ((instDec 0).M.init (List.replicate 14 true)).space        -- 14
#eval Mbudget (instDec 0) (List.replicate 14 true)               -- 1
-- §4 对照：d=0 的带面 3 格 < 14 格输入布局的 31 格（溢出，不是趟价差格）
#eval bandWidth (instDec 0) (List.replicate 14 true)             -- 3
#eval 2 * (14 : ℕ) + 3                                           -- 31

end Numbers

end

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.space_move_bounds
#print axioms PvsNP.space_step_bounds
#print axioms PvsNP.space_run_ge
#print axioms PvsNP.space_run_le
#print axioms PvsNP.space_mono_between
#print axioms PvsNP.init_space_cons
#print axioms PvsNP.initLapCost_poly
#print axioms PvsNP.lapL_poly
#print axioms PvsNP.lapL_pos
#print axioms PvsNP.bandWidth_le_lapL
#print axioms PvsNP.lap1_band_lower
#print axioms PvsNP.lap1_band_lower_cons
#print axioms PvsNP.band_fits_lapL
#print axioms PvsNP.band_slack_lapL
#print axioms PvsNP.Mbudget_d0
#print axioms PvsNP.overflow_at_init
#print axioms PvsNP.d0_14_overflows
#print axioms PvsNP.lapCost_d0
#print axioms PvsNP.bandWidth_d0
#print axioms PvsNP.d0_14_layout_gt_band
#print axioms PvsNP.d0_small_input
#print axioms PvsNP.stepLap_of_initLapData
#print axioms PvsNP.initLapData_of_stepLap
#print axioms PvsNP.initLapData_iff_stepLap
#print axioms PvsNP.stepTracePoly_of_initLapData
#print axioms PvsNP.initLapData_iff_stepTracePoly
#print axioms PvsNP.stepSimGapPoly_of_initLapData
#print axioms PvsNP.pspace_subset_dspaceStrict_of_initLapData
#print axioms PvsNP.initLapData_of_halting
#print axioms PvsNP.tinyM_haltsInSpace
#print axioms PvsNP.initLapData_tinyDec
#print axioms PvsNP.stepTracePoly_tinyDec
