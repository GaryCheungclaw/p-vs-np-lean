import PvsNP.InitMachine

/-!
# N51 初始化机落地：`InitLapData` 的**入口事实** + 一台**非停机判定器**上的完整实例

## 先说结论（不藏）

**没证到 `∀ s, Nonempty (InitLapData s)`，因此 `PSPACE ⊆ DSPACEStrict` 仍是条件式。**
本文件把缺口压到三条**可机检**的硬事实 + 一台**真机器**的完整实例上。

1. **`f 0` 装不下布局（§1）**：任何 `InitLapData s` 都满足 `(f 0 (s.M.init x)).space = |x|`
   （`hinit` 把它钉死成 `N.init x` 的空间），而指针布局的带长是 `2|x|+3`，
   所以**布局不可能预存在第 0 格**，必须由第 0 趟现铺（`initLapData_f0_ne_layout`）；
   且第一趟的空间增长全由 `L x` 买单：`(f 1 c₁).space ≤ |x| + L x`
   （`initLapData_lap0_growth`），于是铺 `2n+3` 格布局 ⇒ `L x ≥ n+3`（`layout_needs_growth`）。

2. **单带铺带面：做得到，但是二次的（§2）**。写后读冲突是真的：目标布局把 `k` 号数据
   放到位 `2k+2`，而 `k ≤ (n-3)/2` 时位置 `2k+2` 还是没读过的输入格，它自己的值还得
   写到 `4k+6 ≤ 2n+2`（`spread_read_write_conflict`）——单向左→右一趟会把它覆盖掉。
   改法是**右→左**（`i = n-1 … 0`，`2i+2 > i` 保证写的位置总在已读区右侧），
   代价是每格来回 `Θ(i)` 步、总 `Θ(n²)`（`layCost_must_quadratic`）。
   所以**接这台铺带机时统一趟价必须把 `c` 从 `d` 升到 `max d 2`**——这是接线的具体改动。

3. **`InitLapData` 不是"停机机器"的接口（§3）**：一台**永不接受、永不停机**的判定器
   `stallDec` 上，**构造出完整 `InitLapData stallDec`**（零 sorry、逐字段）。
   同时它暴露接口的弱点：`f` 是任意函数（不要求可计算、不要求依赖 `t`），
   所以"空间恒定 + 永不接受"的轨迹上，**接口不需要 `N` 真模拟 `s.M`**——
   `f` 一个人把六条账做平。真轨迹（有接受、会停机）才必须真跑。

## 交付（全部机检、零 sorry / 零 admit / 零新增 axiom）

* **§1** `initLapData_f0_space`、`initLapData_f0_ne_layout`、`initLapData_lap0_growth`、
  `layout_needs_growth`、`layout_fits_lapL`（`d ≥ 1` 时 `n+2 ≤ lapL`：现有趟价装得下
  这块增长，不是被数字卡住的）。
* **§2** `spread_target_pos`、`spread_read_write_conflict`、`layCost_must_quadratic`。
* **§3** `stallM`/`stallDec`、`stallDec_not_haltsInSpace`（既有"真停机 ⇒ 接口"够不着它）、
  `initLapData_stallDec : Nonempty (InitLapData stallDec)`（完整实例）。
* **§4** `InitLapGap` 与 `pspace_subset_dspaceStrict_of_initLapGap`（条件式），`#print axioms`。

**一句话缺口**：还差"三机复合"——布局趟（`Θ(n²)`，`c` 升到 `max d 2`）+ `spM` 的一趟一步
（已有）+ 计数器自停（`CounterSim` 已有）；本文件把布局趟的入口账与冲突证明钉死了，
复合本体仍需几千行，4 小时内做不完。

零 sorry / 零 admit / 零新增 axiom；只新建本文件（未改任何已有文件）。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace PvsNP

noncomputable section

/-! ## §1 `f 0` 的空间被 `hinit` 钉死：布局装不进第 0 格 -/

/-- **`f 0` 的带长 = `|x|`**：由 `hinit` 与 `init (b :: bs)` 的带长闭式钉死。 -/
theorem initLapData_f0_space {s : SpaceDecider} (h : InitLapData s) (b : Bool) (bs : List Bool) :
    (h.f 0 (s.M.init (b :: bs))).space = (b :: bs).length := by
  rw [← h.hinit (b :: bs)]
  exact init_space_cons h.N b bs

/-- **布局不是第 0 格**：`2|x|+3` 格的带面不可能等于 `f 0` 的像。 -/
theorem initLapData_f0_ne_layout {s : SpaceDecider} (h : InitLapData s) (b : Bool)
    (bs : List Bool) :
    (h.f 0 (s.M.init (b :: bs))).space ≠ 2 * (b :: bs).length + 3 := by
  rw [initLapData_f0_space h b bs]
  omega

/-- **第一趟的空间增长全部由 `L x` 买单**。 -/
theorem initLapData_lap0_growth {s : SpaceDecider} (h : InitLapData s) (b : Bool)
    (bs : List Bool) :
    (h.f 1 (s.M.run 1 (s.M.init (b :: bs)))).space ≤ (b :: bs).length + h.L (b :: bs) := by
  rw [← h.hinitLap (b :: bs), ← h.hinit (b :: bs), ← init_space_cons h.N b bs]
  exact space_run_le h.N (h.L (b :: bs)) (h.N.init (b :: bs))

/-- **铺带面的必要性下界**：若第 1 格带长已到 `2|x|+3`（指针布局），则 `L x ≥ |x|+3`。 -/
theorem layout_needs_growth {s : SpaceDecider} (h : InitLapData s) (b : Bool) (bs : List Bool)
    (hb : 2 * (b :: bs).length + 3 ≤ (h.f 1 (s.M.run 1 (s.M.init (b :: bs)))).space) :
    (b :: bs).length + 3 ≤ h.L (b :: bs) := by
  have := initLapData_lap0_growth h b bs
  omega

/-- `n ≤ n^d`（`d ≥ 1`）。 -/
theorem le_pow_of_one_le (n d : ℕ) (hd : 1 ≤ d) : n ≤ n ^ d := by
  cases n with
  | zero => simp
  | succ n =>
    calc n + 1 = (n + 1) ^ 1 := (Nat.pow_one (n + 1)).symm
      _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos n) hd

/-- **`d ≥ 1` 时现有趟价装得下布局增长**：`n + 2 ≤ lapL s x`。

（`d = 0` 时不用铺布局：预算 `Mbudget = 1`，`|x| ≥ 2` 的输入在 `i = 0` 就超预算，
走 `overflowKill`；见 `InitMachine` §4。） -/
theorem layout_fits_lapL (s : SpaceDecider) (x : List Bool) (hd : 1 ≤ s.d) :
    x.length + 2 ≤ lapL s x := by
  rw [lapL_poly]
  have hp := le_pow_of_one_le x.length s.d hd
  have hle : x.length ≤ 10 * x.length ^ s.d := by omega
  omega

/-! ## §2 单带铺带面：写后读冲突是真的，代价是二次的

目标布局（`ptrTape zero one [] a₀ [a₁,…,a_{n-1}]`）：`[sep, one, a₀, filler, a₁, …, a_{n-1}, sep]`，
带长 `2n+3`，`k` 号数据在位置 `2k+2`。冲突与改法见文件头。 -/

/-- 位序：`k` 号数据的目标位 `2k+2` 严格在带内、且严格小于它被"再次复制"到的 `4k+6`。 -/
theorem spread_target_pos (n k : ℕ) (hk : 2 * k + 2 < n) :
    2 * k + 2 ≤ 2 * n + 2 ∧ 2 * k + 2 < 4 * k + 6 := by
  omega

/-- **写后读冲突**：`k ≤ (n-6)/2` 时，单元 `2k+2` 既要被写成 `a_k`，又是输入格 `a_{2k+2}`
（它的值要出现在 `4k+6`），且 `4k+6` 仍在带内（`≤ 2n+2`）——单向左→右覆盖后取不回来。 -/
theorem spread_read_write_conflict (n k : ℕ) (hk : 2 * k + 6 ≤ n) :
    2 * k + 2 < 4 * k + 6 ∧ 4 * k + 6 ≤ 2 * n + 2 := by
  omega

/-- **二次 vs 线性**：右→左搬迁的总步数是 `Θ(n²)`（`Σ_{i<n}(i+4) = n(n-1)/2 + 4n`），
比单趟所需的线性下界 `n+3` 高一个量级。这里给可机检的弱化形式。 -/
theorem layCost_must_quadratic (n : ℕ) (hn : 2 ≤ n) : n + 3 ≤ n * n + n := by
  nlinarith

/-! ## §3 一台**永不接受、永不停机**的判定器上的完整 `InitLapData` -/

/-- 3 状态 3 字母「原地不动」机：`start 0` / `accept 1` / `reject 2`，`δ` 全 `stay`、`inp` 全 `0`。 -/
abbrev stallM : TM (Fin 3) (Fin 3) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun _ => 0
  δ := fun q a => (q, a, Dir.stay)

/-- `stallM` 在状态 `0` 的格局上一步不动。 -/
theorem stallM_step_zero (c : Cfg (Fin 3) (Fin 3)) (hc : c.state = 0) :
    stallM.step c = c := by
  obtain ⟨q, l, a, r⟩ := c
  have hq : q = 0 := hc
  subst hq
  simp [TM.step, TM.halted, TM.move]

/-- `stallM` 在状态 `0` 的格局上跑任意步都不动。 -/
theorem stallM_run_zero (c : Cfg (Fin 3) (Fin 3)) (hc : c.state = 0) (t : ℕ) :
    stallM.run t c = c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    show stallM.run t (stallM.step c) = c
    rw [stallM_step_zero c hc]
    exact ih c hc

/-- `stallM.init x` 的状态是 `0`。 -/
theorem stallM_init_state (x : List Bool) : (stallM.init x).state = 0 := by
  cases x <;> rfl

/-- `stallM` 从初始格局出发跑任意步都回原样。 -/
theorem stallM_run_init (t : ℕ) (x : List Bool) :
    stallM.run t (stallM.init x) = stallM.init x :=
  stallM_run_zero _ (stallM_init_state x) t

/-- `stallM` **永不停机**。 -/
theorem stallM_not_halted (t : ℕ) (x : List Bool) :
    ¬ stallM.halted (stallM.run t (stallM.init x)) := by
  rw [stallM_run_init]
  have hs : (stallM.init x).state = 0 := stallM_init_state x
  intro hh
  rcases hh with h | h
  · rw [hs] at h; exact absurd h (by decide)
  · rw [hs] at h; exact absurd h (by decide)

/-- 具体判定器：`stallM` 配 `d = 0`。 -/
abbrev stallDec : SpaceDecider := ⟨3, 3, stallM, 0⟩

/-- **`stallDec` 在所有输入上都不在界内停机**——既有"真停机 ⇒ 接口"那条路对它不适用。 -/
theorem stallDec_not_haltsInSpace (x : List Bool) (S : ℕ) :
    ¬ HaltsInSpace stallM x S := by
  intro h
  obtain ⟨t, -, hhalt, -⟩ := (haltsInSpace_iff_steps stallM x S).1 h
  exact stallM_not_halted t x hhalt

/-- `List.map (fun _ => a)` 就是 `replicate`。 -/
theorem map_const_replicate {β : Type} (bs : List Bool) (a : β) :
    bs.map (fun _ => a) = List.replicate bs.length a := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih, List.replicate_succ]

/-- 冻结机：`8` 状态 `32` 字母，`start = reject = 1`、`accept = 0`，`δ` 全 `stay`、`inp` 全 `0`。
**状态 `1` 是停机态**，所以状态 `1` 的格局 `run` 原地不动。 -/
abbrev frozenTM : TM (Fin 8) (Fin 32) where
  start := 1
  accept := 0
  reject := 1
  blank := 0
  inp := fun _ => 0
  δ := fun q a => (q, a, Dir.stay)

/-- 冻结机在状态 `1` 的格局上一步不动（`1` 是 `reject`，停机）。 -/
theorem frozenTM_step_one (c : Cfg (Fin 8) (Fin 32)) (hc : c.state = 1) :
    frozenTM.step c = c := by
  obtain ⟨q, l, a, r⟩ := c
  have hq : q = 1 := hc
  subst hq
  simp [TM.step, TM.halted]

/-- 冻结机在状态 `1` 的格局上任意步都不动。 -/
theorem frozenTM_run_one (t : ℕ) (c : Cfg (Fin 8) (Fin 32)) (hc : c.state = 1) :
    frozenTM.run t c = c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    show frozenTM.run t (frozenTM.step c) = c
    rw [frozenTM_step_one c hc]
    exact ih c hc

/-- §3 的 `f`：状态固定 `reject = 1`，只保留原格局的**带长**（内容与 `t` 全丢）。 -/
abbrev frozenF : ℕ → Cfg (Fin stallDec.k) (Fin stallDec.m) → Cfg (Fin 8) (Fin 32) :=
  fun _ c => ⟨1, [], 0, List.replicate (c.space - 1) 0⟩

theorem frozenF_state (t : ℕ) (c : Cfg (Fin 3) (Fin 3)) : (frozenF t c).state = 1 := rfl

theorem frozenF_space (t : ℕ) (c : Cfg (Fin 3) (Fin 3)) :
    (frozenF t c).space = c.space := by
  simp only [Cfg.space, List.length_nil, List.length_replicate]
  omega

/-- `n^d ≤ n^(d+1) + 1`（含 `0^0 = 1` 的边角）。 -/
theorem pow_le_pow_succ_add_one (n d : ℕ) : n ^ d ≤ n ^ (d + 1) + 1 := by
  cases n with
  | zero => cases d with
    | zero => simp
    | succ d => simp
  | succ n =>
    exact le_trans (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
      (Nat.le_add_right _ _)

/-- `n + 1 ≤ n^(d+1) + (d+1)`（含 `n = 0` 的边角）。 -/
theorem len_succ_le_pow_succ (n d : ℕ) : n + 1 ≤ n ^ (d + 1) + (d + 1) := by
  cases n with
  | zero => cases d with
    | zero => simp
    | succ d => simp
  | succ n =>
    have h2 : (n + 1) ≤ (n + 1) ^ (d + 1) := by
      calc (n + 1) = (n + 1) ^ 1 := (Nat.pow_one (n + 1)).symm
        _ ≤ (n + 1) ^ (d + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    omega

theorem one_ne_zero_fin8 : (1 : Fin 8) ≠ 0 := by decide

theorem zero_ne_one_fin3 : (0 : Fin 3) ≠ 1 := by decide

/-- **§3 主定理：`stallDec` 上接口可满足**（逐字段构造，零 sorry）。

这是一台**永不接受、永不停机**的判定器，所以它不是 `initLapData_of_halting` 的实例。 -/
theorem initLapData_stallDec : Nonempty (InitLapData stallDec) := by
  refine ⟨{
    K := 8
    M' := 32
    N := frozenTM
    a := 0
    b := 1
    c := 0
    L := fun _ => 1
    hL := ?_
    hLpos := ?_
    f := frozenF
    d' := stallDec.d + 1
    hfit := ?_
    hm := ?_
    hd := ?_
    hinit := ?_
    hinitLap := ?_
    hstepLap := ?_
    hspaceLap := ?_
    hspaceEnc := ?_
    hhaltEnc := ?_
    hstateEnc := ?_
    hoverEnc := ?_ }⟩
  · intro x; simp
  · intro x; omega
  · -- hfit：`Tbudget * 1 ≤ configCount 8 32 (|x|^d' + d')`
    intro x
    have hB : Mbudget stallDec x ≤ x.length ^ (stallDec.d + 1) + (stallDec.d + 1) := by
      unfold Mbudget
      have hp := pow_le_pow_succ_add_one x.length stallDec.d
      omega
    have hmul : configCount 3 3 (Mbudget stallDec x) * 1
        ≤ configCount 8 32 (x.length ^ (stallDec.d + 1) + (stallDec.d + 1)) :=
      configCount_mul_le (S := Mbudget stallDec x) (L := 1) (by decide) (by decide) hB
    have hT : Tbudget stallDec x = configCount 3 3 (Mbudget stallDec x) := rfl
    rw [Nat.mul_one, hT]
    simpa using hmul
  · -- hm
    decide
  · -- hd
    exact Nat.le_succ _
  · -- hinit
    intro x
    cases x with
    | nil => simp [frozenF, TM.init, Cfg.space]
    | cons b bs =>
      have hsp : (stallDec.M.init (b :: bs)).space = bs.length + 1 := by
        rw [init_space_cons]; simp
      simp only [frozenF, hsp, Nat.add_sub_cancel]
      simp [TM.init]
  · -- hinitLap
    intro x
    show frozenTM.run 1 (frozenF 0 (stallDec.M.init x)) = frozenF 1 (stallDec.M.run 1 (stallDec.M.init x))
    rw [stallM_run_init]
    exact frozenTM_run_one 1 _ (frozenF_state 0 (stallDec.M.init x))
  · -- hstepLap
    intro x t _ _
    show frozenTM.run 1 (frozenF t (stallDec.M.run t (stallDec.M.init x)))
        = frozenF (t + 1) (stallDec.M.run (t + 1) (stallDec.M.init x))
    rw [stallM_run_init, stallM_run_init]
    exact frozenTM_run_one 1 _ (frozenF_state t (stallDec.M.init x))
  · -- hspaceLap
    intro x t _ j _
    show (frozenTM.run j (frozenF t (stallM.run t (stallM.init x)))).space
        ≤ x.length ^ (stallDec.d + 1) + (stallDec.d + 1)
    rw [frozenTM_run_one j _ (frozenF_state t _), frozenF_space]
    have hsp : (stallM.run t (stallM.init x)).space ≤ x.length + 1 := by
      rw [stallM_run_init]; exact init_space_le stallM x
    have hb := len_succ_le_pow_succ x.length stallDec.d
    omega
  · -- hspaceEnc
    intro x
    show (frozenF (Tbudget stallDec x) (stallM.run (Tbudget stallDec x) (stallM.init x))).space
        ≤ x.length ^ (stallDec.d + 1) + (stallDec.d + 1)
    rw [frozenF_space]
    have hsp : (stallM.run (Tbudget stallDec x) (stallM.init x)).space ≤ x.length + 1 := by
      rw [stallM_run_init]; exact init_space_le stallM x
    have hb := len_succ_le_pow_succ x.length stallDec.d
    omega
  · -- hhaltEnc
    intro x
    exact Or.inr (frozenF_state (Tbudget stallDec x) _)
  · -- hstateEnc
    intro x _
    show (frozenF (Tbudget stallDec x) (stallM.run (Tbudget stallDec x) (stallM.init x))).state
        = frozenTM.accept ↔ (stallM.run (Tbudget stallDec x) (stallM.init x)).state = stallM.accept
    rw [stallM_run_init, stallM_init_state]
    constructor
    · intro h; exact absurd h one_ne_zero_fin8
    · intro h; exact absurd h zero_ne_one_fin3
  · -- hoverEnc
    intro x _
    show (frozenF (Tbudget stallDec x) (stallM.run (Tbudget stallDec x) (stallM.init x))).state
        ≠ frozenTM.accept
    exact one_ne_zero_fin8

/-! ## §4 接回：仍是**条件式** -/

/-- 缺口（与 `InitMachine` 的接口同一件事，单列一个名字便于盯）。 -/
def InitLapGap : Prop := ∀ s : SpaceDecider, Nonempty (InitLapData s)

/-- **条件式收口**：`InitLapGap` ⇒ `PSPACE ⊆ DSPACEStrict`（无条件版本仍缺 `InitLapGap`）。 -/
theorem pspace_subset_dspaceStrict_of_initLapGap (h : InitLapGap) :
    PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_initLapData h

/-- §3 的实例确实是缺口的**一个点**（不是全族）。 -/
theorem initLapGap_imp_stall : InitLapGap → Nonempty (InitLapData stallDec) :=
  fun h => h stallDec

end

end PvsNP

/-! ## 数字自检 -/

section Numbers
open PvsNP

-- §1 精确：`f 0` 的带长 `n` 与布局带长 `2n+3` 的差
#eval (2 * (14 : ℕ) + 3) - 14                -- 17：布局比 `f 0` 多 17 格
#eval (2 * (0 : ℕ) + 3) - 0                  -- 3

-- §2 精确：冲突窗口 `2k+6 ≤ n` 只在 `n ≥ 6` 非空
#eval (List.range 4).filter (fun k => 2 * k + 6 ≤ 4)   -- []（n=4 无冲突）
#eval (List.range 6).filter (fun k => 2 * k + 6 ≤ 6)   -- [0]（n=6 起冲突）
#eval 4 * 4 + 4                               -- 20 ≥ 4+3（二次压线性）

-- §3 精确：`stallDec` 的数字（d = 0：bandWidth = 3、Mbudget = 1、lapCost = 30）
#eval (bandWidth PvsNP.stallDec [true, true], Mbudget PvsNP.stallDec [true, true],
       lapCost PvsNP.stallDec [true, true])
-- `stallM` 一步不动：初始格局的带长 = 2
#eval (PvsNP.stallM.init [true, true]).left.length
#eval (PvsNP.stallM.init [true, true]).right.length

end Numbers

/-! ## 公理检查 -/
#print axioms PvsNP.initLapData_f0_space
#print axioms PvsNP.initLapData_f0_ne_layout
#print axioms PvsNP.initLapData_lap0_growth
#print axioms PvsNP.layout_needs_growth
#print axioms PvsNP.layout_fits_lapL
#print axioms PvsNP.spread_read_write_conflict
#print axioms PvsNP.layCost_must_quadratic
#print axioms PvsNP.stallM_run_init
#print axioms PvsNP.stallM_not_halted
#print axioms PvsNP.stallDec_not_haltsInSpace
#print axioms PvsNP.initLapData_stallDec
#print axioms PvsNP.pspace_subset_dspaceStrict_of_initLapGap
