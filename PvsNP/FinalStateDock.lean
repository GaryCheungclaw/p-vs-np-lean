/-
# FinalStateDock · 精确拆解 + 「族 × 状态数 k」网格（**未全证**）

`OracleSimSpace` §7 把 `P^A ⊆ PSPACE` 的机器层压到一条具名命题 `FinalStateDock`
（`run` 终点态 = `orun` 终点态）。本文件不把它当定理：拆成可分别机检的部件，
在若干「族 × k」格上真正证出来。零 `sorry`、零新 `axiom`。

## 已证（按格；非空实例在哪一列都标了）

| 族 | 切片条件 | k = 1 | k ≥ 2 | 路线 |
|---|---|---|---|---|
| A | `p = 0` | ✅ `dockZero`（`V.accept = V.start`，RHS 恒真） | ✅ `dockZero` | `DockEq` 直证（常量模拟器） |
| B | `p = 1`、`start = ask` 非停机 | 空片（`start = ask ≠ accept` 与 `Fin 1` 矛盾） | ✅ `dockOne`，实例 `dockOne_instance`（k=3） | `DockEq` 直证 |
| C | 从不 `ask`、按时停机 | 空片（`neverAsk_k1_empty`） | ✅ `dockStruct_freeHalt` + `dockBit_freeSim`，实例 `dockStruct_freeHalt_instance`（k=3,m=2） | `DockStruct`+`DockBit`（恒等 φ） |
| D（新） | **自答机**（`yes = no`、`ask` 一步原地换态）、按时停机 | 空片（`selfAnswering_k1_empty`） | ✅ `dock_selfAnswer`，实例 `dock_selfAnswer_instance`（k=4,m=2） | `DockStruct`+`DockBit`（恒等 φ） |

- `finalStateDock_iff_all` / `finalStateDock_of_cover`：整条 dock 的逐字拆解 + 覆盖组装。
- `finalStateDock_of_struct_bit`（整条）/ `finalStateDockOn_of_struct_bit_on`（分片）：
  `DockStruct` + `DockBit` ⇒ dock，纯逻辑，无 gap。**第一次有非空见证**（族 C/D）。
- 空间侧：`space_stable_of_halted` + `correct_of_dock_early`（终点空间降成「按时停机
  且停机前空间够」，不碰解释器）。
- 族 D **严格超出**族 C：`selfAsk_fails_neverAsk` 机检「自答机第 0 步就停在 `ask`」——
  C 的「从不提问」前提对它为假，但格局轨迹仍与 `run` 逐时刻相同（`cfg_eq_of_selfAnswer`）。
- `no_dockBit_k1`：`k = 1` 时 2 态常量机的 `DockBit` **必然失败**（`Fin 1` 只有一点），
  所以 A/B 的 `k = 1` 格只能走 `DockEq` 直证（`dockZero`/`dockOne` 正是）——不是漏做。

## 未证 / 剩余缺口
* **全量覆盖没有**：`DockEq` 要模拟器在 `configCount` 步末的接受态等于 `V` 在**恰好**
  `p.eval` 步的态。`V` 可能在 `p.eval` 前既不接受也不拒绝，而 `run` 到 `configCount`
  仍可能接受 ⇒ 必须让解释器**在正确时刻停机并复算查询**（仓库自评 1500–3000 行）。
* 机检反例 `not_dock_identity`：`sim := V.toTM` 在 `p = 0` 上就失败
  （`configCount 4 2 1 = 25` 步进接受态，而 `orun 0` 停在 `start`）。
* **多次查询（≥ 2）、任意非恒定 `A`**：`DockStruct`/`DockBit` 映射未构造。卡点就在
  `OTM.ostep`：`answer` 把 `buf` 清空、`plain` 又把它追加——「同一查询同一答案的复算」
  这一层语义还没有机器，所以族 B/D 都只覆盖「答案不改变其后轨迹」的单次情形。
-/

import PvsNP.OracleSimSpace

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

namespace PvsNP
namespace OracleSimSpace

open Polynomial

/-! ## §0 记法：一条 dock 方程 -/

/-- 一条 dock 方程：模拟器跑满 `configCount` 步的终点态 = 被模拟机器跑 `p.eval |x|` 步的终点态。 -/
def DockEq (A : List Bool → Bool) (sim : SimFamily)
    (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool) : Prop :=
  ((sim k m V p).M.run
      (configCount (sim k m V p).k (sim k m V p).m
        (x.length ^ (sim k m V p).d + (sim k m V p).d))
      ((sim k m V p).M.init x)).state = (sim k m V p).M.accept ↔
    (V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept

/-- `FinalStateDock` 逐字就是「所有 `(k,m,V,p,x)` 的 `DockEq` 都成立」。 -/
theorem finalStateDock_iff_all (A : List Bool → Bool) (s : ℕ → ℕ) (sim : SimFamily) :
    FinalStateDock A s sim ↔ ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      DockEq A sim k m V p x :=
  Iff.rfl

/-- **分片 dock**：只在满足 `P` 的那些 `(k,m,V,p,x)` 上要求 `DockEq`。
`P` 的第 5 个参数是输入 `x`，因为「按时停机」「不提问」这类条件都要提到 `x`。 -/
def FinalStateDockOn (A : List Bool → Bool) (s : ℕ → ℕ) (sim : SimFamily)
    (P : (k : ℕ) → (m : ℕ) → OTM (Fin k) (Fin m) → ℕ[X] → List Bool → Prop) : Prop :=
  ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
    P k m V p x → DockEq A sim k m V p x

/-- **覆盖组装**：若每个 `(k,m,V,p,x)` 都落在某个已证分片的覆盖里，则整条 dock 成立。
这就是「把 `FinalStateDock` 拆成三部分逐部分机检」的组装规则。 -/
theorem finalStateDock_of_cover {A : List Bool → Bool} {s : ℕ → ℕ} {sim : SimFamily}
    {P : (k : ℕ) → (m : ℕ) → OTM (Fin k) (Fin m) → ℕ[X] → List Bool → Prop}
    (hP : FinalStateDockOn A s sim P)
    (hcov : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool), P k m V p x) :
    FinalStateDock A s sim :=
  fun k m V p x => hP k m V p x (hcov k m V p x)

/-! ## §1 三部分：结构相等 / 输出位相等 / 空间不变 -/

/-- **结构相等**：模拟器终点态经状态映射 `φ` 落到 `orun` 的终点态。 -/
def DockStruct (A : List Bool → Bool) (sim : SimFamily)
    (φ : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin (sim k m V p).k → Fin k) : Prop :=
  ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
    φ k m V p ((sim k m V p).M.run (configCount (sim k m V p).k (sim k m V p).m
        (x.length ^ (sim k m V p).d + (sim k m V p).d)) ((sim k m V p).M.init x)).state
      = (V.orun A (p.eval x.length) (V.oinit x)).cfg.state

/-- **输出位相等**：`φ` 的接受原像**恰**是模拟器的接受态（两向都要，不是单向）。 -/
def DockBit (sim : SimFamily)
    (φ : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin (sim k m V p).k → Fin k) : Prop :=
  ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (q : Fin (sim k m V p).k),
    φ k m V p q = V.accept ↔ q = (sim k m V p).M.accept

/-- **结构 + 输出位 ⇒ `FinalStateDock`**（本文件的主分解定理，纯逻辑，无 gap）。 -/
theorem finalStateDock_of_struct_bit {A : List Bool → Bool} {s : ℕ → ℕ} {sim : SimFamily}
    {φ : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin (sim k m V p).k → Fin k}
    (hs : DockStruct A sim φ) (hb : DockBit sim φ) : FinalStateDock A s sim := by
  refine fun k m V p x => ?_
  have h := hb k m V p ((sim k m V p).M.run
    (configCount (sim k m V p).k (sim k m V p).m
      (x.length ^ (sim k m V p).d + (sim k m V p).d))
    ((sim k m V p).M.init x)).state
  rw [hs k m V p x] at h
  exact h.symm

/-- 停机后 `run` 恒定（任意起点）；`TM.run_stable` 的一般化。 -/
theorem run_stable_cfg {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ} {t0 i : ℕ}
    (hh : M.halted (M.run t0 c)) (h : t0 ≤ i) : M.run i c = M.run t0 c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [TM.run_add]
  exact TM.run_of_halted M hh j

/-- **空间不变（停机型）**：`0..t0` 停机且全程空间 `≤ S` ⇒ 任何时刻都 `≤ S`。 -/
theorem space_stable_of_halted {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ}
    {t0 S : ℕ} (hh : M.halted (M.run t0 c)) (hsp : ∀ i ≤ t0, (M.run i c).space ≤ S) :
    ∀ i, (M.run i c).space ≤ S := by
  intro i
  by_cases hi : i ≤ t0
  · exact hsp i hi
  · rw [run_stable_cfg M hh (Nat.le_of_not_le hi)]
    exact hsp t0 le_rfl

/-- 把 `correct_of_dock` 的「终点空间」前提降成「存在按时停机的 `t0`，其前空间都 `≤ S`」。 -/
theorem correct_of_dock_early {A : List Bool → Bool} {s : ℕ → ℕ} {sim : SimFamily}
    (hd : FinalStateDock A s sim)
    (hearly : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      ∃ t0 ≤ configCount (sim k m V p).k (sim k m V p).m
          (x.length ^ (sim k m V p).d + (sim k m V p).d),
        (sim k m V p).M.halted ((sim k m V p).M.run t0 ((sim k m V p).M.init x)) ∧
        ∀ i ≤ t0, ((sim k m V p).M.run i ((sim k m V p).M.init x)).space
          ≤ x.length ^ (sim k m V p).d + (sim k m V p).d) :
    ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      ((V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept) ↔
        acceptsInSpace (sim k m V p).M x
          (x.length ^ (sim k m V p).d + (sim k m V p).d) = true := by
  intro k m V p x
  obtain ⟨t0, ht0, hhalt, hsp⟩ := hearly k m V p x
  have hh : (sim k m V p).M.halted ((sim k m V p).M.run
      (configCount (sim k m V p).k (sim k m V p).m
        (x.length ^ (sim k m V p).d + (sim k m V p).d)) ((sim k m V p).M.init x)) := by
    rw [run_stable_cfg (sim k m V p).M hhalt ht0]
    exact hhalt
  have hsp' : ((sim k m V p).M.run
      (configCount (sim k m V p).k (sim k m V p).m
        (x.length ^ (sim k m V p).d + (sim k m V p).d)) ((sim k m V p).M.init x)).space
      ≤ x.length ^ (sim k m V p).d + (sim k m V p).d :=
    space_stable_of_halted (sim k m V p).M hhalt hsp _
  exact (hd k m V p x).symm.trans
    (acceptsInSpace_iff_run_final (sim k m V p).M x _ hh hsp').symm

/-! ## §2 最小情形 A：`p = 0`，任意 `A`、任意机器（零次查询） -/

/-- 两台状态的常量机：`start` 直接是接受/拒绝态，故 `run` 是恒等。 -/
def bitTM (b : Bool) : TM (Fin 2) (Fin 2) where
  start := if b then 0 else 1
  accept := 0
  reject := 1
  blank := 0
  inp := fun _ => 0
  δ := fun _ a => (0, a, Dir.stay)

theorem bitTM_init_state (b : Bool) (x : List Bool) :
    ((bitTM b).init x).state = (bitTM b).start := by
  cases x <;> rfl

theorem bitTM_halted_init (b : Bool) (x : List Bool) : (bitTM b).halted ((bitTM b).init x) := by
  rw [TM.halted, bitTM_init_state]
  cases b <;> decide

/-- 常量机的接受位**就是** `b`：读数是 `b = true`，不是别的。 -/
theorem bitTM_accept_iff (b : Bool) (t : ℕ) (x : List Bool) :
    ((bitTM b).run t ((bitTM b).init x)).state = (bitTM b).accept ↔ b = true := by
  rw [TM.run_of_halted _ (bitTM_halted_init b x) t, bitTM_init_state]
  cases b <;> simp [bitTM]

/-- `p = 0` 的模拟器：起点直接编码 `V.start = V.accept`。 -/
noncomputable def dockSimZero : SimFamily :=
  fun k m V _ => ⟨2, 2, bitTM (decide (V.start = V.accept)), 0⟩

/-- **最小情形 A（机检）**：`p = 0` 时 dock 成立，`A` 任意、`V` 任意。
两边都是 `V.start = V.accept`：左边由 `bitTM_accept_iff`，右边是 `orun 0 = id`。 -/
theorem dockZero (A : List Bool → Bool) (s : ℕ → ℕ) :
    FinalStateDockOn A s dockSimZero (fun _ _ _ p _ => p = 0) := by
  show ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
    p = 0 → DockEq A dockSimZero k m V p x
  intro k m V p x hp
  subst hp
  have hl : (((dockSimZero k m V 0).M.run
      (configCount (dockSimZero k m V 0).k (dockSimZero k m V 0).m
        (x.length ^ (dockSimZero k m V 0).d + (dockSimZero k m V 0).d))
      ((dockSimZero k m V 0).M.init x)).state = (dockSimZero k m V 0).M.accept)
      ↔ decide (V.start = V.accept) = true :=
    bitTM_accept_iff _ _ _
  have hr : (V.orun A ((0 : ℕ[X]).eval x.length) (V.oinit x)).cfg.state = V.accept
      ↔ V.start = V.accept := by
    have h0 : ((0 : ℕ[X]).eval x.length) = 0 := by simp
    rw [h0]
    show (V.toTM.init x).state = V.accept ↔ V.start = V.accept
    rw [show (V.toTM.init x).state = V.start from by cases x <;> rfl]
  show _ ↔ _
  rw [hl, hr, decide_eq_true_eq]

/-! ## §3 最小情形 B：单次查询（`p = 1`，`V.start = ask`） -/

/-- `oinit` 的机器状态就是 `V.start`（`TM.init` 对 `x` 分情形）。 -/
theorem oinit_cfg_state {Q Γ : Type} (V : OTM Q Γ) (x : List Bool) :
    (V.oinit x).cfg.state = V.start := by
  cases x <;> rfl

/-- **第 1 步就是查询**：起点为 `ask` 且 `ask` 非停机态 ⇒ `orun` 一步后状态是
`if A [] then yes else no`。（查询串恒为 `[]`：`oinit` 的缓冲是空的。） -/
theorem orun_one_of_start_ask {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool) (ha : V.start = V.ask)
    (ha1 : V.ask ≠ V.accept) (ha2 : V.ask ≠ V.reject) :
    (V.orun A 1 (V.oinit x)).cfg.state = (if A [] then V.yes else V.no) := by
  have hcs := oinit_cfg_state V x
  have hnh : ¬ V.toTM.halted (V.oinit x).cfg := by
    intro h
    rcases h with h | h
    · exact ha1 (ha.symm.trans (hcs.symm.trans h))
    · exact ha2 (ha.symm.trans (hcs.symm.trans h))
  have hst : (V.oinit x).cfg.state = V.ask := hcs.trans ha
  show (V.ostep A (V.oinit x)).cfg.state = (if A [] then V.yes else V.no)
  rw [OTM.ostep, if_neg hnh, if_pos hst]
  simp only [OTM.answer]
  rw [show (V.oinit x).buf = [] from rfl]

/-- 单查询切片用的模拟器：起点编码「这一问的答案会让 `V` 接受吗」。 -/
noncomputable def dockSimOne (A : List Bool → Bool) : SimFamily :=
  fun k m V _ => ⟨2, 2, bitTM (decide ((if A [] then V.yes else V.no) = V.accept)), 0⟩

/-- **最小情形 B（机检）**：`p = 1` 且起点就是 `ask`（`ask` 非停机态）时 dock 成立。
这里 `A` 真正被用到（`A []` 决定第 1 步跳 `yes` 还是 `no`），但只用到 `A []` 这一个值。 -/
theorem dockOne (A : List Bool → Bool) (s : ℕ → ℕ) :
    FinalStateDockOn A s (dockSimOne A)
      (fun _ _ V p _ => p = 1 ∧ V.start = V.ask ∧ V.ask ≠ V.accept ∧ V.ask ≠ V.reject) := by
  show ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
    (p = 1 ∧ V.start = V.ask ∧ V.ask ≠ V.accept ∧ V.ask ≠ V.reject) →
      DockEq A (dockSimOne A) k m V p x
  intro k m V p x hp
  obtain ⟨hp1, ha, ha1, ha2⟩ := hp
  subst hp1
  have hl : (((dockSimOne A k m V 1).M.run
      (configCount (dockSimOne A k m V 1).k (dockSimOne A k m V 1).m
        (x.length ^ (dockSimOne A k m V 1).d + (dockSimOne A k m V 1).d))
      ((dockSimOne A k m V 1).M.init x)).state = (dockSimOne A k m V 1).M.accept)
      ↔ decide ((if A [] then V.yes else V.no) = V.accept) = true :=
    bitTM_accept_iff _ _ _
  have hr : (V.orun A ((1 : ℕ[X]).eval x.length) (V.oinit x)).cfg.state = V.accept
      ↔ (if A [] then V.yes else V.no) = V.accept := by
    rw [show ((1 : ℕ[X]).eval x.length) = 1 from by simp,
      orun_one_of_start_ask V A x ha ha1 ha2]
  show _ ↔ _
  rw [hl, hr, decide_eq_true_eq]

/-- **恒真 oracle 的读数**：`dockSimOne (fun _ => true)` 第 1 步状态是 `yes`。 -/
theorem dockOne_constTrue (s : ℕ → ℕ) :
    FinalStateDockOn (fun _ => true) s (dockSimOne (fun _ => true))
      (fun _ _ V p _ => p = 1 ∧ V.start = V.ask ∧ V.ask ≠ V.accept ∧ V.ask ≠ V.reject) :=
  dockOne (fun _ => true) s

/-- **恒假 oracle 的读数**：`dockSimOne (fun _ => false)` 的第 1 步状态退化成 `no`，
于是同一条 `dockOne` 直接给出 `V.no = V.accept` 这一格。 -/
theorem dockOne_constFalse (s : ℕ → ℕ) :
    FinalStateDockOn (fun _ => false) s (dockSimOne (fun _ => false))
      (fun _ _ V p _ => p = 1 ∧ V.start = V.ask ∧ V.ask ≠ V.accept ∧ V.ask ≠ V.reject) :=
  dockOne (fun _ => false) s

/-- 单查询切片的**非空实例**：`start = ask = 0`、`accept = 1`、`reject = 2`。 -/
def askOTM : OTM (Fin 3) (Fin 2) :=
  { start := 0, accept := 1, reject := 2, blank := 0, inp := fun b => if b then 1 else 0,
    δ := fun _ a => (0, a, Dir.stay), ask := 0, yes := 1, no := 2, wr := fun _ _ => none }

/-- **`dockOne` 非空（机检读数）**：任意 `A`、任意 `x`，`askOTM` + `p = 1` 的终点对接成立。 -/
theorem dockOne_instance (A : List Bool → Bool) (x : List Bool) :
    DockEq A (dockSimOne A) 3 2 askOTM 1 x :=
  dockOne A (fun n => n + 1) 3 2 askOTM 1 x ⟨rfl, rfl, by decide, by decide⟩

/-! ## §4 最小情形 C：不提问、且按时停机的机器（任意 `p`、任意 `x`） -/

/-- `orun` 的加法：`orun (m+n) = orun n ∘ orun m`（与 `run_add` 平行）。 -/
theorem orun_add {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool) :
    ∀ (m n : ℕ) (c : OCfg Q Γ), V.orun A (m + n) c = V.orun A n (V.orun A m c) := by
  intro m
  induction m with
  | zero => intro n c; simp [OTM.orun]
  | succ m ih =>
    intro n c
    rw [Nat.succ_add]
    show V.orun A (m + n) (V.ostep A c) = V.orun A n (V.orun A (m + 1) c)
    rw [ih n (V.ostep A c)]
    rfl

/-- `run (t+1) = step ∘ run t`（`run` 的定义对第一参数递归，需换一次序）。 -/
theorem run_succ_eq_step {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    M.run (t + 1) c = M.step (M.run t c) := by
  rw [TM.run_add M t 1]
  rfl

/-- **不提问 ⇒ `orun` 的 `cfg` 就是普通 `run`**（缓冲仍在长，但机器格局逐字一致）。 -/
theorem orun_cfg_eq_run_of_neverAsk {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool)
    (h : ∀ t, (V.orun A t (V.oinit x)).cfg.state ≠ V.ask) :
    ∀ t, (V.orun A t (V.oinit x)).cfg = V.toTM.run t (V.toTM.init x) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orun_add V A t 1, run_succ_eq_step]
    show (V.ostep A (V.orun A t (V.oinit x))).cfg = V.toTM.step (V.toTM.run t (V.toTM.init x))
    by_cases hh : V.toTM.halted (V.orun A t (V.oinit x)).cfg
    · rw [OTM.ostep, if_pos hh, ih]
      have hh' : V.toTM.halted (V.toTM.run t (V.toTM.init x)) := by rw [← ih]; exact hh
      exact (TM.step_of_halted V.toTM hh').symm
    · rw [OTM.ostep, if_neg hh]
      have hnn : ¬ ((V.orun A t (V.oinit x)).cfg.state = V.ask) := h t
      rw [if_neg hnn]
      show V.toTM.step (V.orun A t (V.oinit x)).cfg = V.toTM.step (V.toTM.run t (V.toTM.init x))
      rw [ih]

/-- 直接拿 `V.toTM` 当模拟器（不带 oracle）。 -/
def freeSim (dd : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), ℕ) : SimFamily :=
  fun k m V p => ⟨k, m, V.toTM, dd k m V p⟩

/-- `configCount k m S ≥ S`（只要 `k > 0`）。 -/
theorem le_configCount (k m S : ℕ) (hk : 0 < k) : S ≤ configCount k m S := by
  unfold configCount
  have h1 : 1 ≤ (m + 1) ^ S := Nat.one_le_pow' S m
  have h3 : S + 1 ≤ k * (S + 1) * (m + 1) ^ S := by
    calc S + 1 = 1 * (S + 1) * 1 := by ring
      _ ≤ k * (S + 1) * (m + 1) ^ S :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1 ≤ k) le_rfl) h1
  omega

/-- `p.eval n ≤ n^d + d` 对某个统一 `d` 成立（取 `d = p.eval 1 + p.natDegree + 1`）。 -/
theorem exists_d_ge_eval (p : ℕ[X]) : ∃ d : ℕ, ∀ n : ℕ, p.eval n ≤ n ^ d + d := by
  refine ⟨p.eval 1 + p.natDegree + 1, ?_⟩
  intro n
  have h := Growth.eval_le_pow_add p n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hz : (0 : ℕ) ^ (p.eval 1 + p.natDegree) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (p.eval 1 + p.natDegree) with h0 | h0
      · rw [h0]; norm_num
      · rw [Nat.zero_pow h0]; omega
    have h1 : (0 : ℕ) ^ (p.eval 1 + p.natDegree + 1) = 0 := Nat.zero_pow (by omega)
    omega
  · have hpow : n ^ (p.eval 1 + p.natDegree) ≤ n ^ (p.eval 1 + p.natDegree + 1) :=
      Nat.pow_le_pow_right hn (by omega)
    omega

/-- **最小情形 C（机检）**：**分片**「`V` 从不进入 `ask` ∧ 在 `p.eval |x|` 内停机」上
取 `sim := V.toTM` 就对（`p`、`x` 任意；`A` 不参与，因为机器从不提问）。用分片而非全局假设，
否则切片为空。 -/
theorem dock_freeHalt {A : List Bool → Bool} {s : ℕ → ℕ}
    {dd : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), ℕ}
    (hnum : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      p.eval x.length ≤ x.length ^ dd k m V p + dd k m V p) :
    FinalStateDockOn A s (freeSim dd)
      (fun _ _ V p x => (∀ t, (V.orun A t (V.oinit x)).cfg.state ≠ V.ask) ∧
        V.toTM.halted (V.toTM.run (p.eval x.length) (V.toTM.init x))) := by
  intro k m V p x hp
  obtain ⟨hnever, hhalt⟩ := hp
  have hcfg : (V.orun A (p.eval x.length) (V.oinit x)).cfg
      = V.toTM.run (p.eval x.length) (V.toTM.init x) :=
    orun_cfg_eq_run_of_neverAsk V A x hnever (p.eval x.length)
  have hR : (V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept
      ↔ (V.toTM.run (p.eval x.length) (V.toTM.init x)).state = V.accept := by
    rw [hcfg]
  show ((freeSim dd k m V p).M.run
      (configCount (freeSim dd k m V p).k (freeSim dd k m V p).m
        (x.length ^ (freeSim dd k m V p).d + (freeSim dd k m V p).d))
      ((freeSim dd k m V p).M.init x)).state = (freeSim dd k m V p).M.accept
    ↔ (V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept
  rw [hR]
  have hle : p.eval x.length ≤ configCount k m (x.length ^ dd k m V p + dd k m V p) := by
    have h1 := hnum k m V p x
    have hk : 0 < k := by have := V.start.isLt; omega
    have h2 := le_configCount k m (x.length ^ dd k m V p + dd k m V p) hk
    omega
  show (V.toTM.run (configCount k m (x.length ^ dd k m V p + dd k m V p))
        (V.toTM.init x)).state = V.toTM.accept
      ↔ (V.toTM.run (p.eval x.length) (V.toTM.init x)).state = V.toTM.accept
  rw [run_stable_cfg V.toTM hhalt hle]

/-- `dock_freeHalt` 的数值前提**非空**：`ddEval` 逐 `p` 取 `exists_d_ge_eval` 的见证。 -/
noncomputable def ddEval (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) : ℕ :=
  Classical.choose (exists_d_ge_eval p)

theorem ddEval_spec (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool) :
    p.eval x.length ≤ x.length ^ ddEval k m V p + ddEval k m V p :=
  Classical.choose_spec (exists_d_ge_eval p) x.length

/-- 立即停机、`ask` 不可达的机器（`ask = 2`，状态恒为 `0`）。 -/
def haltOTM : OTM (Fin 3) (Fin 2) :=
  { start := 0, accept := 0, reject := 1, blank := 0, inp := fun _ => 0,
    δ := fun _ a => (0, a, Dir.stay), ask := 2, yes := 0, no := 1, wr := fun _ _ => none }

theorem haltOTM_state (x : List Bool) : (haltOTM.oinit x).cfg.state = (0 : Fin 3) := by
  cases x <;> rfl

theorem haltOTM_halted (x : List Bool) : haltOTM.halted (haltOTM.oinit x).cfg :=
  Or.inl (haltOTM_state x)

theorem haltOTM_neverAsk (A : List Bool → Bool) (x : List Bool) :
    ∀ t, (haltOTM.orun A t (haltOTM.oinit x)).cfg.state ≠ haltOTM.ask := by
  intro t
  rw [OTM.orun_of_halted haltOTM A (haltOTM_halted x) t, haltOTM_state x]
  decide

/-- **`dock_freeHalt` 非空（机检读数）**：`haltOTM`、`p = 1` 的终点对接真的成立。 -/
theorem dock_freeHalt_instance (A : List Bool → Bool) (s : ℕ → ℕ) :
    DockEq A (freeSim ddEval) 3 2 haltOTM 1 [] := by
  refine dock_freeHalt (A := A) (s := s) ddEval_spec 3 2 haltOTM 1 [] ⟨?_, ?_⟩
  · exact haltOTM_neverAsk A []
  · have h2 : haltOTM.toTM.halted (haltOTM.toTM.init ([] : List Bool)) := haltOTM_halted []
    simp only [Polynomial.eval_one]
    show haltOTM.toTM.halted (haltOTM.toTM.run 1 (haltOTM.toTM.init []))
    rw [TM.run_of_halted haltOTM.toTM h2]
    exact h2

/-! ## §5 反例：把 `V` 自己当模拟器在 `p = 0` 上失败 -/

/-- 具体机器：`0 → 3 → 2(accept)`，第 2 步接受、第 1 步不接受。 -/
def counterTM : TM (Fin 4) (Fin 2) where
  start := 0
  accept := 2
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a => if q = 0 then (3, a, Dir.stay) else if q = 3 then (2, a, Dir.stay) else (q, a, Dir.stay)

/-- 同机的 oracle 版本：`ask = 3`，第 1 步若走到 `ask` 就直接答 `yes/no`。 -/
def counterOTM : OTM (Fin 4) (Fin 2) :=
  { counterTM with ask := 3, yes := 0, no := 1, wr := fun _ _ => none }

/-- **恒等模拟器在 `p = 0` 上失败（机检反例）**：`k=4, m=2, p=0, x=[]` 时左边（跑
`configCount 4 2 1 = 25` 步）进接受态、右边（`orun 0`）停在 `start`。 -/
theorem not_dock_identity :
    ¬ FinalStateDock (fun _ => true) (fun n => n + 1)
      (fun k m V p => ⟨k, m, V.toTM, 1⟩) := by
  intro h
  have key := h 4 2 counterOTM 0 []
  have hc : configCount 4 2 (([] : List Bool).length ^ (1 : ℕ) + 1) = 25 := by decide
  rw [hc] at key
  simp only [Polynomial.eval_zero] at key
  have hl : (counterTM.run 25 (counterTM.init [])).state = counterTM.accept := by decide
  have hr : ¬ ((counterOTM.orun (fun _ => true) 0 (counterOTM.oinit [])).cfg.state
      = counterOTM.accept) := by decide
  exact hr (key.mp hl)

/-! ## §6 切片版主分解 + 恒等映射（`DockStruct`/`DockBit` 的第一个非空见证） -/

/-- 分片版 `DockStruct`：只在 `P` 上要求终点状态经 `φ` 对齐。 -/
def DockStructOn (A : List Bool → Bool) (sim : SimFamily)
    (φ : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin (sim k m V p).k → Fin k)
    (P : (k : ℕ) → (m : ℕ) → OTM (Fin k) (Fin m) → ℕ[X] → List Bool → Prop) : Prop :=
  ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool), P k m V p x →
    φ k m V p ((sim k m V p).M.run (configCount (sim k m V p).k (sim k m V p).m
        (x.length ^ (sim k m V p).d + (sim k m V p).d)) ((sim k m V p).M.init x)).state
      = (V.orun A (p.eval x.length) (V.oinit x)).cfg.state

/-- 分片版 `DockBit`：`P` 上 `φ` 的接受原像恰是模拟器接受态。 -/
def DockBitOn (sim : SimFamily)
    (φ : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin (sim k m V p).k → Fin k)
    (P : (k : ℕ) → (m : ℕ) → OTM (Fin k) (Fin m) → ℕ[X] → List Bool → Prop) : Prop :=
  ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool), P k m V p x →
    ∀ q : Fin (sim k m V p).k, φ k m V p q = V.accept ↔ q = (sim k m V p).M.accept

/-- **切片主分解**：分片 `DockStruct` + 分片 `DockBit` ⇒ 分片 dock（与 §1 主定理同构）。 -/
theorem finalStateDockOn_of_struct_bit_on {A : List Bool → Bool} {s : ℕ → ℕ} {sim : SimFamily}
    {φ : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin (sim k m V p).k → Fin k}
    {P : (k : ℕ) → (m : ℕ) → OTM (Fin k) (Fin m) → ℕ[X] → List Bool → Prop}
    (hs : DockStructOn A sim φ P) (hb : DockBitOn sim φ P) :
    FinalStateDockOn A s sim P := by
  intro k m V p x hP
  have h := hb k m V p x hP
    ((sim k m V p).M.run (configCount (sim k m V p).k (sim k m V p).m
      (x.length ^ (sim k m V p).d + (sim k m V p).d)) ((sim k m V p).M.init x)).state
  rw [hs k m V p x hP] at h
  exact h.symm

/-! ### §6.1 恒等状态映射：一条 `DockStruct` 核心，两个族共用 -/

/-- **核心**：若 `orun` 与 `run` 逐时刻格局相同，则 `freeSim dd` 跑满 `configCount` 的终点态
**逐字**等于 `orun` 在 `p.eval` 步的终点态。（`configCount ≥ p.eval` 由 `hnum` 供数。） -/
theorem freeSim_dockStruct_core {A : List Bool → Bool}
    {dd : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), ℕ} {k m : ℕ}
    (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool)
    (hcfg : ∀ t, (V.orun A t (V.oinit x)).cfg = V.toTM.run t (V.toTM.init x))
    (hhalt : V.toTM.halted (V.toTM.run (p.eval x.length) (V.toTM.init x)))
    (hnum : p.eval x.length ≤ x.length ^ dd k m V p + dd k m V p) :
    ((freeSim dd k m V p).M.run
        (configCount (freeSim dd k m V p).k (freeSim dd k m V p).m
          (x.length ^ (freeSim dd k m V p).d + (freeSim dd k m V p).d))
        ((freeSim dd k m V p).M.init x)).state
      = (V.orun A (p.eval x.length) (V.oinit x)).cfg.state := by
  have hk : 0 < k := by have := V.start.isLt; omega
  have hle : p.eval x.length ≤ configCount k m (x.length ^ dd k m V p + dd k m V p) := by
    have h2 := le_configCount k m (x.length ^ dd k m V p + dd k m V p) hk
    omega
  show (V.toTM.run (configCount k m (x.length ^ dd k m V p + dd k m V p))
      (V.toTM.init x)).state = (V.orun A (p.eval x.length) (V.oinit x)).cfg.state
  rw [hcfg (p.eval x.length), run_stable_cfg V.toTM hhalt hle]

/-- 恒等映射满足 `DockBit`（`freeSim` 的接受态**就是** `V.accept`）。 -/
theorem dockBit_freeSim (dd : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), ℕ)
    (P : (k : ℕ) → (m : ℕ) → OTM (Fin k) (Fin m) → ℕ[X] → List Bool → Prop) :
    DockBitOn (freeSim dd) (fun _ _ _ _ q => q) P := by
  intro k m V p x _ q
  exact Iff.rfl

/-! ### §6.2 族 C（不提问 + 按时停机）：`DockStruct` 恒等见证，`k = 1` 也在内 -/

/-- 族 C 的 `DockStructOn`（恒等 `φ`）。与 `dock_freeHalt` 同一内容，但走 §6 主分解。 -/
theorem dockStruct_freeHalt {A : List Bool → Bool}
    {dd : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), ℕ}
    (hnum : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      p.eval x.length ≤ x.length ^ dd k m V p + dd k m V p) :
    DockStructOn A (freeSim dd) (fun _ _ _ _ q => q)
      (fun _ _ V p x => (∀ t, (V.orun A t (V.oinit x)).cfg.state ≠ V.ask) ∧
        V.toTM.halted (V.toTM.run (p.eval x.length) (V.toTM.init x))) := by
  intro k m V p x hp
  exact freeSim_dockStruct_core V p x
    (orun_cfg_eq_run_of_neverAsk V A x hp.1) hp.2 (hnum k m V p x)

/-- **族 C 经主分解重证**（与 `dock_freeHalt` 逐字同结论）。 -/
theorem dock_freeHalt_struct_bit {A : List Bool → Bool} {s : ℕ → ℕ}
    {dd : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), ℕ}
    (hnum : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      p.eval x.length ≤ x.length ^ dd k m V p + dd k m V p) :
    FinalStateDockOn A s (freeSim dd)
      (fun _ _ V p x => (∀ t, (V.orun A t (V.oinit x)).cfg.state ≠ V.ask) ∧
        V.toTM.halted (V.toTM.run (p.eval x.length) (V.toTM.init x))) :=
  finalStateDockOn_of_struct_bit_on (dockStruct_freeHalt hnum) (dockBit_freeSim dd _)

/-! ### §6.3 族 D（新）：**自答机**——真的提问，但答案不改变格局轨迹 -/

/-- **自答条件**：`yes = no`，且 `ask` 处一步「原地不动、只把状态换到 `yes`」，且 `ask` 不停机。
这样的机器在 `orun` 里**确实进 `ask`**（族 C 的「从不提问」前提假），但 `orun` 的格局
序列与普通 `run` 逐时刻相同：答案的两种取值落到同一状态，磁带也不动。 -/
def SelfAnswering {Q Γ : Type} (V : OTM Q Γ) : Prop :=
  V.yes = V.no ∧ (∀ a : Γ, V.δ V.ask a = (V.yes, a, Dir.stay)) ∧
    V.ask ≠ V.accept ∧ V.ask ≠ V.reject

/-- `ask` 处的一步就是「状态换 `yes`、磁带不动、不停机」。 -/
theorem step_at_selfAsk {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (hsa : SelfAnswering V) {c : Cfg Q Γ} (hc : c.state = V.ask) :
    V.toTM.step c = { c with state := V.yes } := by
  obtain ⟨-, hself, ha1, ha2⟩ := hsa
  have hnh : ¬ V.toTM.halted c := by
    intro h
    rcases h with h | h
    · exact ha1 (hc.symm.trans h)
    · exact ha2 (hc.symm.trans h)
  rw [TM.step, if_neg hnh, hc, hself c.head]
  rfl

/-- **自答 ⇒ 格局轨迹与 `run` 相同**（对任意 `A`、任意 `x`）。 -/
theorem cfg_eq_of_selfAnswer {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (hsa : SelfAnswering V) (x : List Bool) :
    ∀ t, (V.orun A t (V.oinit x)).cfg = V.toTM.run t (V.toTM.init x) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orun_add V A t 1, run_succ_eq_step]
    show (V.ostep A (V.orun A t (V.oinit x))).cfg = V.toTM.step (V.toTM.run t (V.toTM.init x))
    by_cases hh : V.toTM.halted (V.orun A t (V.oinit x)).cfg
    · rw [OTM.ostep, if_pos hh, ih]
      have hh' : V.toTM.halted (V.toTM.run t (V.toTM.init x)) := by rw [← ih]; exact hh
      rw [TM.step_of_halted V.toTM hh']
    · rw [OTM.ostep, if_neg hh]
      by_cases ha : (V.orun A t (V.oinit x)).cfg.state = V.ask
      · rw [if_pos ha]
        have hstep := step_at_selfAsk V hsa
          (c := V.toTM.run t (V.toTM.init x)) (by rw [← ih]; exact ha)
        rw [OTM.answer, hstep, ← ih]
        cases hb : A (V.orun A t (V.oinit x)).buf <;> simp [hsa.1]
      · rw [if_neg ha, OTM.plain, ih]

/-- **族 D 的 `DockStructOn`**（恒等 `φ`，`k` 任意，`m` 任意）。 -/
theorem dockStruct_selfAnswer {A : List Bool → Bool}
    {dd : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), ℕ}
    (hnum : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      p.eval x.length ≤ x.length ^ dd k m V p + dd k m V p) :
    DockStructOn A (freeSim dd) (fun _ _ _ _ q => q)
      (fun _ _ V p x => SelfAnswering V ∧
        V.toTM.halted (V.toTM.run (p.eval x.length) (V.toTM.init x))) := by
  intro k m V p x hp
  exact freeSim_dockStruct_core V p x
    (cfg_eq_of_selfAnswer V A hp.1 x) hp.2 (hnum k m V p x)

/-- **族 D 的 dock（新格）**：自答机 + 按时停机 ⇒ dock；`k`、`m` 全任意（含 `k = 1`）。 -/
theorem dock_selfAnswer {A : List Bool → Bool} {s : ℕ → ℕ}
    {dd : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), ℕ}
    (hnum : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]) (x : List Bool),
      p.eval x.length ≤ x.length ^ dd k m V p + dd k m V p) :
    FinalStateDockOn A s (freeSim dd)
      (fun _ _ V p x => SelfAnswering V ∧
        V.toTM.halted (V.toTM.run (p.eval x.length) (V.toTM.init x))) :=
  finalStateDockOn_of_struct_bit_on (dockStruct_selfAnswer hnum) (dockBit_freeSim dd _)

/-- 自答机的具体实例：`start = ask = 3`，`ask` 处原地跳到 `yes = no = 1`（接受）。 -/
def selfAskOTM : OTM (Fin 4) (Fin 2) where
  start := 3
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a => if q = 3 then (1, a, Dir.stay) else (q, a, Dir.stay)
  ask := 3
  yes := 1
  no := 1
  wr := fun _ _ => none

theorem selfAskOTM_selfAnswering : SelfAnswering selfAskOTM := by
  refine ⟨rfl, ?_, by decide, by decide⟩
  intro a
  simp [selfAskOTM]

/-- **`≠` 读数**：`selfAskOTM` 在第 0 步就停在 `ask`，所以族 C 的「从不提问」前提对它为假
（族 D 严格超出族 C，不是改名重复）。 -/
theorem selfAsk_reaches_ask (A : List Bool → Bool) (x : List Bool) :
    (selfAskOTM.orun A 0 (selfAskOTM.oinit x)).cfg.state = selfAskOTM.ask := by
  cases x <;> rfl

theorem selfAsk_fails_neverAsk (A : List Bool → Bool) (x : List Bool) :
    ¬ (∀ t, (selfAskOTM.orun A t (selfAskOTM.oinit x)).cfg.state ≠ selfAskOTM.ask) :=
  fun h => h 0 (selfAsk_reaches_ask A x)

/-- **族 D 非空（机检）**：`selfAskOTM`、`p = 1`、空输入时 dock 成立。 -/
theorem dock_selfAnswer_instance (A : List Bool → Bool) (s : ℕ → ℕ) :
    DockEq A (freeSim ddEval) 4 2 selfAskOTM 1 [] := by
  refine dock_selfAnswer (A := A) (s := s) ddEval_spec 4 2 selfAskOTM 1 [] ⟨?_, ?_⟩
  · exact selfAskOTM_selfAnswering
  · simp only [Polynomial.eval_one]
    decide

/-! ### §6.4 空片读数：`k = 1` 时 C/D 两族的切片是空的（定理空真，非空实例在 k = 3/4） -/

/-- **族 D 在 `k = 1` 是空片**：`Fin 1` 里 `ask = accept`，与 `ask ≠ accept` 直接冲突。 -/
theorem selfAnswering_k1_empty (V : OTM (Fin 1) (Fin 1)) : ¬ SelfAnswering V :=
  fun h => h.2.2.1 (Subsingleton.elim _ _)

/-- **族 C 在 `k = 1` 也是空片**：第 0 步状态就是 `start`，而 `Fin 1` 里 `start = ask`。 -/
theorem neverAsk_k1_empty (A : List Bool → Bool) (V : OTM (Fin 1) (Fin 1)) (x : List Bool) :
    ¬ (∀ t, (V.orun A t (V.oinit x)).cfg.state ≠ V.ask) := by
  intro h
  have h0 : (V.orun A 0 (V.oinit x)).cfg.state = V.start := by cases x <;> rfl
  exact h 0 (by rw [h0]; exact Subsingleton.elim V.start V.ask)

/-- **族 C 的 `DockStruct` 非空读数**：`haltOTM`（`k = 3, m = 2`）、`p = 1`、空输入上，
恒等映射把模拟器第 `configCount 3 2 1 = 13` 步的终点态真的送到 `orun` 第 1 步的终点态。 -/
theorem dockStruct_freeHalt_instance :
    ((freeSim ddEval 3 2 haltOTM 1).M.run
        (configCount (freeSim ddEval 3 2 haltOTM 1).k (freeSim ddEval 3 2 haltOTM 1).m
          (([] : List Bool).length ^ (freeSim ddEval 3 2 haltOTM 1).d
            + (freeSim ddEval 3 2 haltOTM 1).d))
        ((freeSim ddEval 3 2 haltOTM 1).M.init [])).state
      = (haltOTM.orun (fun _ => true) ((1 : ℕ[X]).eval ([] : List Bool).length)
          (haltOTM.oinit [])).cfg.state := by
  refine dockStruct_freeHalt (A := fun _ => true) ddEval_spec 3 2 haltOTM 1 [] ⟨?_, ?_⟩
  · exact haltOTM_neverAsk (fun _ => true) []
  · simp only [Polynomial.eval_one]
    have h2 : haltOTM.toTM.halted (haltOTM.toTM.init ([] : List Bool)) := haltOTM_halted []
    show haltOTM.toTM.halted (haltOTM.toTM.run 1 (haltOTM.toTM.init []))
    rw [TM.run_of_halted haltOTM.toTM h2]
    exact h2

/-! ### §6.5 `k = 1` 为什么只能走 `DockEq`：`DockBit` 与 2 态常量机不可能同真 -/

/-- 单状态 oracle 机（每个字段都唯一）。 -/
def oneOTM : OTM (Fin 1) (Fin 1) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)
  ask := 0
  yes := 0
  no := 0
  wr := fun _ _ => none

/-- **不可能性**：`k = 1` 时 `Fin 1` 只有一点，2 态常量机 `dockSimZero` 的 `DockBit`
必然失败（`q = 1` 也映射到 `V.accept`）。所以族 A/B 的 `k = 1` 格必须用 `DockEq` 直证，
`dockZero`/`dockOne` 正是那条路。 -/
theorem no_dockBit_k1
    (φ : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin 2 → Fin k) :
    ¬ DockBit dockSimZero φ := by
  intro hb
  have h := hb 1 1 oneOTM 0 ⟨1, by decide⟩
  have hl : φ 1 1 oneOTM 0 ⟨1, by decide⟩ = oneOTM.accept := Subsingleton.elim _ _
  have hq : (⟨1, by decide⟩ : Fin 2) = (dockSimZero 1 1 oneOTM 0).M.accept := h.mp hl
  have hv := congrArg Fin.val hq
  simp only [dockSimZero, bitTM] at hv
  omega

/-! ## §7 数值读数 / 负向读数 / 公理账 -/

-- 读数：`p=0` 模拟器跑满 `2·(1+1)·(2+1)^1+1 = 13` 步；空输入 1 格、两符号输入 2 格。
example : configCount 1 1 1 = 5 := by decide
example : configCount 2 2 1 = 13 := by decide
example : ((selfAskOTM.toTM.run 1 (selfAskOTM.toTM.init [])).state = selfAskOTM.accept) := by decide
example : ((bitTM true).run 13 ((bitTM true).init [])).space = 1 := by decide
example : ((bitTM true).run 13 ((bitTM true).init [true, false])).space = 2 := by decide
-- `≠`：`bitTM false` 落在拒绝态；反例里第 1 步不进接受态、第 2 步进。
example : ¬ ((bitTM false).start = (bitTM false).accept) := by decide
example : (counterTM.run 1 (counterTM.init [])).state ≠ counterTM.accept := by decide
example : (counterTM.run 2 (counterTM.init [])).state = counterTM.accept := by decide

#print axioms finalStateDock_iff_all
#print axioms finalStateDock_of_struct_bit
#print axioms run_stable_cfg
#print axioms space_stable_of_halted
#print axioms correct_of_dock_early
#print axioms dockZero
#print axioms orun_one_of_start_ask
#print axioms dockOne
#print axioms dockOne_constTrue
#print axioms dockOne_constFalse
#print axioms orun_add
#print axioms orun_cfg_eq_run_of_neverAsk
#print axioms le_configCount
#print axioms exists_d_ge_eval
#print axioms dock_freeHalt
#print axioms dockOne_instance
#print axioms dock_freeHalt
#print axioms dock_freeHalt_instance
#print axioms not_dock_identity
#print axioms finalStateDockOn_of_struct_bit_on
#print axioms dockBit_freeSim
#print axioms freeSim_dockStruct_core
#print axioms dockStruct_freeHalt
#print axioms dock_freeHalt_struct_bit
#print axioms step_at_selfAsk
#print axioms cfg_eq_of_selfAnswer
#print axioms dockStruct_selfAnswer
#print axioms dock_selfAnswer
#print axioms selfAsk_fails_neverAsk
#print axioms dock_selfAnswer_instance
#print axioms selfAnswering_k1_empty
#print axioms neverAsk_k1_empty
#print axioms dockStruct_freeHalt_instance
#print axioms no_dockBit_k1

end OracleSimSpace
end PvsNP
