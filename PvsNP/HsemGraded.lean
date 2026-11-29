import PvsNP.HsemCounter
import PvsNP.HsemInit

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

/-!
# T35 · 按长度分级的内层机：把 `hsem` 那条「过强义务」修掉

## 0. 问题（T28 钉死的现场）

`PvsNP.HsemCounter.hsem_counter` 三件事同时成立：

1. `sliceLang jWalk (X*X) = {x | 2 ≤ |x|}`；
2. `HSem jWalk (X*X) twoTM (|x|+1)` **为真**（4 状态机 `twoTM`）；
3. `∀ M T Qb B bb, ¬ (DeviceLayer M T B (X*X) bb ∧ HFlip B jWalk)` —— 装配路线的
   **假设集在该目标是空集**。

问题不在「设备不存在」，而在 `hflip` 那条义务**太强**：它要求**一台**内层机 `B`
对**所有**长度同时是 `OtmAccept j` 的补判定器（`flipAccept_needs_prefix_gap`：这条在
`jWalk` 上无解，因为 `OtmAccept` 不是前缀封闭的）。而装配链里 `B` 从来没有跨长度使用过 ——
`hsem` 的结论只按长度 `m = q.eval|x|` 用到内层机。

## 1. 修法（T28 建议）：内层机按长度分级

把「一台 `B` 管所有 `m`」换成「每个 `m` 各自一台 `B m`」，去掉跨长度的前缀压力：

| 件 | 内容 | 状态 |
|---|---|---|
| `HFlipGraded` | 分级 `hS`（状态层）：`∀ m s, |s| = m → (跑到 (B m) 的 reject 态 ↔ OtmAccept j s)` | 定义 |
| `HFlipGradedW` | 分级 `hflip`（词级，对齐 `HFlipReal.HFlip`）| 定义 |
| `FlipAcceptGraded` | 分级 `FlipAccept`（词级，accept / `¬ OtmAccept` 写法）| 定义 |
| `hflipGradedW_of_flipAcceptGraded` | 去翻转版 ⇒ 原版（逐长度 `InnerOK`，**零成本**）| ✅ 证 |
| `flipAcceptGraded_of_hflipGradedW` | 反向 | ✅ 证 |
| `hflipGraded_iff_word` | 状态层 ⟺ 词级（逐长度 `InnerOK`）| ✅ 证 |
| `hflipGraded_iff_flipAcceptGraded` | 两种分级写法等价 ⇒ 用 `¬ OtmAccept` 写没换题 | ✅ 证 |
| `hflipGradedW_exists` | 分级版 ⇒ 任务书里 `∀ m, ∃ B_m, …` 的逐长度写法 | ✅ 证 |
| `DeviceLayerGraded` | `DeviceLayer` 的内层机换成 `B m`（其余三小件**逐字不动**）| 定义 |
| `deviceLayerGraded_of_deviceLayer` | 旧设备层 ⇒ 新设备层（`B` 取常函数，`rfl`）| ✅ 证 |
| `hdev_of_device_layer_graded` | 分级设备层 ⇒ 设备接受 ⟺ `LoopSem (B m) m` | ✅ 证 |
| `hsem_of_device_graded` | **主定理**：分级设备层 + 分级 `hS` ⇒ `HSem` | ✅ 证 |
| `graded_of_hflip` / `graded_of_hflip_state` | 旧整台 `hflip` ⇒ 分级版（**放宽，不是换题**）| ✅ 证 |
| `hsem_of_device_via_graded` | 旧假设集经新路线仍得 `HSem`（结论逐字不变）| ✅ 证（推论）|
| `hflipGraded_satisfiable_jWalk` | `jWalk` 上分级版（含 `InnerOK`）**可满足** | ✅ 证 |

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace HsemGraded

open TM
open Polynomial
open PvsNP.EnumLoop

variable {Qb : Type} [DecidableEq Qb]

/-! ## 2. 分级翻转（词级 / 状态层 / accept 层三种写法） -/

/-- **分级 `hflip`（词级）**：对**每个**长度 `m` 有自己的内层机 `B m`，
在长度 `m` 的候选上「逐字跑到 `homeAt (B m).reject s`」⟺ OTM 接受。 -/
def HFlipGradedW (B : ℕ → TM Qb (Option Bool)) (j : ℕ) : Prop :=
  ∀ m : ℕ, ∀ s : List Bool, s.length = m →
    ((∃ t : ℕ, (B m).run t (EnumLoop.homeAt (B m).start s)
        = EnumLoop.homeAt (B m).reject s) ↔ SelfRefSem.OtmAccept j s)

/-- **分级 `hS`（状态层）**——`HsemInit.hsem_of_device_init` 的 `hS` 的分级版，
主定理 `hsem_of_device_graded` 用的就是这条：只要「跑到 `reject` 态」。 -/
def HFlipGraded (B : ℕ → TM Qb (Option Bool)) (j : ℕ) : Prop :=
  ∀ m : ℕ, ∀ s : List Bool, s.length = m →
    ((∃ t : ℕ, ((B m).run t (EnumLoop.homeAt (B m).start s)).state = (B m).reject)
      ↔ SelfRefSem.OtmAccept j s)

/-- **分级 `FlipAccept`（词级，`¬ OtmAccept` 写法）**：每个长度上各有自己的补判定器。 -/
def FlipAcceptGraded (B : ℕ → TM Qb (Option Bool)) (j : ℕ) : Prop :=
  ∀ m : ℕ, ∀ s : List Bool, s.length = m →
    ((∃ t : ℕ, (B m).run t (EnumLoop.homeAt (B m).start s)
        = EnumLoop.homeAt (B m).accept s) ↔ ¬ SelfRefSem.OtmAccept j s)

/-- 任务书里的 `∀ m, ∃ B_m, …` 逐长度写法（分级 `hflip` 的等价展开，一个方向）。 -/
theorem hflipGradedW_exists {j : ℕ} {B : ℕ → TM Qb (Option Bool)} (h : HFlipGradedW B j) :
    ∀ m : ℕ, ∃ Bm : TM Qb (Option Bool), ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, Bm.run t (EnumLoop.homeAt Bm.start s) = EnumLoop.homeAt Bm.reject s)
        ↔ SelfRefSem.OtmAccept j s) :=
  fun m => ⟨B m, fun s hs => h m s hs⟩

/-- **分级去翻转版 ⇒ 分级原版**（逐长度 `InnerOK` 的符号翻转，零成本；
`HFlipReal.hflip_of_flipAccept` 的逐长度复制）。 -/
theorem hflipGradedW_of_flipAcceptGraded {j : ℕ} {B : ℕ → TM Qb (Option Bool)} {bb : ℕ → ℕ}
    (hok : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m)) (h : FlipAcceptGraded B j) :
    HFlipGradedW B j := by
  intro m s hlen
  have h1 := HFlipReal.reach_reject_iff_not_reach_accept (B := B m) (hok m) (s := s) hlen
  have h2 := h m s hlen
  rw [h1, h2]
  exact ⟨fun hn => Classical.not_not.mp hn, fun hp => Classical.not_not.mpr hp⟩

/-- **分级原版 ⇒ 分级去翻转版**（反向；`HFlipReal.flipAccept_of_hflip` 的逐长度复制）。 -/
theorem flipAcceptGraded_of_hflipGradedW {j : ℕ} {B : ℕ → TM Qb (Option Bool)} {bb : ℕ → ℕ}
    (hok : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m)) (h : HFlipGradedW B j) :
    FlipAcceptGraded B j := by
  intro m s hlen
  have h1 := HFlipReal.reach_reject_iff_not_reach_accept (B := B m) (hok m) (s := s) hlen
  have h2 := h m s hlen
  have h3 : ¬ (∃ t : ℕ, (B m).run t (EnumLoop.homeAt (B m).start s)
      = EnumLoop.homeAt (B m).accept s) ↔ SelfRefSem.OtmAccept j s := h1.symm.trans h2
  constructor
  · intro ha ho
    exact (h3.mpr ho) ha
  · intro hno
    by_contra hna
    exact hno (h3.mp hna)

/-- **状态层 ⟺ 词级**（逐长度 `InnerOK`）：`HsemInit.config_of_state_reject` 给「状态 ⟹ 逐字」。 -/
theorem hflipGraded_iff_word {j : ℕ} {B : ℕ → TM Qb (Option Bool)} {bb : ℕ → ℕ}
    (hok : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m)) :
    HFlipGraded B j ↔ HFlipGradedW B j := by
  constructor
  · intro h m s hs
    constructor
    · rintro ⟨t, ht⟩
      exact (h m s hs).1 ⟨t, by rw [ht]; exact EnumLoop.homeAt_state_self _ s⟩
    · intro hacc
      obtain ⟨t, ht⟩ := (h m s hs).2 hacc
      exact ⟨t, HsemInit.config_of_state_reject (B m) (hok m) hs ht⟩
  · intro h m s hs
    constructor
    · rintro ⟨t, ht⟩
      exact (h m s hs).1 ⟨t, HsemInit.config_of_state_reject (B m) (hok m) hs ht⟩
    · intro hacc
      obtain ⟨t, ht⟩ := (h m s hs).2 hacc
      exact ⟨t, by rw [ht]; exact EnumLoop.homeAt_state_self _ s⟩

/-- **两种分级写法等价**（逐长度 `InnerOK` 下）—— 用 `¬ OtmAccept` 写没换题。 -/
theorem hflipGraded_iff_flipAcceptGraded {j : ℕ} {B : ℕ → TM Qb (Option Bool)} {bb : ℕ → ℕ}
    (hok : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m)) :
    HFlipGraded B j ↔ FlipAcceptGraded B j := by
  constructor
  · intro h
    exact flipAcceptGraded_of_hflipGradedW hok ((hflipGraded_iff_word hok).1 h)
  · intro h
    exact (hflipGraded_iff_word hok).2 (hflipGradedW_of_flipAcceptGraded hok h)

/-! ## 3. 分级设备层（与 `HSemAssembly.DeviceLayer` 逐字同形，内层机换成 `B m`）

`(loopTM (B m)).accept` 与 `m` 无关（`loopTM` 的接受态恒为 `Sum.inr 4`），
所以验收那一条用 `(loopTM (B 0)).accept` 写；旧定义在此处**逐字**相同。 -/

/-- `DeviceLayer` 的分级版：`x` 只经 `m = q.eval x.length` 用到内层机 `B m`。 -/
def DeviceLayerGraded {k K : ℕ} (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
    {Qb : Type} [DecidableEq Qb] (B : ℕ → TM Qb (Option Bool)) (q : ℕ[X])
    (bb : ℕ → ℕ) : Prop :=
  (∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m)) ∧
    ∃ (Tp : List Bool → ℕ) (tp : ℕ[X])
      (sim : Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop),
      (∀ x : List Bool, Tp x ≤ tp.eval x.length) ∧
      (∀ x : List Bool, sim (M.run (Tp x) (M.init x))
          (EnumLoop.homeAt (EnumLoop.loopTM (B (q.eval x.length))).start
            (List.replicate (q.eval x.length) false))) ∧
      (∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
          ((EnumLoop.loopTM (B (q.eval x.length))).run j
            (EnumLoop.homeAt (EnumLoop.loopTM (B (q.eval x.length))).start
              (List.replicate (q.eval x.length) false)))) ∧
      (∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), sim c c' →
          (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM (B 0)).accept)) ∧
      (∀ x : List Bool, T x = Tp x + HSemAssembly.LoopBudget (bb (q.eval x.length))
        (q.eval x.length))

/-- **旧 ⇒ 新**：`DeviceLayer` 就是 `B` 取常函数的分级设备层（同一个 `Prop`）。 -/
theorem deviceLayerGraded_of_deviceLayer {q : ℕ[X]} {k K : ℕ} {M : TM (Fin k) (Fin K)}
    {T : List Bool → ℕ} {B : TM Qb (Option Bool)} {bb : ℕ → ℕ}
    (hD : HSemAssembly.DeviceLayer M T B q bb) :
    DeviceLayerGraded M T (fun _ => B) q bb :=
  hD

/-- **分级设备层 ⇒ 设备接受 ⟺ 分级环语义**（`hdev_of_device_layer` 的逐字推广）。 -/
theorem hdev_of_device_layer_graded {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) {Qb : Type} [DecidableEq Qb] (B : ℕ → TM Qb (Option Bool))
    (bb : ℕ → ℕ) (hD : DeviceLayerGraded M T B q bb) :
    ∀ x : List Bool,
      ((M.run (T x) (M.init x)).state = M.accept) ↔
        SelfRefSem.LoopSem (B (q.eval x.length)) (q.eval x.length) := by
  obtain ⟨hInner, Tp, tp, sim, -, hpre, hsim, hacc, hT⟩ := hD
  intro x
  rw [hT x]
  exact (hacc _ _ (hsim x (HSemAssembly.LoopBudget (bb (q.eval x.length)) (q.eval x.length)))).trans
    (HSemAssembly.loop_state_at_budget (B (q.eval x.length)) (hInner (q.eval x.length)))

/-! ## 4. 主定理：分级设备层 + 分级 `hS` ⇒ `HSem` -/

/-- **`hsem`（分级版）**：`DeviceLayerGraded` + `HFlipGraded` ⇒ `HSem`。
与 `HsemInit.hsem_of_device_init` 只差「内层机按 `q.eval|x|` 取」。 -/
theorem hsem_of_device_graded {j : ℕ} {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) {Qb : Type} [DecidableEq Qb] (B : ℕ → TM Qb (Option Bool))
    (bb : ℕ → ℕ)
    (hG : HFlipGraded B j) (hD : DeviceLayerGraded M T B q bb) :
    SelfRefSem.HSem j q M T := by
  rw [SelfRefSem.hsem_iff_enumSem]
  intro x
  rw [hdev_of_device_layer_graded M T B bb hD x]
  exact HsemInit.loopSem_iff_exists_otm_state (B (q.eval x.length)) j (q.eval x.length)
    ⟨bb (q.eval x.length), hD.1 (q.eval x.length)⟩ (hG (q.eval x.length))

/-- **旧整台 `hflip` ⇒ 分级词级版** —— 分级是**放宽**。 -/
theorem graded_of_hflip {j : ℕ} {B : TM Qb (Option Bool)} (h : HFlipReal.HFlip B j) :
    HFlipGradedW (fun _ => B) j :=
  fun m s hs => h m s hs

/-- **旧整台 `hflip` ⇒ 分级状态层版**（`hS` 形态；要先有逐长度 `InnerOK` 才能把词级转状态级）。 -/
theorem graded_of_hflip_state {j : ℕ} {B : TM Qb (Option Bool)} {bb : ℕ → ℕ}
    (hok : ∀ m : ℕ, EnumLoop.InnerOK B m (bb m)) (h : HFlipReal.HFlip B j) :
    HFlipGraded (fun _ => B) j :=
  (hflipGraded_iff_word (B := fun _ => B) hok).2 (graded_of_hflip h)

/-- **旧假设集经新路线仍得 `HSem`**（结论逐字不变 ⇒ 不是换题）。 -/
theorem hsem_of_device_via_graded {j : ℕ} {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (bb : ℕ → ℕ)
    (hflip : HFlipReal.HFlip B j) (hD : HSemAssembly.DeviceLayer M T B q bb) :
    SelfRefSem.HSem j q M T :=
  hsem_of_device_graded M T (fun _ => B) bb (graded_of_hflip_state hD.1 hflip)
    (deviceLayerGraded_of_deviceLayer hD)

/-! ## 5. `jWalk` 上分级版**可满足**（逐长度两台常驻机）

长度 `m ≥ 2`：`rejAllTM`（一步进 `reject`）；长度 `m ≤ 1`：`accAllTM`（一步进 `accept`）。
两台都是 3 状态 / `Γ = Option Bool` / 1 步干净停机。对照 T28 的
`hsem_device_hflip_unsat`（旧整台版在该目标上**空集**）：分级后**非空**。 -/

/-- 一步拒绝（对任意输入、任意长度）。状态 `0 = start, 1 = accept, 2 = reject`。 -/
def rejAllTM : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun q a => if q = 0 then (2, a, Dir.stay) else (q, a, Dir.stay)

/-- 一步接受（对任意输入、任意长度）。 -/
def accAllTM : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun q a => if q = 0 then (1, a, Dir.stay) else (q, a, Dir.stay)

/-- 分级内层机：`m ≥ 2` 用「全拒」，`m ≤ 1` 用「全收」。 -/
def jWalkInner (m : ℕ) : TM (Fin 3) (Option Bool) :=
  if 2 ≤ m then rejAllTM else accAllTM

/-- `rejAllTM` 一步到 `homeAt reject`。 -/
theorem rej_run_one (bs : List Bool) :
    rejAllTM.run 1 (EnumLoop.homeAt rejAllTM.start bs)
      = EnumLoop.homeAt rejAllTM.reject bs := by
  cases bs with
  | nil => rfl
  | cons b rest => rfl

/-- `accAllTM` 一步到 `homeAt accept`。 -/
theorem acc_run_one (bs : List Bool) :
    accAllTM.run 1 (EnumLoop.homeAt accAllTM.start bs)
      = EnumLoop.homeAt accAllTM.accept bs := by
  cases bs with
  | nil => rfl
  | cons b rest => rfl

/-- 「全拒」一步即停在 `reject`，此后不动（`reject` 是驻点）。 -/
theorem rej_run_succ (t : ℕ) (bs : List Bool) :
    rejAllTM.run (t + 1) (EnumLoop.homeAt rejAllTM.start bs)
      = EnumLoop.homeAt rejAllTM.reject bs := by
  rw [Nat.add_comm, TM.run_add, rej_run_one]
  exact TM.run_of_halted rejAllTM (Or.inr (EnumLoop.homeAt_state_self _ bs)) t

/-- 「全收」一步即停在 `accept`，此后不动。 -/
theorem acc_run_succ (t : ℕ) (bs : List Bool) :
    accAllTM.run (t + 1) (EnumLoop.homeAt accAllTM.start bs)
      = EnumLoop.homeAt accAllTM.accept bs := by
  rw [Nat.add_comm, TM.run_add, acc_run_one]
  exact TM.run_of_halted accAllTM (Or.inl (EnumLoop.homeAt_state_self _ bs)) t

/-- `accAllTM` 永不停在 `reject`。 -/
theorem acc_never_reject (t : ℕ) (bs : List Bool) :
    (accAllTM.run t (EnumLoop.homeAt accAllTM.start bs)).state ≠ (2 : Fin 3) := by
  cases t with
  | zero => simp [TM.run, EnumLoop.homeAt_state_self, accAllTM]
  | succ t => rw [acc_run_succ]; simp [EnumLoop.homeAt_state_self, accAllTM]

/-- `rejAllTM` 对任意长度 `m`、界 `1` 是 `InnerOK` 的。 -/
theorem rejInnerOK (m : ℕ) : EnumLoop.InnerOK rejAllTM m 1 where
  blank := rfl
  ne := by decide
  start_acc := by decide
  start_rej := by decide
  clean := by
    intro bs _
    refine ⟨1, le_rfl, Or.inr (rej_run_one bs), ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    constructor <;> simp [TM.run, EnumLoop.homeAt_state_self, rejAllTM]

/-- `accAllTM` 对任意长度 `m`、界 `1` 是 `InnerOK` 的。 -/
theorem accInnerOK (m : ℕ) : EnumLoop.InnerOK accAllTM m 1 where
  blank := rfl
  ne := by decide
  start_acc := by decide
  start_rej := by decide
  clean := by
    intro bs _
    refine ⟨1, le_rfl, Or.inl (acc_run_one bs), ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    constructor <;> simp [TM.run, EnumLoop.homeAt_state_self, accAllTM]

/-- 分级内层机束 `InnerOK`。 -/
theorem jWalkInner_innerOK (m : ℕ) : EnumLoop.InnerOK (jWalkInner m) m 1 := by
  unfold jWalkInner
  split
  · exact rejInnerOK m
  · exact accInnerOK m

/-- **`jWalk` 上的分级状态层翻转成立**（逐长度）。 -/
theorem hflipGraded_jWalkInner (m : ℕ) (s : List Bool) (hs : s.length = m) :
    ((∃ t : ℕ, ((jWalkInner m).run t (EnumLoop.homeAt (jWalkInner m).start s)).state
        = (jWalkInner m).reject)
      ↔ SelfRefSem.OtmAccept PvsNP.PrefixGap.jWalk s) := by
  rw [PvsNP.HsemCounter.otmAccept_walk_iff, hs]
  unfold jWalkInner
  split
  · rename_i h2
    exact ⟨fun _ => h2, fun _ => ⟨1, by rw [rej_run_one, EnumLoop.homeAt_state_self]⟩⟩
  · rename_i h2
    exact ⟨fun ⟨t, ht⟩ => absurd ht (acc_never_reject t s), fun hle => absurd hle h2⟩

/-- **主结论（可满足性）**：`jWalk` 上存在分级内层机束，同时满足 `InnerOK` 与 `HFlipGraded`。 -/
theorem hflipGraded_satisfiable_jWalk :
    ∃ (B : ℕ → TM (Fin 3) (Option Bool)) (bb : ℕ → ℕ),
      (∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m)) ∧ HFlipGraded B PvsNP.PrefixGap.jWalk :=
  ⟨jWalkInner, fun _ => 1, jWalkInner_innerOK, fun m s hs => hflipGraded_jWalkInner m s hs⟩

end HsemGraded
end PvsNP

/-! ## 6. 公理审计 -/
#print axioms PvsNP.HsemGraded.hflipGradedW_exists
#print axioms PvsNP.HsemGraded.hflipGradedW_of_flipAcceptGraded
#print axioms PvsNP.HsemGraded.flipAcceptGraded_of_hflipGradedW
#print axioms PvsNP.HsemGraded.hflipGraded_iff_word
#print axioms PvsNP.HsemGraded.hflipGraded_iff_flipAcceptGraded
#print axioms PvsNP.HsemGraded.deviceLayerGraded_of_deviceLayer
#print axioms PvsNP.HsemGraded.hdev_of_device_layer_graded
#print axioms PvsNP.HsemGraded.hsem_of_device_graded
#print axioms PvsNP.HsemGraded.graded_of_hflip
#print axioms PvsNP.HsemGraded.graded_of_hflip_state
#print axioms PvsNP.HsemGraded.hsem_of_device_via_graded
#print axioms PvsNP.HsemGraded.rej_run_one
#print axioms PvsNP.HsemGraded.acc_never_reject
#print axioms PvsNP.HsemGraded.rejInnerOK
#print axioms PvsNP.HsemGraded.accInnerOK
#print axioms PvsNP.HsemGraded.jWalkInner_innerOK
#print axioms PvsNP.HsemGraded.hflipGraded_jWalkInner
#print axioms PvsNP.HsemGraded.hflipGraded_satisfiable_jWalk
