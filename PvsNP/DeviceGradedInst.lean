import PvsNP.HsemGraded
import PvsNP.DeviceLayerInst
import PvsNP.DeviceFull2

/-!
# T37 · `DeviceLayerGraded` 的机器级装配（`sim` / `Tp` / `LoopBudget`）

T35（`PvsNP/HsemGraded.lean`）把语义层修好了：`HFlipGraded` / `DeviceLayerGraded` /
`hsem_of_device_graded` 全绿，`jWalk` 上可满足。剩下的缺口（T35 NOTES §6）是老
`DeviceLayer` 的同一个机器级缺口：`DeviceLayerGraded` 里的

* `sim`（`M` 的格局 ↔ 枚举环 `loopTM (B m)` 的格局），
* `Tp`（前缀段步数）与 `tp`（它的多项式上界），
* `T` 的账（`Tp x + LoopBudget (bb m) m`，`m = q.eval |x|`），

三件没有证。本文件把它们**从「逐 `x` 的单步同步」引擎化**，也就是把老三段（前缀 / 编码 /
分段）的装配照搬到分级版上：

| 段 | 老件（`DeviceLayerInst` / `DeviceFull2`） | 分级版（本文件） | 说明 |
|---|---|---|---|
| 前缀 | `prefix_run`（`2n+1` 步） | `TpPrefix` + `TpPrefix_spec` + `TpPrefix_poly` | **与内层机无关**：只是把步数命名成 `Tp` 并给多项式 `2X+3` 压住 |
| 编码 | `DevCodec.sim_run`（单步 ⇒ 每 `j` 步） | `graded_sim_run` / `graded_sim_accept_run` | `sim_run` **对内层机通用** ⇒ `N := loopTM (B m)` 逐 `m` 取，一行套用 |
| 分段 | `DevStage.segmentTM` / `DevFour.threeTM` | `graded_three_run` | `M₃ := loopTM (B m)`，`three_run` 直接套（`n₁+n₂+n₃+2`） |
| 步数 | — | `loopBudget_at` / `LoopBudget_mono_b` / `graded_time_poly` | `T x ≤ tp.eval|x| + LoopBudget b (q.eval|x|)` 的显式式 |
| 收口 | `deviceLayer_param` | `deviceLayerGraded_of_stepsync` / `hsemGraded_from_stepsync` | 把 `sim` 的「每 `j` 步」义务降到**逐 `x` 单步同步 + 前缀命中** |
| 实例 | `deviceLayer_inst` / `hsem_inst` | `deviceLayerGraded_inst` / `hsem_graded_inst` | `q := X + C(2(t+1))`，`B : ℕ → TM` |

判据：零 sorry / admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP
namespace DevGraded

open TM
open Polynomial

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. 前缀段：与内层机无关（步数 `2n+1`，多项式 `2X+3`）

`prefixTM` 只吐「位置 0 空白、位置 1 起全 `true`」的在家形，压根不碰枚举环，所以它
在分级链里的位置与 `m` 无关：`Tp` 取它，`tp := 2X+3` 直接压住。 -/

/-- 前缀段步数（`x = []` 时 1 步，否则 `2|x|+1`）。 -/
def TpPrefix (x : List Bool) : ℕ := if x = [] then 1 else 2 * x.length + 1

/-- **前缀段（分级链里位置不变）**：`TpPrefix` 步到达 `homeAt (Sum.inl q) 1^{|x|}`。 -/
theorem TpPrefix_spec {Q : Type} [DecidableEq Q] (q : Q) (x : List Bool) :
    (DevPrefix.prefixTM q).run (TpPrefix x) ((DevPrefix.prefixTM q).init x)
      = EnumLoop.homeAt (Sum.inl q) (List.replicate x.length true) := by
  simpa [TpPrefix] using DevPrefix.prefix_run q x

/-- 前缀段步数的多项式上界 `tp := 2X + 3`（`t` 无关、`m` 无关）。 -/
noncomputable def tpPrefix : ℕ[X] := Polynomial.C 2 * Polynomial.X + Polynomial.C 3

theorem TpPrefix_poly (x : List Bool) : TpPrefix x ≤ tpPrefix.eval x.length := by
  have h := DevTime.prefix_time_poly x
  simpa [TpPrefix, tpPrefix] using h

/-! ## 2. 编码段：`DevCodec.sim_run` 对**内层机通用** ⇒ 逐 `m` 直接套

`DeviceLayerGraded` 的 `hsim` 要「每个 `j` 都 `sim`」。`DevCodec.sim_run` 的 `N` 是任意
`TM Q' Γ'`，所以把 `N := loopTM (B m)`（`m = q.eval|x|` 固定时）就一行落地。 -/

/-- **单步同步 ⇒ 每 `j` 步同步**（`N := loopTM (B m)`；内层机随 `m` 变，`sim_run` 本身不变）。 -/
theorem graded_sim_run {k K : ℕ} (M : TM (Fin k) (Fin K)) (B : ℕ → TM Qb (Option Bool))
    (m : ℕ)
    (simx : Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop)
    (hstep : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)),
      simx c c' → simx (M.step c) ((EnumLoop.loopTM (B m)).step c')) :
    ∀ (n : ℕ) (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)),
      simx c c' → simx (M.run n c) ((EnumLoop.loopTM (B m)).run n c') :=
  DevCodec.sim_run M (EnumLoop.loopTM (B m)) simx hstep

/-- **接受保持的单点形 ⇒ 全轨迹形**（同 `sim_run`，`N := loopTM (B m)`）。 -/
theorem graded_sim_accept_run {k K : ℕ} (M : TM (Fin k) (Fin K))
    (B : ℕ → TM Qb (Option Bool)) (m : ℕ)
    (simx : Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop)
    (hstep : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)),
      simx c c' → simx (M.step c) ((EnumLoop.loopTM (B m)).step c'))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), simx c c' →
      (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM (B m)).accept))
    (n : ℕ) (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)) (h : simx c c') :
    ((M.run n c).state = M.accept ↔ ((EnumLoop.loopTM (B m)).run n c').state
      = (EnumLoop.loopTM (B m)).accept) :=
  DevCodec.sim_accept_run M (EnumLoop.loopTM (B m)) simx hstep hacc n c c' h

/-- `loopTM` 的接受态与 `m` 无关（`Sum.inr 4`）⇒ 分级下「验收那一条」可以统一写。 -/
theorem gradedLoop_accept_eq (B : ℕ → TM Qb (Option Bool)) (m : ℕ) :
    (EnumLoop.loopTM (B m)).accept = (EnumLoop.loopTM (B 0)).accept := rfl

/-! ## 3. 分段段：`DevStage.segmentTM` 是两台机的通用组合子 ⇒ `threeTM` 直接套

`DevFour.threeTM M₁ M₂ M₃ = segment(segment(M₁,M₂),M₃)`；分级版只是把 `M₃` 换成
`loopTM (B m)`（`m` 固定时两台机照旧、2 个 1 步接缝 ⇒ `n₁+n₂+n₃+2` 步）。 -/

/-- **分级三段链的步数**（`M₃ := loopTM (B m)`）：`n₁+n₂+n₃+2` 步到 `encR d₃`。 -/
theorem graded_three_run {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M₁ : TM Q₁ (Option Bool)) (M₂ : TM Q₂ (Option Bool))
    (B : ℕ → TM Qb (Option Bool)) (m n₁ n₂ n₃ : ℕ)
    (hb21 : M₂.blank = M₁.blank) (hb32 : (EnumLoop.loopTM (B m)).blank = M₂.blank)
    (c₁ : Cfg Q₁ (Option Bool)) (d₂ : Cfg Q₂ (Option Bool))
    (d₃ : Cfg (Qb ⊕ Fin 6) (Option Bool))
    (h1 : ∀ j < n₁, ¬ M₁.halted (M₁.run j c₁)) (hn1 : M₁.halted (M₁.run n₁ c₁))
    (h2 : ∀ j < n₂, ¬ M₂.halted (M₂.run j (DevFour.nextCfg M₂.start (M₁.run n₁ c₁))))
    (hn2 : M₂.halted (M₂.run n₂ (DevFour.nextCfg M₂.start (M₁.run n₁ c₁))))
    (hd₂ : d₂ = M₂.run n₂ (DevFour.nextCfg M₂.start (M₁.run n₁ c₁)))
    (hd₃ : d₃ = (EnumLoop.loopTM (B m)).run n₃ (DevFour.nextCfg (EnumLoop.loopTM (B m)).start d₂)) :
    (DevFour.threeTM M₁ M₂ (EnumLoop.loopTM (B m))).run (n₁ + n₂ + n₃ + 2)
        (DevStage.encL (DevStage.encL c₁)) = DevStage.encR d₃ :=
  DevFour.three_run M₁ M₂ (EnumLoop.loopTM (B m)) hb21 hb32 n₁ n₂ n₃ c₁ d₂ d₃
    h1 hn1 h2 hn2 hd₂ hd₃

/-! ## 4. 步数公式：`T x = Tp x + LoopBudget (bb m) m`，`m = q.eval|x|`

`LoopBudget` 是显式式（`HSemAssembly` §4），这里补两件「能直接算」的：
展开式（把 `m` 换成 `q.eval|x|`）与对 `b` 的单调性（用来把 `bb m` 统一压成常数界）。 -/

/-- `LoopBudget` 在分级链上的展开（`m = q.eval|x|`，逐字定义）。 -/
theorem loopBudget_at (q : ℕ[X]) (bb : ℕ → ℕ) (x : List Bool) :
    HSemAssembly.LoopBudget (bb (q.eval x.length)) (q.eval x.length)
      = (2 ^ (q.eval x.length) - 1) * (bb (q.eval x.length) + 2 * (q.eval x.length) + 7)
        + bb (q.eval x.length) + 1 + (q.eval x.length + 1) := rfl

/-- `LoopBudget` 对每候选界 `b` 单调。 -/
theorem LoopBudget_mono_b {m b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    HSemAssembly.LoopBudget b₁ m ≤ HSemAssembly.LoopBudget b₂ m := by
  have hmul : (2 ^ m - 1) * (b₁ + 2 * m + 7) ≤ (2 ^ m - 1) * (b₂ + 2 * m + 7) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [HSemAssembly.LoopBudget]
  omega

/-- **时间账的显式上界**：`Tp x ≤ tp.eval|x|`、`bb m ≤ b` ⇒
`T x ≤ tp.eval|x| + LoopBudget b (q.eval|x|)`。 -/
theorem graded_time_poly {q tp : ℕ[X]} {T : List Bool → ℕ} {Tp : List Bool → ℕ}
    {bb : ℕ → ℕ} (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb (q.eval x.length)) (q.eval x.length))
    (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length) {b : ℕ} (hb : ∀ m : ℕ, bb m ≤ b)
    (x : List Bool) :
    T x ≤ tp.eval x.length + HSemAssembly.LoopBudget b (q.eval x.length) := by
  rw [hT x]
  exact Nat.add_le_add (hTp x) (LoopBudget_mono_b (hb _))

/-! ## 5. 收口：逐 `x` 单步同步 ⇒ `DeviceLayerGraded`

`DeviceLayerGraded` 的 `sim` 只被用在「`M` 跑到 `Tp x + j` 之后的格局」对上「`loopTM (B m)`
的第 `j` 步」；所以把 `sim` 放成「**存在**一个 `x` 的逐长度 codec」就够，`hsim` 由
`graded_sim_run` 把单步同步升级成 `j` 步同步。这就把 T35 NOTES §6 那条「每 `j` 步同步」
的义务真正消掉（它从来不是数学内容，是编码引理）。 -/

/-- **单步同步 + 前缀命中 ⇒ `DeviceLayerGraded`**（机器级收口）。 -/
theorem deviceLayerGraded_of_stepsync {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) (Tp : List Bool → ℕ) (tp : ℕ[X])
    (B : ℕ → TM Qb (Option Bool)) (bb : ℕ → ℕ)
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m))
    (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (simx : List Bool → Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, simx x (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM (B (q.eval x.length))).start
        (List.replicate (q.eval x.length) false)))
    (hstep : ∀ (x : List Bool) (c : Cfg (Fin k) (Fin K))
      (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), simx x c c' →
        simx x (M.step c) ((EnumLoop.loopTM (B (q.eval x.length))).step c'))
    (hacc : ∀ (x : List Bool) (c : Cfg (Fin k) (Fin K))
      (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), simx x c c' →
        (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM (B 0)).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb (q.eval x.length)) (q.eval x.length)) :
    HsemGraded.DeviceLayerGraded M T B q bb := by
  refine ⟨hInner, Tp, tp, fun c c' => ∃ x : List Bool, simx x c c', hTp,
    fun x => ⟨x, hpre x⟩, ?_, ?_, hT⟩
  · -- 每 `j` 步：`graded_sim_run` 把单步同步升级成 `j` 步
    intro x j
    have h := graded_sim_run M B (q.eval x.length) (simx x) (hstep x)
      j (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM (B (q.eval x.length))).start
        (List.replicate (q.eval x.length) false)) (hpre x)
    rw [← TM.run_add] at h
    exact ⟨x, h⟩
  · -- 接受保持：见证 `x` 自己给（`DeviceLayerGraded` 的验收条与 `hacc` 逐字同形）
    rintro c c' ⟨x, hx⟩
    exact hacc x c c' hx

/-- **`hsem`（收口版）**：`HFlipGraded` + 逐 `x` 单步同步 ⇒ `HSem j q M T`。 -/
theorem hsemGraded_from_stepsync {j : ℕ} {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) (Tp : List Bool → ℕ) (tp : ℕ[X])
    (B : ℕ → TM Qb (Option Bool)) (bb : ℕ → ℕ)
    (hG : HsemGraded.HFlipGraded B j)
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m))
    (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (simx : List Bool → Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, simx x (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM (B (q.eval x.length))).start
        (List.replicate (q.eval x.length) false)))
    (hstep : ∀ (x : List Bool) (c : Cfg (Fin k) (Fin K))
      (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), simx x c c' →
        simx x (M.step c) ((EnumLoop.loopTM (B (q.eval x.length))).step c'))
    (hacc : ∀ (x : List Bool) (c : Cfg (Fin k) (Fin K))
      (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), simx x c c' →
        (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM (B 0)).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb (q.eval x.length)) (q.eval x.length)) :
    SelfRefSem.HSem j q M T :=
  HsemGraded.hsem_of_device_graded M T B bb hG
    (deviceLayerGraded_of_stepsync M T Tp tp B bb hInner hTp simx hpre hstep hacc hT)

/-! ## 6. 参数版装配（与老 `DevLayer.deviceLayer_param` 逐字对应） -/

/-- **`DeviceLayerGraded` 的参数版**：九条字段逐条对上（`sim` 是**给定的**关系）。 -/
theorem deviceLayerGraded_param {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) (B : ℕ → TM Qb (Option Bool)) (bb : ℕ → ℕ)
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (sim : Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, sim (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM (B (q.eval x.length))).start
        (List.replicate (q.eval x.length) false)))
    (hsim : ∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
      ((EnumLoop.loopTM (B (q.eval x.length))).run j
        (EnumLoop.homeAt (EnumLoop.loopTM (B (q.eval x.length))).start
          (List.replicate (q.eval x.length) false))))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), sim c c' →
      (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM (B 0)).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb (q.eval x.length)) (q.eval x.length)) :
    HsemGraded.DeviceLayerGraded M T B q bb :=
  ⟨hInner, Tp, tp, sim, hTp, hpre, hsim, hacc, hT⟩

/-- **`hsem`（参数版）**：`deviceLayerGraded_param` + `hsem_of_device_graded`。 -/
theorem hsemGraded_from_param {j : ℕ} {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) (B : ℕ → TM Qb (Option Bool)) (bb : ℕ → ℕ)
    (hG : HsemGraded.HFlipGraded B j)
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (sim : Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, sim (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM (B (q.eval x.length))).start
        (List.replicate (q.eval x.length) false)))
    (hsim : ∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
      ((EnumLoop.loopTM (B (q.eval x.length))).run j
        (EnumLoop.homeAt (EnumLoop.loopTM (B (q.eval x.length))).start
          (List.replicate (q.eval x.length) false))))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), sim c c' →
      (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM (B 0)).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb (q.eval x.length)) (q.eval x.length)) :
    SelfRefSem.HSem j q M T :=
  HsemGraded.hsem_of_device_graded M T B bb hG
    (deviceLayerGraded_param M T B bb hInner Tp tp hTp sim hpre hsim hacc hT)

/-! ## 7. 具体实例：`q := X + C(2(t+1))`（`q.eval n = n + 2(t+1)`）

与老 `DevInstance.deviceLayer_inst` / `hsem_inst` 逐字对应，只把内层机换成 `B : ℕ → TM`。 -/

namespace DevGradedInstance

/-- 固定 `q`：`qFixed t`（沿用 `DevInstance.qFixed`，`q.eval n = n + 2(t+1)`）。 -/
theorem qFixed_eval_graded (t n : ℕ) : (DevInstance.qFixed t).eval n = n + 2 * (t + 1) :=
  DevInstance.qFixed_eval t n

/-- **`deviceLayerGraded_inst`**：`q = X + C(2(t+1))` 的分级 `DeviceLayer` 实例。 -/
theorem deviceLayerGraded_inst {k K : ℕ} (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
    (B : ℕ → TM Qb (Option Bool)) (bb : ℕ → ℕ) (t : ℕ)
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (sim : Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, sim (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM (B ((DevInstance.qFixed t).eval x.length))).start
        (List.replicate ((DevInstance.qFixed t).eval x.length) false)))
    (hsim : ∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
      ((EnumLoop.loopTM (B ((DevInstance.qFixed t).eval x.length))).run j
        (EnumLoop.homeAt (EnumLoop.loopTM (B ((DevInstance.qFixed t).eval x.length))).start
          (List.replicate ((DevInstance.qFixed t).eval x.length) false))))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), sim c c' →
      (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM (B 0)).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb ((DevInstance.qFixed t).eval x.length))
        ((DevInstance.qFixed t).eval x.length)) :
    HsemGraded.DeviceLayerGraded M T B (DevInstance.qFixed t) bb :=
  deviceLayerGraded_param M T B bb hInner Tp tp hTp sim hpre hsim hacc hT

/-- **`hsem_graded_inst`**：`q = X + C(2(t+1))` 的分级 `HSem` 实例（`j = 0`）。 -/
theorem hsem_graded_inst {k K : ℕ} (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
    (B : ℕ → TM Qb (Option Bool)) (bb : ℕ → ℕ) (t : ℕ)
    (hG : HsemGraded.HFlipGraded B 0)
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (sim : Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, sim (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM (B ((DevInstance.qFixed t).eval x.length))).start
        (List.replicate ((DevInstance.qFixed t).eval x.length) false)))
    (hsim : ∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
      ((EnumLoop.loopTM (B ((DevInstance.qFixed t).eval x.length))).run j
        (EnumLoop.homeAt (EnumLoop.loopTM (B ((DevInstance.qFixed t).eval x.length))).start
          (List.replicate ((DevInstance.qFixed t).eval x.length) false))))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), sim c c' →
      (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM (B 0)).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb ((DevInstance.qFixed t).eval x.length))
        ((DevInstance.qFixed t).eval x.length)) :
    SelfRefSem.HSem 0 (DevInstance.qFixed t) M T :=
  hsemGraded_from_param M T B bb hG hInner Tp tp hTp sim hpre hsim hacc hT

/-- **`hsem_graded_inst_stepsync`**：实例的「单步同步」版（不用先证 `hsim`）。 -/
theorem hsem_graded_inst_stepsync {k K : ℕ} (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
    (B : ℕ → TM Qb (Option Bool)) (bb : ℕ → ℕ) (t : ℕ)
    (hG : HsemGraded.HFlipGraded B 0)
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK (B m) m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (simx : List Bool → Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, simx x (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM (B ((DevInstance.qFixed t).eval x.length))).start
        (List.replicate ((DevInstance.qFixed t).eval x.length) false)))
    (hstep : ∀ (x : List Bool) (c : Cfg (Fin k) (Fin K))
      (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), simx x c c' →
        simx x (M.step c)
          ((EnumLoop.loopTM (B ((DevInstance.qFixed t).eval x.length))).step c'))
    (hacc : ∀ (x : List Bool) (c : Cfg (Fin k) (Fin K))
      (c' : Cfg (Qb ⊕ Fin 6) (Option Bool)), simx x c c' →
        (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM (B 0)).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb ((DevInstance.qFixed t).eval x.length))
        ((DevInstance.qFixed t).eval x.length)) :
    SelfRefSem.HSem 0 (DevInstance.qFixed t) M T :=
  hsemGraded_from_stepsync M T Tp tp B bb hG hInner hTp simx hpre hstep hacc hT

end DevGradedInstance

end DevGraded
end PvsNP

/-! ## 8. 公理审计 -/
#print axioms PvsNP.DevGraded.TpPrefix_spec
#print axioms PvsNP.DevGraded.TpPrefix_poly
#print axioms PvsNP.DevGraded.graded_sim_run
#print axioms PvsNP.DevGraded.graded_sim_accept_run
#print axioms PvsNP.DevGraded.gradedLoop_accept_eq
#print axioms PvsNP.DevGraded.graded_three_run
#print axioms PvsNP.DevGraded.loopBudget_at
#print axioms PvsNP.DevGraded.LoopBudget_mono_b
#print axioms PvsNP.DevGraded.graded_time_poly
#print axioms PvsNP.DevGraded.deviceLayerGraded_of_stepsync
#print axioms PvsNP.DevGraded.hsemGraded_from_stepsync
#print axioms PvsNP.DevGraded.deviceLayerGraded_param
#print axioms PvsNP.DevGraded.hsemGraded_from_param
#print axioms PvsNP.DevGraded.DevGradedInstance.deviceLayerGraded_inst
#print axioms PvsNP.DevGraded.DevGradedInstance.hsem_graded_inst
#print axioms PvsNP.DevGraded.DevGradedInstance.hsem_graded_inst_stepsync
