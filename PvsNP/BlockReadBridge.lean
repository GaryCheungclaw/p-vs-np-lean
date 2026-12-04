/-
# A57 · 块读数跨机桥：`Q18`（`realTM18b`）↔ `Q24`（`realTM24`）

**首句**：只新建本文件 `PvsNP/BlockReadBridge.lean`，不改任何已存在的 `.lean`。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。

## 这一卡回答 A56 缺的那一条

A56（`PvsNP/SavitchLapCapstone.lean`）三件里两件已成：**带宽** `run_k_laps_band_ok`、
**步数** `lapSteps = 4`；**块读数**只报缺口，原文是：

> `realTM11s : TM (Fin 76)` 没有块计数器；`some (k+1)` 在 `realTM18b : TM Q18 = Fin 160`；
> 两台机之间没有跨机桥。

本卡把「跨机桥」到底能建到哪一层，逐层钉死（结论全部可编译复现）：

### ① 读数传递 —— **成（强版）**

桥不是状态码对号，而是**配置级一步交换 + 运行级归纳**：

* `step_lift`：对任意 `Q18` 配置 `c`，只要 `c.state.val ≠ 127`（圈口）且 `c` 未停机，
  则 `realTM24.step (liftCfg c) = liftCfg (realTM18b.step c)`——状态、符号、方向、带面
  **四项逐字相同**（用 `Q24VsQ18.lift_commutes`，它只对 `s.val ≠ 127` 成立）。
* `run_lift_off_mouth`：避开圈口 `t` 步 ⇒ `realTM24.run t (liftCfg c) = liftCfg (realTM18b.run t c)`。
* `blockOf24_liftCfg : blockOf24 w (liftCfg c) = blockOf18 w c`（`rfl`：带面逐字同一张）。
* `run_lift_block`：`blockOf24 w (realTM24.run t (liftCfg c)) = blockOf18 w (realTM18b.run t c)`。

所以「块读数」确实可以跨机搬——**但只在圈口之前**。

### ② 单圈传递 —— **半（圈前成、圈口不可传，且已给出反例）**

* 圈口是**唯一**不交换的状态：`Q24VsQ18.lift_diverges`（`127 → wbGo`）对
  `delta18b 127 g = (128, g, stay)`。
* `step_mouth_diverge`：在 `127` 上一步就分叉（`wbGo ≠ ι 128`），不是「差不多」。
* `lap1_prefix_transport`：从圈起点后第 1 步（状态 `128`）起，**前 11 步**逐字同步
  （`realTM24.run 11 (lift c₁) = lift (realTM18b.run 12 lapStart)`）；
  `lap1_at_mouth_diverges`：第 12 步撞 `127`，立刻不等（`decide` 实证）。
* 每圈步数差 `22` 已在 `Q24VsQ18.lap_steps_differ`；本卡不重复。

### ③ k 圈收口 —— **未，且被证伪（不是「没做完」）**

`q24_lap_start_dead`：把 `realTM24` 直接放在 `Q18` 的圈起点上
（`liftCfg (initW 4 0)`，状态 `127`），它走 `22` 步写回相后落在 **`ι 132`**，
而 `132` 在 `Q24` 里是**吸收态**（`delta24 (ι 132) g = (ι 132, g, stay)`，五字母全 `stay`）。
于是 `no_lap_counter_transport`：`∀ t, realTM24.run (22 + t) (lift lapStart) = realTM24.run 22 (lift lapStart)`，
配置**永远冻结**；`q24_lap_readout_frozen` 给出块读数也永远冻结在 `some 0`
（`q24_lap_readout_value`），故对任意 `k ≥ 1` 都**不可能**读出 `some k`
（`q24_lap_readout_never_pos`）。

对照 `one_lap_w`：`Q18` 侧跑 `lapsW 4 k` 步读出 `some k`。两条结论并排即
`no_readout_transport`：**同一个 `some k` 不是一条桥的两端，而是两套协议的各自结论。**

### 结论一句话（给论文 §5）

> `Q24` 与 `Q18` 共用主表（除圈口 `127` 外一步交换），所以**任意避开圈口的运行**都能
> 逐字搬过去、块读数随之搬过去；但 `127` 正是圈边界，`Q24` 在那里进 22 步写回相并
> 落到吸收态 `132`。因此「`k` 圈后块读数 `= some k`」**不能**由跨机模拟得到，
> 只能作为两台机各自协议的独立定理（`one_lap_w` / `total_general_le`）。
-/

import PvsNP.Q24VsQ18
import PvsNP.ParamBlockMachine

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace BlockReadBridge

open TM SavitchRealTM SavitchCombined SavitchBlockReset SavitchRewind SavitchScratchW
  SavitchParamWidth SavitchLapGeneral ParamBlockMachine Q24VsQ18

/-! ## §1 配置抬升 `liftCfg : Cfg Q18 → Cfg Q24`（状态走 `ι`，带面逐字不动） -/

/-- 抬升：状态用包含映射 `ι`，左带/头格/右带**逐字照抄**。 -/
def liftCfg (c : Cfg Q18 Alph) : Cfg Q24 Alph :=
  ⟨Q24VsQ18.iota c.state, c.left, c.head, c.right⟩

@[simp] theorem liftCfg_state (c : Cfg Q18 Alph) :
    (liftCfg c).state = Q24VsQ18.iota c.state := rfl

@[simp] theorem liftCfg_left (c : Cfg Q18 Alph) : (liftCfg c).left = c.left := rfl

@[simp] theorem liftCfg_head (c : Cfg Q18 Alph) : (liftCfg c).head = c.head := rfl

@[simp] theorem liftCfg_right (c : Cfg Q18 Alph) : (liftCfg c).right = c.right := rfl

/-- `ι` 单射（三层 `Sum` 的 `inl/inr` 直接打穿）。 -/
theorem iota_injective : Function.Injective Q24VsQ18.iota := by
  intro a b h
  simpa [Q24VsQ18.iota] using h

/-- `liftCfg` 单射（状态靠 `ι`，带面靠逐字相等）。 -/
theorem liftCfg_injective : Function.Injective liftCfg := by
  intro a b h
  have h1 : Q24VsQ18.iota a.state = Q24VsQ18.iota b.state :=
    congrArg (fun x : Cfg Q24 Alph => x.state) h
  have h2 : a.left = b.left := congrArg (fun x : Cfg Q24 Alph => x.left) h
  have h3 : a.head = b.head := congrArg (fun x : Cfg Q24 Alph => x.head) h
  have h4 : a.right = b.right := congrArg (fun x : Cfg Q24 Alph => x.right) h
  have h5 : a.state = b.state := iota_injective h1
  cases a
  cases b
  simp_all

/-! ## §2 停机条件同步：`ι` 把 `Q18` 的停/拒**原样**送进 `Q24` -/

/-- `Q18` 的停/拒正是 `Q24` 的停/拒在 `ι` 下的原像：抬升不改变「是否停机」。 -/
theorem halted24_lift_iff (c : Cfg Q18 Alph) :
    SavitchBlockReset.realTM24.halted (liftCfg c) ↔ SavitchRewind.realTM18b.halted c := by
  simp [TM.halted, liftCfg, Q24VsQ18.iota, SavitchBlockReset.realTM24,
    SavitchLapLedgerWB.realTM23, SavitchLapEndToEnd.realTM22]

/-- 抬升后不停机 ⇔ 原来不停机。 -/
theorem not_halted24_lift (c : Cfg Q18 Alph)
    (hh : ¬ SavitchRewind.realTM18b.halted c) :
    ¬ SavitchBlockReset.realTM24.halted (liftCfg c) := by
  rw [halted24_lift_iff]; exact hh

/-- `Q18` 的停/拒数值：`39` / `38`（`decide` 钉死，后面判「未停机」用）。 -/
theorem accept18_val : SavitchRewind.realTM18b.accept.val = 39 := by decide

theorem reject18_val : SavitchRewind.realTM18b.reject.val = 38 := by decide

/-- 状态值不是 `39`/`38` ⇒ 未停机。 -/
theorem not_halted18_of_val (c : Cfg Q18 Alph)
    (h39 : c.state.val ≠ 39) (h38 : c.state.val ≠ 38) :
    ¬ SavitchRewind.realTM18b.halted c := by
  intro h
  simp only [TM.halted] at h
  rcases h with h | h
  · exact h39 (by rw [h]; exact accept18_val)
  · exact h38 (by rw [h]; exact reject18_val)

/-! ## §3 一步桥（带面级）：`move` 与 `step` -/

/-- **`move` 交换**：抬升后的 `move` 等于 `move` 之后抬升（三个方向逐一验证）。 -/
theorem move_lift (s : Q18) (l : List Alph) (a : Alph) (r : List Alph) (d : Dir) :
    SavitchBlockReset.realTM24.move (Q24VsQ18.iota s) l a r d
      = liftCfg (SavitchRewind.realTM18b.move s l a r d) := by
  cases d with
  | stay => simp [TM.move, liftCfg]
  | left =>
      cases l <;>
        simp [TM.move, liftCfg, SavitchBlockReset.realTM24, SavitchRewind.realTM18b]
  | right =>
      cases r <;>
        simp [TM.move, liftCfg, SavitchBlockReset.realTM24, SavitchRewind.realTM18b]

/-- **一步交换（配置级，四项全对）**：只要状态不是圈口 `127` 且未停机，
    `realTM24` 的一步就是 `realTM18b` 一步的抬升——状态/左带/头格/右带**逐字相等**。 -/
theorem step_lift (c : Cfg Q18 Alph) (h127 : c.state.val ≠ 127)
    (hh : ¬ SavitchRewind.realTM18b.halted c) :
    SavitchBlockReset.realTM24.step (liftCfg c) = liftCfg (SavitchRewind.realTM18b.step c) := by
  have hh24 : ¬ SavitchBlockReset.realTM24.halted (liftCfg c) := not_halted24_lift c hh
  unfold TM.step
  rw [if_neg hh24, if_neg hh]
  simp only [SavitchBlockReset.realTM24, SavitchRewind.realTM18b, liftCfg]
  rw [Q24VsQ18.lift_commutes c.state h127 c.head]
  exact move_lift _ _ _ _ _

/-! ## §4 运行桥 + 块读数（①：读数传递，强版） -/

/-- `run (n+1) c = step (run n c)`（`run` 在库里是 `run (n+1) c = run n (step c)`）。 -/
theorem run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.step (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      show M.run (n + 1) (M.step c) = M.step (M.run (n + 1) c)
      rw [ih (M.step c)]
      rfl

/-- 一步不动 ⇒ 永远不动。 -/
theorem run_fixed {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ}
    (h : M.step c = c) (n : ℕ) : M.run n c = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, ih, h]

/-- **运行桥（避开圈口版）**：`t` 步内状态始终不是 `127`、且始终未停机，
    则 `Q24` 的 `t` 步运行就是 `Q18` 的 `t` 步运行逐字抬升。 -/
theorem run_lift_off_mouth (t : ℕ) (c : Cfg Q18 Alph)
    (havoid : ∀ i < t, (SavitchRewind.realTM18b.run i c).state.val ≠ 127)
    (hnoHalt : ∀ i < t, ¬ SavitchRewind.realTM18b.halted (SavitchRewind.realTM18b.run i c)) :
    SavitchBlockReset.realTM24.run t (liftCfg c)
      = liftCfg (SavitchRewind.realTM18b.run t c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hav : ∀ i < t, (SavitchRewind.realTM18b.run i c).state.val ≠ 127 :=
        fun i hi => havoid i (Nat.lt_succ_of_lt hi)
      have hno : ∀ i < t, ¬ SavitchRewind.realTM18b.halted (SavitchRewind.realTM18b.run i c) :=
        fun i hi => hnoHalt i (Nat.lt_succ_of_lt hi)
      rw [run_succ, ih hav hno]
      rw [step_lift _ (havoid t (Nat.lt_succ_self t)) (hnoHalt t (Nat.lt_succ_self t))]
      rw [← run_succ]

/-- `Q18` 侧的块读数（就是 `ParamBlockMachine.blkW`，不重写）。 -/
def blockOf18 (w : ℕ) (c : Cfg Q18 Alph) : Option ℕ := ParamBlockMachine.blkW w c

/-- `Q24` 侧的同口径块读数（`band24` 与 `tapeOf` 是同一条带面展开）。 -/
def blockOf24 (w : ℕ) (c : Cfg Q24 Alph) : Option ℕ :=
  readScratchW ((SavitchBlockReset.band24 c).drop 1) w

/-- **读数传递（定义级）**：抬升不碰带面，故 `Q24` 的块读数 = `Q18` 的块读数（`rfl`）。 -/
theorem blockOf24_liftCfg (w : ℕ) (c : Cfg Q18 Alph) :
    blockOf24 w (liftCfg c) = blockOf18 w c := rfl

/-- **读数传递（运行级，① 的最小可交付）**：避开圈口的 `t` 步内，
    `Q24` 的块读数与 `Q18` 的块读数逐字相等。 -/
theorem run_lift_block (w t : ℕ) (c : Cfg Q18 Alph)
    (havoid : ∀ i < t, (SavitchRewind.realTM18b.run i c).state.val ≠ 127)
    (hnoHalt : ∀ i < t, ¬ SavitchRewind.realTM18b.halted (SavitchRewind.realTM18b.run i c)) :
    blockOf24 w (SavitchBlockReset.realTM24.run t (liftCfg c))
      = blockOf18 w (SavitchRewind.realTM18b.run t c) := by
  rw [run_lift_off_mouth t c havoid hnoHalt, blockOf24_liftCfg]

/-! ## §5 圈口 `127`：唯一不交换点（② 的负半边） -/

/-- `delta18b` 在 `127` 上一律去 `128`（原地不动带）。 -/
theorem delta18b_z127 (g : Alph) :
    SavitchRewind.delta18b z127 g = (z128, g, Dir.stay) := by
  fin_cases g <;> decide

/-- **圈口一步就分叉**：`Q24` 在 `127` 上进写回相 `wbGo`，`Q18` 进 `128`，不是同一件事。 -/
theorem step_mouth_diverge (l : List Alph) (a : Alph) (r : List Alph) :
    SavitchBlockReset.realTM24.step (liftCfg (⟨z127, l, a, r⟩ : Cfg Q18 Alph))
      ≠ liftCfg (SavitchRewind.realTM18b.step (⟨z127, l, a, r⟩ : Cfg Q18 Alph)) := by
  have hh : ¬ SavitchRewind.realTM18b.halted (⟨z127, l, a, r⟩ : Cfg Q18 Alph) :=
    not_halted18_of_val _ (by simp [z127]) (by simp [z127])
  have hh24 : ¬ SavitchBlockReset.realTM24.halted (liftCfg (⟨z127, l, a, r⟩ : Cfg Q18 Alph)) :=
    not_halted24_lift _ hh
  unfold TM.step
  rw [if_neg hh24, if_neg hh]
  simp only [SavitchBlockReset.realTM24, SavitchRewind.realTM18b, liftCfg]
  rw [Q24VsQ18.lift_diverges a, delta18b_z127 a]
  simp [TM.move, liftCfg, Q24VsQ18.iota]

/-! ## §6 单圈实例：圈前 11 步可传，第 12 步撞圈口即断（② 的正半边） -/

/-- `w = 4` 的圈起点（`Q18` 的 `initW 4 0`，状态 `127`）。 -/
def lapStart4 : Cfg Q18 Alph := ParamBlockMachine.initW 4 0

/-- 圈起点后第 1 步（状态 `128`，已经离开圈口）。 -/
def after0 : Cfg Q18 Alph := SavitchRewind.realTM18b.run 1 lapStart4

/-- 从 `after0` 起 11 步内不碰 `127`（`decide` 实证：状态 `128,129,130,131,133,134,134,136,137,137,137`）。 -/
theorem after0_avoid : ∀ i < 11, (SavitchRewind.realTM18b.run i after0).state.val ≠ 127 := by
  decide

/-- 从 `after0` 起 11 步内不停机。 -/
theorem after0_noHalt :
    ∀ i < 11, ¬ SavitchRewind.realTM18b.halted (SavitchRewind.realTM18b.run i after0) := by
  decide

/-- **圈前 11 步逐字同步**：`realTM24.run 11 (lift after0) = lift (realTM18b.run 12 lapStart4)`。 -/
theorem lap1_prefix_transport :
    SavitchBlockReset.realTM24.run 11 (liftCfg after0)
      = liftCfg (SavitchRewind.realTM18b.run 12 lapStart4) := by
  rw [run_lift_off_mouth 11 after0 after0_avoid after0_noHalt]
  rfl

/-- **同一件事的块读数版**（① 在真圈上的落地）。 -/
theorem lap1_prefix_block (w : ℕ) :
    blockOf24 w (SavitchBlockReset.realTM24.run 11 (liftCfg after0))
      = blockOf18 w (SavitchRewind.realTM18b.run 12 lapStart4) := by
  rw [run_lift_block w 11 after0 after0_avoid after0_noHalt]
  have h : SavitchRewind.realTM18b.run 11 after0
      = SavitchRewind.realTM18b.run 12 lapStart4 := by
    have hh := TM.run_add SavitchRewind.realTM18b 1 11 lapStart4
    simpa [after0] using hh.symm
  rw [h]

/-- **第 12 步就断**：撞上圈口 `127` 之后两台机不再一致（`decide` 实证）。 -/
theorem lap1_at_mouth_diverges :
    SavitchBlockReset.realTM24.run 12 (liftCfg after0)
      ≠ liftCfg (SavitchRewind.realTM18b.run 13 lapStart4) := by
  decide

/-! ## §7 ③ k 圈收口：**证伪**（从 `Q18` 圈起点直接跑 `Q24` 会死） -/

/-- 状态 `132`（`Q18` 主表里的格子；`Q24` 里同样是底座段）。 -/
def z132 : Q18 := ⟨132, by norm_num⟩

/-- `delta24` 在 `ι 132` 上是**吸收**的：五字母都 `stay`、不改符号。 -/
theorem delta24_iota132 (g : Alph) :
    SavitchBlockReset.delta24 (Q24VsQ18.iota z132) g
      = (Q24VsQ18.iota z132, g, Dir.stay) := by
  fin_cases g <;> decide

/-- `ι 132` 是一步不动点（任意带面）。 -/
theorem step24_iota132 (l : List Alph) (a : Alph) (r : List Alph) :
    SavitchBlockReset.realTM24.step (liftCfg (⟨z132, l, a, r⟩ : Cfg Q18 Alph))
      = liftCfg (⟨z132, l, a, r⟩ : Cfg Q18 Alph) := by
  have hh : ¬ SavitchRewind.realTM18b.halted (⟨z132, l, a, r⟩ : Cfg Q18 Alph) :=
    not_halted18_of_val _ (by simp [z132]) (by simp [z132])
  have hh24 : ¬ SavitchBlockReset.realTM24.halted (liftCfg (⟨z132, l, a, r⟩ : Cfg Q18 Alph)) :=
    not_halted24_lift _ hh
  unfold TM.step
  rw [if_neg hh24]
  simp only [SavitchBlockReset.realTM24, liftCfg]
  rw [delta24_iota132]
  simp [TM.move, liftCfg]

/-- `Q24` 从 `Q18` 圈起点走 `22` 步后的配置（写完回相后的死点）。 -/
def deadCfg : Cfg Q24 Alph := SavitchBlockReset.realTM24.run 22 (liftCfg lapStart4)

/-- 死点的状态正好是 `ι 132`（`decide`：22 步逐格算）。 -/
theorem deadCfg_state : deadCfg.state = Q24VsQ18.iota z132 := by
  decide

/-- 死点是真·不动点。 -/
theorem deadCfg_fixed : SavitchBlockReset.realTM24.step deadCfg = deadCfg := by
  have h := step24_iota132 deadCfg.left deadCfg.head deadCfg.right
  have he : deadCfg
      = liftCfg (⟨z132, deadCfg.left, deadCfg.head, deadCfg.right⟩ : Cfg Q18 Alph) := by
    cases hd : deadCfg with
    | mk st l a r =>
      have hs : st = Q24VsQ18.iota z132 := by simpa [hd] using deadCfg_state
      subst hs
      rfl
  rw [he]
  exact h

/-- **③ 的证伪（核心）**：从 `Q18` 圈起点起算，`22` 步之后 `Q24` 永远冻结。 -/
theorem q24_lap_start_dead (t : ℕ) :
    SavitchBlockReset.realTM24.run t deadCfg = deadCfg :=
  run_fixed _ deadCfg_fixed t

/-- 换一种写法：`22 + t` 步之后配置永远等于第 `22` 步的配置。 -/
theorem no_lap_counter_transport (t : ℕ) :
    SavitchBlockReset.realTM24.run (22 + t) (liftCfg lapStart4) = deadCfg := by
  have h := TM.run_add realTM24 22 t (liftCfg lapStart4)
  rw [h]
  exact q24_lap_start_dead t

/-- 块读数也永远冻结。 -/
theorem q24_lap_readout_frozen (w t : ℕ) :
    blockOf24 w (SavitchBlockReset.realTM24.run (22 + t) (liftCfg lapStart4))
      = blockOf24 w deadCfg := by
  rw [no_lap_counter_transport]

/-- 冻结值就是 `some 0`（写回相把块清零；`decide` 实证）。 -/
theorem q24_lap_readout_value : blockOf24 4 deadCfg = some 0 := by
  decide

/-- **`k ≥ 1` 的块读数在 `Q24` 上永远读不出来**（从 `Q18` 圈起点起算）。 -/
theorem q24_lap_readout_never_pos (k : ℕ) (hk : k ≠ 0) (t : ℕ) :
    blockOf24 4 (SavitchBlockReset.realTM24.run (22 + t) (liftCfg lapStart4)) ≠ some k := by
  rw [q24_lap_readout_frozen, q24_lap_readout_value]
  intro h
  exact hk (by simpa using h.symm)

/-- **`no_readout_transport`（③ 的最终判词）**：
    `Q18` 侧跑 `lapsW 4 k` 步读数是 `some k`（`one_lap_w`），
    而 `Q24` 从同一个圈起点出发，任何时刻（`22 + t`）都读不出 `some k`（`k ≥ 1`）。
    两个 `some k` 是**两套协议各自的定理**，不是一台机模拟另一台机的结果。 -/
theorem no_readout_transport (k : ℕ) (hk : 0 < k) (hk14 : k ≤ 14) (t : ℕ) :
    blockOf18 4 (SavitchRewind.realTM18b.run (ParamBlockMachine.lapsW 4 k)
        (ParamBlockMachine.initW 4 0)) = some k
      ∧ blockOf24 4 (SavitchBlockReset.realTM24.run (22 + t) (liftCfg lapStart4)) ≠ some k := by
  have hk' : k ≤ 2 ^ 4 - 2 := by
    have h14 : (2 : ℕ) ^ 4 - 2 = 14 := by norm_num
    omega
  refine ⟨?_, q24_lap_readout_never_pos k (by omega) t⟩
  exact (ParamBlockMachine.one_lap_w 4 k (by norm_num) hk').2

/-! ## §8 数值探针（可复现的 `#eval` 证据） -/

-- `Q18` 侧：跑 `1` 圈后块读数 = `some 1`（`one_lap_w` 的实例）
#eval (ParamBlockMachine.lapsW 4 1,
  blockOf18 4 (SavitchRewind.realTM18b.run (ParamBlockMachine.lapsW 4 1)
    (ParamBlockMachine.initW 4 0)))

-- `Q24` 侧：从 `Q18` 圈起点跑 `22` 步后的状态码与块读数（`132` / `some 0`）
#eval (SavitchBlockReset.q24Code deadCfg.state, blockOf24 4 deadCfg)

-- 再跑 `30` 步（总 `52` 步）：配置与读数**完全没变**（`132` / `some 0`）
#eval (SavitchBlockReset.q24Code (SavitchBlockReset.realTM24.run (22 + 30) (liftCfg lapStart4)).state,
  blockOf24 4 (SavitchBlockReset.realTM24.run (22 + 30) (liftCfg lapStart4)))

-- 圈口两边各走一步后的状态码（`2000` 段写回相 vs `128`）
#eval (SavitchBlockReset.q24Code (SavitchBlockReset.realTM24.run 1 (liftCfg lapStart4)).state,
  (SavitchRewind.realTM18b.run 1 lapStart4).state.val)

/-! ## §9 公理自检 -/

#print axioms liftCfg_injective
#print axioms halted24_lift_iff
#print axioms not_halted18_of_val
#print axioms move_lift
#print axioms step_lift
#print axioms run_succ
#print axioms run_fixed
#print axioms run_lift_off_mouth
#print axioms blockOf24_liftCfg
#print axioms run_lift_block
#print axioms delta18b_z127
#print axioms step_mouth_diverge
#print axioms lap1_prefix_transport
#print axioms lap1_prefix_block
#print axioms lap1_at_mouth_diverges
#print axioms delta24_iota132
#print axioms step24_iota132
#print axioms deadCfg_state
#print axioms deadCfg_fixed
#print axioms q24_lap_start_dead
#print axioms no_lap_counter_transport
#print axioms q24_lap_readout_value
#print axioms q24_lap_readout_never_pos
#print axioms no_readout_transport

end BlockReadBridge
end PvsNP
