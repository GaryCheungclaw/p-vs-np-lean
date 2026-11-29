import PvsNP.Branch
import PvsNP.ChainJoin

/-!
# E1 · 内层验证器模拟的「重复到 halt」主循环机 `simLoopTM`

## 这一棒要补的是什么

`ChainJoin.joinTM = StepB.oneStep ▸ StepChain12.phase12` 只做**一步**仿真（263 步）。
`NOTES_COLLAPSE_FINAL.md` §1 第 5 行 / §2 Q2 第 2 条要的是「把它重复到内层机停机为止」
的那台机，步数账按「圈数 × 每圈成本」线性记。

本文件把这件事拆成两层：

1. **§1–§3：与具体内层机无关的循环外壳**。一台测试机 `HT`（读带子判「内层停机了没」）
   加一台一步仿真机 `STEP`，用 `TM.branchLoop` 接成
   `simLoopTM STEP HT = HT ▸(继续) STEP ▸(回 `HT.start`)`：
   测试机接受（已停机）→ 走 `inr (inl 0)` 出口；测试机拒绝（没停）→ 跑一步仿真，
   仿真机一接受就跳回 `HT.start`。
   主定理 `LoopSpec.run`：内层 `b` 步停机 ⇒ `b * (ht + 2 + hs) + (ht + 1)` 步到出口，
   带子逐字 = 内层第 `b` 步之后的带子。闭式就是 **`b` 倍**，不是别的。
   `LoopSpec.noHalt`：全程（除了最后一步）不撞 `accept`/`reject`。

2. **§4：具体小实例真跑**。内层机用「两格 `o` 后跟一格 `x`」的最简实例（`b = 2` 步就 halt），
   测试机 / 一步机各 1 步，`decide` 跑完整 10 步逐格核对。

## 与真实链的接缝（下一棒）

真实链条上 `STEP := joinTM`、`hs := oneStepSteps + 1 + phase12Steps`。
但 `hlink` 那一格是**已知的负结果**（`T9Loop3.hlink_false` / `skOut_right_ne_entry_right`）：
一步仿真的出口带子 ≠ 下一步的入口带子。所以本文件的 `LoopSpec` 把
「`STEP` 的出口带子 = 下一次的入口带子」写成**显式前提**（`step_run` 那一格）——
这正是「查表补格」子机要交的东西。缺口的精确接口写在 `NOTES_E1_SIMLOOP.md`。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace SimLoop

open PvsNP Lookup

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-! ## 0. 出口哑机

出口那半边只放一台「`start = accept = reject = 0`」的哑机：测试机一接受，
`branchLoop` 把状态交给 `inr (inl idTM.start) = inr (inl 0)`，那**就是**整台循环机的接受态，
所以出口不多花一步、也不带任何计数。 -/

/-- 出口哑机：三个状态同一个点，δ 恒停留（它从不在循环里跑）。 -/
def idTM : TM (Fin 1) ΓL where
  start := 0
  accept := 0
  reject := 0
  blank := z
  inp := fun _ => z
  δ := fun _ _ => (0, z, Dir.stay)

theorem idTM_accept : idTM.accept = 0 := rfl

theorem idTM_start : idTM.start = 0 := rfl

/-! ## 1. 主循环机 -/

/-- **内层模拟主循环机**（`HT` = 停机测试机，`STEP` = 一步仿真机）：

* 入口 `Sum.inl HT.start`（测试机起步，带子必须摆成「下一步仿真的入口」）；
* `HT` 接受 = 内层已停机 → `Sum.inr (Sum.inl 0)` = **整台机的接受态**（出口，同一带子，零额外步）；
* `HT` 拒绝 = 内层没停 → `Sum.inr (Sum.inr STEP.start)` 跑一步仿真；
* `STEP` 接受 = 一步跑完 → 跳回 `Sum.inl HT.start`（`branchLoop` 的 `loopTo`），带子不动。

状态集合 = `Qh ⊕ (Fin 1 ⊕ Qs)`：`inl` = 测试机（含「等待」「已判没停」两处），
`inr (inl _)` = 出口，`inr (inr _)` = 一步仿真机。**没有任何计数器**。 -/
abbrev simLoopTM {Qs Qh : Type} [DecidableEq Qs] [DecidableEq Qh]
    (STEP : TM Qs ΓL) (HT : TM Qh ΓL) : TM (Qh ⊕ (Fin 1 ⊕ Qs)) ΓL :=
  HT.branchLoop idTM STEP HT.start

/-- 抬进循环机：测试机一侧的格局（状态进 `inl`，带子三格原样）。 -/
abbrev up (Qs : Type) {Qh : Type} (c : Cfg Qh ΓL) : Cfg (Qh ⊕ (Fin 1 ⊕ Qs)) ΓL :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

/-- 循环机的出口格局：状态 `inr (inl 0)`（= 接受态），带子取给定的那一份。 -/
abbrev exitCfg (Qs : Type) {Qh : Type} (c : Cfg Qh ΓL) : Cfg (Qh ⊕ (Fin 1 ⊕ Qs)) ΓL :=
  ⟨Sum.inr (Sum.inl 0), c.left, c.head, c.right⟩

theorem simLoopTM_start {Qs Qh : Type} [DecidableEq Qs] [DecidableEq Qh]
    (STEP : TM Qs ΓL) (HT : TM Qh ΓL) :
    (simLoopTM STEP HT).start = Sum.inl HT.start := rfl

theorem simLoopTM_accept {Qs Qh : Type} [DecidableEq Qs] [DecidableEq Qh]
    (STEP : TM Qs ΓL) (HT : TM Qh ΓL) :
    (simLoopTM STEP HT).accept = Sum.inr (Sum.inl 0) := rfl

theorem simLoopTM_reject {Qs Qh : Type} [DecidableEq Qs] [DecidableEq Qh]
    (STEP : TM Qs ΓL) (HT : TM Qh ΓL) :
    (simLoopTM STEP HT).reject = Sum.inr (Sum.inr STEP.reject) := rfl

theorem simLoopTM_blank {Qs Qh : Type} [DecidableEq Qs] [DecidableEq Qh]
    (STEP : TM Qs ΓL) (HT : TM Qh ΓL) :
    (simLoopTM STEP HT).blank = HT.blank := rfl

/-! ## 2. `branchLoop` 在 `inl` 那一侧的单步/整趟（`Branch.lean` 只给了 `branch` 的，
`branchLoop` 的 δ 在 `inl` 上与之逐字相同，这里补齐；`Nno` 侧直接用 `branchLoop_run_no`）。 -/

section BLPatch

variable {Q₁ Q₂ Q₃ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Q₃]
variable (M : TM Q₁ Γ) (Nok : TM Q₂ Γ) (Nno : TM Q₃ Γ) (loopTo : Q₁)

theorem bl_not_halted_inl (q₁ : Q₁) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬(M.branchLoop Nok Nno loopTo).halted ⟨Sum.inl q₁, l, a, r⟩ := by
  rintro (h | h) <;> exact Sum.inl_ne_inr h

theorem bl_delta_inl {q₁ : Q₁} (hacc : q₁ ≠ M.accept) (hrej : q₁ ≠ M.reject) (a : Γ) :
    (M.branchLoop Nok Nno loopTo).δ (Sum.inl q₁) a =
      (Sum.inl (M.δ q₁ a).1, (M.δ q₁ a).2.1, (M.δ q₁ a).2.2) := by
  simp only [TM.branchLoop]
  rw [if_neg hacc, if_neg hrej]

theorem bl_delta_accept (a : Γ) :
    (M.branchLoop Nok Nno loopTo).δ (Sum.inl M.accept) a =
      (Sum.inr (Sum.inl Nok.start), a, Dir.stay) := by
  simp [TM.branchLoop]

theorem bl_delta_reject (hne : M.accept ≠ M.reject) (a : Γ) :
    (M.branchLoop Nok Nno loopTo).δ (Sum.inl M.reject) a =
      (Sum.inr (Sum.inr Nno.start), a, Dir.stay) := by
  simp [TM.branchLoop, hne.symm]

/-- `M` 没停时的单步：与 `M` 完全同步。 -/
theorem bl_step_inl {q₁ : Q₁} (hacc : q₁ ≠ M.accept) (hrej : q₁ ≠ M.reject)
    (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branchLoop Nok Nno loopTo).step ⟨Sum.inl q₁, l, a, r⟩ =
      ⟨Sum.inl (M.step ⟨q₁, l, a, r⟩).state, (M.step ⟨q₁, l, a, r⟩).left,
        (M.step ⟨q₁, l, a, r⟩).head, (M.step ⟨q₁, l, a, r⟩).right⟩ := by
  have hnh : ¬M.halted ⟨q₁, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  rw [TM.step, if_neg (bl_not_halted_inl M Nok Nno loopTo q₁ l a r), TM.step, if_neg hnh]
  rcases hδ : M.δ q₁ a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, TM.branchLoop, hacc, hrej, hδ]

/-- `M` 接受：交接给 `Nok.start`（同带子）。 -/
theorem bl_step_accept (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branchLoop Nok Nno loopTo).step ⟨Sum.inl M.accept, l, a, r⟩ =
      ⟨Sum.inr (Sum.inl Nok.start), l, a, r⟩ := by
  rw [TM.step, if_neg (bl_not_halted_inl M Nok Nno loopTo M.accept l a r),
    bl_delta_accept M Nok Nno loopTo a]
  simp [TM.move]

/-- `M` 拒绝：交给 `Nno.start`（同带子）。 -/
theorem bl_step_reject (hne : M.accept ≠ M.reject) (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branchLoop Nok Nno loopTo).step ⟨Sum.inl M.reject, l, a, r⟩ =
      ⟨Sum.inr (Sum.inr Nno.start), l, a, r⟩ := by
  rw [TM.step, if_neg (bl_not_halted_inl M Nok Nno loopTo M.reject l a r),
    bl_delta_reject M Nok Nno loopTo hne a]
  simp [TM.move]

/-- 整趟：`M` 没停的地方，`branchLoop` 逐字跟走。 -/
theorem bl_run_inl (c : Cfg Q₁ Γ) :
    ∀ (t : ℕ),
      (∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject) →
      (M.branchLoop Nok Nno loopTo).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩
  | 0, _ => rfl
  | t + 1, h => by
    have hprev : (M.branchLoop Nok Nno loopTo).run t
        ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩ :=
      bl_run_inl c t (fun i hi => h i (by omega))
    have ht := h t (by omega)
    rw [TM.run_succ (M := M.branchLoop Nok Nno loopTo) t, hprev,
      bl_step_inl M Nok Nno loopTo ht.1 ht.2]
    rw [TM.run_succ M t]

end BLPatch

/-! ## 3. 接口束 `LoopSpec` + 主定理

`LoopSpec` 把「这一趟到底能不能接上」写成**逐格显式**的字段，一点不含糊：

* `entry i`：第 `i` 次测试的入口格局（状态恒为 `HT.start`，带子 = 内层第 `i` 步之后的带子）；
* `test_cont`：内层没停时，测试机 `ht` 步**回到 `HT.reject`、带子一格不动**（这就是「继续边」的口径）；
* `step_run`：一步仿真机从 `STEP.start` 跑 `hs` 步、**带子推到 `entry (i+1)` 的带子**；
  这一格就是 `hlink` 的形状（真实链条上它缺一台「查表补格」机，见 NOTES）；
* `test_halt`：内层已停时，测试机 `ht` 步**回到 `HT.accept`、带子一格不动**。

`b` 是「内层跑 `b` 步就停机」的那个 `b`。 -/

structure LoopSpec (Qs Qh : Type) [DecidableEq Qs] [DecidableEq Qh] where
  /-- 一步仿真机 -/
  STEP : TM Qs ΓL
  /-- 停机测试机 -/
  HT : TM Qh ΓL
  /-- 每次测试的步数 -/
  ht : ℕ
  /-- 每步仿真的步数 -/
  hs : ℕ
  /-- 内层 `b` 步就停机 -/
  b : ℕ
  /-- 第 `i` 次测试的入口格局 -/
  entry : ℕ → Cfg Qh ΓL
  /-- 入口状态恒为 `HT.start`（`branchLoop` 的 `loopTo` 落点能对上） -/
  entry_start : ∀ i, (entry i).state = HT.start
  /-- 两台机空格一致（`branchLoop_run_no` 的前提） -/
  blank_eq : HT.blank = STEP.blank
  /-- 测试机两出口不同（`branch_step_reject` 的前提） -/
  acc_ne_rej : HT.accept ≠ HT.reject
  /-- 一步机的拒绝态不在起点上 -/
  step_start_ne_rej : STEP.start ≠ STEP.reject
  /-- 一步机的接受态不是拒绝态 -/
  step_acc_ne_rej : STEP.accept ≠ STEP.reject
  /-- **继续边**：没停时测试机回到自己的拒绝态、带子一格不动 -/
  test_cont : ∀ i, i < b →
    HT.run ht (entry i) = ⟨HT.reject, (entry i).left, (entry i).head, (entry i).right⟩
  /-- 继续那 `ht` 步里测试机不撞自己的两个出口 -/
  test_cont_safe : ∀ i, i < b → ∀ j, j < ht →
    (HT.run j (entry i)).state ≠ HT.accept ∧ (HT.run j (entry i)).state ≠ HT.reject
  /-- **一步仿真**：带子推到第 `i+1` 次测试的入口带子（`hlink` 形状） -/
  step_run : ∀ i, i < b →
    STEP.run hs ⟨STEP.start, (entry i).left, (entry i).head, (entry i).right⟩
      = ⟨STEP.accept, (entry (i + 1)).left, (entry (i + 1)).head, (entry (i + 1)).right⟩
  /-- 一步那 `hs` 步里仿真机不撞自己的两个出口 -/
  step_safe : ∀ i, i < b → ∀ j, j < hs →
    (STEP.run j ⟨STEP.start, (entry i).left, (entry i).head, (entry i).right⟩).state
        ≠ STEP.accept
      ∧ (STEP.run j ⟨STEP.start, (entry i).left, (entry i).head, (entry i).right⟩).state
        ≠ STEP.reject
  /-- **停机边**：内层已停时测试机回到自己的接受态、带子一格不动 -/
  test_halt : HT.run ht (entry b) = ⟨HT.accept, (entry b).left, (entry b).head, (entry b).right⟩
  /-- 停机那 `ht` 步里测试机不撞自己的两个出口 -/
  test_halt_safe : ∀ j, j < ht →
    (HT.run j (entry b)).state ≠ HT.accept ∧ (HT.run j (entry b)).state ≠ HT.reject

namespace LoopSpec

variable {Qs Qh : Type} [DecidableEq Qs] [DecidableEq Qh] (S : LoopSpec Qs Qh)

/-- 循环机本体。 -/
abbrev sim (S : LoopSpec Qs Qh) : TM (Qh ⊕ (Fin 1 ⊕ Qs)) ΓL := simLoopTM S.STEP S.HT

/-- **一圈**的步数：测试 `ht` + 交接 1 + 一步仿真 `hs` + 跳回 1。 -/
def unit (S : LoopSpec Qs Qh) : ℕ := S.ht + 1 + S.hs + 1

/-- **总步数闭式**：`b * unit + (ht + 1)` —— 就是 `b` 倍（最后一趟测试 + 出口那一步）。 -/
def cost (S : LoopSpec Qs Qh) : ℕ := S.b * S.unit + (S.ht + 1)

theorem unit_eq (S : LoopSpec Qs Qh) : S.unit = (S.ht + 1) + S.hs + 1 := rfl

theorem cost_eq (S : LoopSpec Qs Qh) :
    S.cost = S.b * (S.ht + 2 + S.hs) + (S.ht + 1) := by
  unfold cost unit; ring

/-! ### 3.1 一程（继续边） -/

/-- 测试段：`ht` 步后停在 `⟨Sum.inl HT.reject, 带子不动⟩`。 -/
theorem run_test (S : LoopSpec Qs Qh) (i : ℕ) (hi : i < S.b) :
    S.sim.run S.ht (up Qs (S.entry i)) =
      ⟨Sum.inl S.HT.reject, (S.entry i).left, (S.entry i).head, (S.entry i).right⟩ := by
  have h := bl_run_inl S.HT idTM S.STEP S.HT.start (S.entry i) S.ht
    (fun j hj => S.test_cont_safe i hi j hj)
  rw [S.test_cont i hi] at h
  simpa only [up, S.entry_start i] using h

/-- 交接那一步：`HT.reject` → `Sum.inr (Sum.inr STEP.start)`。 -/
theorem run_handoff (S : LoopSpec Qs Qh) (i : ℕ) (hi : i < S.b) :
    S.sim.run (S.ht + 1) (up Qs (S.entry i)) =
      ⟨Sum.inr (Sum.inr S.STEP.start), (S.entry i).left, (S.entry i).head, (S.entry i).right⟩ := by
  rw [TM.run_add, S.run_test i hi]
  show S.sim.step ⟨Sum.inl S.HT.reject, _, _, _⟩ = _
  rw [bl_step_reject S.HT idTM S.STEP S.HT.start S.acc_ne_rej]

/-- 仿真段：`hs` 步后停在 `⟨Sum.inr (Sum.inr STEP.accept), entry (i+1) 的带子⟩`。 -/
theorem run_step (S : LoopSpec Qs Qh) (i : ℕ) (hi : i < S.b) :
    S.sim.run (S.ht + 1 + S.hs) (up Qs (S.entry i)) =
      ⟨Sum.inr (Sum.inr S.STEP.accept), (S.entry (i + 1)).left, (S.entry (i + 1)).head,
        (S.entry (i + 1)).right⟩ := by
  rw [TM.run_add, S.run_handoff i hi]
  have h := TM.branchLoop_run_no S.HT idTM S.STEP S.HT.start S.blank_eq
    (S.entry i).left (S.entry i).head (S.entry i).right S.hs
    (fun j hj => S.step_safe i hi j hj)
  rw [h]
  show (⟨Sum.inr (Sum.inr (S.STEP.run S.hs ⟨S.STEP.start, _, _, _⟩).state), _, _, _⟩
    : Cfg (Qh ⊕ (Fin 1 ⊕ Qs)) ΓL) = _
  rw [S.step_run i hi]

/-- **整一圈（继续边）**：`unit` 步，从第 `i` 次测试入口回到第 `i+1` 次测试入口。 -/
theorem run_iter (S : LoopSpec Qs Qh) (i : ℕ) (hi : i < S.b) :
    S.sim.run S.unit (up Qs (S.entry i)) = up Qs (S.entry (i + 1)) := by
  rw [show S.unit = (S.ht + 1 + S.hs) + 1 from rfl, TM.run_add, S.run_step i hi]
  show S.sim.step ⟨Sum.inr (Sum.inr S.STEP.accept), _, _, _⟩ = _
  rw [TM.branchLoop_step_loop S.HT idTM S.STEP S.step_acc_ne_rej S.HT.start
    (S.entry (i + 1)).left (S.entry (i + 1)).head (S.entry (i + 1)).right]
  simp only [up, S.entry_start (i + 1)]

/-! ### 3.2 循环外壳：`k` 圈到第 `k` 次入口 -/

theorem run_rounds (S : LoopSpec Qs Qh) :
    ∀ k ≤ S.b, S.sim.run (k * S.unit) (up Qs (S.entry 0)) = up Qs (S.entry k)
  | 0, _ => by rw [Nat.zero_mul]; rfl  | k + 1, hk => by
    have hk' : k ≤ S.b := by omega
    have hkb : k < S.b := by omega
    rw [show (k + 1) * S.unit = k * S.unit + S.unit from by ring, TM.run_add,
      run_rounds S k hk', S.run_iter k hkb]

/-- **主定理**：内层 `b` 步停机 ⇒ 循环机跑 `cost` 步到出口，带子逐字 = 内层第 `b` 步之后的带子。 -/
theorem run (S : LoopSpec Qs Qh) :
    S.sim.run S.cost (up Qs (S.entry 0)) = exitCfg Qs (S.entry S.b) := by
  rw [show S.cost = S.b * S.unit + (S.ht + 1) from rfl, TM.run_add,
    S.run_rounds S.b (le_refl _)]
  -- 最后一趟测试 + 出口那一步
  have htest : S.sim.run S.ht (up Qs (S.entry S.b)) =
      ⟨Sum.inl S.HT.accept, (S.entry S.b).left, (S.entry S.b).head, (S.entry S.b).right⟩ := by
    have h := bl_run_inl S.HT idTM S.STEP S.HT.start (S.entry S.b) S.ht
      (fun j hj => S.test_halt_safe j hj)
    rw [S.test_halt] at h
    simpa only [up, S.entry_start S.b] using h
  rw [TM.run_add, htest]
  show S.sim.step ⟨Sum.inl S.HT.accept, _, _, _⟩ = _
  rw [bl_step_accept S.HT idTM S.STEP S.HT.start]
  rfl

/-! ### 3.3 全程不停机

`inl` 那一侧永远不是停机态（停机态都在 `inr` 半边）；`inr (inr q)` 是拒绝态当且仅当
`q = STEP.reject`。按「测试段 / 交接步 / 仿真段 / 跳回步」四段分别证，再拼成前缀。 -/

theorem inl_not_halted (S : LoopSpec Qs Qh) (q : Qh) (l : List ΓL) (a : ΓL) (r : List ΓL) :
    ¬ S.sim.halted ⟨Sum.inl q, l, a, r⟩ := by
  rintro (h | h) <;> exact Sum.inl_ne_inr h

/-- 测试段（一般 `i`，安全条件参数化）：`j < ht` 时不停机。 -/
theorem test_seg_noHalt (S : LoopSpec Qs Qh) (i : ℕ)
    (hsafe : ∀ k, k < S.ht → (S.HT.run k (S.entry i)).state ≠ S.HT.accept
      ∧ (S.HT.run k (S.entry i)).state ≠ S.HT.reject)
    (j : ℕ) (hj : j < S.ht) :
    ¬ S.sim.halted (S.sim.run j (up Qs (S.entry i))) := by
  have h := bl_run_inl S.HT idTM S.STEP S.HT.start (S.entry i) j
    (fun k hk => hsafe k (by omega))
  rw [h]
  exact S.inl_not_halted _ _ _ _

/-- 测试段结束那一格（状态 `Sum.inl HT.reject` 或 `Sum.inl HT.accept`）不停机。 -/
theorem test_end_noHalt (S : LoopSpec Qs Qh) (q : Qh) (l : List ΓL) (a : ΓL) (r : List ΓL) :
    ¬ S.sim.halted (⟨Sum.inl q, l, a, r⟩ : Cfg (Qh ⊕ (Fin 1 ⊕ Qs)) ΓL) :=
  S.inl_not_halted q l a r

/-- 交接之后那一格（`Sum.inr (Sum.inr STEP.start)`）不停机。 -/
theorem handoff_end_noHalt (S : LoopSpec Qs Qh) (l : List ΓL) (a : ΓL) (r : List ΓL) :
    ¬ S.sim.halted (⟨Sum.inr (Sum.inr S.STEP.start), l, a, r⟩
      : Cfg (Qh ⊕ (Fin 1 ⊕ Qs)) ΓL) := by
  rintro (h | h)
  · exact Sum.inr_ne_inl (Sum.inr.inj h)
  · exact S.step_start_ne_rej (Sum.inr.inj (Sum.inr.inj h))

/-- 仿真段：`ht + 1 + j`（`j < hs`）不停机。 -/
theorem step_seg_noHalt (S : LoopSpec Qs Qh) (i : ℕ) (hi : i < S.b)
    (j : ℕ) (hj : j < S.hs) :
    ¬ S.sim.halted (S.sim.run (S.ht + 1 + j) (up Qs (S.entry i))) := by
  rw [show S.ht + 1 + j = (S.ht + 1) + j from by ring, TM.run_add, S.run_handoff i hi]
  have h := TM.branchLoop_run_no S.HT idTM S.STEP S.HT.start S.blank_eq
    (S.entry i).left (S.entry i).head (S.entry i).right j
    (fun k hk => S.step_safe i hi k (by omega))
  rw [h]
  rintro (hacc | hrej)
  · exact Sum.inr_ne_inl (Sum.inr.inj hacc)
  · exact (S.step_safe i hi j hj).2 (Sum.inr.inj (Sum.inr.inj hrej))

/-- 仿真段结束那一格（`Sum.inr (Sum.inr STEP.accept)`）不停机。 -/
theorem step_end_noHalt (S : LoopSpec Qs Qh) (i : ℕ) (hi : i < S.b) :
    ¬ S.sim.halted (S.sim.run (S.ht + 1 + S.hs) (up Qs (S.entry i))) := by
  rw [S.run_step i hi]
  rintro (hacc | hrej)
  · exact Sum.inr_ne_inl (Sum.inr.inj hacc)
  · exact S.step_acc_ne_rej (Sum.inr.inj (Sum.inr.inj hrej))

/-- **一整圈（继续边）里不停机**：`j < unit`。 -/
theorem run_iter_noHalt (S : LoopSpec Qs Qh) (i : ℕ) (hi : i < S.b)
    (j : ℕ) (hj : j < S.unit) :
    ¬ S.sim.halted (S.sim.run j (up Qs (S.entry i))) := by
  have hju : j < S.ht + 1 + S.hs + 1 := hj
  rcases Nat.lt_or_ge j S.ht with h1 | h1
  · exact S.test_seg_noHalt i (S.test_cont_safe i hi) j h1
  rcases Nat.lt_or_ge j (S.ht + 1) with h2 | h2
  · have hje : j = S.ht := by omega
    rw [hje, S.run_test i hi]
    exact S.test_end_noHalt S.HT.reject _ _ _
  rcases Nat.lt_or_ge j (S.ht + 1 + S.hs) with h3 | h3
  · have hje : j = S.ht + 1 + (j - (S.ht + 1)) := by omega
    rw [hje]
    exact S.step_seg_noHalt i hi (j - (S.ht + 1)) (by omega)
  · have hje : j = S.ht + 1 + S.hs := by omega
    rw [hje]
    exact S.step_end_noHalt i hi

/-- **前 `k` 圈不停机**：`j < k * unit`。 -/
theorem noHalt_prefix (S : LoopSpec Qs Qh) :
    ∀ k ≤ S.b, ∀ j < k * S.unit,
      ¬ S.sim.halted (S.sim.run j (up Qs (S.entry 0)))
  | 0, _, j, hj => by
    rw [Nat.zero_mul] at hj
    exact absurd hj (Nat.not_lt_zero j)
  | k + 1, hk, j, hj => by
    have hk' : k ≤ S.b := by omega
    have hkb : k < S.b := by omega
    rcases Nat.lt_or_ge j (k * S.unit) with h | h
    · exact noHalt_prefix S k hk' j h
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
      have hru : r < S.unit := by
        rw [hr, show (k + 1) * S.unit = k * S.unit + S.unit from by ring] at hj
        omega
      rw [hr, TM.run_add, S.run_rounds k hk']
      exact S.run_iter_noHalt k hkb r hru

/-- **`noHalt` 主定理**：整趟 `cost` 步里（`j < cost`）一个停机态都不撞。
最后一个 `+1` 就是出口那一步，所以「中途」不含出口本身。 -/
theorem noHalt (S : LoopSpec Qs Qh) (j : ℕ) (hj : j < S.cost) :
    ¬ S.sim.halted (S.sim.run j (up Qs (S.entry 0))) := by
  have hjc : j < S.b * S.unit + (S.ht + 1) := hj
  rcases Nat.lt_or_ge j (S.b * S.unit) with h | h
  · exact S.noHalt_prefix S.b (le_refl _) j h
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    have hru : r < S.ht + 1 := by omega
    rw [hr, TM.run_add, S.run_rounds S.b (le_refl _)]
    rcases Nat.lt_or_ge r S.ht with h1 | h1
    · exact S.test_seg_noHalt S.b S.test_halt_safe r h1
    · have hre : r = S.ht := by omega
      rw [hre]
      have h := bl_run_inl S.HT idTM S.STEP S.HT.start (S.entry S.b) S.ht
        (fun k hk => S.test_halt_safe k hk)
      rw [S.test_halt] at h
      rw [h]
      exact S.test_end_noHalt S.HT.accept _ _ _

end LoopSpec

/-! ## 4. 具体小实例：`b = 2` 真跑

内层机就用仓库里最简的那种：带子是 `o o x`，头往右走两格就到 `x`（= 停机）。
测试机 / 一步机各 1 步，所以一圈 = `1 + 1 + 1 + 1 = 4` 步，`b = 2` 圈，
总步数 `2 * 4 + 2 = 10`。下面 `decide` 真跑完整 10 步逐格核对。 -/

namespace Toy

/-- 内层状态编码用的三值状态集（`0` = 干活 / `1` = 接受 / `2` = 拒绝）。 -/
abbrev Q3 : Type := Fin 3

/-- 停机测试机：只看头一格——`x` → 接受（内层已停），别的 → 拒绝（没停）。1 步。 -/
def HT : TM Q3 ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => z
  δ := fun _ g => if g = x then (1, g, Dir.stay) else (2, g, Dir.stay)

/-- 一步仿真机（内层「往右走一格」）：`o` → 写 `o` 右移；`x` → 原地接受。1 步。 -/
def STEP : TM Q3 ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => z
  δ := fun _ g => if g = x then (1, g, Dir.stay) else (1, g, Dir.right)

/-- 内层第 `i` 步之后的带子：`i = 0, 1` 头在 `o` 上，`i = 2` 头在 `x` 上（停机）。 -/
def entry : ℕ → Cfg Q3 ΓL
  | 0 => ⟨0, [], o, [o, x]⟩
  | 1 => ⟨0, [o], o, [x]⟩
  | _ => ⟨0, [o, o], x, []⟩

/-- 接口束实例：所有字段都真证（每格 `decide` 或 `rfl`）。 -/
def spec : LoopSpec Q3 Q3 where
  STEP := STEP
  HT := HT
  ht := 1
  hs := 1
  b := 2
  entry := entry
  entry_start := by
    intro i
    match i with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  blank_eq := rfl
  acc_ne_rej := by decide
  step_start_ne_rej := by decide
  step_acc_ne_rej := by decide
  test_cont := by
    intro i hi
    interval_cases i <;> decide
  test_cont_safe := by
    intro i hi j hj
    interval_cases i <;> interval_cases j <;> decide
  step_run := by
    intro i hi
    interval_cases i <;> decide
  step_safe := by
    intro i hi j hj
    interval_cases i <;> interval_cases j <;> decide
  test_halt := by decide
  test_halt_safe := by
    intro j hj
    interval_cases j <;> decide

/-- 一圈 4 步。 -/
example : spec.unit = 4 := by decide

/-- 总步数 `2 * 4 + 2 = 10`。 -/
example : spec.cost = 10 := by decide

/-- **主定理落在这个实例上**（零假设，`spec` 已把接口交清）。 -/
example : spec.sim.run spec.cost (up Q3 (spec.entry 0)) = exitCfg Q3 (spec.entry spec.b) :=
  LoopSpec.run spec

/-- **真跑 10 步逐格核对**：入口 `⟦ o ⟧ o x`（测试机起步）→ 出口 `⟦ x ⟧`（接受态，头在 `x`）。 -/
example : spec.sim.run 10 ⟨Sum.inl 0, [], o, [o, x]⟩
    = ⟨Sum.inr (Sum.inl 0), [o, o], x, []⟩ := by decide

end Toy

end SimLoop
end PvsNP

#print axioms PvsNP.SimLoop.bl_step_inl
#print axioms PvsNP.SimLoop.LoopSpec.run
#print axioms PvsNP.SimLoop.LoopSpec.noHalt
#print axioms PvsNP.SimLoop.Toy.spec

