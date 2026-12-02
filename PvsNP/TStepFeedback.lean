/-
# L7db · 带面回灌：入口从**出口带面**直接构造（不经过 `(v,s')` 闭式重建）

卡：`CARD_L7db_带面回灌.md`。只新增本文件，不改 `TStepProgress.lean` / `TStepReal.lean`。

`153bfaa` 确诊：d=0 / d=2 出口带面**逐字等于**入口带面（49/75 步一字不改），
入口却按 `(v,s')` 闭式重建 ⇒ 带面从不喂回入口，这两条腿在带面上没有反馈通道。

本文件把入口改成**从带面读出来**：

1. `bsVals` / `readV` / `readS'` / `dirOfTape`：纯带面读者（数据格值、第二数据格值、
   `hd` 相对位置判方向），不碰任何视图字段；
2. `entryFromTape`：由出口带面拼出下一轮 `EntryPoint`，`v` 的推进量取自**带面上
   `hd` 的相对位移**（`hdIdx - 1`），方向取自 `hd` 的相对位置；
3. `step2Feed`：跑一腿 → 取出口带面 → `entryFromTape` 建下一轮入口；
4. 与 `step2Real`（闭式重建）逐腿对比。

## 结论（诚实边界，第 3/4 条）

* **第 4 条成立**：`entryFromTape` 能逐字还原入口参数：
  d=0 `↦ ⟨0,v,s'⟩`（与入口等价，往返恒等），d=1 `↦ ⟨1,v+2,s'⟩`（取到真实前移量 +2），
  d=2 `↦ ⟨0,v,s'⟩`。**并且 d=0 的带面回灌与闭式重建逐字同结果**
  （`feed_eq_real_zero`）——这说明在 d=0 上「从带面读」不产生任何新信息，即
  **带面回灌在这条腿上与原入口完全等价**，这是定理级结论，不是测不出来。
* 第 3 条**不成立**，原因被本文件钉死：`exitTape 0 v s' = exitTape 2 v s'`
  对**所有** `v s'` 逐字成立（`exitTape_zero_eq_two`）⇒ 任何只读带面的函数都无法
  区分 d=0 与 d=2（`entryFromTape_cannot_separate`），更不可能从带面读出这两条腿的
  「进度」。d=2 回灌后方向会被读成 0（`step2Feed_two_dir_loss`）——这是带面碰撞的
  后果（信息丢失），不是进度。
* d=1 唯一带面真动：`hd` 相对位置 1 → 3，回灌 `v ↦ v + 2`
  （`TStepFeed_one_v`，n 轮 `v + 2n`），与 `TStepReal_one_v` 逐字一致
  （`feed_eq_real_one`）。
-/
import PvsNP.TStepProgress

namespace PvsNP

open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepV2Shift (exitTail)
open PvsNP.StepV2ShiftL (exitTailL)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

/-! ## 1. 带面读者（纯 `List G`，不碰视图） -/

/-- 带面上所有 `b` 格的值，按出现顺序收集（跳过 `start/hd/sep/endCfg/endSt`）。 -/
def bsVals : List G → List ℕ
  | [] => []
  | some (V3Sym.b v) :: xs => v :: bsVals xs
  | _ :: xs => bsVals xs

/-- 第一个数据格的值（= 入口参数 `v` 的带面来源）。 -/
def readV (t : List G) : ℕ := (bsVals t).head?.getD 0

/-- 第二个数据格的值（= 入口参数 `s'` 的带面来源）。 -/
def readS' (t : List G) : ℕ := ((bsVals t).drop 1).head?.getD 0

/-- 方向只能由 `hd` 的相对位置判：`hd` 在第 3 格 ⇒ d=1，否则（第 1 格）⇒ d=0。 -/
def dirOfTape (t : List G) : Fin 3 := if hdIdx t = 3 then 1 else 0

/-- **入口从出口带面构造**：方向 + 第一数据格 + （第一数据格值 + `hd` 相对位移）。
`hd` 的位移就是这一步读头真实走过的格数（不用 `(v,s')` 参数预测）。 -/
def entryFromTape (t : List G) : EntryPoint :=
  ⟨dirOfTape t, readV t + (hdIdx t - 1), readS' t⟩

/-! ## 2. 三条腿出口带面的读数（逐字算，不靠 `decide` 枚举） -/

theorem bsVals_exit_zero (v s' : ℕ) : bsVals (exitTape 0 v s') = [v, s'] := by
  simp [exitTape_zero_form, exitTail, ShiftRightV3TM.emb, bsVals]

theorem bsVals_exit_one (v s' : ℕ) : bsVals (exitTape 1 v s') = [v, s'] := by
  simp [exitTape_one_form, exitTail, ShiftRightV3TM.emb, bsVals]

theorem bsVals_exit_two (v s' : ℕ) : bsVals (exitTape 2 v s') = [v, s'] := by
  simp [exitTape_two_form, exitTailL, ShiftLeftV3TM.emb, bsVals]

theorem readV_exit_zero (v s' : ℕ) : readV (exitTape 0 v s') = v := by
  simp [readV, bsVals_exit_zero]

theorem readV_exit_one (v s' : ℕ) : readV (exitTape 1 v s') = v := by
  simp [readV, bsVals_exit_one]

theorem readV_exit_two (v s' : ℕ) : readV (exitTape 2 v s') = v := by
  simp [readV, bsVals_exit_two]

theorem readS'_exit_zero (v s' : ℕ) : readS' (exitTape 0 v s') = s' := by
  simp [readS', bsVals_exit_zero]

theorem readS'_exit_one (v s' : ℕ) : readS' (exitTape 1 v s') = s' := by
  simp [readS', bsVals_exit_one]

theorem readS'_exit_two (v s' : ℕ) : readS' (exitTape 2 v s') = s' := by
  simp [readS', bsVals_exit_two]

/-! ## 3. `entryFromTape` 在三条腿出口带面上的结果 -/

/-- d=0：回灌给出**原入口本身**（`hd` 索引 1，位移 0）。 -/
theorem entryFromTape_exit_zero (v s' : ℕ) :
    entryFromTape (exitTape 0 v s') = ⟨0, v, s'⟩ := by
  simp [entryFromTape, dirOfTape, hdIdx_exit_zero, readV_exit_zero, readS'_exit_zero]

/-- d=1：回灌给出 `v + 2`（`hd` 索引 1 → 3 的真实位移），方向仍 1。 -/
theorem entryFromTape_exit_one (v s' : ℕ) :
    entryFromTape (exitTape 1 v s') = ⟨1, v + 2, s'⟩ := by
  simp [entryFromTape, dirOfTape, hdIdx_exit_one, readV_exit_one, readS'_exit_one]

/-- d=2：回灌给出 `⟨0,v,s'⟩` —— 方向被读成 0（见第 5 节碰撞定理）。 -/
theorem entryFromTape_exit_two (v s' : ℕ) :
    entryFromTape (exitTape 2 v s') = ⟨0, v, s'⟩ := by
  simp [entryFromTape, dirOfTape, hdIdx_exit_two, readV_exit_two, readS'_exit_two]

/-! ## 4. `step2Feed`：跑一腿 → 用出口带面建下一轮入口 -/

/-- 带面回灌的一轮：视图取出口真带面，入口参数**全部由 `entryFromTape` 给出**。 -/
def step2Feed (w : ExitViewFull) : ExitViewFull :=
  let p := recover w
  let t := exitTape p.dir p.v p.s'
  let q := entryFromTape t
  { dir := q.dir
    view := exitViewReal p.dir p.v p.s'
    entryShape := entryShapeOf q.dir q.v q.s' }

theorem step2Feed_view_tape (w : ExitViewFull) :
    (step2Feed w).view.tape = exitTape (recover w).dir (recover w).v (recover w).s' := rfl

/-- d=0 通用：`recover = ⟨0,V,S⟩` 的任何视图，回灌一轮后仍是 `⟨0,V,S⟩`。 -/
theorem step2Feed_recover_zero (w : ExitViewFull) {V S : ℕ}
    (h : recover w = ⟨0, V, S⟩) : recover (step2Feed w) = ⟨0, V, S⟩ := by
  have hd : w.dir = 0 := congrArg EntryPoint.dir h
  have hv : w.entryShape.v = V := congrArg EntryPoint.v h
  have hs : w.entryShape.s' = S := congrArg EntryPoint.s' h
  simp [step2Feed, recover, hd, hv, hs, entryShapeOf, entryFromTape_exit_zero]

/-- d=0：回灌一轮**原封不动**（入口参数 = 原入口）。 -/
theorem step2Feed_zero_recover (v s' : ℕ) :
    recover (step2Feed (viewFull 0 v s')) = ⟨0, v, s'⟩ := by
  exact step2Feed_recover_zero _ rfl

/-- d=1：回灌一轮 `v ↦ v + 2`。 -/
theorem step2Feed_one_recover (v s' : ℕ) :
    recover (step2Feed (viewFull 1 v s')) = ⟨1, v + 2, s'⟩ := by
  simp [step2Feed, recover, viewFull, entryShapeOf, entryFromTape_exit_one]

/-- d=2：回灌一轮后方向变成 0（带面碰撞导致的误读）。 -/
theorem step2Feed_two_recover (v s' : ℕ) :
    recover (step2Feed (viewFull 2 v s')) = ⟨0, v, s'⟩ := by
  simp [step2Feed, recover, viewFull, entryShapeOf, entryFromTape_exit_two]

/-- **d=2 的方向在回灌里丢了**：读回来的 `dir ≠ 2`。 -/
theorem step2Feed_two_dir_loss (v s' : ℕ) :
    (recover (step2Feed (viewFull 2 v s'))).dir ≠ 2 := by
  rw [step2Feed_two_recover]
  show (0 : Fin 3) ≠ 2
  decide

/-- **d=0 的带面回灌与闭式重建同结果**（本卡第 4 条的定理级结论）。 -/
theorem feed_eq_real_zero (v s' : ℕ) :
    recover (step2Feed (viewFull 0 v s')) = recover (step2Real (viewFull 0 v s')) := by
  rw [step2Feed_zero_recover]
  simp [step2Real, recover, viewFull, entryShapeOf, exitHeadPos_zero]

/-- **d=1 的带面回灌与闭式重建同结果**（都拿到 +2，来源不同：位移 vs 左带长）。 -/
theorem feed_eq_real_one (v s' : ℕ) :
    recover (step2Feed (viewFull 1 v s')) = recover (step2Real (viewFull 1 v s')) := by
  rw [step2Feed_one_recover]
  simp [step2Real, recover, viewFull, entryShapeOf, exitHeadPos_one]

/-! ## 5. 带面碰撞：d=0 与 d=2 出口带面**对所有** `v s'` 逐字相同 -/

/-- **硬结论**：两条腿的出口带面逐字相等（不是 `v,s'<2` 的枚举巧合）。 -/
theorem exitTape_zero_eq_two (v s' : ℕ) : exitTape 0 v s' = exitTape 2 v s' := by
  simp [exitTape_zero_form, exitTape_two_form, exitTail, exitTailL]

/-- 任何**只读带面**的入口构造都分不开 d=0 / d=2。 -/
theorem entryFromTape_cannot_separate (v s' : ℕ) :
    entryFromTape (exitTape 0 v s') = entryFromTape (exitTape 2 v s') := by
  rw [exitTape_zero_eq_two]

/-- 因此 `entryFromTape (exitTape 2 …)` 的方向必然不是 2。 -/
theorem entryFromTape_exit_two_dir_ne (v s' : ℕ) :
    (entryFromTape (exitTape 2 v s')).dir ≠ 2 := by
  rw [entryFromTape_exit_two]
  show (0 : Fin 3) ≠ 2
  decide

/-! ## 6. 迭代：n 轮带面回灌 -/

def TStepFeed : ℕ → ExitViewFull → ExitViewFull
  | 0, w => w
  | n + 1, w => TStepFeed n (step2Feed w)

theorem TStepFeed_zero (w : ExitViewFull) : TStepFeed 0 w = w := rfl

theorem TStepFeed_succ (n : ℕ) (w : ExitViewFull) :
    TStepFeed (n + 1) w = TStepFeed n (step2Feed w) := rfl

theorem TStepFeed_succ' (n : ℕ) (w : ExitViewFull) :
    TStepFeed (n + 1) w = step2Feed (TStepFeed n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    show TStepFeed (n + 1) (step2Feed w) = step2Feed (TStepFeed (n + 1) w)
    rw [ih (w := step2Feed w)]
    rfl

/-- d=0 通用：`recover = ⟨0,V,S⟩` 上跑 n 轮仍 `⟨0,V,S⟩`（带面回灌不产生进度）。 -/
theorem TStepFeed_recover_zero (n : ℕ) (w : ExitViewFull) {V S : ℕ}
    (h : recover w = ⟨0, V, S⟩) : recover (TStepFeed n w) = ⟨0, V, S⟩ := by
  induction n generalizing V S w with
  | zero => simpa [TStepFeed] using h
  | succ n ih =>
    show recover (TStepFeed n (step2Feed w)) = ⟨0, V, S⟩
    exact ih (step2Feed w) (step2Feed_recover_zero w h)

theorem TStepFeed_zero_recover (n : ℕ) (v s' : ℕ) :
    recover (TStepFeed n (viewFull 0 v s')) = ⟨0, v, s'⟩ :=
  TStepFeed_recover_zero n _ rfl

/-- d=1：n 轮后 `v ↦ v + 2n`（带面位移是真计数）。 -/
theorem TStepFeed_recover_one (n : ℕ) (w : ExitViewFull) {V S : ℕ}
    (h : recover w = ⟨1, V, S⟩) :
    recover (TStepFeed n w) = ⟨1, V + 2 * n, S⟩ := by
  induction n generalizing V S w with
  | zero => simpa [TStepFeed] using h
  | succ n ih =>
    show recover (TStepFeed n (step2Feed w)) = ⟨1, V + 2 * (n + 1), S⟩
    have hd : w.dir = 1 := congrArg EntryPoint.dir h
    have hv : w.entryShape.v = V := congrArg EntryPoint.v h
    have hs : w.entryShape.s' = S := congrArg EntryPoint.s' h
    have h1 : recover (step2Feed w) = ⟨1, V + 2, S⟩ := by
      simp [step2Feed, recover, hd, hv, hs, entryShapeOf, entryFromTape_exit_one]
    have h2 := ih (w := step2Feed w) h1
    rw [h2]
    have : V + 2 + 2 * n = V + 2 * (n + 1) := by omega
    rw [this]

theorem TStepFeed_one_v (n v s' : ℕ) :
    (recover (TStepFeed n (viewFull 1 v s'))).v = v + 2 * n := by
  have h := TStepFeed_recover_one n (viewFull 1 v s') (V := v) (S := s') rfl
  rw [h]

/-- d=1：一轮就与原视图可区分（`v+2 ≠ v`）。 -/
theorem TStepFeed_one_ne (v s' : ℕ) :
    TStepFeed 1 (viewFull 1 v s') ≠ viewFull 1 v s' := by
  intro h
  have hv : (recover (TStepFeed 1 (viewFull 1 v s'))).v
      = (recover (viewFull 1 v s')).v := congrArg (fun w => (recover w).v) h
  have h1 : (recover (TStepFeed 1 (viewFull 1 v s'))).v = v + 2 * 1 :=
    TStepFeed_one_v 1 v s'
  have h2 : (recover (viewFull 1 v s')).v = v := rfl
  rw [h1, h2] at hv
  omega

/-- d=2：n+1 轮后入口参数 = `⟨0,v,s'⟩`（首轮回灌把方向误读成 0，之后按 d=0 不动）。 -/
theorem TStepFeed_two_recover (n : ℕ) (v s' : ℕ) :
    recover (TStepFeed (n + 1) (viewFull 2 v s')) = ⟨0, v, s'⟩ := by
  rw [TStepFeed_succ]
  exact TStepFeed_recover_zero n _ (step2Feed_two_recover v s')

/-- d=2：一轮后方向已变 0，永不回来（带面碰撞的后果，不是进度）。 -/
theorem TStepFeed_two_dir_stuck (n : ℕ) (v s' : ℕ) :
    (recover (TStepFeed (n + 1) (viewFull 2 v s'))).dir = 0 := by
  rw [TStepFeed_two_recover n v s']

/-! ## 7. `decide` 小测 -/

example : bsVals (exitTape 1 1 1) = [1, 1] := by decide

example : entryFromTape (exitTape 0 1 0) = ⟨0, 1, 0⟩ := entryFromTape_exit_zero 1 0

example : entryFromTape (exitTape 1 1 1) = ⟨1, 3, 1⟩ := entryFromTape_exit_one 1 1

example : entryFromTape (exitTape 2 1 1) = ⟨0, 1, 1⟩ := entryFromTape_exit_two 1 1

example : (recover (TStepFeed 4 (viewFull 1 1 1))).v = 1 + 2 * 4 :=
  TStepFeed_one_v 4 1 1

/-! ## 8. 公理表 -/

#print axioms bsVals_exit_zero
#print axioms bsVals_exit_one
#print axioms bsVals_exit_two
#print axioms entryFromTape_exit_zero
#print axioms entryFromTape_exit_one
#print axioms entryFromTape_exit_two
#print axioms step2Feed_zero_recover
#print axioms step2Feed_one_recover
#print axioms step2Feed_two_recover
#print axioms step2Feed_two_dir_loss
#print axioms feed_eq_real_zero
#print axioms feed_eq_real_one
#print axioms exitTape_zero_eq_two
#print axioms entryFromTape_cannot_separate
#print axioms step2Feed_recover_zero
#print axioms TStepFeed_zero_recover
#print axioms TStepFeed_recover_zero
#print axioms TStepFeed_two_recover
#print axioms TStepFeed_recover_one
#print axioms TStepFeed_one_v
#print axioms TStepFeed_one_ne
#print axioms TStepFeed_two_dir_stuck

end PvsNP
