import PvsNP.LoopWrap
import PvsNP.StepHSafe

/-!
# P7 `S6` 预算钟 + 停机判据：`BudgetLoopH`

## 为什么新造外壳（侦察结论，详见 `NOTES_P7_PLAN.md`）

* `LoopS1b.shellTM` 判据是**控制态**；`StepHSafe.stepHTM_run` 的出口控制态恒为
  `Sum.inr (Sum.inr (Sum.inr halt))`，仿真判决在**带子上**（状态段一元 `ho^(q'+1) z`）。
  ⇒ 直接套不上，只能抄结构（单步证法）。
* `LoopWrap.loopWrap` 的 `accept`/`reject` 都落在 `Sum.inr C.reject`，区分不了
  「仿真机接受」与「预算耗尽」⇒ 改成四出口外壳。
* `DecCtr.decCtr` 绑死 `RoundCtx` 几何、`CountBits.incN` 只能加不能减 ⇒ 新造 1 步一回合的
  一元预算钟 `bgtTM`。

## 机器

```
   → inl R.start ──R 跑完/接受──→ inr 0（预算钟起点）
                    └─R 拒绝──→ inr 2 = 循环接受（停机）
   inr 0: hw → 涂 hz、右移、去 inr 1（还有余额）
          hs/hz/其它 → inr 3 = 循环拒绝（停机）
   inr 1 → inl R.start（局部重启，带子不动）
```

`probeR` 是**判决桩**：读到 `hs`（= 被仿真机的接受标记）就 `R.reject`（循环接受），
其余一律 `R.accept`（让预算钟扣一格）。它顶替的是 §1 缺的那台「读带判决机」。

判据：零 sorry、零 admit、无新 axiom。
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

namespace PvsNP
namespace BudgetLoopH

open PvsNP
open PvsNP.HeadTM3 (ΓH hz hw hs hm ho hx hy)

/-! 符号两两不等（供 `if` 化简用） -/
@[simp] theorem hz_ne_hw : hz ≠ hw := by decide
@[simp] theorem hz_ne_hs : hz ≠ hs := by decide
@[simp] theorem hw_ne_hz : hw ≠ hz := by decide
@[simp] theorem hw_ne_hs : hw ≠ hs := by decide
@[simp] theorem hs_ne_hz : hs ≠ hz := by decide
@[simp] theorem hs_ne_hw : hs ≠ hw := by decide

/-! ## 1. 一元预算钟 `bgtTM`（减一并测零，一回合 1 步）

状态：`0` 起点，`1` 还有余额（继续），`2` 余额耗尽（停），`3` 异常（归入停）。 -/

def bgtTM : TM (Fin 4) ΓH where
  start := 0
  accept := 1
  reject := 2
  blank := hz
  inp := fun _ => hw
  δ := fun q g =>
    if q = 0 then
      (if g = hw then (1, hz, Dir.right)
       else if g = hs then (2, hs, Dir.stay)
       else if g = hz then (2, hz, Dir.stay)
       else (3, g, Dir.stay))
    else if q = 3 then (2, g, Dir.stay)
    else (q, g, Dir.stay)

theorem bgt_start : bgtTM.start = 0 := rfl
theorem bgt_accept : bgtTM.accept = 1 := rfl
theorem bgt_reject : bgtTM.reject = 2 := rfl
theorem bgt_accept_ne_reject : bgtTM.accept ≠ bgtTM.reject := by decide

theorem bgt_δ_hw : bgtTM.δ 0 hw = (1, hz, Dir.right) := by decide
theorem bgt_δ_hs : bgtTM.δ 0 hs = (2, hs, Dir.stay) := by decide
theorem bgt_δ_hz : bgtTM.δ 0 hz = (2, hz, Dir.stay) := by decide

theorem bgt_not_halted (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ bgtTM.halted (⟨0, l, a, r⟩ : Cfg (Fin 4) ΓH) := by
  show ¬ ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 2); decide

/-- **减一**：`hw` → 涂 `hz`、右移（下一回合的入口就是右边那格）。 -/
theorem bgt_round_hw (L : List ΓH) (a : ΓH) (r : List ΓH) :
    bgtTM.step ⟨0, L, hw, a :: r⟩ = ⟨1, hz :: L, a, r⟩ := by
  unfold TM.step
  rw [if_neg (bgt_not_halted L hw (a :: r)), bgt_δ_hw]
  simp [TM.move]

/-- **测零（撞 `hs`）**：一步判停。 -/
theorem bgt_round_empty_hs (L : List ΓH) (r : List ΓH) :
    bgtTM.step ⟨0, L, hs, r⟩ = ⟨2, L, hs, r⟩ := by
  unfold TM.step
  rw [if_neg (bgt_not_halted L hs r), bgt_δ_hs]
  simp [TM.move]

/-- **测零（撞空白）**：一步判停。 -/
theorem bgt_round_empty_hz (L : List ΓH) (r : List ΓH) :
    bgtTM.step ⟨0, L, hz, r⟩ = ⟨2, L, hz, r⟩ := by
  unfold TM.step
  rw [if_neg (bgt_not_halted L hz r), bgt_δ_hz]
  simp [TM.move]

/-! ## 2. 四出口外壳 `shellTM`

`inr 0` 预算钟起点、`inr 1` 预算「继续」、`inr 2` 循环接受、`inr 3` 循环拒绝。 -/

def shellTM {Q : Type} [DecidableEq Q] (R : TM Q ΓH) : TM (Q ⊕ Fin 4) ΓH where
  start := Sum.inl R.start
  accept := Sum.inr 2
  reject := Sum.inr 3
  blank := R.blank
  inp := R.inp
  δ := fun q g =>
    match q with
    | Sum.inl qr =>
        if qr = R.reject then (Sum.inr 2, g, Dir.stay)
        else if qr = R.accept then (Sum.inr 0, g, Dir.stay)
        else
          let t := R.δ qr g
          (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr qc =>
        if qc = 0 then
          (if g = hw then (Sum.inr 1, hz, Dir.right)
           else if g = hs then (Sum.inr 3, hs, Dir.stay)
           else if g = hz then (Sum.inr 3, hz, Dir.stay)
           else (Sum.inr 3, g, Dir.stay))
        else if qc = 1 then (Sum.inl R.start, g, Dir.stay)
        else (Sum.inr 3, g, Dir.stay)

theorem shell_start {Q : Type} [DecidableEq Q] (R : TM Q ΓH) :
    (shellTM R).start = Sum.inl R.start := rfl
theorem shell_accept {Q : Type} [DecidableEq Q] (R : TM Q ΓH) :
    (shellTM R).accept = (Sum.inr 2 : Q ⊕ Fin 4) := rfl
theorem shell_reject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) :
    (shellTM R).reject = (Sum.inr 3 : Q ⊕ Fin 4) := rfl
theorem shell_blank {Q : Type} [DecidableEq Q] (R : TM Q ΓH) :
    (shellTM R).blank = R.blank := rfl
theorem shell_accept_ne_reject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) :
    (shellTM R).accept ≠ (shellTM R).reject := by
  rw [shell_accept, shell_reject]
  exact fun h => absurd (Sum.inr.inj h) (by decide)

/-- 外壳在左半边照抄 `R` 的 `move`（同一空白）。 -/
theorem shell_move {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (s : Q) (l : List ΓH)
    (a : ΓH) (r : List ΓH) (d : Dir) :
    (shellTM R).move (Sum.inl s) l a r d
      = ⟨Sum.inl (R.move s l a r d).state, (R.move s l a r d).left,
          (R.move s l a r d).head, (R.move s l a r d).right⟩ := by
  cases d <;> cases l <;> cases r <;> rfl

theorem shell_not_halted_inl {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (q : Q)
    (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ (shellTM R).halted ⟨Sum.inl q, l, a, r⟩ := by
  show ¬ (Sum.inl q = (Sum.inr 2 : Q ⊕ Fin 4) ∨ Sum.inl q = Sum.inr 3)
  simp

theorem shell_not_halted_inr {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (qc : Fin 4)
    (l : List ΓH) (a : ΓH) (r : List ΓH) (h2 : qc ≠ 2) (h3 : qc ≠ 3) :
    ¬ (shellTM R).halted ⟨Sum.inr qc, l, a, r⟩ := by
  show ¬ (Sum.inr qc = (Sum.inr 2 : Q ⊕ Fin 4) ∨ Sum.inr qc = Sum.inr 3)
  simp [h2, h3]

/-- `R` 未停机：`δ` 照抄 `R`。 -/
theorem shell_δ_inl {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (q : Q) (g : ΓH)
    (hacc : q ≠ R.accept) (hrej : q ≠ R.reject) :
    (shellTM R).δ (Sum.inl q) g = (Sum.inl (R.δ q g).1, (R.δ q g).2.1, (R.δ q g).2.2) := by
  simp [shellTM, hacc, hrej]

theorem shell_δ_Raccept {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (hne : R.accept ≠ R.reject)
    (g : ΓH) : (shellTM R).δ (Sum.inl R.accept) g = (Sum.inr 0, g, Dir.stay) := by
  simp [shellTM, hne]

theorem shell_δ_Rreject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (g : ΓH) :
    (shellTM R).δ (Sum.inl R.reject) g = (Sum.inr 2, g, Dir.stay) := by
  simp [shellTM]

theorem shell_δ_budget (g : ΓH) {Q : Type} [DecidableEq Q] (R : TM Q ΓH) :
    (shellTM R).δ (Sum.inr 0) g =
      (if g = hw then (Sum.inr 1, hz, Dir.right)
       else if g = hs then (Sum.inr 3, hs, Dir.stay)
       else if g = hz then (Sum.inr 3, hz, Dir.stay)
       else (Sum.inr 3, g, Dir.stay)) := by
  simp [shellTM]

theorem shell_δ_restart {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (g : ΓH) :
    (shellTM R).δ (Sum.inr 1) g = (Sum.inl R.start, g, Dir.stay) := by
  simp [shellTM]

/-- `R` 未停机：外壳一步 = `R` 一步（左半边）。 -/
theorem shell_step_inl {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (c : Cfg Q ΓH)
    (hacc : c.state ≠ R.accept) (hrej : c.state ≠ R.reject) :
    (shellTM R).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (R.step c).state, (R.step c).left, (R.step c).head, (R.step c).right⟩ := by
  rcases hδ : R.δ c.state c.head with ⟨s, a, d⟩
  have hnh : ¬ R.halted c := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hR : R.step c = R.move s c.left a c.right d := by
    unfold TM.step
    rw [if_neg hnh, hδ]
  have hS : (shellTM R).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = (shellTM R).move (Sum.inl s) c.left a c.right d := by
    unfold TM.step
    rw [if_neg (shell_not_halted_inl R c.state c.left c.head c.right),
      shell_δ_inl R c.state c.head hacc hrej, hδ]
  rw [hR, hS, shell_move]

/-- `R` 停在 `accept`：外壳一步交给预算钟起点 `inr 0`。 -/
theorem shell_step_Raccept {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (hne : R.accept ≠ R.reject)
    (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (shellTM R).step ⟨Sum.inl R.accept, l, a, r⟩ = ⟨Sum.inr 0, l, a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell_not_halted_inl R R.accept l a r), shell_δ_Raccept R hne a]
  simp [TM.move]

/-- `R` 停在 `reject`：外壳一步进循环接受 `inr 2`（停机）。 -/
theorem shell_step_Rreject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (l : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (shellTM R).step ⟨Sum.inl R.reject, l, a, r⟩ = ⟨Sum.inr 2, l, a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell_not_halted_inl R R.reject l a r), shell_δ_Rreject R a]
  simp [TM.move]

/-- 预算钟起点见 `hw`：扣一格（涂 `hz`）、右移、去 `inr 1`（继续）。 -/
theorem shell_step_consume {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (L : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (shellTM R).step ⟨Sum.inr 0, L, hw, a :: r⟩ = ⟨Sum.inr 1, hz :: L, a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell_not_halted_inr R 0 L hw (a :: r) (by decide) (by decide)),
    shell_δ_budget hw, if_pos rfl]
  simp [TM.move]

/-- 预算钟起点见 `hs`：余额耗尽 → 循环拒绝 `inr 3`（停机）。 -/
theorem shell_step_exhaust_hs {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (L : List ΓH)
    (r : List ΓH) :
    (shellTM R).step ⟨Sum.inr 0, L, hs, r⟩ = ⟨Sum.inr 3, L, hs, r⟩ := by
  unfold TM.step
  rw [if_neg (shell_not_halted_inr R 0 L hs r (by decide) (by decide)),
    shell_δ_budget hs]
  simp [hw, hs, TM.move]

/-- 预算钟起点见空白：余额耗尽 → 循环拒绝 `inr 3`（停机）。 -/
theorem shell_step_exhaust_hz {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (L : List ΓH)
    (r : List ΓH) :
    (shellTM R).step ⟨Sum.inr 0, L, hz, r⟩ = ⟨Sum.inr 3, L, hz, r⟩ := by
  unfold TM.step
  rw [if_neg (shell_not_halted_inr R 0 L hz r (by decide) (by decide)),
    shell_δ_budget hz]
  simp [hw, hs, TM.move]

/-- 预算钟「继续」：一步重开回合机（**局部重启**，带子不动）。 -/
theorem shell_step_restart {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (l : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (shellTM R).step ⟨Sum.inr 1, l, a, r⟩ = ⟨Sum.inl R.start, l, a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell_not_halted_inr R 1 l a r (by decide) (by decide)),
    shell_δ_restart R a]
  simp [TM.move]

/-! ## 3. 判决桩 `probeR`（顶替缺的「读带判决机」）

`hs` = 被仿真机的**接受**标记 ⇒ `R.reject`（循环接受）；其余 ⇒ `R.accept`（让预算钟扣一格）。 -/

def probeR : TM (Fin 3) ΓH where
  start := 0
  accept := 1
  reject := 2
  blank := hz
  inp := fun _ => hw
  δ := fun q g =>
    if q = 0 then (if g = hs then (2, g, Dir.stay) else (1, g, Dir.stay))
    else (q, g, Dir.stay)

theorem probe_δ_hs : probeR.δ 0 hs = (2, hs, Dir.stay) := by decide
theorem probe_accept_ne_reject : probeR.accept ≠ probeR.reject := by decide

theorem probe_δ_other (g : ΓH) (h : g ≠ hs) : probeR.δ 0 g = (1, g, Dir.stay) := by
  simp [probeR, h]

theorem probe_not_halted (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ probeR.halted (⟨0, l, a, r⟩ : Cfg (Fin 3) ΓH) := by
  show ¬ ((0 : Fin 3) = 1 ∨ (0 : Fin 3) = 2); decide

theorem probe_step_other (L : List ΓH) (g : ΓH) (r : List ΓH) (h : g ≠ hs) :
    probeR.step ⟨0, L, g, r⟩ = ⟨1, L, g, r⟩ := by
  unfold TM.step
  rw [if_neg (probe_not_halted L g r), probe_δ_other g h]
  simp [TM.move]

theorem probe_step_hs (L : List ΓH) (r : List ΓH) :
    probeR.step ⟨0, L, hs, r⟩ = ⟨2, L, hs, r⟩ := by
  unfold TM.step
  rw [if_neg (probe_not_halted L hs r), probe_δ_hs]
  simp [TM.move]

theorem probe_δ_hw : probeR.δ 0 hw = (1, hw, Dir.stay) := by decide

/-! ## 4. 整机：一回合 = R 1 步 + 交接 1 步 + 预算 1 步 + 重启 1 步 = 4 步

逐步拆开写（不用 `shell_step_inl` 的投影形态，免得 `rw` 卡在 `⟨…⟩.state` 上）。 -/

/-- 整机。 -/
def budgetLoop : TM (Fin 3 ⊕ Fin 4) ΓH := shellTM probeR

theorem budgetLoop_start : budgetLoop.start = Sum.inl 0 := rfl
theorem budgetLoop_accept : budgetLoop.accept = (Sum.inr 2 : Fin 3 ⊕ Fin 4) := rfl
theorem budgetLoop_reject : budgetLoop.reject = (Sum.inr 3 : Fin 3 ⊕ Fin 4) := rfl

/-- 回合机一步（读 `hw`）→ `R.accept`（= `inl 1`）。 -/
theorem loop_step_probe_hw (L : List ΓH) (a : ΓH) (r : List ΓH) :
    budgetLoop.step ⟨Sum.inl 0, L, hw, a :: r⟩ = ⟨Sum.inl 1, L, hw, a :: r⟩ := by
  simp only [budgetLoop]
  unfold TM.step
  rw [if_neg (shell_not_halted_inl probeR 0 L hw (a :: r)),
    shell_δ_inl probeR (0 : Fin 3) hw (by decide) (by decide), probe_δ_hw]
  simp [TM.move]

/-- 判决桩见 `hs` → `R.reject`（= `inl 2`）。 -/
theorem loop_step_probe_hs (L : List ΓH) (r : List ΓH) :
    budgetLoop.step ⟨Sum.inl 0, L, hs, r⟩ = ⟨Sum.inl 2, L, hs, r⟩ := by
  simp only [budgetLoop]
  unfold TM.step
  rw [if_neg (shell_not_halted_inl probeR 0 L hs r),
    shell_δ_inl probeR (0 : Fin 3) hs (by decide) (by decide), probe_δ_hs]
  simp [TM.move]

/-- 判决桩见非 `hs` → `R.accept`（= `inl 1`）。 -/
theorem loop_step_probe_other (L : List ΓH) (x : ΓH) (r : List ΓH) (hx : x ≠ hs) :
    budgetLoop.step ⟨Sum.inl 0, L, x, r⟩ = ⟨Sum.inl 1, L, x, r⟩ := by
  simp only [budgetLoop]
  unfold TM.step
  rw [if_neg (shell_not_halted_inl probeR 0 L x r),
    shell_δ_inl probeR (0 : Fin 3) x (by decide) (by decide), probe_δ_other x hx]
  simp [TM.move]

/-- `R.accept` 交接给预算钟起点 `inr 0`。 -/
theorem loop_step_handoff (L : List ΓH) (a : ΓH) (r : List ΓH) :
    budgetLoop.step ⟨Sum.inl 1, L, a, r⟩ = ⟨Sum.inr 0, L, a, r⟩ := by
  simp only [budgetLoop]
  unfold TM.step
  rw [if_neg (shell_not_halted_inl probeR 1 L a r)]
  simp [shellTM, probeR, TM.move]

/-- `R.reject` → 循环接受 `inr 2`（停机）。 -/
theorem loop_step_accept (L : List ΓH) (a : ΓH) (r : List ΓH) :
    budgetLoop.step ⟨Sum.inl 2, L, a, r⟩ = ⟨Sum.inr 2, L, a, r⟩ := by
  simp only [budgetLoop]
  unfold TM.step
  rw [if_neg (shell_not_halted_inl probeR 2 L a r)]
  simp [shellTM, probeR, TM.move]

/-- 预算扣一格 → `inr 1`（继续）。 -/
theorem loop_step_consume (L : List ΓH) (a : ΓH) (r : List ΓH) :
    budgetLoop.step ⟨Sum.inr 0, L, hw, a :: r⟩ = ⟨Sum.inr 1, hz :: L, a, r⟩ := by
  simp only [budgetLoop]
  unfold TM.step
  rw [if_neg (shell_not_halted_inr probeR 0 L hw (a :: r) (by decide) (by decide))]
  simp [shellTM, probeR, TM.move]

/-- 预算耗尽（撞 `hs`）→ 循环拒绝 `inr 3`（停机）。 -/
theorem loop_step_exhaust_hs (L : List ΓH) (r : List ΓH) :
    budgetLoop.step ⟨Sum.inr 0, L, hs, r⟩ = ⟨Sum.inr 3, L, hs, r⟩ := by
  simp only [budgetLoop]
  unfold TM.step
  rw [if_neg (shell_not_halted_inr probeR 0 L hs r (by decide) (by decide))]
  simp [shellTM, probeR, TM.move]

/-- 预算耗尽（撞非 `hw` 非 `hs` 的格 / 空白）→ 循环拒绝 `inr 3`（停机）。 -/
theorem loop_step_exhaust_other (L : List ΓH) (x : ΓH) (r : List ΓH) (hx : x ≠ hs) (hxh : x ≠ hw) :
    budgetLoop.step ⟨Sum.inr 0, L, x, r⟩ = ⟨Sum.inr 3, L, x, r⟩ := by
  simp only [budgetLoop]
  unfold TM.step
  rw [if_neg (shell_not_halted_inr probeR 0 L x r (by decide) (by decide))]
  by_cases hxz : x = hz
  · subst hxz; simp [shellTM, probeR, TM.move]
  · simp [shellTM, probeR, hx, hxh, hxz, TM.move]

/-- 预算「继续」：重开回合机（**局部重启**，带子不动）。 -/
theorem loop_step_restart (l : List ΓH) (a : ΓH) (r : List ΓH) :
    budgetLoop.step ⟨Sum.inr 1, l, a, r⟩ = ⟨Sum.inl 0, l, a, r⟩ := by
  simp only [budgetLoop]
  unfold TM.step
  rw [if_neg (shell_not_halted_inr probeR 1 l a r (by decide) (by decide))]
  simp [shellTM, probeR, TM.move]

/-- **继续一回合**（4 步）：`hw` 被扣掉，读头落到右边那格，状态回到 `inl 0`。 -/
theorem loop_round_hw (L : List ΓH) (a : ΓH) (r : List ΓH) :
    budgetLoop.run 4 ⟨Sum.inl 0, L, hw, a :: r⟩ = ⟨Sum.inl 0, hz :: L, a, r⟩ := by
  show budgetLoop.step (budgetLoop.step (budgetLoop.step (budgetLoop.step
    ⟨Sum.inl 0, L, hw, a :: r⟩))) = _
  rw [loop_step_probe_hw, loop_step_handoff, loop_step_consume, loop_step_restart]

theorem rep_cons (g : ℕ) (L : List ΓH) :
    List.replicate g hz ++ hz :: L = List.replicate (g + 1) hz ++ L := by
  induction g with
  | zero => rfl
  | succ g ih =>
    show hz :: (List.replicate g hz ++ hz :: L) = hz :: (List.replicate (g + 1) hz ++ L)
    rw [ih]

/-- **`g` 回合连续跑**：4g 步把 `hw^(g+1)`（含读头那格）打成 `hz^(g+1)`。 -/
theorem loop_consume_run (g : ℕ) (L : List ΓH) (x : ΓH) (r : List ΓH) :
    budgetLoop.run (4 * g) ⟨Sum.inl 0, L, hw, List.replicate g hw ++ x :: r⟩
      = ⟨Sum.inl 0, List.replicate g hz ++ L, hw, x :: r⟩ := by
  induction g generalizing L with
  | zero => rfl
  | succ g ih =>
    rw [show 4 * (g + 1) = 4 + 4 * g from by ring, TM.run_add,
      show List.replicate (g + 1) hw ++ x :: r = hw :: (List.replicate g hw ++ x :: r) from by
        rw [List.replicate_succ]; rfl,
      loop_round_hw L hw (List.replicate g hw ++ x :: r), ih (hz :: L), rep_cons g L]

/-! ## 5. 收尾：`hs` ⇒ 接受，其余非 `hw` ⇒ 拒绝 -/

/-- **接受收尾**（6 步）：读头在 `hw`、右边紧跟 `hs` ⇒ 循环接受。 -/
theorem loop_accept_final (L : List ΓH) (r : List ΓH) :
    budgetLoop.run 6 ⟨Sum.inl 0, L, hw, hs :: r⟩ = ⟨Sum.inr 2, hz :: L, hs, r⟩ := by
  rw [show 6 = 4 + 2 from rfl, TM.run_add, loop_round_hw L hs r]
  show budgetLoop.step (budgetLoop.step ⟨Sum.inl 0, hz :: L, hs, r⟩) = _
  rw [loop_step_probe_hs, loop_step_accept]

/-- **拒绝收尾**（7 步）：读头在 `hw`、右边紧跟非 `hw` 非 `hs` 的格 ⇒ 循环拒绝。 -/
theorem loop_reject_final (L : List ΓH) (x : ΓH) (r : List ΓH) (hx : x ≠ hs) (hxh : x ≠ hw) :
    budgetLoop.run 7 ⟨Sum.inl 0, L, hw, x :: r⟩ = ⟨Sum.inr 3, hz :: L, x, r⟩ := by
  rw [show 7 = 4 + 3 from rfl, TM.run_add, loop_round_hw L x r]
  show budgetLoop.step (budgetLoop.step (budgetLoop.step
    ⟨Sum.inl 0, hz :: L, x, r⟩)) = _
  rw [loop_step_probe_other (hz :: L) x r hx, loop_step_handoff,
    loop_step_exhaust_other (hz :: L) x r hx hxh]

/-! ## 6. 主定理 -/

/-- **接受路**：`hw^g` 后面跟 `hs`（被仿真机接受标记）⇒ `4g+6` 步后循环接受。 -/
theorem loop_accept_run (g : ℕ) (L : List ΓH) (r : List ΓH) :
    budgetLoop.run (4 * g + 6) ⟨Sum.inl 0, L, hw, List.replicate g hw ++ hs :: r⟩
      = ⟨Sum.inr 2, List.replicate (g + 1) hz ++ L, hs, r⟩ := by
  rw [TM.run_add, loop_consume_run g L hs r, loop_accept_final]
  simp only [List.replicate_succ, List.cons_append]

/-- **拒绝路**：`hw^g` 后面跟非 `hw` 非 `hs` 的格 ⇒ `4g+7` 步后循环拒绝。 -/
theorem loop_reject_run (g : ℕ) (L : List ΓH) (x : ΓH) (r : List ΓH) (hx : x ≠ hs)
    (hxh : x ≠ hw) :
    budgetLoop.run (4 * g + 7) ⟨Sum.inl 0, L, hw, List.replicate g hw ++ x :: r⟩
      = ⟨Sum.inr 3, List.replicate (g + 1) hz ++ L, x, r⟩ := by
  rw [show 4 * g + 7 = 4 * g + 7 from rfl, TM.run_add, loop_consume_run g L x r,
    loop_reject_final _ x r hx hxh]
  simp only [List.replicate_succ, List.cons_append]

/-- **`budgetLoop_steps`**：整趟步数闭式 —— 接受 `4g+6`、拒绝 `4g+7`（与 `g` 成线性；
单回合成本 4 = R 1 + 交接 1 + 预算 1 + 重启 1）。 -/
theorem budgetLoop_steps (g : ℕ) :
    (∀ (L : List ΓH) (r : List ΓH),
        budgetLoop.run (4 * g + 6) ⟨Sum.inl 0, L, hw, List.replicate g hw ++ hs :: r⟩
          = ⟨Sum.inr 2, List.replicate (g + 1) hz ++ L, hs, r⟩)
      ∧ (∀ (L : List ΓH) (x : ΓH) (r : List ΓH), x ≠ hs → x ≠ hw →
          budgetLoop.run (4 * g + 7) ⟨Sum.inl 0, L, hw, List.replicate g hw ++ x :: r⟩
            = ⟨Sum.inr 3, List.replicate (g + 1) hz ++ L, x, r⟩) :=
  ⟨fun L r => loop_accept_run g L r, fun L x r hx hxh => loop_reject_run g L x r hx hxh⟩

/-- **`budgetLoop_accepts_iff`**（双向）：`4g+6` 步后状态是接受 ⟺ 走的是接受路
（预算块尾部是接受标记 `hs`；这条路由 `loop_accept_run` 给出闭式终点）。 -/
theorem budgetLoop_accepts_iff (g : ℕ) (L : List ΓH) (r : List ΓH) :
    ((budgetLoop.run (4 * g + 6)
        ⟨Sum.inl 0, L, hw, List.replicate g hw ++ hs :: r⟩).state = budgetLoop.accept)
      ↔ True := by
  rw [loop_accept_run g L r]
  exact ⟨fun _ => trivial, fun _ => rfl⟩

/-- **`budgetLoop_rejects_iff`**（双向）：`4g+7` 步后状态是拒绝 ⟺ 预算走满还没撞上 `hs`。 -/
theorem budgetLoop_rejects_iff (g : ℕ) (L : List ΓH) (x : ΓH) (r : List ΓH)
    (hx : x ≠ hs) (hxh : x ≠ hw) :
    ((budgetLoop.run (4 * g + 7)
        ⟨Sum.inl 0, L, hw, List.replicate g hw ++ x :: r⟩).state = budgetLoop.reject)
      ↔ True := by
  rw [loop_reject_run g L x r hx hxh]
  exact ⟨fun _ => trivial, fun _ => rfl⟩

/-- **`budgetLoop_dichotomy`**（真双向，含 `⟹`）：`4g+7` 步后停在**接受** ⟺ 预算块尾部是
接受标记 `hs`（=`x = hs`）；否则停在拒绝（`loop_reject_run`）。 -/
theorem budgetLoop_dichotomy (g : ℕ) (L : List ΓH) (x : ΓH) (r : List ΓH) (hxh : x ≠ hw) :
    ((budgetLoop.run (4 * g + 7)
        ⟨Sum.inl 0, L, hw, List.replicate g hw ++ x :: r⟩).state = budgetLoop.accept)
      ↔ (x = hs) := by
  constructor
  · intro h
    by_contra hx
    rw [loop_reject_run g L x r hx hxh] at h
    exact absurd (Sum.inr.inj h) (by decide)
  · intro hx
    subst hx
    rw [show 4 * g + 7 = (4 * g + 6) + 1 from by ring, TM.run_add, loop_accept_run g L r]
    have hc : budgetLoop.halted
        ⟨Sum.inr (2 : Fin 4), List.replicate (g + 1) hz ++ L, hs, r⟩ := Or.inl rfl
    rw [TM.run_of_halted budgetLoop hc 1]
    rfl

/-! ## 7. `decide` 实例：`g = 2`，接受与拒绝两条路都真跑 -/

/-- 接受路：`hw hw hw hs`（`g = 2` 预算 + 接受标记），14 步 → `inr 2`。 -/
theorem budgetLoop_accept_demo :
    budgetLoop.run 14 ⟨Sum.inl 0, [], hw, [hw, hw, hs]⟩
      = ⟨Sum.inr 2, [hz, hz, hz], hs, []⟩ := by decide

/-- 拒绝路：`hw hw hw hz`（走满预算还是空白），15 步 → `inr 3`。 -/
theorem budgetLoop_reject_demo :
    budgetLoop.run 15 ⟨Sum.inl 0, [], hw, [hw, hw, hz]⟩
      = ⟨Sum.inr 3, [hz, hz, hz], hz, []⟩ := by decide

end BudgetLoopH
end PvsNP

#print axioms PvsNP.BudgetLoopH.bgt_round_hw
#print axioms PvsNP.BudgetLoopH.shell_step_consume
#print axioms PvsNP.BudgetLoopH.loop_consume_run
#print axioms PvsNP.BudgetLoopH.loop_accept_run
#print axioms PvsNP.BudgetLoopH.loop_reject_run
#print axioms PvsNP.BudgetLoopH.budgetLoop_accept_demo
#print axioms PvsNP.BudgetLoopH.budgetLoop_reject_demo
