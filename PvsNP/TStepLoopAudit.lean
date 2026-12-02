/-
# L7ct · 退化排查：`step2` 是幂等的，「n 轮 = 恒等」= 死循环

## 结论（5 行内）

1. **退化**：`step2` 幂等（`step2_idem`），`TStepLoop n`（`n ≥ 1`）= `step2` = 一次投影（`TStepLoop_stabilizes`）。
   故 `TStepLoop_viewFull` / `TStepLoop_view_zero` 只说明「跑 n 轮什么都没动」，**不含任何机器进度**。
2. **病根**：`step2` 只把 `recover w` 的**入口**参数 `(d, v, s')` 原样装回 `viewFull`；
   `buildEntry p` 的结果绑在 `_entry` 上后被丢弃（`step2_eq_ignoringEntry` 证明它不进产出）⇒
   `stepDirDecide` 从未运行过，**出口**的 `v, s'`（机器一步之后的新值）根本没进视图。
3. **修法**：下游必须把出口参数写回（`step2With next`），`next` 非恒等时一轮就变
   （`step2With_shift_ne`、`TStepLoopWith_shift`：`v` 每轮 `+1`，n 轮后 `v + n`）。
   真修法里 `next` 不能只看 `(v, s')`，还得把 `stepDirDecide_run_*` 的**出口带面**一起喂进来。

本文件只新增，不改 `TStepLoop.lean` / `ExitViewFull.lean`；零 sorry。
-/
import PvsNP.TStepLoop

namespace PvsNP

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

/-! ## 1. 判据：`buildEntry` 不进产出 ⇒ `step2` 只是「入口参数装箱」 -/

/-- 把 `buildEntry` 整个丢掉后的 `step2`：产出只由 `recover w` 决定。 -/
def step2IgnoringEntry (w : ExitViewFull) : ExitViewFull :=
  viewFull (recover w).dir (recover w).v (recover w).s'

/-- **病根定理**：`step2` 与「完全不用 `EntryCfg`」的版本逐字相同。
即 `buildEntry`（那一步真重建的 `St` 构型）对下一轮视图毫无贡献。 -/
theorem step2_eq_ignoringEntry (w : ExitViewFull) :
    step2 w = step2IgnoringEntry w := rfl

/-- 产出只依赖 `recover`：入口构型换了、参数没换 ⇒ 视图一模一样。 -/
theorem step2_congr {w w' : ExitViewFull} (h : recover w = recover w') :
    step2 w = step2 w' := by
  rw [step2_eq_ignoringEntry, step2_eq_ignoringEntry]
  unfold step2IgnoringEntry
  rw [h]

/-! ## 2. 幂等：`step2 (step2 w) = step2 w`（对所有 `w`，不只是像集内） -/

/-- `step2` 之后参数三元组原封不动（`viewFull` 的往返在这一层无损耗）。 -/
theorem recover_step2 (w : ExitViewFull) : recover (step2 w) = recover w := rfl

/-- **第 1 条判据**：`step2` 幂等。等价于说 `step2` 是到 `viewFull` 像上的投影，
再拍一次不动 —— 这不是「进了一步」，而是「一步都没走」。 -/
theorem step2_idem (w : ExitViewFull) : step2 (step2 w) = step2 w := by
  simp only [step2, recover, viewFull, entryShapeOf]

/-- 像上不动点（与已证的 `step2_viewFull` 同一条，此处独立复述作为判据证据）。 -/
theorem step2_viewFull_audit (d : Fin 3) (v s' : ℕ) :
    step2 (viewFull d v s') = viewFull d v s' := rfl

/-! ## 3. `TStepLoop`：`n ≥ 1` 就停在第一步 -/

theorem TStepLoop_one (w : ExitViewFull) : TStepLoop 1 w = step2 w := rfl

/-- **退化判据（核心）**：任何正轮数都等于只走一轮（而一轮本身又不动）。 -/
theorem TStepLoop_stabilizes (n : ℕ) (w : ExitViewFull) :
    TStepLoop (n + 1) w = step2 w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [TStepLoop_succ]
    exact (ih (step2 w)).trans (step2_idem w)

/-- 复述 `c079543` 的两条：它们只是 `TStepLoop_stabilizes` 的推论，
读作「死循环」而不是「进度」。 -/
theorem TStepLoop_viewFull_audit (n : ℕ) (d : Fin 3) (v s' : ℕ) :
    TStepLoop (n + 1) (viewFull d v s') = viewFull d v s' := by
  rw [TStepLoop_stabilizes, step2_viewFull]

/-- 零方向同理：`n + 1` 轮后视图仍是 `toView0`（不是「算到第 n 步」，是「第一步就没算」）。 -/
theorem TStepLoop_view_zero_audit (n v s' : ℕ) :
    (TStepLoop (n + 1) (viewFull 0 v s')).view = toView0 v s' := by
  rw [TStepLoop_viewFull_audit]; rfl

/-! ## 4. 修法骨架：视图携带**出口**参数，下一轮才真的变

现定义 = `next ≡ (v, s')`（不变）。下面参数化出真正需要的东西：
`next : (v, s') → (v', s')` 表示「机器一步之后的出口参数」。非恒等 ⇒ 一轮就变。 -/

/-- 出口参数映射（真修法里应由 `stepDirDecide_run_*` 的出口带面+状态算出）。 -/
def nextShift (v s' : ℕ) : ℕ × ℕ := (v + 1, s')

/-- 带「出口参数」的一轮：入口反推 → 取出口参数 → 用**出口**参数装下一轮全视图。 -/
def step2With (next : ℕ → ℕ → ℕ × ℕ) (w : ExitViewFull) : ExitViewFull :=
  let p := recover w
  let q := next p.v p.s'
  viewFull p.dir q.1 q.2

/-- 现定义正是 `next ≡ id` 的特例 —— 这就是「原地打转」的精确来源。 -/
theorem step2_eq_step2With_id (w : ExitViewFull) :
    step2 w = step2With (fun v s' => (v, s')) w := rfl

/-- 非恒等 `next`：一轮就改参数（`v ↦ v+1`）。 -/
theorem step2With_shift_v (w : ExitViewFull) :
    (step2With nextShift w).entryShape.v = w.entryShape.v + 1 := rfl

/-- **非退化证据**：`next` 非恒等 ⇒ `step2With` 一轮就不是恒等映射。
与 `step2_idem` 对照，说明病在「`next` 恒等 / 根本没算出口」，不在定理写法。 -/
theorem step2With_shift_ne (w : ExitViewFull) : step2With nextShift w ≠ w := by
  intro h
  have hv := step2With_shift_v w
  rw [h] at hv
  omega

/-! ## 5. 修法验证：非退化循环真的在计数 -/

def TStepLoopWith (next : ℕ → ℕ → ℕ × ℕ) : ℕ → ExitViewFull → ExitViewFull
  | 0, w => w
  | n + 1, w => TStepLoopWith next n (step2With next w)

/-- `step2With nextShift` 把「出口参数 `v+1`」写回视图（定义层可达）。 -/
theorem step2With_shift_viewFull (d : Fin 3) (v s' : ℕ) :
    step2With nextShift (viewFull d v s') = viewFull d (v + 1) s' := rfl

/-- `next = v+1` 时，`n` 轮后 `v` 恰好是 `v + n`：真进度（对照 `TStepLoop` 的恒等）。 -/
theorem TStepLoopWith_shift (n : ℕ) (d : Fin 3) (v s' : ℕ) :
    (TStepLoopWith nextShift n (viewFull d v s')).entryShape.v = v + n := by
  induction n generalizing v s' with
  | zero => rfl
  | succ n ih =>
    show (TStepLoopWith nextShift n (step2With nextShift (viewFull d v s'))).entryShape.v
      = v + (n + 1)
    rw [step2With_shift_viewFull]
    have h := ih (v := v + 1) (s' := s')
    omega

/-- 一轮即与原视图可区分（`n = 1` 的具体落地）。 -/
example (d : Fin 3) (v s' : ℕ) :
    TStepLoopWith nextShift 1 (viewFull d v s') ≠ viewFull d v s' := by
  intro h
  have h1 : (TStepLoopWith nextShift 1 (viewFull d v s')).entryShape.v = v + 1 := by
    simpa using TStepLoopWith_shift 1 d v s'
  have h2 : (viewFull d v s').entryShape.v = v := rfl
  rw [h, h2] at h1
  omega

/-! ## 6. 公理表 -/

#print axioms step2_eq_ignoringEntry
#print axioms step2_idem
#print axioms TStepLoop_stabilizes
#print axioms TStepLoop_viewFull_audit
#print axioms step2With_shift_ne
#print axioms TStepLoopWith_shift

end PvsNP
