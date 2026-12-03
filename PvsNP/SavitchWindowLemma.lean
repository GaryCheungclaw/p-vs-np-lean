/-
A13 · 窗口化引理：从无界带 `TM.step` 落到 3 格窗口 `wstep`

## 三行摘要
1. **投影** `proj : Cfg Bool Bool → WCfg` 取（状态、头格、左一格、右一格）。
2. **窗口化不丢信息**：`proj` 一致的**两条**配置，一步之后仍一致 —— **但见下面的边界**：
   严格按卡里「只看左右各一格」的 `proj`，这条**是假的**；本文件给出
   ①反例（真定理 `proj_step_determines_false`）②修正版（多带左右第二格的真定理）
   ③「配置窗口安全」假设下的干净版本。
3. **与 `wstep` 对齐**：对 δ = `DagSemantics.delta`、blank = `false` 的那台机器 `Mwin`，
   在 `state = false` 且左第二格为空白时 `proj (step c) = wstep (proj c)`；
   再把 A12 的 `dag_step_agrees` 串成 `t` 层迭代桥（差项如实写成逐步假设）。

## 边界差异（点名，不含糊）
- `move` 往右走一步后，结果的**右一格**是旧右带的**第二格**；但 `proj` 只看旧右带的**第一格**。
  所以「两配置投影相同 ⇒ 下一步投影相同」在边界上**不成立**（反例见 §3）。
  同理往左走时结果左一格 = 旧左带第二格。**这是 unbounded 带对 3 格窗口的真实信息缺口**，
  不是证明没做出来。
- `wstep` 把窗外一律读空白 `false`；真实带子窗外那一格可以是任意符号。故
  `proj (step c) = wstep (proj c)` 只在「第二格为空白」时成立。
- `wstep` 没有停机概念（`delta` 永远动），而 `TM.step` 在停机状态是恒等。
  因此对齐只对**非停机**配置（`state = false`）陈述。

零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.DagSemantics
import PvsNP.NaturalProofsBridge
import PvsNP.TuringMachine

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.SavitchWindow

open PvsNP DagSemantics

/-! ## §0 取格函数（越界读空白），避免依赖 `List.headD` 的 API 变动 -/

/-- 取一格，空表读默认值 `d`。 -/
def cell (d : Bool) : List Bool → Bool
  | [] => d
  | b :: _ => b

/-- 第二格 = 去掉第一格后取头（即 `cell d (l.drop 1)`），空/单元素表读 `d`。 -/
def cell2 (d : Bool) (l : List Bool) : Bool := cell d (l.drop 1)

@[simp] theorem cell_nil (d : Bool) : cell d [] = d := rfl
@[simp] theorem cell_cons (d b : Bool) (l : List Bool) : cell d (b :: l) = b := rfl
@[simp] theorem cell2_nil (d : Bool) : cell2 d [] = d := rfl
@[simp] theorem cell2_singleton (d b : Bool) : cell2 d [b] = d := rfl
@[simp] theorem cell2_cons (d b : Bool) (l : List Bool) : cell2 d (b :: l) = cell d l := rfl

/-! ## §1 投影：状态 + 头格 + 左一格 + 右一格 -/

/-- 把无界带配置投影到 3 格窗口（状态投影为它本身，`Q = Bool`）。 -/
def proj (M : TM Bool Bool) (c : Cfg Bool Bool) : WCfg :=
  ⟨c.state, cell M.blank c.left, c.head, cell M.blank c.right⟩

@[simp] theorem proj_state (M : TM Bool Bool) (c : Cfg Bool Bool) :
    (proj M c).state = c.state := rfl
@[simp] theorem proj_b0 (M : TM Bool Bool) (c : Cfg Bool Bool) :
    (proj M c).b0 = cell M.blank c.left := rfl
@[simp] theorem proj_b1 (M : TM Bool Bool) (c : Cfg Bool Bool) :
    (proj M c).b1 = c.head := rfl
@[simp] theorem proj_b2 (M : TM Bool Bool) (c : Cfg Bool Bool) :
    (proj M c).b2 = cell M.blank c.right := rfl

/-! ## §2 一步之后投影怎么变（三种方向的精确公式） -/

variable (M : TM Bool Bool)

/-- 原地不动：投影逐格不变。 -/
theorem proj_step_stay (c : Cfg Bool Bool) (h : ¬ M.halted c) (s' w : Bool)
    (hd : M.δ c.state c.head = (s', w, Dir.stay)) :
    proj M (M.step c) = ⟨s', cell M.blank c.left, w, cell M.blank c.right⟩ := by
  simp only [proj, TM.step, ite_eq_right h, hd, TM.move]

/-- 右移：新右一格 = 旧右带的**第二格**（这就是边界缺口）。 -/
theorem proj_step_right (c : Cfg Bool Bool) (h : ¬ M.halted c) (s' w : Bool)
    (hd : M.δ c.state c.head = (s', w, Dir.right)) :
    proj M (M.step c) = ⟨s', w, cell M.blank c.right, cell2 M.blank c.right⟩ := by
  cases hr : c.right with
  | nil => simp [proj, TM.step, ite_eq_right h, hd, TM.move, hr, cell2]
  | cons b r' => simp [proj, TM.step, ite_eq_right h, hd, TM.move, hr]

/-- 左移：新左一格 = 旧左带的**第二格**（同一种缺口，镜像）。 -/
theorem proj_step_left (c : Cfg Bool Bool) (h : ¬ M.halted c) (s' w : Bool)
    (hd : M.δ c.state c.head = (s', w, Dir.left)) :
    proj M (M.step c) = ⟨s', cell2 M.blank c.left, cell M.blank c.left, w⟩ := by
  cases hl : c.left with
  | nil => simp [proj, TM.step, ite_eq_right h, hd, TM.move, hl, cell2]
  | cons b l' => simp [proj, TM.step, ite_eq_right h, hd, TM.move, hl]

/-! ## §3 验收 1：窗口化的真实形式（含边界） -/

/-- **真定理（多带左右第二格 ⇒ 一步决定一步）**：
投影一致 **且** 两侧第二格一致，则一步之后投影仍一致。 -/
theorem proj_step_determines (c₁ c₂ : Cfg Bool Bool) (h : proj M c₁ = proj M c₂)
    (hL : cell2 M.blank c₁.left = cell2 M.blank c₂.left)
    (hR : cell2 M.blank c₁.right = cell2 M.blank c₂.right) :
    proj M (M.step c₁) = proj M (M.step c₂) := by
  have hs : c₁.state = c₂.state := by simpa using congrArg WCfg.state h
  have hl : cell M.blank c₁.left = cell M.blank c₂.left := by
    simpa using congrArg WCfg.b0 h
  have ha : c₁.head = c₂.head := by simpa using congrArg WCfg.b1 h
  have hr : cell M.blank c₁.right = cell M.blank c₂.right := by
    simpa using congrArg WCfg.b2 h
  by_cases hc : M.halted c₁
  · have hc2 : M.halted c₂ := by simpa [TM.halted, hs] using hc
    rw [TM.step_of_halted M hc, TM.step_of_halted M hc2, h]
  · have hc2 : ¬ M.halted c₂ := by
      intro hh
      exact hc (by simpa [TM.halted, ← hs] using hh)
    rcases hd1 : M.δ c₁.state c₁.head with ⟨s', w, d⟩
    have hd2 : M.δ c₂.state c₂.head = (s', w, d) := by rw [← hs, ← ha]; exact hd1
    cases d
    · rw [proj_step_left M c₁ hc s' w hd1, proj_step_left M c₂ hc2 s' w hd2, hL, hl]
    · rw [proj_step_right M c₁ hc s' w hd1, proj_step_right M c₂ hc2 s' w hd2, hr, hR]
    · rw [proj_step_stay M c₁ hc s' w hd1, proj_step_stay M c₂ hc2 s' w hd2, hl, hr]

/-- 「窗口安全」：两侧第二格都是空白（窗外确实是空白的那个情形）。 -/
def WindowSafe (M : TM Bool Bool) (c : Cfg Bool Bool) : Prop :=
  cell2 M.blank c.left = M.blank ∧ cell2 M.blank c.right = M.blank

/-- **验收 1（干净版）**：两条窗口安全配置投影相同 ⇒ 一步之后投影相同。
这时 3 格窗口确实足够 —— 因为窗外一格被保证是空白。 -/
theorem proj_step_determines_safe (c₁ c₂ : Cfg Bool Bool) (h : proj M c₁ = proj M c₂)
    (h₁ : WindowSafe M c₁) (h₂ : WindowSafe M c₂) :
    proj M (M.step c₁) = proj M (M.step c₂) := by
  refine proj_step_determines M c₁ c₂ h ?_ ?_
  · rw [h₁.1, h₂.1]
  · rw [h₁.2, h₂.2]

/-- 反例用的机器：blank = false，δ 恒为「写 true、往右走」。两个停机状态都设 `true`。 -/
def Mbad : TM Bool Bool where
  start := false
  accept := true
  reject := true
  blank := false
  inp := id
  δ := fun _ _ => (true, true, Dir.right)

/-- 反例配置 1：右带只有一格。 -/
def cbad₁ : Cfg Bool Bool := ⟨false, [], true, [true]⟩

/-- 反例配置 2：右带多出一格 `true`（投影看不到）。 -/
def cbad₂ : Cfg Bool Bool := ⟨false, [], true, [true, true]⟩

theorem proj_bad_eq : proj Mbad cbad₁ = proj Mbad cbad₂ := by decide

/-- 一步之后投影不同：右一格从空白变成 `true`。 -/
theorem proj_step_bad_ne :
    proj Mbad (Mbad.step cbad₁) ≠ proj Mbad (Mbad.step cbad₂) := by decide

/-- **点名的缺口**：严格按卡里「只看左右各一格」的 `proj`，窗口化**不是**一步决定的。
（左移情形是其镜像；反例给在右移上。） -/
theorem proj_step_determines_false :
    ¬ ∀ c₁ c₂ : Cfg Bool Bool, proj Mbad c₁ = proj Mbad c₂ →
        proj Mbad (Mbad.step c₁) = proj Mbad (Mbad.step c₂) := by
  intro hall
  exact proj_step_bad_ne (hall cbad₁ cbad₂ proj_bad_eq)

/-! ## §4 验收 2：与 `wstep` 对齐（δ = delta、blank = false 的那台机器） -/

/-- A12 的 δ 规则落成的机器：`δ = delta`，blank = false。 -/
def Mwin : TM Bool Bool where
  start := false
  accept := true
  reject := true
  blank := false
  inp := id
  δ := delta

/-- **验收 2**：非停机（`state = false`）、左第二格空白时，
`proj (step c) = wstep (proj c)`。（此步 `delta false _` 往左走，故只需左侧安全。） -/
theorem proj_step_eq_wstep (c : Cfg Bool Bool) (hs : c.state = false)
    (hL : cell2 false c.left = false) :
    proj Mwin (Mwin.step c) = wstep (proj Mwin c) := by
  obtain ⟨s, L, a, R⟩ := c
  simp only at hs hL
  subst hs
  have hnh : ¬ Mwin.halted ⟨false, L, a, R⟩ := by
    intro hh; rcases hh with hh | hh <;> simp [Mwin] at hh
  have hd : Mwin.δ false a = (true, !a, Dir.left) := by simp [Mwin, delta]
  rw [proj_step_left Mwin ⟨false, L, a, R⟩ hnh true (!a) hd]
  have hL' : cell2 Mwin.blank L = false := by simpa [Mwin] using hL
  simp [proj, wstep, delta, hL']

/-- **验收 3（单步桥）**：`proj` 一步 = DAG 一层，把 A12 的 `dag_step_agrees` 收到机器上。 -/
theorem dag_step_proj (c : Cfg Bool Bool) (hs : c.state = false)
    (hL : cell2 false c.left = false) :
    evalDag stepDag (encFun (proj Mwin c)) = some (enc (proj Mwin (Mwin.step c))) := by
  rw [proj_step_eq_wstep c hs hL]
  exact dag_step_agrees (proj Mwin c)

/-! ## §5 验收 3（迭代）：`t` 层 DAG 求值 = `t` 步 `wstep` 的编码 -/

/-- DAG 的一层：读一串 §位，写回一串位。 -/
def layer (o : Option (List Bool)) : Option (List Bool) :=
  o.bind (fun bits => evalDag stepDag (fun i => bits.getD i false))

theorem layer_enc (x : WCfg) : layer (some (enc x)) = some (enc (wstep x)) :=
  dag_step_agrees x

/-- **无条件**：`t` 层 DAG 在 `enc x` 上 = `enc (wstep^[t] x)`。 -/
theorem layer_iter (t : ℕ) (x : WCfg) :
    layer^[t] (some (enc x)) = some (enc (wstep^[t] x)) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply, layer_enc, ih (wstep x), Function.iterate_succ_apply]

/-- **条件版（差项如实）**：若每一步 `proj` 都与 `wstep` 对齐，则 `t` 步后投影 = `wstep^[t]`。 -/
theorem proj_run_eq_wstep_iter (t : ℕ) (c : Cfg Bool Bool)
    (hstep : ∀ i < t, proj Mwin (Mwin.run (i + 1) c) = wstep (proj Mwin (Mwin.run i c))) :
    proj Mwin (Mwin.run t c) = wstep^[t] (proj Mwin c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      have h0 : proj Mwin (Mwin.step c) = wstep (proj Mwin c) := by
        simpa [TM.run] using hstep 0 (Nat.succ_pos t)
      have hrun : Mwin.run (t + 1) c = Mwin.run t (Mwin.step c) := rfl
      rw [hrun, ih (Mwin.step c) (fun i hi => hstep (i + 1) (by omega)), h0,
        Function.iterate_succ_apply]

/-- **验收 3（桥接主定理）**：`t` 层 DAG 求值 `enc (proj c)` = `enc (proj (run t c))`，
条件恰好落在逐步对齐假设上（单步可由 `proj_step_eq_wstep` 消去）。 -/
theorem dag_run_bridge (t : ℕ) (c : Cfg Bool Bool)
    (hstep : ∀ i < t, proj Mwin (Mwin.run (i + 1) c) = wstep (proj Mwin (Mwin.run i c))) :
    layer^[t] (some (enc (proj Mwin c))) = some (enc (proj Mwin (Mwin.run t c))) := by
  rw [layer_iter, ← proj_run_eq_wstep_iter t c hstep]

/-! ## §6 数字落地 -/

/-- 一个具体配置：状态 false，左带 `[true,false]`，头 `true`，右带 `[false,true]`。 -/
def cnum : Cfg Bool Bool := ⟨false, [true, false], true, [false, true]⟩

-- 投影：状态 false，左一格 true，头 true，右一格 false
#eval proj Mwin cnum
-- wstep 一步（delta false true = (true, false, left)，故头左移一格）
#eval wstep (proj Mwin cnum)
-- 单步 DAG 的总门数（A12：2 + 4 + 8 + 5 = 19）
#eval ((stepDag.map (fun D => D.size)).sum : ℕ)

/-- 门数 19 接 A12。 -/
theorem dag_gate_count : ((stepDag.map (fun D => D.size)).sum : ℕ) = 19 :=
  stepDag_size_total

/-- **`19 ≠ 5`**（19 是单步 DAG 门数，5 是 A11 的块规模，不是一回事）。 -/
theorem nineteen_ne_five : (19 : ℕ) ≠ 5 := by norm_num

/-! ## §7 公理审计 -/

#print axioms PvsNP.SavitchWindow.proj_step_determines
#print axioms PvsNP.SavitchWindow.proj_step_determines_safe
#print axioms PvsNP.SavitchWindow.proj_step_determines_false
#print axioms PvsNP.SavitchWindow.proj_step_eq_wstep
#print axioms PvsNP.SavitchWindow.dag_step_proj
#print axioms PvsNP.SavitchWindow.layer_iter
#print axioms PvsNP.SavitchWindow.proj_run_eq_wstep_iter
#print axioms PvsNP.SavitchWindow.dag_run_bridge
#print axioms PvsNP.SavitchWindow.nineteen_ne_five

end PvsNP.SavitchWindow
