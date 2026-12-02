/-
# L7bo · 段 2：`pdeltaD` —— 终结相位完成分支

段 1（`PvsNP/StepV2Decide.lean`，`f261538`）把接受 / 拒绝拆成 `phAcc` / `phBad` 两个相位，
但 `StepTMV2.pdelta` 只在子机 reject 时写 `Sum.inl badP`；子机 accept 只写
`Sum.inr ⟨next p, start⟩`，而 `nextD` 把 `base` 相位永远映回 `base` 相位 ⇒
`Sum.inl accP` 永远走不到。

本文件**不改** `StepTMV2.pdelta`，另起 `pdeltaD`：在 `pdelta` 前加最高优先级分支
「当前相位已是终结相位 ⇒ 直接落 `Sum.inl`」。证明：

1. `pdeltaD_eq_of_ok`：相位非终结时，`pdeltaD` 与 `pdelta` 逐字相同；
2. `run_eq_of_ok`（**前 57 步不变**的强形式）：相位非终结的构型，任意步数运行相同；
3. `pdeltaD_phAcc` / `step_phAcc`：`phAcc` 一步落 `Sum.inl accP`；
4. `pdeltaD_reaches_halt`：`phAcc` 一步到停机且停机后不动（`phBad` 同理）。
-/
import PvsNP.StepV2Decide

namespace PvsNP
namespace StepV2DecideDelta

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2
open PvsNP.StepV2Decide

set_option autoImplicit false

variable {Γ : Type}

/-! ## 1. 带终结完成分支的转移表 -/

/-- `pdelta` + 最高优先级「终结相位完成」分支。

非终结相位（`Sum.inl`、`Sum.inr ⟨base p, q⟩`）逐字回落到 `pdelta`；
终结相位 `accP` / `badP` 直接写 `Sum.inl`，于是真能停机。 -/
def pdeltaD (S : PhaseSys Γ) : St S → Γ → St S × Γ × Dir
  | Sum.inl x, a => pdelta S (Sum.inl x) a
  | Sum.inr ⟨p, q⟩, a =>
      if p = S.accP then (Sum.inl S.accP, a, Dir.stay)
      else if p = S.badP then (Sum.inl S.badP, a, Dir.stay)
      else pdelta S (Sum.inr ⟨p, q⟩) a

/-- 整机（`pdeltaD` 版）：起手 / 带面与 `phaseTM S` 逐字相同。 -/
def phaseTMD (S : PhaseSys Γ) : TM (St S) Γ where
  start := (phaseTM S).start
  accept := Sum.inl S.accP
  reject := Sum.inl S.badP
  blank := (phaseTM S).blank
  inp := (phaseTM S).inp
  δ := pdeltaD S

@[simp] theorem phaseTMD_start (S : PhaseSys Γ) :
    (phaseTMD S).start = (phaseTM S).start := rfl

@[simp] theorem phaseTMD_accept (S : PhaseSys Γ) :
    (phaseTMD S).accept = Sum.inl S.accP := rfl

@[simp] theorem phaseTMD_reject (S : PhaseSys Γ) :
    (phaseTMD S).reject = Sum.inl S.badP := rfl

/-! ## 2. 「相位非终结」不变量 -/

/-- 相位非终结：状态是 `Sum.inl`，或 `Sum.inr ⟨base p, q⟩`。 -/
def okSt (v s' : ℕ) : StD v s' → Prop
  | Sum.inl _ => True
  | Sum.inr ⟨p, _⟩ => ∃ p₀ : Ph, p = PhD.base p₀

/-- 非终结相位上 `pdeltaD` 与 `pdelta` 逐字相同。

这就是「新分支不影响正常跑」的点态版本：只要相位还是 `base`（或已落 `Sum.inl`
老出口），两条转移表给出同一结果。 -/
theorem pdeltaD_eq_of_ok (v s' : ℕ) (s : StD v s') (a : G) (h : okSt v s' s) :
    pdeltaD (stepV2Decide v s') s a = pdelta (stepV2Decide v s') s a := by
  cases s with
  | inl x => rfl
  | inr pq =>
    obtain ⟨p, q⟩ := pq
    obtain ⟨p₀, rfl⟩ := h
    rfl

/-! ## 3. 一步层面：两机在非终结相位上完全同步 -/

/-- 两机的 `move` 是同一个函数（`blank` 逐字相同）。 -/
theorem move_eq (S : PhaseSys Γ) :
    (phaseTMD S).move = (phaseTM S).move := by
  funext s l a r d
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

@[simp] theorem phaseTMD_delta (S : PhaseSys Γ) : (phaseTMD S).δ = pdeltaD S := rfl

@[simp] theorem phaseTM_delta (S : PhaseSys Γ) : (phaseTM S).δ = pdelta S := rfl

@[simp] theorem phaseTMD_move (S : PhaseSys Γ) :
    (phaseTMD S).move = (phaseTM S).move := move_eq S

/-- 只要 `δ` 在当前位置相同，一步就相同（`step` 只看 `halted`、`δ`、`blank`）。 -/
theorem step_eq_of_pdelta_eq (S : PhaseSys Γ) (c : Cfg (St S) Γ)
    (h : pdeltaD S c.state c.head = pdelta S c.state c.head) :
    (phaseTMD S).step c = (phaseTM S).step c := by
  by_cases hH : (phaseTM S).halted c
  · have hH' : (phaseTMD S).halted c := hH
    simp only [TM.step]
    rw [ite_eq_left hH', ite_eq_left hH]
  · have hH' : ¬ (phaseTMD S).halted c := hH
    simp only [TM.step]
    rw [ite_eq_right hH', ite_eq_right hH]
    simp only [phaseTMD_delta, phaseTM_delta, h, phaseTMD_move]

/-- 非终结相位上两机一步相同（具体到 `stepV2Decide`）。 -/
theorem step_eq_of_ok (v s' : ℕ) (c : Cfg (StD v s') G) (h : okSt v s' c.state) :
    (phaseTMD (stepV2Decide v s')).step c = (decideTM v s').step c :=
  step_eq_of_pdelta_eq _ c (pdeltaD_eq_of_ok v s' c.state c.head h)

/-! ## 4. 不变量保持 -/

/-- `pdelta` 不把 `base` 相位变成终结相位（`nextD` 把 `base` 映回 `base`）。 -/
theorem okSt_pdelta (v s' : ℕ) (s : StD v s') (a : G) (h : okSt v s' s) :
    okSt v s' (pdelta (stepV2Decide v s') s a).1 := by
  cases s with
  | inl x => exact trivial
  | inr pq =>
    obtain ⟨p, q⟩ := pq
    obtain ⟨p₀, rfl⟩ := h
    rcases (MphD v s' (PhD.base p₀)).δ q a with ⟨q', a', d⟩
    simp only [pdelta]
    split_ifs with h1 h2
    · exact ⟨Ph.next p₀, rfl⟩
    · exact trivial
    · exact ⟨p₀, rfl⟩

/-- 一步后仍非终结。 -/
theorem okSt_step (v s' : ℕ) (c : Cfg (StD v s') G) (h : okSt v s' c.state) :
    okSt v s' ((decideTM v s').step c).state := by
  by_cases hH : (decideTM v s').halted c
  · simp only [TM.step]
    rw [ite_eq_left hH]
    exact h
  · simp only [TM.step]
    rw [ite_eq_right hH]
    rw [move_state]
    exact okSt_pdelta v s' c.state c.head h

/-! ## 5. 主定理：前 57 步（其实是任意步）不变 -/

/-- **前 57 步不变（强形式）**：相位非终结的构型，`pdeltaD` 机与原机跑任意
`n` 步都逐字相同。 -/
theorem run_eq_of_ok (v s' : ℕ) :
    ∀ (n : ℕ) (c : Cfg (StD v s') G), okSt v s' c.state →
      (phaseTMD (stepV2Decide v s')).run n c = (decideTM v s').run n c
  | 0, c, _ => rfl
  | n + 1, c, h => by
    show (phaseTMD (stepV2Decide v s')).run n ((phaseTMD (stepV2Decide v s')).step c)
      = (decideTM v s').run n ((decideTM v s').step c)
    rw [step_eq_of_ok v s' c h]
    exact run_eq_of_ok v s' n _ (okSt_step v s' c h)

/-- 前 57 步不变（`57` 是卡上的九相位预算）。 -/
theorem run57_eq (v s' : ℕ) (c : Cfg (StD v s') G) (h : okSt v s' c.state) :
    (phaseTMD (stepV2Decide v s')).run 57 c = (decideTM v s').run 57 c :=
  run_eq_of_ok v s' 57 c h

/-- 起步构型非终结（`startP = base rew1`）。 -/
theorem start_ok (v s' : ℕ) :
    okSt v s' (phaseTMD (stepV2Decide v s')).start := by
  show ∃ p₀ : Ph, PhD.base Ph.rew1 = PhD.base p₀
  exact ⟨Ph.rew1, rfl⟩

/-- 从空/非空输入起跑，前 57 步两机逐步相同。 -/
theorem run57_start (v s' : ℕ) (x : List Bool) :
    (phaseTMD (stepV2Decide v s')).run 57 ((phaseTMD (stepV2Decide v s')).init x)
      = (decideTM v s').run 57 ((decideTM v s').init x) := by
  have hok : okSt v s' ((phaseTMD (stepV2Decide v s')).init x).state := by
    cases x with
    | nil => simpa [TM.init] using start_ok v s'
    | cons b bs => simpa [TM.init] using start_ok v s'
  exact run_eq_of_ok v s' 57 _ hok

/-! ## 6. 终结相位：一步到真停机 -/

/-- `phAcc` 上 `pdeltaD` 写 `Sum.inl accP`。 -/
theorem pdeltaD_phAcc (v s' : ℕ) (q : QphD PhD.phAcc) (a : G) :
    pdeltaD (stepV2Decide v s') (Sum.inr ⟨PhD.phAcc, q⟩) a
      = (Sum.inl (stepV2Decide v s').accP, a, Dir.stay) := by
  simp [pdeltaD, stepV2Decide]

/-- `phBad` 上 `pdeltaD` 写 `Sum.inl badP`。 -/
theorem pdeltaD_phBad (v s' : ℕ) (q : QphD PhD.phBad) (a : G) :
    pdeltaD (stepV2Decide v s') (Sum.inr ⟨PhD.phBad, q⟩) a
      = (Sum.inl (stepV2Decide v s').badP, a, Dir.stay) := by
  simp [pdeltaD, stepV2Decide]

/-- `phAcc` 构型一步落停机构型。 -/
theorem step_phAcc (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTMD (stepV2Decide v s')).step ⟨Sum.inr ⟨PhD.phAcc, PUnit.unit⟩, l, a, r⟩
      = haltAccCfg v s' l r a := by
  have hn : ¬ (phaseTMD (stepV2Decide v s')).halted
      ⟨Sum.inr ⟨PhD.phAcc, PUnit.unit⟩, l, a, r⟩ := by
    simp [TM.halted, phaseTMD, stepV2Decide]
  simp only [TM.step]
  rw [ite_eq_right hn]
  rfl

/-- `phBad` 构型一步落停机构型。 -/
theorem step_phBad (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTMD (stepV2Decide v s')).step ⟨Sum.inr ⟨PhD.phBad, PUnit.unit⟩, l, a, r⟩
      = haltBadCfg v s' l r a := by
  have hn : ¬ (phaseTMD (stepV2Decide v s')).halted
      ⟨Sum.inr ⟨PhD.phBad, PUnit.unit⟩, l, a, r⟩ := by
    simp [TM.halted, phaseTMD, stepV2Decide]
  simp only [TM.step]
  rw [ite_eq_right hn]
  rfl

/-- 停机构型一步不动（真停）。 -/
theorem haltAccCfg_stepD (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTMD (stepV2Decide v s')).step (haltAccCfg v s' l r a)
      = haltAccCfg v s' l r a := by
  have hH : (phaseTMD (stepV2Decide v s')).halted (haltAccCfg v s' l r a) := Or.inl rfl
  simp [TM.step, hH]

theorem haltBadCfg_stepD (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTMD (stepV2Decide v s')).step (haltBadCfg v s' l r a)
      = haltBadCfg v s' l r a := by
  have hH : (phaseTMD (stepV2Decide v s')).halted (haltBadCfg v s' l r a) := Or.inr rfl
  simp [TM.step, hH]

/-- **子机层一步到位停机**：`phAcc` 一步进接受构型，之后不动。 -/
theorem pdeltaD_reaches_halt (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTMD (stepV2Decide v s')).step ⟨Sum.inr ⟨PhD.phAcc, PUnit.unit⟩, l, a, r⟩
        = haltAccCfg v s' l r a ∧
      (phaseTMD (stepV2Decide v s')).step (haltAccCfg v s' l r a)
        = haltAccCfg v s' l r a :=
  ⟨step_phAcc v s' l r a, haltAccCfg_stepD v s' l r a⟩

/-- 拒绝侧同款一步到位。 -/
theorem pdeltaD_reaches_halt_bad (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTMD (stepV2Decide v s')).step ⟨Sum.inr ⟨PhD.phBad, PUnit.unit⟩, l, a, r⟩
        = haltBadCfg v s' l r a ∧
      (phaseTMD (stepV2Decide v s')).step (haltBadCfg v s' l r a)
        = haltBadCfg v s' l r a :=
  ⟨step_phBad v s' l r a, haltBadCfg_stepD v s' l r a⟩

end StepV2DecideDelta
end PvsNP
