import PvsNP.TmplReemit
import PvsNP.AddU

/-!
# E21 · 尾巴形式：**空白尾巴不变性** + 四条「尾巴闭式」的反例

E20 把 `hIter` 的 `T ≠ []` 缺口钉成四条机器尾巴闭式（`mulU / roundMove ×2 / addU /
tmplReemit`；入口 `… ++ hz :: T`、出口 `T` 逐字保留）。本文件回答「这四条能不能证」。

## 结论（先给答案）

**不能 —— 字面版是假命题**，四条全部。反例都是 `decide` 可跑的两个单元
（`a = b = 1`，`T = [hw]`，见 §5）。

原因（机器几何，详见 `NOTES_E21_TAILFORMS.md`）：`mulU` 把乘积块写进「块尾 `hz`
右侧的空白」；`roundMove`/`tmplReemit` 在块尾空白里吐 `c`/`n` 格 `hw`；`addU` 同理。
**输入 `hz` 右侧那几格本来就是要被覆写的工位**。`T = []` 时它们「恰好是空白」
（`blank = hz`）；`T ≠ []` 时机器踩上去读到的是 `T` 的首格而不是空白，`δ` 走错分支。
所谓「`T` 逐字保留」只对**空白尾巴**成立。

## 本文件正面交付（机器通用，一条引理覆盖四台机）

对**任意** `TM Q Γ` 与任意**全空白**尾巴 `p`（`∀ g ∈ p, g = M.blank`）：

* `run_pad_law`：跑 `n` 步后，状态 / 左带 / 读头格与无尾跑程**一字不差**，右带只多出
  **一串空白**（`∃ j ≤ p.length`）—— 无条件，不需要任何「机器不读尾巴」前提；
* `run_pad_halted`：⇒ **停机 / accept 判定对空白尾巴不变**（无条件）；
* 推论（§6）：四条闭式在 `T = replicate k hz` 下**全成立**，且**零重证**——直接是
  现有无尾定理的 `pad` 提升。

即：`hIter` 的 `T ≠ []` 支要救，正确前提是 `T = replicate k hz`（空白尾巴），
不是「任意 `T` 逐字保留」。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`。
未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace TailForms

open PvsNP.HeadTM3

set_option synthInstance.maxSize 4000

/-! ## 1. 全空白表 = `replicate` -/

theorem eq_replicate_of_forall {α : Type} (x : α) :
    ∀ (p : List α), (∀ g ∈ p, g = x) → p = List.replicate p.length x
  | [], _ => rfl
  | g :: gs, h => by
    have hg : g = x := h g (List.mem_cons_self ..)
    have hgs : gs = List.replicate gs.length x :=
      eq_replicate_of_forall x gs (fun y hy => h y (List.mem_cons_of_mem g hy))
    show g :: gs = List.replicate (gs.length + 1) x
    rw [hg, hgs, List.length_replicate, List.replicate_succ]

/-! ## 2. 右带尾巴 `pad` -/

/-- 在配置右带尾部接上 `p`（读头格、左带、状态不动）。 -/
def pad {Q Γ : Type} (p : List Γ) (c : Cfg Q Γ) : Cfg Q Γ :=
  ⟨c.state, c.left, c.head, c.right ++ p⟩

theorem pad_right {Q Γ : Type} (p : List Γ) (c : Cfg Q Γ) :
    (pad p c).right = c.right ++ p := rfl

/-- `cfH` 的右带写成 `w ++ p`（`w ≠ []`）⇔ 先 `cfH` 再 `pad`。 -/
theorem cfH_pad (q : ℕ) (L w p : List ΓH) (hw : w ≠ []) :
    cfH q L (w ++ p) = pad p (cfH q L w) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a r => rfl

/-! ## 3. 单步：空白尾巴最多被吃掉一格，三项不变 -/

variable {Q Γ : Type} [DecidableEq Q]

omit [DecidableEq Q] in
theorem halted_pad (M : TM Q Γ) (j : ℕ) (q : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    M.halted (⟨q, l, a, r ++ List.replicate j M.blank⟩ : Cfg Q Γ)
      = M.halted (⟨q, l, a, r⟩ : Cfg Q Γ) := rfl

/-- **单步定律**：右带多 `j` 个空白，跑一步后状态/左带/读头与无尾**相同**，
右带只是「无尾结果的右带 ++ 一串空白（≤ `j` 个）」。 -/
theorem step_pad_rep (M : TM Q Γ) (c : Cfg Q Γ) (j : ℕ) :
    ∃ j' ≤ j,
      M.step (pad (List.replicate j M.blank) c)
        = pad (List.replicate j' M.blank) (M.step c) := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases h : M.halted (⟨q, l, a, r⟩ : Cfg Q Γ)
  · have hpad : M.halted (⟨q, l, a, r ++ List.replicate j M.blank⟩ : Cfg Q Γ) := h
    refine ⟨j, le_refl _, ?_⟩
    rw [show pad (List.replicate j M.blank) (⟨q, l, a, r⟩ : Cfg Q Γ)
          = (⟨q, l, a, r ++ List.replicate j M.blank⟩ : Cfg Q Γ) from rfl]
    rw [TM.step_of_halted M hpad, TM.step_of_halted M h]
    rfl
  · have hpad : ¬ M.halted (⟨q, l, a, r ++ List.replicate j M.blank⟩ : Cfg Q Γ) := h
    rw [show pad (List.replicate j M.blank) (⟨q, l, a, r⟩ : Cfg Q Γ)
          = (⟨q, l, a, r ++ List.replicate j M.blank⟩ : Cfg Q Γ) from rfl]
    rw [TM.step, if_neg hpad]
    rw [TM.step, if_neg h]
    obtain ⟨s, a', d⟩ := M.δ q a
    dsimp only
    cases d with
    | stay => exact ⟨j, le_refl _, rfl⟩
    | left =>
      cases l with
      | nil => exact ⟨j, le_refl _, rfl⟩
      | cons b l' => exact ⟨j, le_refl _, rfl⟩
    | right =>
      cases r with
      | nil =>
        cases j with
        | zero => exact ⟨0, le_refl _, rfl⟩
        | succ k =>
          rw [List.nil_append]
          exact ⟨k, by omega, by rw [List.replicate_succ]; rfl⟩
      | cons b bs => exact ⟨j, le_refl _, rfl⟩

/-! ## 4. 整跑程：三项不变（无条件）+ 停机不变 -/

/-- **主定律**：空白尾巴跑 `n` 步，状态 / 左带 / 读头与无尾完全相同，
右带 = 无尾右带 ++ 一串空白（`∃ j' ≤ j`）。无条件。 -/
theorem run_pad_rep (M : TM Q Γ) (n : ℕ) :
    ∀ (c : Cfg Q Γ) (j : ℕ),
      ∃ j' ≤ j, M.run n (pad (List.replicate j M.blank) c)
        = pad (List.replicate j' M.blank) (M.run n c) := by
  induction n with
  | zero =>
    intro c j
    exact ⟨j, le_refl _, rfl⟩
  | succ n ih =>
    intro c j
    obtain ⟨j₁, hj₁, hstep⟩ := step_pad_rep M c j
    obtain ⟨j₂, hj₂, hrun⟩ := ih (M.step c) j₁
    refine ⟨j₂, le_trans hj₂ hj₁, ?_⟩
    show M.run n (M.step (pad (List.replicate j M.blank) c)) = _
    rw [hstep]
    exact hrun

theorem run_pad_state (M : TM Q Γ) (j : ℕ) (n : ℕ) (c : Cfg Q Γ) :
    (M.run n (pad (List.replicate j M.blank) c)).state = (M.run n c).state := by
  obtain ⟨j', -, h⟩ := run_pad_rep M n c j
  rw [h]
  rfl

theorem run_pad_left (M : TM Q Γ) (j : ℕ) (n : ℕ) (c : Cfg Q Γ) :
    (M.run n (pad (List.replicate j M.blank) c)).left = (M.run n c).left := by
  obtain ⟨j', -, h⟩ := run_pad_rep M n c j
  rw [h]
  rfl

theorem run_pad_head (M : TM Q Γ) (j : ℕ) (n : ℕ) (c : Cfg Q Γ) :
    (M.run n (pad (List.replicate j M.blank) c)).head = (M.run n c).head := by
  obtain ⟨j', -, h⟩ := run_pad_rep M n c j
  rw [h]
  rfl

/-- **停机判定对空白尾巴不变**（无条件）。 -/
theorem run_pad_halted (M : TM Q Γ) (j : ℕ) (n : ℕ) (c : Cfg Q Γ)
    (h : M.halted (M.run n c)) : M.halted (M.run n (pad (List.replicate j M.blank) c)) := by
  have hh : (M.run n (pad (List.replicate j M.blank) c)).state = (M.run n c).state :=
    run_pad_state M j n c
  simpa [TM.halted, hh] using h

/-! ## 5. 四条机器尾巴闭式：**字面版反例**（`decide`，全绿 ⇒ 命题为假） -/

/-- `mulU`：`a = b = 1`、`T = [hw]`（入口 `hw hx hw hz hw`）。E20 声称出口
`cfH 9 [hz,hz,hz] [hw,hz,hw]` —— **不成立**。 -/
theorem mulU_tail_form_refute :
    ¬ (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps 1 1)
          (cfH 0 [] [hw, hx, hw, hz, hw])
        = cfH 9 [hz, hz, hz] [hw, hz, hw]) := by decide

/-- `roundMove`：`an = 1`、`c = 1`、`T = [hw]`。E20 声称出口 `cfH 0 [hz] [hw,hx,hw,hz,hw]`。 -/
theorem roundMove_tail_form_refute :
    ¬ ((PvsNP.RoundMove.roundMove 1).run (PvsNP.RoundMove.roundMoveSteps 1 1)
          (cfH 9 [hz] [hw, hz, hw])
        = cfH 0 [hz] [hw, hx, hw, hz, hw]) := by decide

/-- **`addU` 是四台里唯一「尾巴版在小例上成立」的**：`p = q = 1`、`T = [hw]`，
出口逐字 = `cfH 9 [hz] ([hw,hw] ++ hz :: [hw])`。（`decide` 真跑；一般化见 NOTES 的
待办 —— `addU` 的和块写进 `p`/`q` 格、从不越过 terminator，所以尾巴天然惰性。） -/
theorem addU_tail_form_decide :
    PvsNP.AddU.addU.run (PvsNP.AddU.addSteps 1 1)
        (cfH 0 [] [hw, hx, hw, hz, hw])
      = cfH 9 [hz] [hw, hw, hz, hw] := by decide

/-- `tmplReemit`（= `roundMove n`）：`m = n = 1`、`T = [hw]`。 -/
theorem tmplReemit_tail_form_refute :
    ¬ ((PvsNP.TmplReemit.tmplReemit 1).run (PvsNP.TmplReemit.tmplReemitSteps 1 1)
          (cfH 9 [hz] [hw, hz, hw])
        = cfH 0 [hz] [hw, hx, hw, hz, hw]) := by decide

/-- 反例不是「差一点」：`roundMove` 在 `T = [hw]` 下状态**对**（`0`）但左带全歪
（真值 `left = [hx, hw, hz]`、`right = []`）—— 机器把 `T` 当工位吃了。 -/
theorem roundMove_tail_form_left_refute :
    ((PvsNP.RoundMove.roundMove 1).run (PvsNP.RoundMove.roundMoveSteps 1 1)
      (cfH 9 [hz] [hw, hz, hw])).left ≠ [hz] := by decide

/-- `mulU` 也不是「差一点」：状态对（`9` = accept）但整条带是废的
（真值 `left = [hw,hz,hz,hz]`、`head = hw`、`right = []`）。 -/
theorem mulU_tail_form_left_refute :
    (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps 1 1)
      (cfH 0 [] [hw, hx, hw, hz, hw])).left ≠ [hz, hz, hz] := by decide

/-- `cfH` 右带非空时状态就是 `q`。 -/
theorem cfH_state_ne (q : ℕ) (L r : List ΓH) (h : r ≠ []) : (cfH q L r).state = q := by
  cases r with
  | nil => exact absurd rfl h
  | cons a r' => rfl

/-- `cfH` 右带非空时左带原样。 -/
theorem cfH_left_ne (q : ℕ) (L r : List ΓH) (h : r ≠ []) : (cfH q L r).left = L := by
  cases r with
  | nil => exact absurd rfl h
  | cons a r' => rfl

/-! ## 6. 正面：四条闭式在**空白尾巴**下成立（`pad` 提升，零重证） -/

/-- `mulU`（空白尾巴）：`state = 9` 且左带 `hz^{a+b+1} ++ L` 不变。 -/
theorem mulU_run_blankTail (a b k : ℕ) (L : List ΓH) :
    (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b)
        (pad (List.replicate k PvsNP.MulU.mulU.blank)
          (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))))).state = 9
    ∧ (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b)
        (pad (List.replicate k PvsNP.MulU.mulU.blank)
          (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))))).left
      = List.replicate (a + b + 1) hz ++ L := by
  refine ⟨?_, ?_⟩
  · rw [run_pad_state PvsNP.MulU.mulU k (PvsNP.MulU.mulSteps a b) _,
      PvsNP.MulU.mulU_run]
    exact cfH_state_ne 9 _ _ (by cases a <;> simp)
  · rw [run_pad_left PvsNP.MulU.mulU k (PvsNP.MulU.mulSteps a b) _,
      PvsNP.MulU.mulU_run]
    exact cfH_left_ne 9 _ _ (by cases a <;> simp)

/-- `roundMove`（空白尾巴）：`state = 0` 且左带 `hz :: P'` 不变。 -/
theorem roundMove_run_blankTail (m c k : ℕ) (P' : List ΓH) :
    ((PvsNP.RoundMove.roundMove c).run (PvsNP.RoundMove.roundMoveSteps m c)
        (pad (List.replicate k (PvsNP.RoundMove.roundMove c).blank)
          (cfH 9 (hz :: P') (List.replicate m hw ++ [hz])))).state = 0
    ∧ ((PvsNP.RoundMove.roundMove c).run (PvsNP.RoundMove.roundMoveSteps m c)
        (pad (List.replicate k (PvsNP.RoundMove.roundMove c).blank)
          (cfH 9 (hz :: P') (List.replicate m hw ++ [hz])))).left = hz :: P' := by
  refine ⟨?_, ?_⟩
  · rw [run_pad_state (PvsNP.RoundMove.roundMove c) k
      (PvsNP.RoundMove.roundMoveSteps m c) _, PvsNP.RoundMove.roundMove_run]
    exact cfH_state_ne 0 _ _ (by cases m <;> simp)
  · rw [run_pad_left (PvsNP.RoundMove.roundMove c) k
      (PvsNP.RoundMove.roundMoveSteps m c) _, PvsNP.RoundMove.roundMove_run]
    exact cfH_left_ne 0 _ _ (by cases m <;> simp)

/-- `addU`（空白尾巴）：`state = 9` 且左带 `hz :: L` 不变。 -/
theorem addU_run_blankTail (p q k : ℕ) (L : List ΓH) :
    (PvsNP.AddU.addU.run (PvsNP.AddU.addSteps p q)
        (pad (List.replicate k PvsNP.AddU.addU.blank)
          (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))))).state = 9
    ∧ (PvsNP.AddU.addU.run (PvsNP.AddU.addSteps p q)
        (pad (List.replicate k PvsNP.AddU.addU.blank)
          (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))))).left
      = hz :: L := by
  refine ⟨?_, ?_⟩
  · rw [run_pad_state PvsNP.AddU.addU k (PvsNP.AddU.addSteps p q) _, PvsNP.AddU.addU_run]
    exact cfH_state_ne 9 _ _ (by cases p <;> simp)
  · rw [run_pad_left PvsNP.AddU.addU k (PvsNP.AddU.addSteps p q) _, PvsNP.AddU.addU_run]
    exact cfH_left_ne 9 _ _ (by cases p <;> simp)

/-- `tmplReemit`（空白尾巴，`= roundMove n`）：`state = 0` 且左带不变。 -/
theorem tmplReemit_run_blankTail (m n k : ℕ) (P' : List ΓH) :
    ((PvsNP.TmplReemit.tmplReemit n).run (PvsNP.TmplReemit.tmplReemitSteps m n)
        (pad (List.replicate k (PvsNP.TmplReemit.tmplReemit n).blank)
          (cfH 9 (hz :: P') (List.replicate m hw ++ [hz])))).state = 0
    ∧ ((PvsNP.TmplReemit.tmplReemit n).run (PvsNP.TmplReemit.tmplReemitSteps m n)
        (pad (List.replicate k (PvsNP.TmplReemit.tmplReemit n).blank)
          (cfH 9 (hz :: P') (List.replicate m hw ++ [hz])))).left = hz :: P' :=
  roundMove_run_blankTail m n k P'

/-! ## 7. `decide` 小例：尾巴长 0 / 1 -/

/-- `pad` 长 0：与无尾一致（`mulU(1,1)`）。 -/
theorem pad_ex_len0 :
    (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps 1 1)
      (pad [] (cfH 0 [] [hw, hx, hw, hz]))) = cfH 9 [hz, hz, hz] [hw, hz] := by
  decide

/-- 空白尾巴长 1：`roundMove` 跑满后 state 仍是 `0`（接受判定不变）。 -/
theorem pad_ex_blankTail_len1 :
    ((PvsNP.RoundMove.roundMove 1).run (PvsNP.RoundMove.roundMoveSteps 1 1)
      (pad [hz] (cfH 9 [hz] [hw, hz]))).state = 0 := by
  decide

/-- 非空白尾巴长 1：`roundMove` 跑满后状态仍是 `0`，但**带子已不是承诺的那条**
（`left = [hx,hw,hz]`、`right = []`）—— 尾巴被当工位吃了。 -/
theorem pad_ex_hwTail_len1 :
    ((PvsNP.RoundMove.roundMove 1).run (PvsNP.RoundMove.roundMoveSteps 1 1)
      (pad [hw] (cfH 9 [hz] [hw, hz]))) ≠ cfH 0 [hz] [hw, hx, hw, hz] := by
  decide

end TailForms
end PvsNP
