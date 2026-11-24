import PvsNP.PowerBudget

/-!
# 幂打印机（brick 3）：计数器驱动的加倍

缺的那块是「**连跑 `m` 轮加倍**」的机器。这里加一个**一元计数器**：
带子最左端放 `H^m`（`cH`），右面接 `1` 块，最右端是读头所在的空白。

一轮的做法（读头始终在最右空白处进出）：

1. **扫描**（状态 1）：往左扫，扫过 `X`/`C` 标记，撞到 `1` 就把它改写成 `X`（状态 2），
   再跑到最右端写一个 `C`（状态 0 → 回到最右空白）
2. 反复第 1 步，直到 `1` 用完，扫描直接撞到那串 `H`（状态 3）
3. **复位**（状态 4）：从最右端往左把 `X`、`C` 全改回 `1`，撞到 `H` 就消费它（写成 `1`）
4. 状态 5 跑回最右端，回到状态 0 开始下一轮

块长递推 `b ↦ 2b + 1`；计数器用完（扫描撞到最左端空白）就接受。

状态：`0` 左退进扫描、`1` 扫描、`2` 右行写 `C`、`3` 右行去复位、`4` 复位、
`5` 右行回扫描、`6` 接受、`7` 拒绝。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 状态集。 -/
abbrev PowQ : Type := Fin 8

/-- 幂打印机。 -/
def powTM : TM PowQ Γ₅ where
  start := ⟨0, by decide⟩
  accept := ⟨6, by decide⟩
  reject := ⟨7, by decide⟩
  blank := 0
  inp := fun b => if b then c1 else cX
  δ := fun q g =>
    if q.val = 0 then
      -- 左退一格，进扫描
      (⟨1, by decide⟩, g, Dir.left)
    else if q.val = 1 then
      -- 扫描：`1` 标记成 `X` 并右行；`H` 说明块耗尽 → 去复位；空白说明计数器空了 → 接受
      (if g = c1 then (⟨2, by decide⟩, cX, Dir.right)
       else if g = cH then (⟨3, by decide⟩, cH, Dir.right)
       else if g = 0 then (⟨6, by decide⟩, g, Dir.stay)
       else (⟨1, by decide⟩, g, Dir.left))
    else if q.val = 2 then
      -- 右行：撞到空白写一个 `C`，回状态 0（左退一格进扫描）
      (if g = 0 then (⟨0, by decide⟩, cC, Dir.right) else (⟨2, by decide⟩, g, Dir.right))
    else if q.val = 3 then
      -- 右行去复位：撞到空白后左退一格
      (if g = 0 then (⟨4, by decide⟩, g, Dir.left) else (⟨3, by decide⟩, g, Dir.right))
    else if q.val = 4 then
      -- 复位：`X`、`C` 改回 `1`；撞到 `H` 消费成 `1` 并转「回扫描」
      (if g = cX then (⟨4, by decide⟩, c1, Dir.left)
       else if g = cC then (⟨4, by decide⟩, c1, Dir.left)
       else if g = cH then (⟨5, by decide⟩, c1, Dir.right)
       else (⟨4, by decide⟩, g, Dir.left))
    else if q.val = 5 then
      -- 右行回扫描：撞到空白回状态 0
      (if g = 0 then (⟨0, by decide⟩, g, Dir.stay) else (⟨5, by decide⟩, g, Dir.right))
    else (q, g, Dir.stay)

namespace PowStep

theorem halted_0 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ powTM.halted (Cfg.mk ⟨0, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [powTM])

theorem halted_1 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ powTM.halted (Cfg.mk ⟨1, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [powTM])

theorem halted_2 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ powTM.halted (Cfg.mk ⟨2, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [powTM])

theorem halted_3 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ powTM.halted (Cfg.mk ⟨3, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [powTM])

theorem halted_4 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ powTM.halted (Cfg.mk ⟨4, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [powTM])

theorem halted_5 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ powTM.halted (Cfg.mk ⟨5, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [powTM])

/-- 状态 0：一律左移进扫描。 -/
theorem step0 (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    powTM.step (Cfg.mk ⟨0, by decide⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨1, by decide⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨1, by decide⟩ l' b (g :: r)) := by
  have hnh := halted_0 (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, TM.move]
  cases l <;> rfl

/-- 状态 1、记号 `1`：标成 `X`、右移。 -/
theorem step1_one (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨1, by decide⟩ l c1 r) =
      Cfg.mk ⟨2, by decide⟩ (cX :: l) (r.headD 0) r.tail := by
  have hnh := halted_1 (l := l) (g := c1) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, TM.move]
  cases r <;> rfl

/-- 状态 1、计数器 `H`：转「去复位」、右移。 -/
theorem step1_H (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨1, by decide⟩ l cH r) =
      Cfg.mk ⟨3, by decide⟩ (cH :: l) (r.headD 0) r.tail := by
  have hnh := halted_1 (l := l) (g := cH) (r := r)
  have hc1 : cH ≠ c1 := by decide
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, hc1, TM.move]
  cases r <;> rfl

/-- 状态 1、空白：计数器空了 → 接受。 -/
theorem step1_blank (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨1, by decide⟩ l 0 r) =
      Cfg.mk ⟨6, by decide⟩ l 0 r := by
  have hnh := halted_1 (l := l) (g := 0) (r := r)
  have h01 : (0 : Γ₅) ≠ c1 := by decide
  have h0H : (0 : Γ₅) ≠ cH := by decide
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, h01, h0H, TM.move]

/-- 状态 1、标记符号：左移。 -/
theorem step1_other {g : Γ₅} (hg1 : g ≠ c1) (hgH : g ≠ cH) (hg0 : g ≠ 0)
    (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨1, by decide⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨1, by decide⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨1, by decide⟩ l' b (g :: r)) := by
  have hnh := halted_1 (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, hg1, hgH, hg0, TM.move]
  cases l <;> rfl

/-- 状态 2、空白：写一个 `C`、右移，回状态 0。 -/
theorem step2_blank (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨2, by decide⟩ l 0 r) =
      Cfg.mk ⟨0, by decide⟩ (cC :: l) (r.headD 0) r.tail := by
  have hnh := halted_2 (l := l) (g := 0) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, TM.move]
  cases r <;> rfl

/-- 状态 2、非空白：右移。 -/
theorem step2_right {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨2, by decide⟩ l g r) =
      Cfg.mk ⟨2, by decide⟩ (g :: l) (r.headD 0) r.tail := by
  have hnh := halted_2 (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, hg, TM.move]
  cases r <;> rfl

/-- 状态 3、空白：左退一格进复位。 -/
theorem step3_blank (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨3, by decide⟩ l 0 r) =
      (match l with
        | [] => Cfg.mk ⟨4, by decide⟩ [] 0 (0 :: r)
        | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b (0 :: r)) := by
  have hnh := halted_3 (l := l) (g := 0) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, TM.move]
  cases l <;> rfl

/-- 状态 3、非空白：右移。 -/
theorem step3_right {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨3, by decide⟩ l g r) =
      Cfg.mk ⟨3, by decide⟩ (g :: l) (r.headD 0) r.tail := by
  have hnh := halted_3 (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, hg, TM.move]
  cases r <;> rfl

/-- 状态 4、`X`：改回 `1`、左移。 -/
theorem step4_X (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨4, by decide⟩ l cX r) =
      (match l with
        | [] => Cfg.mk ⟨4, by decide⟩ [] 0 (c1 :: r)
        | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b (c1 :: r)) := by
  have hnh := halted_4 (l := l) (g := cX) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, TM.move]
  cases l <;> rfl

/-- 状态 4、`C`：改回 `1`、左移。 -/
theorem step4_C (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨4, by decide⟩ l cC r) =
      (match l with
        | [] => Cfg.mk ⟨4, by decide⟩ [] 0 (c1 :: r)
        | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b (c1 :: r)) := by
  have hnh := halted_4 (l := l) (g := cC) (r := r)
  have hCX : cC ≠ cX := by decide
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, hCX, TM.move]
  cases l <;> rfl

/-- 状态 4、`H`：消费成 `1`、右移，转「回扫描」。 -/
theorem step4_H (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨4, by decide⟩ l cH r) =
      Cfg.mk ⟨5, by decide⟩ (c1 :: l) (r.headD 0) r.tail := by
  have hnh := halted_4 (l := l) (g := cH) (r := r)
  have hHX : cH ≠ cX := by decide
  have hHC : cH ≠ cC := by decide
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, hHX, hHC, TM.move]
  cases r <;> rfl

/-- 状态 4、其它符号：左移。 -/
theorem step4_other {g : Γ₅} (hgX : g ≠ cX) (hgC : g ≠ cC) (hgH : g ≠ cH)
    (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨4, by decide⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨4, by decide⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b (g :: r)) := by
  have hnh := halted_4 (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, hgX, hgC, hgH, TM.move]
  cases l <;> rfl

/-- 状态 5、空白：回状态 0。 -/
theorem step5_blank (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨5, by decide⟩ l 0 r) =
      Cfg.mk ⟨0, by decide⟩ l 0 r := by
  have hnh := halted_5 (l := l) (g := 0) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, TM.move]

/-- 状态 5、非空白：右移。 -/
theorem step5_right {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨5, by decide⟩ l g r) =
      Cfg.mk ⟨5, by decide⟩ (g :: l) (r.headD 0) r.tail := by
  have hnh := halted_5 (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [powTM, ↓reduceIte, hg, TM.move]
  cases r <;> rfl

end PowStep

#print axioms PvsNP.PowStep.step0
#print axioms PvsNP.PowStep.step1_one
#print axioms PvsNP.PowStep.step1_H
#print axioms PvsNP.PowStep.step1_blank
#print axioms PvsNP.PowStep.step2_blank
#print axioms PvsNP.PowStep.step3_blank
#print axioms PvsNP.PowStep.step4_X
#print axioms PvsNP.PowStep.step4_H
#print axioms PvsNP.PowStep.step5_blank

end PvsNP
