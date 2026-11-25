import PvsNP.LogTMd

/-!
# 改写机（brick 7a）：`1^m # 0^n` → `H^{m+1} 1^n`

## 为什么需要它

`logTMd` 停机时带子是 `1^{j·d} # 0^{n+1}`，读头停在最右端那个空白上。
可是 `powTM` 要求读头**紧贴最后一个非空白格**（它状态 0 无条件左移一格，
状态 1 见空白就接受）——而图灵机不能缩带子，空白也看不见，
所以「读头走到真带尾」这件事机器自己办不到。两砖不能直接 `TM.seq`。

## 这台机器干的三件事（一趟走完）

1. **阶段 A**：从右端**向左**走，把死格 `0` 改写成 `1`，撞到分隔符 `#` 停
   （分隔符是天然界碑，不用数 `n`）
2. **阶段 B**：跨过 `#`，把计数器 `1` 改写成 `H`，撞到左端空白停
3. **阶段 C**：**向右**走到底，见空白就接受
   （此时左边已全非空白，第一个空白就是真末端）

结果带子 = `H^{m+1} 1^{n+1}`，读头紧贴末端 = `powTM` 的 `Pcfg (m+1) (n+1) 0`。
于是 `blk (m+1) (n+1) = 2^{m+1}(n+2) - 1 ≥ n^d`。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 状态集：`0` 阶段 A、`1` 阶段 B、`2` 阶段 C、`3` 接受、`4` 拒绝。 -/
abbrev RenQ : Type := Fin 5

/-- 改写机。 -/
def renTM : TM RenQ Γ₅ where
  start := ⟨0, by decide⟩
  accept := ⟨3, by decide⟩
  reject := ⟨4, by decide⟩
  blank := 0
  inp := fun b => if b then c1 else 0
  δ := fun q g =>
    if q.val = 0 then
      -- 阶段 A：空白（死格）改写成一元记号，左行；撞到分隔符跨过去
      if g = 0 then (⟨0, by decide⟩, c1, Dir.left)
      else if g = cH then (⟨1, by decide⟩, cH, Dir.left)
      else (⟨0, by decide⟩, g, Dir.left)
    else if q.val = 1 then
      -- 阶段 B：计数器 `1` 改写成 `H`，左行；撞到空白说明到左端，掉头右行
      if g = c1 then (⟨1, by decide⟩, cH, Dir.left)
      else if g = 0 then (⟨2, by decide⟩, cH, Dir.right)
      else (⟨1, by decide⟩, g, Dir.left)
    else if q.val = 2 then
      -- 阶段 C：右行到底；见空白接受
      (if g = 0 then (⟨3, by decide⟩, 0, Dir.stay) else (⟨2, by decide⟩, g, Dir.right))
    else (q, g, Dir.stay)

theorem ren_halted_0 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ renTM.halted (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [renTM])

theorem ren_halted_1 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ renTM.halted (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [renTM])

theorem ren_halted_2 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ renTM.halted (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [renTM])

namespace RenStep

theorem ne_10 : (⟨1, by decide⟩ : RenQ) ≠ ⟨0, by decide⟩ := by
  intro h; exact absurd (congrArg Fin.val h) (by decide)

theorem ne_20 : (⟨2, by decide⟩ : RenQ) ≠ ⟨0, by decide⟩ := by
  intro h; exact absurd (congrArg Fin.val h) (by decide)

theorem ne_21 : (⟨2, by decide⟩ : RenQ) ≠ ⟨1, by decide⟩ := by
  intro h; exact absurd (congrArg Fin.val h) (by decide)

theorem ne_c10 : (c1 : Γ₅) ≠ 0 := by decide

theorem ne_c1H : (c1 : Γ₅) ≠ cH := by decide

theorem ne_0H : (0 : Γ₅) ≠ cH := by decide

theorem ne_01 : (0 : Γ₅) ≠ c1 := by decide

/-- 阶段 A：读到死格空白 → 改写成 `1`，左行。 -/
theorem step0_blank (l r : List Γ₅) :
    renTM.step (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ l 0 r) =
      Cfg.mk (Q := RenQ) ⟨0, by decide⟩ l.tail (l.headD 0) (c1 :: r) := by
  have hnh := ren_halted_0 (l := l) (g := 0) (r := r)
  have h1 : ¬ ((0 : Γ₅) = cH) := ne_0H
  rw [TM.step, if_neg hnh]
  simp [renTM, ↓reduceIte, TM.move, h1]
  cases l <;> rfl

/-- 阶段 A：读到分隔符 → 跨过去，进阶段 B（左行）。 -/
theorem step0_sep (l r : List Γ₅) :
    renTM.step (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ l cH r) =
      Cfg.mk (Q := RenQ) ⟨1, by decide⟩ l.tail (l.headD 0) (cH :: r) := by
  have hnh := ren_halted_0 (l := l) (g := cH) (r := r)
  have hH0 : ¬ (cH = (0 : Γ₅)) := by decide
  rw [TM.step, if_neg hnh]
  simp [renTM, ↓reduceIte, hH0, TM.move]
  cases l <;> rfl

/-- 阶段 A：其它符号 → 原样留着，左行。 -/
theorem step0_other {g : Γ₅} (hg0 : g ≠ 0) (hgH : g ≠ cH) (l r : List Γ₅) :
    renTM.step (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ l g r) =
      Cfg.mk (Q := RenQ) ⟨0, by decide⟩ l.tail (l.headD 0) (g :: r) := by
  have hnh := ren_halted_0 (l := l) (g := g) (r := r)
  rw [TM.step, if_neg hnh]
  simp [renTM, ↓reduceIte, hg0, hgH, TM.move]
  cases l <;> rfl

/-- 阶段 B：读到计数器 `1` → 改写成 `H`，左行。 -/
theorem step1_one (l r : List Γ₅) :
    renTM.step (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ l c1 r) =
      Cfg.mk (Q := RenQ) ⟨1, by decide⟩ l.tail (l.headD 0) (cH :: r) := by
  have hnh := ren_halted_1 (l := l) (g := c1) (r := r)
  rw [TM.step, if_neg hnh]
  simp [renTM, ↓reduceIte, ne_10, TM.move]
  cases l <;> rfl

/-- 阶段 B：读到左端空白 → 把它写成 `H`（并进计数器）、掉头右行，进阶段 C。 -/
theorem step1_blank (l r : List Γ₅) :
    renTM.step (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ l 0 r) =
      Cfg.mk (Q := RenQ) ⟨2, by decide⟩ (cH :: l) (r.headD 0) r.tail := by
  have hnh := ren_halted_1 (l := l) (g := 0) (r := r)
  rw [TM.step, if_neg hnh]
  simp [renTM, ↓reduceIte, ne_01, ne_10, TM.move]
  cases r <;> rfl

/-- 阶段 B：其它符号 → 原样留着，左行。 -/
theorem step1_other {g : Γ₅} (hg1 : g ≠ c1) (hg0 : g ≠ 0) (l r : List Γ₅) :
    renTM.step (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ l g r) =
      Cfg.mk (Q := RenQ) ⟨1, by decide⟩ l.tail (l.headD 0) (g :: r) := by
  have hnh := ren_halted_1 (l := l) (g := g) (r := r)
  rw [TM.step, if_neg hnh]
  simp [renTM, ↓reduceIte, hg1, hg0, TM.move]
  cases l <;> rfl

/-- 阶段 C：见空白 → 接受。 -/
theorem step2_blank (l r : List Γ₅) :
    renTM.step (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ l 0 r) = Cfg.mk (Q := RenQ) ⟨3, by decide⟩ l 0 r := by
  have hnh := ren_halted_2 (l := l) (g := 0) (r := r)
  rw [TM.step, if_neg hnh]
  simp [renTM, ↓reduceIte, ne_20, ne_21, TM.move]

/-- 阶段 C：非空白 → 原样留着，右行。 -/
theorem step2_right {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅) :
    renTM.step (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ l g r) =
      Cfg.mk (Q := RenQ) ⟨2, by decide⟩ (g :: l) (r.headD 0) r.tail := by
  have hnh := ren_halted_2 (l := l) (g := g) (r := r)
  rw [TM.step, if_neg hnh]
  simp [renTM, ↓reduceIte, hg, ne_20, ne_21, TM.move]
  cases r <;> rfl

end RenStep

end PvsNP
