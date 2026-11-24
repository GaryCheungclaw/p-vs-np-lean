import PvsNP.SumFin

/-!
# 二进制计数器（候选枚举的第一步）

枚举 `2^m` 个候选证书，第一件事是「把计数器加一」。计数器放在头下开始、**低位在前**，
向右进位。本文件造这台机器并证明它真的就是加一：

* `incTM`：3 个状态（`0` 加一 / `1` 完成 / `2` 溢出），字母表 `Option Bool`（`none` = 空白）
* `incTM_carry`：低位有 `j` 个 1 再跟一个 0 时，跑 `j+1` 步把 `j` 个 1 全部清成 0、
  下一个 0 变 1，**带子长度不变**
* `incTM_overflow`：全是 1（`j` 位）时，跑 `j+2` 步进拒绝态（进位溢出，得换下一块）

为什么先要它：`q.eval n` 位计数器走遍全部 `2^(q.eval n)` 个候选，靠的就是反复加一；
「加一不涨空间」这一条是整台机器空间账的地基。

判据：`lake env lean PvsNP/Counter.lean` 零报错、无 sorryAx。
-/

namespace PvsNP

/-- 加一机器：低位在头下，向右进位。 -/
def incTM : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then
      match g with
      | some false => (1, some true, Dir.stay)
      | some true => (0, some false, Dir.right)
      | none => (2, none, Dir.stay)
    else (q, g, Dir.stay)

/-- 头下是 0：一步变 1，完成。 -/
theorem incTM_step_zero (L R : List (Option Bool)) :
    incTM.run 1 ⟨0, L, some false, R⟩ = ⟨1, L, some true, R⟩ := by
  simp [TM.run, TM.step, TM.halted, incTM, TM.move]

/-- 头下是 1、右边还有格子：写 0，向右进一位（继续进位）。 -/
theorem incTM_step_one (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)) :
    incTM.run 1 ⟨0, L, some true, g :: R⟩ = ⟨0, some false :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, incTM, TM.move]

/-- 头下是 1、右边没了：写 0、向右出新格（空白），下一格看到的必然是空白。 -/
theorem incTM_step_one_end (L : List (Option Bool)) :
    incTM.run 1 ⟨0, L, some true, []⟩ = ⟨0, some false :: L, none, []⟩ := by
  simp [TM.run, TM.step, TM.halted, incTM, TM.move]

/-- 头下是空白：进位溢出，进拒绝态。 -/
theorem incTM_step_blank (L R : List (Option Bool)) :
    incTM.run 1 ⟨0, L, none, R⟩ = ⟨2, L, none, R⟩ := by
  simp [TM.run, TM.step, TM.halted, incTM, TM.move]

/-- 列表辅助：`replicate (n+1) a ++ l = a :: (replicate n a ++ l)`。 -/
theorem replicate_succ_append {α : Type} (n : ℕ) (a : α) (l : List α) :
    List.replicate (n + 1) a ++ l = a :: (List.replicate n a ++ l) := by
  rw [List.replicate_succ, List.cons_append]

/-- 列表辅助：`replicate n a ++ a :: l = a :: (replicate n a ++ l)`。 -/
theorem replicate_append_cons {α : Type} (n : ℕ) (a : α) (l : List α) :
    List.replicate n a ++ a :: l = a :: (List.replicate n a ++ l) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih, List.cons_append]

/-- **进位主引理**：头下是 1、右边再跟 `j` 个 1 和一个 0 时，跑 `j+2` 步：
`j+1` 个 1 全部清成 0、那个 0 变 1，带子长度不变。 -/
theorem incTM_carry (L : List (Option Bool)) (R : List (Option Bool)) :
    ∀ j : ℕ,
      incTM.run (j + 2) ⟨0, L, some true, List.replicate j (some true) ++ some false :: R⟩ =
        ⟨1, List.replicate (j + 1) (some false) ++ L, some true, R⟩
  | 0 => by
    have h := incTM_step_one L (some false) R
    show incTM.run (1 + 1) ⟨0, L, some true, some false :: R⟩ = _
    rw [TM.run_add, h, incTM_step_zero]
    simp
  | j + 1 => by
    have hstep := incTM_step_one L (some true) (List.replicate j (some true) ++ some false :: R)
    rw [List.replicate_succ, List.cons_append]
    rw [show j + 1 + 2 = 1 + (j + 2) by omega, TM.run_add, hstep]
    rw [incTM_carry (some false :: L) R j, replicate_append_cons]
    conv_rhs => rw [replicate_succ_append]

/-- **溢出**：头下是 1、右边还有 `j` 个 1（一共 `j+1` 位全 1）时，跑 `j+2` 步进拒绝态。
（不含停机后的空转步：`j+1` 次进位 + 1 次溢出判定。） -/
theorem incTM_overflow (L : List (Option Bool)) :
    ∀ j : ℕ,
      incTM.run (j + 2) ⟨0, L, some true, List.replicate j (some true)⟩ =
        ⟨2, List.replicate (j + 1) (some false) ++ L, none, []⟩
  | 0 => by
    simp [TM.run, TM.step, TM.halted, incTM, TM.move]
  | j + 1 => by
    have hstep := incTM_step_one L (some true) (List.replicate j (some true))
    rw [List.replicate_succ]
    rw [show j + 1 + 2 = 1 + (j + 2) by omega, TM.run_add, hstep]
    rw [incTM_overflow (some false :: L) j, replicate_append_cons]
    conv_rhs => rw [replicate_succ_append]

/-- **加一不涨空间**（进位路径）：初始格数与结束格数完全相同。 -/
theorem incTM_carry_space (L : List (Option Bool)) (R : List (Option Bool)) (j : ℕ) :
    (incTM.run (j + 2) ⟨0, L, some true,
        List.replicate j (some true) ++ some false :: R⟩).space =
      (⟨0, L, some true,
        List.replicate j (some true) ++ some false :: R⟩ : Cfg (Fin 3) (Option Bool)).space := by
  rw [incTM_carry]
  simp [Cfg.space, List.length_replicate, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end PvsNP

#print axioms PvsNP.incTM_carry
#print axioms PvsNP.incTM_overflow
#print axioms PvsNP.incTM_carry_space
