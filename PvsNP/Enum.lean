import PvsNP.Counter

/-!
# 枚举机：加一 + 溢出即停

`incTM` 只会加一次。要把 `2^m` 个候选走一遍，需要「加完自动回到加一态」的循环机，
并在进位溢出时停下（说明所有候选都试过了）。

`enumTM` 用 4 个状态：

* `0` 加一（跟 `incTM` 的加一态完全一样）
* `1` 加一完成 → 回到 `0`（这一步就是「循环」）
* `3` 接受 = 枚举完毕（进位溢出，说明计数器已经数满一圈）
* `2` 拒绝（留空未用，充数）

本文件证明：

* `enumTM_carry`：低位 `j` 个 1 跟一个 0 → 跑 `j+3` 步（加一 `j+2` 步 + 循环 1 步），
  回到加一态，计数器已加一，**带子长度不变**
* `enumTM_overflow`：全 1 → 跑 `j+2` 步进接受态（枚举完毕）
* 两条空间引理：整个循环过程中格数不增

判据：`lake env lean PvsNP/Enum.lean` 零报错、无 sorryAx。

> 🔴 **2026-11-25 更正（重要）**：`enumTM` **枚举不了 `2^m` 个候选**。
> 实测（`lake env lean` 直接跑，不是推理）：m=2 时 `enumTM.run 8 (init 2)` 已经是接受态，
> 它只走过 `01 → 10` 两个值。原因是加一完成后**不回最低位**，最低位再也回不到 1，
> 于是它会数 `1, 2, 4, 8, …`（每次只有一个 1）。
> **要枚举请用 `PvsNP/CountFix.lean` 的 `countTM`**：
> `CountRun.run_inc`（一轮 ≤ `2m+6` 步）、`CountBits.run_enum`（第 k 个候选 = k 的二进制）、
> `CountBits.incN_zero_overflow`（走满 `2^m` 轮必溢出）。
> 本文件里的 `enumTM_carry` / `enumTM_overflow` 只是**这台机器自己**的性质，仍然成立，
> 但不要拿它当「枚举器正确性」用（目前除本文件外没有别的文件引用 `enumTM`）。
-/

namespace PvsNP

/-- 枚举机：加一 → 完成 → 回加一；溢出 → 接受。 -/
def enumTM : TM (Fin 4) (Option Bool) where
  start := 0
  accept := 3
  reject := 2
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then
      match g with
      | some false => (1, some true, Dir.stay)
      | some true => (0, some false, Dir.right)
      | none => (3, none, Dir.stay)
    else if q = 1 then (0, g, Dir.stay)
    else (q, g, Dir.stay)

/-- 头下是 0：写成 1，进入「完成」态。 -/
theorem enumTM_step_zero (L R : List (Option Bool)) :
    enumTM.run 1 ⟨0, L, some false, R⟩ = ⟨1, L, some true, R⟩ := by
  simp [TM.run, TM.step, TM.halted, enumTM, TM.move]

/-- 头下是 1、右边还有格子：写 0，向右进位。 -/
theorem enumTM_step_one (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)) :
    enumTM.run 1 ⟨0, L, some true, g :: R⟩ = ⟨0, some false :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, enumTM, TM.move]

/-- 头下是 1、右边没了：写 0，向右出新空白格。 -/
theorem enumTM_step_one_end (L : List (Option Bool)) :
    enumTM.run 1 ⟨0, L, some true, []⟩ = ⟨0, some false :: L, none, []⟩ := by
  simp [TM.run, TM.step, TM.halted, enumTM, TM.move]

/-- 头下是空白：进位溢出 → 接受（枚举完毕）。 -/
theorem enumTM_step_overflow (L R : List (Option Bool)) :
    enumTM.run 1 ⟨0, L, none, R⟩ = ⟨3, L, none, R⟩ := by
  simp [TM.run, TM.step, TM.halted, enumTM, TM.move]

/-- 「完成」态回到「加一」态：这就是循环。 -/
theorem enumTM_step_loop (L R : List (Option Bool)) (g : Option Bool) :
    enumTM.run 1 ⟨1, L, g, R⟩ = ⟨0, L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, enumTM, TM.move]

/-- **加一 + 循环**：低位 `j` 个 1 跟一个 0，跑 `j+3` 步回到加一态，计数器已加一，长度不变。 -/
theorem enumTM_carry (L : List (Option Bool)) (R : List (Option Bool)) :
    ∀ j : ℕ,
      enumTM.run (j + 3) ⟨0, L, some true, List.replicate j (some true) ++ some false :: R⟩ =
        ⟨0, List.replicate (j + 1) (some false) ++ L, some true, R⟩
  | 0 => by
    simp [TM.run, TM.step, TM.halted, enumTM, TM.move]
  | j + 1 => by
    have hstep := enumTM_step_one L (some true) (List.replicate j (some true) ++ some false :: R)
    rw [List.replicate_succ, List.cons_append]
    rw [show j + 1 + 3 = 1 + (j + 3) by omega, TM.run_add, hstep]
    rw [enumTM_carry (some false :: L) R j, replicate_append_cons]
    conv_rhs => rw [replicate_succ_append]

/-- **溢出即接受**：头下是 1、右边还有 `j` 个 1（共 `j+1` 位全 1），跑 `j+2` 步进接受态。 -/
theorem enumTM_overflow (L : List (Option Bool)) :
    ∀ j : ℕ,
      enumTM.run (j + 2) ⟨0, L, some true, List.replicate j (some true)⟩ =
        ⟨3, List.replicate (j + 1) (some false) ++ L, none, []⟩
  | 0 => by
    simp [TM.run, TM.step, TM.halted, enumTM, TM.move]
  | j + 1 => by
    have hstep := enumTM_step_one L (some true) (List.replicate j (some true))
    rw [List.replicate_succ]
    rw [show j + 1 + 2 = 1 + (j + 2) by omega, TM.run_add, hstep]
    rw [enumTM_overflow (some false :: L) j, replicate_append_cons]
    conv_rhs => rw [replicate_succ_append]

/-- 加一 + 循环不涨空间。 -/
theorem enumTM_carry_space (L : List (Option Bool)) (R : List (Option Bool)) (j : ℕ) :
    (enumTM.run (j + 3) ⟨0, L, some true,
        List.replicate j (some true) ++ some false :: R⟩).space =
      (⟨0, L, some true,
        List.replicate j (some true) ++ some false :: R⟩ : Cfg (Fin 4) (Option Bool)).space := by
  rw [enumTM_carry]
  simp [Cfg.space, List.length_replicate, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- 溢出路径最多多用 **1 格**（走出新空白格的那一格，而且这一步不写东西）。 -/
theorem enumTM_overflow_space_le (L : List (Option Bool)) (j : ℕ) :
    (enumTM.run (j + 2) ⟨0, L, some true, List.replicate j (some true)⟩).space ≤
      (⟨0, L, some true, List.replicate j (some true)⟩ : Cfg (Fin 4) (Option Bool)).space + 1 := by
  rw [enumTM_overflow]
  simp [Cfg.space, List.length_replicate]
  omega

end PvsNP

#print axioms PvsNP.enumTM_carry
#print axioms PvsNP.enumTM_overflow
#print axioms PvsNP.enumTM_carry_space
#print axioms PvsNP.enumTM_overflow_space_le
