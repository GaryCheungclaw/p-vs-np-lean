/-
# L13y · 计数器递增段：`w := w + 1`

本文件**只新建**，不改任何已有文件（`realTM15w` / `delta15w` 原封不动）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 口径（先写死）

- 本卡**只做「加一」这个动作本身**：带面上的逐位进位。
  **不含环终止判据**（`w < ?` 的比较 / `while` 的退出条件），那是下一张卡。
- **溢出行为显式定义**：`incrW` 内部走 `None` 时（前 `w` 格全是 `z1`，
  或字段不满 `w` 格）**保持原值返回**（不写、不截断、不抛错）。
  即 `incrW (scratchW w (2^w - 1) ++ rest) w = scratchW w (2^w - 1) ++ rest`
  （`incrW_overflow`）。机器上对应「撞空白后进恒等态」，本卡不接 ±1 溢出到下一层。

## 结果

1. **纯函数层**：`incrW`（LSB 在前，逐位 `z1→z0` 继续、`z0→z1` 收官）；
   `incrW_scratchW`：`k+1 < 2^w` 时把字段写成 `k+1` 的编码；`incrW_spec` 读回 `some (k+1)`。
2. **机器段**：独立进位机 `incrTM`（`Fin 5` 态，同一带 zipper 布局），
   `w=4` 上 `k=0`（3 步）与 `k=1`（5 步）两个具体实例跑通、读回 `some 1` / `some 2`。
   ⚠️ 如实说明：**没有**把这段拼进 `realTM15w`（`Fin 108` 无空态，拼接要状态嵌入
   `Fin 108 → Fin 111` + 跑程模拟，超出本卡 20 分钟预算）；差的就是这一步嵌入。
3. **数字**：`incrW` 在 `k=0..3` 读回 `1/2/3/4`；`w=4,k=15` 溢出 → 保持 `15`；
   `(1:ℕ) ≠ 0`、`(4:ℕ) ≠ 3`、`3 ≠ 5`（两实例步数）。
-/

import PvsNP.SavitchScratchDone
import PvsNP.SavitchWField
import PvsNP.SavitchScratchW

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchIncrW

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCounterAudit

/-! ## §1 带面 `sgOf ∘ symOf = id`（把 `Alph` 字段翻回 `SG` 再走进位） -/

theorem map_sgOf_symOf (l : List SG) : (l.map symOf).map sgOf = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sgOf_symOf, ih]

/-- `scratchW` 的字段部分翻回 `SG` 就是 `wField`。 -/
theorem scratchW_map_sgOf (w k : ℕ) : (scratchW w k).map sgOf = wField w k := by
  show ((wField w k).map symOf).map sgOf = wField w k
  exact map_sgOf_symOf (wField w k)

/-! ## §2 纯函数层：`incrW`（进位；溢出/非位 → 保持原值） -/

/-- **带面 +1**：前 `w` 格逐位加一（LSB 在前）。
    - 遇 `z0`：写 `z1` 收官；
    - 遇 `z1`：写 `z0` 继续进位；
    - 前 `w` 格全 `z1`（溢出）或字段不满 / 含非位符号：**原值不动**（`none` 分支）。 -/
def incrW (l : List Alph) (w : ℕ) : List Alph :=
  match incScan ((l.take w).map sgOf) with
  | some f => f.map symOf ++ l.drop w
  | none => l

/-- **溢出点（`w` 位全 1）**：`incScan` 跑出字段 → `none`。 -/
theorem incScan_allOnes : ∀ w : ℕ, incScan (cField w (2 ^ w - 1)) = none
  | 0 => rfl
  | w + 1 => by
      rw [cField_succ]
      have hbit : bitAt (2 ^ (w + 1) - 1) 0 = SG.z1 := by
        rw [bitAt_zero, pow_succ]
        have hp : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        have hmod : (2 ^ w * 2 - 1) % 2 = 1 := by omega
        simp [hmod]
      have hdiv : (2 ^ (w + 1) - 1) / 2 = 2 ^ w - 1 := by
        rw [pow_succ]
        have hp : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        omega
      rw [hbit, hdiv]
      simp [incScan, incScan_allOnes w]

/-- **验收（核心）**：`k+1 < 2^w` 时，字段 `k` 加一恰是字段 `k+1`，余下带面不动。 -/
theorem incrW_scratchW (rest : List Alph) (w k : ℕ) (hk : k + 1 < 2 ^ w) :
    incrW (scratchW w k ++ rest) w = scratchW w (k + 1) ++ rest := by
  unfold incrW
  have htake : (scratchW w k ++ rest).take w = scratchW w k := by
    calc (scratchW w k ++ rest).take w
        = (scratchW w k ++ rest).take (scratchW w k).length := by rw [scratchW_len]
      _ = scratchW w k := List.take_left
  have hdrop : (scratchW w k ++ rest).drop w = rest := by
    calc (scratchW w k ++ rest).drop w
        = (scratchW w k ++ rest).drop (scratchW w k).length := by rw [scratchW_len]
      _ = rest := List.drop_left
  have hscan : incScan (wField w k) = some (wField w (k + 1)) := by
    rw [wField_eq_cField, wField_eq_cField]
    exact depthInc_one w k hk
  rw [htake, scratchW_map_sgOf, hscan, hdrop]
  rfl

/-- **验收（读回）**：加一后按 `w` 位读回 `some (k+1)`。 -/
theorem incrW_spec (rest : List Alph) (w k : ℕ) (hk : k + 1 < 2 ^ w) :
    readScratchW (incrW (scratchW w k ++ rest) w) w = some (k + 1) := by
  rw [incrW_scratchW rest w k hk]
  exact readScratchW_read rest w (k + 1) hk

/-- **溢出显式**：全 `z1` 字段加一 = **原值保持**（不改带面）。 -/
theorem incrW_overflow (rest : List Alph) (w : ℕ) :
    incrW (scratchW w (2 ^ w - 1) ++ rest) w = scratchW w (2 ^ w - 1) ++ rest := by
  unfold incrW
  have htake : (scratchW w (2 ^ w - 1) ++ rest).take w = scratchW w (2 ^ w - 1) := by
    calc (scratchW w (2 ^ w - 1) ++ rest).take w
        = (scratchW w (2 ^ w - 1) ++ rest).take (scratchW w (2 ^ w - 1)).length := by
          rw [scratchW_len]
      _ = scratchW w (2 ^ w - 1) := List.take_left
  have hscan : incScan (wField w (2 ^ w - 1)) = none := by
    rw [wField_eq_cField]
    exact incScan_allOnes w
  rw [htake, scratchW_map_sgOf, hscan]

/-! ## §3 机器段：独立进位机 `incrTM`（同带 zipper，`Fin 5` 态） -/

def qS : Fin 5 := 0
def qAdd : Fin 5 := 1
def qBack : Fin 5 := 2
def qDone : Fin 5 := 3
def qRej : Fin 5 := 4

/-- δ：`qS` 右移进字段；`qAdd` 逐位进位（`z1→z0` 右移，`z0→z1` 左移收官）；
    `qBack` 左移穿过翻成的 `z0`，撞空白即停（`qDone`）；其余恒等。 -/
def deltaI (q : Fin 5) (g : Alph) : Fin 5 × Alph × Dir :=
  if q = qS then
    (if g = blankA then (qAdd, blankA, Dir.right) else (qRej, g, Dir.stay))
  else if q = qAdd then
    (if g = symOf SG.z1 then (qAdd, symOf SG.z0, Dir.right)
     else if g = symOf SG.z0 then (qBack, symOf SG.z1, Dir.left)
     else (qRej, g, Dir.stay))
  else if q = qBack then
    (if g = symOf SG.z0 then (qBack, symOf SG.z0, Dir.left) else (qDone, g, Dir.stay))
  else if q = qDone then (qDone, g, Dir.stay) else (qRej, g, Dir.stay)

/-- 进位机：与 `realTM15w` 同字母表 / 同带 zipper 布局的独立小机。 -/
def incrTM : TM (Fin 5) Alph where
  start := qS
  accept := qDone
  reject := qRej
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := deltaI

/-- **实例 1（`k=0`，3 步）**：`0 → 1`。 -/
theorem run3_k0 :
    incrTM.run 3 (⟨qS, [], blankA, scratchW 4 0⟩ : Cfg (Fin 5) Alph)
      = ⟨qDone, [], blankA, scratchW 4 1⟩ := by
  decide

/-- **实例 2（`k=1`，5 步）**：`1 → 2`（一次进位后收官）。 -/
theorem run5_k1 :
    incrTM.run 5 (⟨qS, [], blankA, scratchW 4 1⟩ : Cfg (Fin 5) Alph)
      = ⟨qDone, [], blankA, scratchW 4 2⟩ := by
  decide

/-- 实例 1 读回：`some 1`。 -/
theorem machine_read_k0 :
    readScratchW ((incrTM.run 3 (⟨qS, [], blankA, scratchW 4 0⟩
      : Cfg (Fin 5) Alph)).right) 4 = some 1 := by
  rw [run3_k0]
  simpa using readScratchW_read ([] : List Alph) 4 1 (by decide)

/-- 实例 2 读回：`some 2`。 -/
theorem machine_read_k1 :
    readScratchW ((incrTM.run 5 (⟨qS, [], blankA, scratchW 4 1⟩
      : Cfg (Fin 5) Alph)).right) 4 = some 2 := by
  rw [run5_k1]
  simpa using readScratchW_read ([] : List Alph) 4 2 (by decide)

/-- 机器两实例可分：`some 1 ≠ some 2`。 -/
theorem machine_reads_ne :
    readScratchW ((incrTM.run 3 (⟨qS, [], blankA, scratchW 4 0⟩
      : Cfg (Fin 5) Alph)).right) 4
      ≠ readScratchW ((incrTM.run 5 (⟨qS, [], blankA, scratchW 4 1⟩
        : Cfg (Fin 5) Alph)).right) 4 := by
  rw [machine_read_k0, machine_read_k1]
  exact fun h => (by decide : (1 : ℕ) ≠ 2) (Option.some_inj.mp h)

/-! ## §4 数字（`#eval` + 定理） -/

#eval readScratchW (incrW (scratchW 4 0) 4) 4
#eval readScratchW (incrW (scratchW 4 1) 4) 4
#eval readScratchW (incrW (scratchW 4 2) 4) 4
#eval readScratchW (incrW (scratchW 4 3) 4) 4
#eval readScratchW (incrW (scratchW 4 15) 4) 4
#eval incrW (scratchW 4 15) 4 == scratchW 4 15

/-- `k=0 → 1`。 -/
theorem incr_k0 : readScratchW (incrW (scratchW 4 0) 4) 4 = some 1 := by decide

/-- `k=1 → 2`。 -/
theorem incr_k1 : readScratchW (incrW (scratchW 4 1) 4) 4 = some 2 := by decide

/-- `k=2 → 3`。 -/
theorem incr_k2 : readScratchW (incrW (scratchW 4 2) 4) 4 = some 3 := by decide

/-- `k=3 → 4`。 -/
theorem incr_k3 : readScratchW (incrW (scratchW 4 3) 4) 4 = some 4 := by decide

/-- 溢出点：`k=15`（4 位全 1）加一 → 读回仍是 `15`（原值保持，显式口径）。 -/
theorem incr_overflow_eval :
    readScratchW (incrW (scratchW 4 15) 4) 4 = some 15 := by decide

/-- 溢出确实**不等于**正常加一后的 `16`：`some 15 ≠ some 16`。 -/
theorem incr_overflow_ne_sixteen :
    readScratchW (incrW (scratchW 4 15) 4) 4 ≠ some 16 := by
  rw [incr_overflow_eval]
  exact fun h => (by decide : (15 : ℕ) ≠ 16) (Option.some_inj.mp h)

/-- **`(1:ℕ) ≠ 0`**（卡面点名）。 -/
theorem one_ne_zero : (1 : ℕ) ≠ 0 := by decide

/-- **`(4:ℕ) ≠ 3`**（卡面点名）。 -/
theorem four_ne_three : (4 : ℕ) ≠ 3 := by decide

/-- **`3 ≠ 5`**：两个机器实例步数不同（`k=0` 3 步 / `k=1` 5 步）。 -/
theorem three_ne_five : (3 : ℕ) ≠ 5 := by decide

/-! ## §5 公理表 -/

#print axioms scratchW_map_sgOf
#print axioms incrW_scratchW
#print axioms incrW_spec
#print axioms incrW_overflow
#print axioms run3_k0
#print axioms run5_k1
#print axioms machine_read_k0
#print axioms machine_read_k1
#print axioms machine_reads_ne
#print axioms incr_k0
#print axioms incr_k1
#print axioms incr_k2
#print axioms incr_k3
#print axioms incr_overflow_eval
#print axioms incr_overflow_ne_sixteen
#print axioms one_ne_zero
#print axioms four_ne_three
#print axioms three_ne_five

end SavitchIncrW
end PvsNP
