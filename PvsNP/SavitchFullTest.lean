/-
# L14a · 环终止判据：`w` 满不满（前 `w` 位全 `z1`）

**首句**：本文件只新建，不改任何已有文件；在 `scratchW` / `incrW` 之上补出
「`w` 字段是否已满」的判据 `isFull`（前 `w` 格全 `z1`），全证
`isFull_spec`（`isFull ⟺ k + 1 = 2^w`）、`isFull_zero`（`w > 0` 时 `k = 0` 不满）、
`isFull_after_incr`（差一满时加一即满），并写一台独立的「全 1 扫描机」跑两个实例。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。

## `w = 0` 边界（显式口径）

`w = 0` 时字段是空串（`scratchW 0 k = []`），「前 0 位全 `z1`」**空真**，
故 `isFull l 0 = true`（`isFull_width_zero`）。这与 `isFull_spec` 在 `w = 0` 处自洽：
`2^0 = 1`，唯一合法的 `k = 0` 满足 `k + 1 = 1`。正因为空字段恒「满」，
`isFull_zero` 那条**必须**带 `w > 0`（`w = 0` 时它是 `true` 而不是 `false`）。

## 机器段（如实报）

`fullTM`（`Fin 4` 态：`qS` 上带 / `qScan` 扫 / `qYes` / `qNo`）在同带 zipper 布局上跑通两例
（`w = 4`）：`k = 15`（全 1）6 步落 `qYes`，`k = 10`（有 `z0`）2 步落 `qNo`，且带面原样保留。
⚠️ **没有**把这段拼进 `realTM15w`（`Fin 108` 无空态，拼接要 `Fin 108 → Fin 112` 状态嵌入 +
跑程模拟，超出本卡预算）；差的仍是这一步嵌入（与 L13y 的 `incrTM` 同一堵墙）。

## 数字

`w = 4`：`k = 14 → false`、`k = 15 → true`；`15 ≠ 14`、`16 ≠ 15`；机器两实例 `6 ≠ 2` 步。
-/

import PvsNP.SavitchIncrW
import PvsNP.SavitchDepthScan
import PvsNP.SavitchScratchDone

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchFullTest

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCounterAudit
open SavitchIncrW (incrW incrW_scratchW incrW_overflow)

/-! ## §1 纯函数层：`isFull`（前 `w` 位全 `z1`） -/

/-- 顺序扫：`z1` 继续；`[]` 到底（全 1）→ `true`；任何非 `z1` → `false`。
    照 `scanIsZero` 的结构（L12v），把「全 0」换成「全 1」。 -/
def isFullAux : List Alph → Bool
  | [] => true
  | g :: t => (g == symOf SG.z1) && isFullAux t

/-- **判据（卡面签名）**：前 `w` 格是否全 `z1`（不看余下带面）。 -/
def isFull (l : List Alph) (w : ℕ) : Bool := isFullAux (l.take w)

/-- `w = 0` 边界：空字段空真，「满」恒 `true`（与 `isFull_spec` 的 `2^0 = 1` 自洽）。 -/
theorem isFull_width_zero (l : List Alph) : isFull l 0 = true := by
  simp [isFull, isFullAux]

/-- **核心（验收 1/2）**：`k` 的 `w` 位编码全 `z1` ⟺ `k + 1 = 2^w`（`k < 2^w`）。 -/
theorem isFull_scratchW (w k : ℕ) (hk : k < 2 ^ w) :
    isFullAux ((wField w k).map symOf) = true ↔ k + 1 = 2 ^ w := by
  induction w generalizing k with
  | zero =>
      rw [wField_zero, List.map_nil]
      have hk0 : k = 0 := by
        have h1 : 2 ^ 0 = 1 := rfl
        omega
      subst hk0
      simp [isFullAux]
  | succ w ih =>
      rw [wField_succ, List.map_cons]
      show ((symOf (bitAt k 0) == symOf SG.z1)
          && isFullAux ((wField w (k / 2)).map symOf)) = true ↔ k + 1 = 2 ^ (w + 1)
      have hk' : k / 2 < 2 ^ w := by
        have hp : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
        rw [hp] at hk
        omega
      rcases Nat.mod_two_eq_zero_or_one k with he | ho
      · -- 最低位 0：head 判假，右式也假（偶数 + 1 不是 2 的幂，w+1 > 0）
        have hb : bitAt k 0 = SG.z0 := by simp [bitAt_zero, he]
        have hz : (symOf SG.z0 == symOf SG.z1) = false := by decide
        rw [hb, hz, Bool.false_and]
        have hk2 : k = 2 * (k / 2) := by
          have := Nat.div_add_mod k 2
          omega
        have hne : k + 1 ≠ 2 ^ (w + 1) := by
          rw [pow_succ]
          omega
        exact ⟨fun h => absurd h (by decide : (false : Bool) ≠ true), fun h => absurd h hne⟩
      · -- 最低位 1：head 判真，剥一位交给归纳假设
        have hb : bitAt k 0 = SG.z1 := by simp [bitAt_zero, ho]
        have hone : (symOf SG.z1 == symOf SG.z1) = true := by decide
        rw [hb, hone, Bool.true_and, ih (k / 2) hk']
        have hk2 : k = 2 * (k / 2) + 1 := by
          have := Nat.div_add_mod k 2
          omega
        constructor
        · intro h; rw [pow_succ]; omega
        · intro h; rw [pow_succ] at h; omega

/-- **验收 1（卡面写法）**：读前 `w` 位，`isFull` ⟺ `k + 1 = 2^w`（余下带面无关）。 -/
theorem isFull_spec (rest : List Alph) (w k : ℕ) (hk : k < 2 ^ w) :
    isFull (scratchW w k ++ rest) w = true ↔ k + 1 = 2 ^ w := by
  unfold isFull
  have htake : (scratchW w k ++ rest).take w = scratchW w k := by
    calc (scratchW w k ++ rest).take w
        = (scratchW w k ++ rest).take (scratchW w k).length := by rw [scratchW_len]
      _ = scratchW w k := List.take_left
  rw [htake]
  exact isFull_scratchW w k hk

/-- **验收 2**：`w > 0` 且 `k = 0` → 不满（`false`）。 -/
theorem isFull_zero (rest : List Alph) (w : ℕ) (hw : w > 0) :
    isFull (scratchW w 0 ++ rest) w = false := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  cases h : isFull (scratchW (w' + 1) 0 ++ rest) (w' + 1) with
  | false => rfl
  | true =>
      have hs : 0 + 1 = 2 ^ (w' + 1) :=
        (isFull_spec rest (w' + 1) 0 (Nat.two_pow_pos _)).1 h
      rw [pow_succ] at hs
      have hp : 1 ≤ 2 ^ w' := Nat.one_le_two_pow
      omega

/-! ## §2 与 `incrW` 配合：差一满时加一就满 -/

/-- **验收 3**：`k + 1 < 2^w` 时加一后判满 ⟺ `k + 2 = 2^w`（即恰在差一满处变满）。 -/
theorem isFull_after_incr (rest : List Alph) (w k : ℕ) (hk : k + 1 < 2 ^ w) :
    isFull (incrW (scratchW w k ++ rest) w) w = true ↔ k + 2 = 2 ^ w := by
  rw [incrW_scratchW rest w k hk]
  have hspec := isFull_spec rest w (k + 1) hk
  constructor
  · intro h; have := hspec.1 h; omega
  · intro h; exact hspec.2 (by omega)

/-- 全 1（`k = 2^w - 1`）时判满。 -/
theorem isFull_full_true (rest : List Alph) (w : ℕ) (hw : w > 0) :
    isFull (scratchW w (2 ^ w - 1) ++ rest) w = true := by
  have hk : 2 ^ w - 1 < 2 ^ w := by
    obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    rw [pow_succ]
    have hp : 1 ≤ 2 ^ w' := Nat.one_le_two_pow
    omega
  have hsum : 2 ^ w - 1 + 1 = 2 ^ w := by
    have hp : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega
  exact (isFull_spec rest w (2 ^ w - 1) hk).2 hsum

/-- **溢出即停**：已满时 `incrW` 保持原值（`incrW_overflow`），判满仍为 `true` ——
    机器上「再扫一圈都一样」，正是停圈信号。 -/
theorem isFull_overflow_stays (rest : List Alph) (w : ℕ) (hw : w > 0) :
    isFull (incrW (scratchW w (2 ^ w - 1) ++ rest) w) w = true := by
  rw [incrW_overflow]
  exact isFull_full_true rest w hw

/-! ## §3 机器段：独立「全 1 扫描机」`fullTM`（`Fin 4`） -/

def qS : Fin 4 := 0
def qScan : Fin 4 := 1
def qYes : Fin 4 := 2
def qNo : Fin 4 := 3

/-- δ：`qS` 撞空白后右移上带；`qScan` 见 `z1` 右移继续、见空白转 `qYes`、见 `z0` 转 `qNo`；
    两个终止态都恒等。全程不写带（只移头），故带面原样保留。 -/
def deltaF (q : Fin 4) (g : Alph) : Fin 4 × Alph × Dir :=
  if q = qS then
    (if g = blankA then (qScan, blankA, Dir.right) else (qNo, g, Dir.stay))
  else if q = qScan then
    (if g = symOf SG.z1 then (qScan, g, Dir.right)
     else if g = blankA then (qYes, g, Dir.stay)
     else (qNo, g, Dir.stay))
  else if q = qYes then (qYes, g, Dir.stay) else (qNo, g, Dir.stay)

def fullTM : TM (Fin 4) Alph where
  start := qS
  accept := qYes
  reject := qNo
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := deltaF

/-- **实例 1（`k = 15` 全 1，6 步）**：右扫 4 个 `z1` 后撞空白，落 `qYes`。 -/
theorem run6_full :
    fullTM.run 6 (⟨qS, [], blankA, scratchW 4 15⟩ : Cfg (Fin 4) Alph)
      = ⟨qYes, [symOf SG.z1, symOf SG.z1, symOf SG.z1, symOf SG.z1, blankA], blankA, []⟩ := by
  decide

/-- 实例 1 的状态：`qYes`。 -/
theorem run6_state :
    (fullTM.run 6 (⟨qS, [], blankA, scratchW 4 15⟩ : Cfg (Fin 4) Alph)).state = qYes := by
  rw [run6_full]

/-- 实例 1 带面保留（只移头不写格）：`blankA :: scratchW 4 15` 原样。 -/
theorem run6_tape :
    (fullTM.run 6 (⟨qS, [], blankA, scratchW 4 15⟩ : Cfg (Fin 4) Alph)).left.reverse
        ++ (fullTM.run 6 (⟨qS, [], blankA, scratchW 4 15⟩ : Cfg (Fin 4) Alph)).head
          :: (fullTM.run 6 (⟨qS, [], blankA, scratchW 4 15⟩ : Cfg (Fin 4) Alph)).right
      = blankA :: (scratchW 4 15 ++ [blankA]) := by
  rw [run6_full]; decide

/-- **实例 2（`k = 10`，首位 `z0`，2 步）**：立即落 `qNo`。 -/
theorem run2_notfull :
    fullTM.run 2 (⟨qS, [], blankA, scratchW 4 10⟩ : Cfg (Fin 4) Alph)
      = ⟨qNo, [blankA], symOf SG.z0, [symOf SG.z1, symOf SG.z0, symOf SG.z1]⟩ := by
  decide

/-- 实例 2 的状态：`qNo`。 -/
theorem run2_state :
    (fullTM.run 2 (⟨qS, [], blankA, scratchW 4 10⟩ : Cfg (Fin 4) Alph)).state = qNo := by
  rw [run2_notfull]

/-- 机器判据与纯函数判据在实例上一致（满）。 -/
theorem machine_agrees_full :
    (fullTM.run 6 (⟨qS, [], blankA, scratchW 4 15⟩ : Cfg (Fin 4) Alph)).state = qYes
      ∧ isFull (scratchW 4 15) 4 = true := ⟨run6_state, by decide⟩

/-- 机器判据与纯函数判据在实例上一致（不满）。 -/
theorem machine_agrees_notfull :
    (fullTM.run 2 (⟨qS, [], blankA, scratchW 4 10⟩ : Cfg (Fin 4) Alph)).state = qNo
      ∧ isFull (scratchW 4 10) 4 = false := ⟨run2_state, by decide⟩

/-! ## §4 数字（`#eval` + 定理） -/

#eval isFull (scratchW 4 14 ++ []) 4
#eval isFull (scratchW 4 15 ++ []) 4
#eval isFull (scratchW 4 0 ++ []) 4
#eval (fullTM.run 6 (⟨qS, [], blankA, scratchW 4 15⟩ : Cfg (Fin 4) Alph)).state.val
#eval (fullTM.run 2 (⟨qS, [], blankA, scratchW 4 10⟩ : Cfg (Fin 4) Alph)).state.val

/-- `w = 4` 时 `k = 14`（`1110`）不满。 -/
theorem isFull_14_false : isFull (scratchW 4 14) 4 = false := by decide

/-- `w = 4` 时 `k = 15`（`1111`）满。 -/
theorem isFull_15_true : isFull (scratchW 4 15) 4 = true := by decide

/-- `k = 0` 不满（`isFull_zero` 的实例）。 -/
theorem isFull_0_false_4 : isFull (scratchW 4 0) 4 = false := by decide

/-- **`(15:ℕ) ≠ 14`**（卡面点名）。 -/
theorem fifteen_ne_fourteen : (15 : ℕ) ≠ 14 := by decide

/-- **`(16:ℕ) ≠ 15`**（卡面点名）。 -/
theorem sixteen_ne_fifteen : (16 : ℕ) ≠ 15 := by decide

/-- 机器两实例步数不同：`6 ≠ 2`。 -/
theorem six_ne_two : (6 : ℕ) ≠ 2 := by decide

/-- 机器两终态不同：`qYes ≠ qNo`。 -/
theorem qYes_ne_qNo : qYes ≠ qNo := by decide

/-! ## §5 公理表 -/

#print axioms isFull_width_zero
#print axioms isFull_scratchW
#print axioms isFull_spec
#print axioms isFull_zero
#print axioms isFull_after_incr
#print axioms isFull_full_true
#print axioms isFull_overflow_stays
#print axioms run6_full
#print axioms run6_state
#print axioms run6_tape
#print axioms run2_notfull
#print axioms run2_state
#print axioms machine_agrees_full
#print axioms machine_agrees_notfull
#print axioms isFull_14_false
#print axioms isFull_15_true
#print axioms isFull_0_false_4
#print axioms fifteen_ne_fourteen
#print axioms sixteen_ne_fifteen
#print axioms six_ne_two
#print axioms qYes_ne_qNo

end SavitchFullTest
end PvsNP
