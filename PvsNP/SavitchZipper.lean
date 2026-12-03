/-
# L12i · 拉链编码：左带 / 头格 / 右带，把 #6 的最后一格 `none` 收进「头」

L12d/L12f 的车道 `List (Option SG)` 把空白 `4` 请进了编码层，但 #6（`pushWr → pushRd`）
仍差一格：车道没有「头在哪」。本卡把编码升为**拉链** `Zip`（`left / head / right`，
全 `Option SG`）：`toCfg` 落 `Cfg (Fin 108) Alph`（`none ↦ blankA`），`ofCfg` 反向。
于是 `TM.move … .right` 的「写一格 → 右移」= 写出格进 `left` 头、新头 = 原 `right` 头
（空则 `none`），严格等式，差格被头格位置吸收。

零 `sorry` / `admit` / 新 `axiom`；`#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

import PvsNP.SavitchBlankLane
import PvsNP.SavitchLaneAlign
import PvsNP.TuringMachine

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchZipper

open SavitchStackTM SavitchRealTM SavitchBlankLane SavitchLaneAlign
  SavitchDriverBackFix SavitchAlignTable SavitchEnc13b SavitchBackMerge

/-! ## §1 拉链：左带 / 头格 / 右带 -/

/-- **拉链**：`left` 最近格在前，`head` 是头格（可为 `none` = 空白），`right` 是右侧带。 -/
structure Zip where
  left : List (Option SG)
  head : Option SG
  right : List (Option SG)
  deriving DecidableEq, Repr

/-- 拉链 → 机器配置（状态任给，编码层把 `none` 兑现成 `blankA`）。 -/
def toCfgAt (q : Fin 108) (z : Zip) : Cfg (Fin 108) Alph :=
  ⟨q, z.left.map laneSym, laneSym z.head, z.right.map laneSym⟩

/-- 默认状态 `0` 的 `toCfg`（卡面签名；状态由编码层外置）。 -/
def toCfg (z : Zip) : Cfg (Fin 108) Alph := toCfgAt 0 z

/-- 机器配置 → 拉链（`blankA ↦ none`，其余走 `optOf`）。 -/
def ofCfg (c : Cfg (Fin 108) Alph) : Zip :=
  ⟨c.left.map optOf, optOf c.head, c.right.map optOf⟩

namespace Zip

/-- 写头格：把 `head` 置为 `some c`（右移还没发生）。 -/
def write (z : Zip) (c : SG) : Zip := { z with head := some c }

/-- **写一格 → 右移**：写出的格进 `left` 头；新头 = 原 `right` 头（空则 `none`），
`right` 变尾。逐字对齐 `TM.move … .right` 的两个分支。 -/
def writeHeadRight (z : Zip) (c : SG) : Zip :=
  match z.right with
  | [] => { left := some c :: z.left, head := none, right := [] }
  | b :: r' => { left := some c :: z.left, head := b, right := r' }

end Zip

/-! ## §2 验收 1：往返 `ofCfg ∘ toCfg = id` -/

/-- 车格格 → 机器符号 → 车格格：`optOf (laneSym x) = x`（`none ↦ 4 ↦ none`）。 -/
theorem optOf_laneSym (x : Option SG) : optOf (laneSym x) = x := by
  cases x with
  | none => rfl
  | some a => exact optOf_symOf a

/-- 列表版：`map (optOf ∘ laneSym) = id`。 -/
theorem map_optOf_laneSym (l : List (Option SG)) :
    l.map (fun x => optOf (laneSym x)) = l := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [optOf_laneSym x, ih]

/-- **往返（验收 1）**：`ofCfg (toCfg z) = z`。无条件成立——头格取 `none` 也合法，
`toCfg` 把它兑现成 `blankA`，`ofCfg` 再取回 `none`。 -/
theorem ofCfg_toCfg (z : Zip) : ofCfg (toCfg z) = z := by
  obtain ⟨l, h, r⟩ := z
  simp only [ofCfg, toCfg, toCfgAt, List.map_map, Function.comp_def]
  rw [map_optOf_laneSym l, optOf_laneSym h, map_optOf_laneSym r]

/-- `toCfg` 不改左/右带的车道像（左段投影）。 -/
theorem toCfg_left (q : Fin 108) (z : Zip) : (toCfgAt q z).left = z.left.map laneSym := rfl

/-- 写头格与 `toCfg` 交换：`toCfg (z.write c)` 的头格恰是 `symOf c`。 -/
theorem toCfg_write_head (q : Fin 108) (c : SG) (z : Zip) :
    (toCfgAt q (z.write c)).head = symOf c := rfl

/-! ## §3 验收 2（核心）：`pushWr` 严格对齐 `TM.move … .right` -/

/-- **`pushWr` 拉链对齐（任意状态，严格等式）**：
`TM.move … .right`（写入符号 = 当前头格）恰等于 `toCfgAt` 的 `writeHeadRight`。
右带空 → 新头 `none`；非空 → 新头 = 右带头。 -/
theorem pushWr_zip_move (q : Fin 108) (c : SG) (z : Zip) :
    TM.move realTM15 q (toCfg (z.write c)).left (toCfg (z.write c)).head
        (toCfg (z.write c)).right Dir.right = toCfgAt q (z.writeHeadRight c) := by
  obtain ⟨l, h, r⟩ := z
  cases r with
  | nil => rfl
  | cons b r' => rfl

/-- **`pushWr_zip`（卡面原句）**：写头为 `some c`、再右移一步的带面 = `toCfg (z.writeHeadRight c)`。
严格等式——新头直接取原右带头（空则 `none`），#6 的「差一格」被头格位置吸收。 -/
theorem pushWr_zip (c : SG) (z : Zip) :
    TM.move realTM15 (0 : Fin 108) (toCfg (z.write c)).left ((toCfg (z.write c)).head)
        (toCfg (z.write c)).right Dir.right = toCfg (z.writeHeadRight c) :=
  pushWr_zip_move 0 c z

/-- 机器实例：`realTM15` 的 `back` 边（写回读到的符号、`right`）。
从「头格 = `symOf c`」的配置一步后正是 `writeHeadRight`。**#6 收口：严格等式，无偏移。** -/
theorem pushWr_zip_step (c e : SG) (z : Zip) :
    realTM15.step ⟨st13 (.p11 (.p10 .back)) e, (toCfg (z.write c)).left,
        (toCfg (z.write c)).head, (toCfg (z.write c)).right⟩
      = toCfgAt (st13 .bkShift e) (z.writeHeadRight c) := by
  have hlt := not_halted15 (p := .p11 (.p10 .back)) (by decide) e
    (toCfg (z.write c)).left (toCfg (z.write c)).head (toCfg (z.write c)).right
  have hδ : delta15 (st13 (.p11 (.p10 .back)) e) (toCfg (z.write c)).head
      = (st13 .bkShift e, (toCfg (z.write c)).head, Dir.right) := delta15_back e _
  simp only [TM.step, hlt, ite_false]
  simpa [TM.move, hδ, realTM15] using pushWr_zip_move (st13 .bkShift e) c z

/-- 拉链位移恰好一格：`left` 长 +1。 -/
theorem pushWr_zip_left_len (c : SG) (z : Zip) :
    (z.writeHeadRight c).left.length = z.left.length + 1 := by
  obtain ⟨l, h, r⟩ := z
  cases r <;> rfl

/-- 写头右移后 `left` 恰多写格（一格进 `left` 头）。 -/
theorem writeHeadRight_left (c : SG) (z : Zip) :
    (z.writeHeadRight c).left = some c :: z.left := by
  obtain ⟨l, h, r⟩ := z
  cases r <;> rfl

/-- 带长账：写一格 → 右移总格数 = 原总格数 + （右带空时 1，否则 0）——
右带空时 `move` 会「长出新格」，非空时只是把一格从 `right` 挪进 `left`。 -/
theorem pushWr_zip_total_len (c : SG) (z : Zip) :
    (z.writeHeadRight c).left.length + (z.writeHeadRight c).right.length
      = z.left.length + z.right.length + (if z.right = [] then 1 else 0) := by
  obtain ⟨l, h, r⟩ := z
  cases r with
  | nil =>
      change (some c :: l).length + 0 = l.length + 0 + (if ([] : List (Option SG)) = [] then 1 else 0)
      simp [List.length_cons]
  | cons b r' =>
      change (some c :: l).length + r'.length
        = l.length + (r'.length + 1) + (if (b :: r') = [] then 1 else 0)
      simp [List.length_cons, List.cons_ne_nil]
      omega

/-! ## §4 数字（`#eval` + `≠`） -/

#eval (Zip.mk [] none []).head
#eval ((none : Option SG) ≠ some SG.z1)
#eval ((4 : ℕ) ≠ 3)
#eval (((toCfg (Zip.mk [] none [])).head).val)
#eval (((toCfg (Zip.mk [] (some SG.z1) [])).head).val)
#eval ((Zip.mk [some SG.bl] (some SG.md) [some SG.z0]).left.length)

/-- 空拉链的头格 = `none`。 -/
theorem zip_empty_head : (Zip.mk [] none []).head = none := rfl

/-- **`none ≠ some SG.z1`**：空白头格与实格不同。 -/
theorem none_ne_some_z1 : (none : Option SG) ≠ some SG.z1 := by decide

/-- **`4 ≠ 3`**：空白读数 vs 栈顶实格读数。 -/
theorem four_ne_three : (4 : ℕ) ≠ 3 := by decide

/-- `toCfg` 后空白头读数 = `4`。 -/
theorem toCfg_blank_head_val : ((toCfg (Zip.mk [] none [])).head).val = 4 := rfl

/-- `toCfg` 后 `z1` 头读数 = `3`。 -/
theorem toCfg_z1_head_val : ((toCfg (Zip.mk [] (some SG.z1) [])).head).val = 3 := rfl

/-- 两个读数严格不同：`4 ≠ 3`（不是同一个 `Fin 5` 值）。 -/
theorem toCfg_head_vals_ne :
    ((toCfg (Zip.mk [] none [])).head).val ≠ ((toCfg (Zip.mk [] (some SG.z1) [])).head).val :=
  four_ne_three

/-! ## §5 公理表 -/

#print axioms optOf_laneSym
#print axioms map_optOf_laneSym
#print axioms ofCfg_toCfg
#print axioms toCfg_write_head
#print axioms pushWr_zip_move
#print axioms pushWr_zip
#print axioms pushWr_zip_step
#print axioms pushWr_zip_left_len
#print axioms none_ne_some_z1
#print axioms four_ne_three
#print axioms toCfg_blank_head_val
#print axioms toCfg_z1_head_val

end SavitchZipper
end PvsNP
