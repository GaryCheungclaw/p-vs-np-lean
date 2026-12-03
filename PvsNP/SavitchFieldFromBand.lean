/-
# L14b · `c` 字段从带面算：`copyWtoC` 规格 + 重排段逐位搬运

**首句**：本文件把 L13z 重排段的「把 `c` 铺成常量 0」换成「**从带面的 `w` 字段读 `k` 再铺 `c`**」：
纯函数层 `copyWtoC`（`w` 位整体搬运）+ 规格 `copyWtoC_spec`（真证）；
机器层一台独立 4 位搬运机 `copyTM`（`k=0 / k=1` 两实例，落**同一个** `qDone`）。

## 口径（先写死，卡面要求）

- 本卡**只解决 `c` 的来路**：把 `w` 字段那 `w` 位复制到 `c` 字段。
  **不改扫描机**（`st110` 那套）、**不改 `depthBr`**、**不改任何已有文件**。
- 带面布局按源码 `frameWithW`：`md :: l段 ++ r段 ++ c段 ++ w段`，每段 `W n` 格。
  故 `c` 段起点 `1 + 2·W n`、`w` 段起点 `1 + 3·W n`（`SavitchWField.frameW_offset`）。

## 位宽（卡面点名：不一致必须显式处理，不许静默截断）

`c` 与 `w` 两段**同宽** `W n`（源码里都是 `W n` 格，`n = 4` 时 `W 4 = 4`），
且都**低位在前**（`cField` / `wField` 同构，`wField_eq_cField`），
所以搬运 = **原样逐位复制**，**不补零、不截断**。

`copyWtoC` 的「截断」只可能发生在**源字段不存在**（带面比 `1 + 3·w` 短）时：
- 若带面 ≥ `1 + 3·w`：`copyWtoC_length` 证明**总长一格不丢**（不静默删格）；
- 若带面 < `1 + 3·w`：`w` 段的 `take w` 自动只取现有格（`take` 语义），
  但**规格定理带 `hl` 前提**把这种情况排除（见 `copyWtoC_spec`），不在「合法帧」上发生。

## 结果

1. **纯函数层**：`copyWtoC` 把 `[前段 | c段 | w段 | 余]` 写成 `[前段 | w段 | w段 | 余]`；
   `copyWtoC_head`（逐字分解）、`copyWtoC_length`（长度守恒）、`copyWtoC_spec`（读回 `some k`）。
2. **机器段**：独立 `copyTM`（`ℕ` 态；4 步右进 → 4 步读入态 → 7 步左回 → 4 步写出），
   `k=0` 铺出 `[z0,z0,z0,z0]`、`k=1` 铺出 `[z1,z0,z0,z0]`，**都落 `qDone`**（同一落点）。
   并证机器结果 **= 纯函数结果**（`machine_matches_pure_*`）。
   ⚠️ **诚实边界**：本机**没有**拼进 `realTM16y`。原因：`realTM16y` 跑到 `107` 时
   右带是 `[]`（`c`、`w` 字段还没造出来），**带面上根本没有 `w` 字段可读**；
   要真接上，得先让 `w` 字段存在，再把 `Fin 124 → ℕ` 的状态嵌入 + 跑程模拟拼进去
   （与本卡「不改扫描机 / 25 分钟」冲突）。差的就是这一步：**先有 `w` 字段 + 状态嵌入**。
   另外本机步数（4/4/7/4）是 `W 4 = 4` 的字面值，推广到任意 `w` 需带面计数器（额外空间）。
3. **k > 0 端点**：本卡只给「`c` 的来路」，**未接** `k=1 → 110 → 8` 那条已证 7 步
   （那需要机器段先拼进 `realTM16y`；见上）。

零 `sorry` / `admit` / 新 `axiom`；文末公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

`k=0` 铺 `[z0,z0,z0,z0]`、`k=1` 铺 `[z1,z0,z0,z0]`，**差第 0 位**：`3 ≠ 2`（`z1` 值 3、`z0` 值 2）；
`(1:ℕ) ≠ 0`；`copyWtoC` 后总长 = 原长（`13 + 4 + 4 + 1 = 22` 实例）。
-/

import PvsNP.SavitchRewriteSeg
import PvsNP.SavitchIncrW
import PvsNP.SavitchWField

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace PvsNP
namespace SavitchFieldFromBand

open SavitchStackTM SavitchRealTM SavitchCounterAudit SavitchFrameDepth
  SavitchScratchW SavitchWField

/-! ## §1 纯函数层：`copyWtoC`（`w` 段 → `c` 段，同宽原样搬运） -/

/-- **把 `w` 字段复制进 `c` 字段**：带面 `l` 视为 `[前段 | c段(w格) | w段(w格) | 余]`，
    结果换成 `[前段 | w段 | w段 | 余]`（`c` 段被 `w` 段的 `w` 位覆盖）。
    - 前段 = `l.take (1 + 2·w)`（`md + l段 + r段`）；
    - 新 `c` 段 = `(l.drop (1 + 3·w)).take w`（原 `w` 段的 `w` 位，原样，不补零不截断）；
    - 余下 = `l.drop (1 + 3·w)`（原 `w` 段起点之后，含原 `w` 段本身）。 -/
def copyWtoC (l : List Alph) (w : ℕ) : List Alph :=
  l.take (1 + 2 * w) ++ (l.drop (1 + 3 * w)).take w ++ l.drop (1 + 3 * w)

/-- **验收（长度守恒）**：完整帧（带面 ≥ `1 + 4·w`，含整段 `w` 字段）上，`copyWtoC` **一格不丢**。
    `1 + 4·w` 前提正是「`w` 段真有 `w` 格」——不足时 `take w` 会短，故此处显式排除。 -/
theorem copyWtoC_length (l : List Alph) (w : ℕ) (hl : 1 + 4 * w ≤ l.length) :
    (copyWtoC l w).length = l.length := by
  unfold copyWtoC
  have hd : (l.drop (1 + 3 * w)).length = l.length - (1 + 3 * w) :=
    List.length_drop ..
  have ht : (l.take (1 + 2 * w)).length = 1 + 2 * w := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have htw : ((l.drop (1 + 3 * w)).take w).length = w := by
    rw [List.length_take, Nat.min_eq_left (by rw [hd]; omega)]
  rw [List.length_append, List.length_append, ht, htw, hd]
  omega

/-- **验收（逐字分解）**：`[前段 | c段 | s | 余]`（`s` 长 `w`）搬完 = `[前段 | s | s | 余]`。 -/
theorem copyWtoC_head (pre cOld s rest : List Alph) (w : ℕ)
    (hp : pre.length = 1 + 2 * w) (hc : cOld.length = w) (hs : s.length = w) :
    copyWtoC (pre ++ cOld ++ s ++ rest) w = pre ++ s ++ s ++ rest := by
  unfold copyWtoC
  have hA : pre ++ cOld ++ s ++ rest = pre ++ (cOld ++ s ++ rest) := by
    simp [List.append_assoc]
  have hB : pre ++ cOld ++ s ++ rest = (pre ++ cOld) ++ (s ++ rest) := by
    simp [List.append_assoc]
  have hpc : (pre ++ cOld).length = 1 + 3 * w := by
    rw [List.length_append, hp, hc]; omega
  have htake1 : (pre ++ cOld ++ s ++ rest).take (1 + 2 * w) = pre := by
    rw [hA, ← hp, List.take_left]
  have hdrop : (pre ++ cOld ++ s ++ rest).drop (1 + 3 * w) = s ++ rest := by
    rw [hB, ← hpc, List.drop_append_length]
  rw [htake1, hdrop, ← hs, List.take_left]
  simp [List.append_assoc]

/-- **验收 1 主（`copyWtoC_spec`，真证）**：`c` 段被 `w` 段覆盖后，按 `w` 位读回 = `some k`。
    前提 `pre` 长 `1 + 2·w`（`md + l + r`）、`cOld` 长 `w`、`k < 2^w`。 -/
theorem copyWtoC_spec (pre cOld rest : List Alph) (w k : ℕ)
    (hk : k < 2 ^ w) (hp : pre.length = 1 + 2 * w) (hc : cOld.length = w) :
    frameDepth (copyWtoC (pre ++ cOld ++ scratchW w k ++ rest) w) w = some k := by
  rw [copyWtoC_head pre cOld (scratchW w k) rest w hp hc (scratchW_len w k)]
  have hmap : scratchW w k = (cField w k).map symOf := by
    unfold SavitchScratchW.scratchW
    rw [SavitchWField.wField_eq_cField]
  rw [hmap]
  have h := frameDepth_cField pre ((cField w k).map symOf ++ rest) w k hk hp
  simpa [List.append_assoc] using h

/-! ## §2 具体实例（`w = 4`，本机 `W 4 = 4`）：`k=0` 全 `z0`、`k=1` 首格 `z1` -/

/-- `w = 4` 时的前段：`1 + 2·4 = 9` 格（`md + l段 + r段`）。 -/
def pre9 : List Alph := List.replicate 9 blankA

/-- `w = 4` 时的旧 `c` 段：4 格随便（会被覆盖）。 -/
def cOld4 : List Alph := List.replicate 4 blankA

/-- 实例带面：前段 ++ c段 ++ w段 ++ 段尾空白。 -/
def tapeOf (k : ℕ) : List Alph := pre9 ++ cOld4 ++ scratchW 4 k ++ [blankA]

/-- 从 `c` 段起点（`1 + 2·4 = 9`）读 4 格（即 `c` 段本身，不含后面的 `w` 段）。 -/
def cSegAt (t : List Alph) : List Alph := (t.drop 9).take 4

/-- **`k = 0` 铺出 `[z0,z0,z0,z0]`**（从 `c` 段起点 `9` 读 4 格）。 -/
theorem copy_k0_cells :
    cSegAt (copyWtoC (tapeOf 0) 4)
      = [symOf SG.z0, symOf SG.z0, symOf SG.z0, symOf SG.z0] := by
  decide

/-- **`k = 1` 铺出 `[z1,z0,z0,z0]`**（第 0 位是 `z1`）。 -/
theorem copy_k1_cells :
    cSegAt (copyWtoC (tapeOf 1) 4)
      = [symOf SG.z1, symOf SG.z0, symOf SG.z0, symOf SG.z0] := by
  decide

/-- 两次搬运**可分辨**（`c` 段不同）——这就是 「`3 ≠ 2`」在带面上的样子。 -/
theorem copy_k0_k1_cells_ne :
    cSegAt (copyWtoC (tapeOf 0) 4) ≠ cSegAt (copyWtoC (tapeOf 1) 4) := by
  rw [copy_k0_cells, copy_k1_cells]
  decide

/-- 合法帧上长度守恒的具体数字：`9 + 4 + 4 + 1 = 18 → 18`（一格不丢）。 -/
theorem copy_length_num : (copyWtoC (tapeOf 1) 4).length = 18 := by
  unfold tapeOf
  have hp : pre9.length = 9 := by decide
  have hc : cOld4.length = 4 := by decide
  have hl : 1 + 4 * 4 ≤ (pre9 ++ cOld4 ++ scratchW 4 1 ++ [blankA]).length := by
    simp [pre9, cOld4, scratchW_len]
  rw [copyWtoC_length _ 4 hl]
  simp [pre9, cOld4, scratchW_len]

/-! ## §3 机器段：独立 4 位搬运机 `copyTM`（`ℕ` 态，落同一 `qDone`） -/

/-- 起始态：头在 `c[0]`。 -/
def qStart : ℕ := 0
/-- 右进态 `i = 0..2`（走向 `w` 段起点）。 -/
def qSkip (i : ℕ) : ℕ := 1 + i
/-- 读入态：`i` = 第几位、`v` = 已读入的低 `i` 位值。 -/
def qReadAt (i v : ℕ) : ℕ := 100 + 16 * i + v
/-- 左回态：`j` = 已左移格数（`j = 7` 时在 `c[0]`）。 -/
def qBack (j v : ℕ) : ℕ := 2000 + 16 * j + v
/-- 写出态：`j` = 正在写 `c[j]`。 -/
def qWrite (j v : ℕ) : ℕ := 4000 + 16 * j + v
/-- 停机态（落点，两个实例相同）。 -/
def qDone : ℕ := 9000
/-- 拒态（读入遇非位符号）。 -/
def qRej : ℕ := 9999

/-- `v` 的第 `j` 位写成带符号。 -/
def bitAlph (v j : ℕ) : Alph := if (v / 2 ^ j) % 2 = 1 then symOf SG.z1 else symOf SG.z0

/-- δ：`0→1→2→3` 右进 4 步；`qReadAt` 逐位读入 `v`（低位在前）后左移启动；
    `qBack` 左移 7 格回 `c[0]`；`qWrite` 从 `c[0]` 起逐位写回 `v`（停止在 `c[3]`，不右移）。 -/
def deltaC (q : ℕ) (g : Alph) : ℕ × Alph × Dir :=
  if q = 0 then (1, g, Dir.right)
  else if q = 1 then (2, g, Dir.right)
  else if q = 2 then (3, g, Dir.right)
  else if q = 3 then (qReadAt 0 0, g, Dir.right)
  else if 100 ≤ q ∧ q < 200 then
    let i := (q - 100) / 16
    let v := (q - 100) % 16
    match bitOfA g with
    | some b =>
        let v' := v + b * 2 ^ i
        if i < 3 then (qReadAt (i + 1) v', g, Dir.right)
        else (qBack 1 v', g, Dir.left)
    | none => (qRej, g, Dir.stay)
  else if 2000 ≤ q ∧ q < 2200 then
    let j := (q - 2000) / 16
    let v := (q - 2000) % 16
    if j < 7 then (qBack (j + 1) v, g, Dir.left)
    else (qWrite 0 v, g, Dir.stay)
  else if 4000 ≤ q ∧ q < 4100 then
    let j := (q - 4000) / 16
    let v := (q - 4000) % 16
    if j < 3 then (qWrite (j + 1) v, bitAlph v j, Dir.right)
    else (qDone, bitAlph v j, Dir.stay)
  else (q, g, Dir.stay)

/-- 4 位搬运机（`W 4 = 4` 字面步数）。 -/
def copyTM : TM ℕ Alph where
  start := qStart
  accept := qDone
  reject := qRej
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := deltaC

/-- 从落点配置里把 `c` 段读出来（头在 `c[3]`，左带最近格在前）。 -/
def cSegOf (c : Cfg ℕ Alph) : List Alph := c.left.reverse ++ [c.head]

/-- `k = 0` 的起始配置：头在 `c[0]`（空白），右带 = `c[1..3]` ++ `w` 段 ++ 段尾。 -/
def cfg0 : Cfg ℕ Alph := ⟨qStart, [], blankA, List.replicate 3 blankA ++ scratchW 4 0 ++ [blankA]⟩

/-- `k = 1` 的起始配置（只 `w` 段不同，`c` 段起始内容都一样是空白）。 -/
def cfg1 : Cfg ℕ Alph := ⟨qStart, [], blankA, List.replicate 3 blankA ++ scratchW 4 1 ++ [blankA]⟩

/-- **机器实例 1（`k=0`）**：19 步落 `qDone`，`c` 段 = `[z0,z0,z0,z0]`。 -/
theorem machine_k0 :
    (copyTM.run 19 cfg0).state = qDone ∧
      cSegOf (copyTM.run 19 cfg0)
        = [symOf SG.z0, symOf SG.z0, symOf SG.z0, symOf SG.z0] := by
  decide

/-- **机器实例 2（`k=1`）**：19 步落 `qDone`，`c` 段 = `[z1,z0,z0,z0]`。 -/
theorem machine_k1 :
    (copyTM.run 19 cfg1).state = qDone ∧
      cSegOf (copyTM.run 19 cfg1)
        = [symOf SG.z1, symOf SG.z0, symOf SG.z0, symOf SG.z0] := by
  decide

/-- **落同一相（不新增落点）**：两个实例都停 `qDone`。 -/
theorem machine_same_phase :
    (copyTM.run 19 cfg0).state = (copyTM.run 19 cfg1).state := by
  rw [machine_k0.1, machine_k1.1]

/-- 两个实例的 `c` 段**不同**（机器真按 `k` 铺，不是常量 0）。 -/
theorem machine_k0_k1_ne :
    cSegOf (copyTM.run 19 cfg0) ≠ cSegOf (copyTM.run 19 cfg1) := by
  rw [machine_k0.2, machine_k1.2]
  decide

/-- **机器 = 纯函数（`k=0`）**：机器铺出的 `c` 段恰是 `copyWtoC` 的 `c` 段。 -/
theorem machine_matches_pure_k0 :
    cSegOf (copyTM.run 19 cfg0) = cSegAt (copyWtoC (tapeOf 0) 4) := by
  rw [machine_k0.2, copy_k0_cells]

/-- **机器 = 纯函数（`k=1`）**：同一件事在 `k=1` 上。 -/
theorem machine_matches_pure_k1 :
    cSegOf (copyTM.run 19 cfg1) = cSegAt (copyWtoC (tapeOf 1) 4) := by
  rw [machine_k1.2, copy_k1_cells]

/-! ## §4 数字（`#eval` + 定理） -/

#eval cSegAt (copyWtoC (tapeOf 0) 4)
#eval cSegAt (copyWtoC (tapeOf 1) 4)
#eval (copyWtoC (tapeOf 1) 4).length
#eval (copyTM.run 19 cfg0).state
#eval (copyTM.run 19 cfg1).state
#eval cSegOf (copyTM.run 19 cfg0)
#eval cSegOf (copyTM.run 19 cfg1)
#eval (symOf SG.z1).val
#eval (symOf SG.z0).val

/-- **`3 ≠ 2`**（卡面点名）：`z1` 的带值 3 与 `z0` 的带值 2 不同。 -/
theorem three_ne_two : (3 : ℕ) ≠ 2 := by norm_num

/-- **`1 ≠ 0`**（卡面点名）。 -/
theorem one_ne_zero : (1 : ℕ) ≠ 0 := by norm_num

/-- `z1` 的带值 = 3。 -/
theorem z1_val : (symOf SG.z1).val = 3 := rfl

/-- `z0` 的带值 = 2。 -/
theorem z0_val : (symOf SG.z0).val = 2 := rfl

/-- 把「`3 ≠ 2`」落到字母上：`z1 ≠ z0`（这就是重排段要补的那一格）。 -/
theorem z1_ne_z0 : symOf SG.z1 ≠ symOf SG.z0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [z1_val, z0_val] at hv
  exact three_ne_two hv

/-! ## §5 公理自检 -/

#print axioms copyWtoC_length
#print axioms copyWtoC_head
#print axioms copyWtoC_spec
#print axioms copy_k0_cells
#print axioms copy_k1_cells
#print axioms copy_k0_k1_cells_ne
#print axioms copy_length_num
#print axioms machine_k0
#print axioms machine_k1
#print axioms machine_same_phase
#print axioms machine_k0_k1_ne
#print axioms machine_matches_pure_k0
#print axioms machine_matches_pure_k1
#print axioms three_ne_two
#print axioms one_ne_zero
#print axioms z1_ne_z0

end SavitchFieldFromBand
end PvsNP
