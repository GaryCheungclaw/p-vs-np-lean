/-
# L14r · `bl → z0` 归并扫：把 `padTM` 写的空白标记换成真零

只新建，不改任何已有文件（`padTM` / `padDelta` 原封不动，新机 `padTM2`）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 干什么

L14o 的机器段 `padTM`（`Fin 11`，`n = 4` 跑 `54` 步）把"零"写成了 `bl`（可分辨的空白），
和计数器位 `z0/z1` 能区分开 —— 这正是 L14i 说的歧义来源。本机在 `padTM` 后面接一段
**归并扫**：

- 前 11 个态（`0..10`）语义与 `padDelta` 逐条相同（`qZ/qWalk/qAdd/qBack/qC0..qC3/qR`，
  外加 `qDone`）。所以 `n = 4` 的前 `54` 步和 `padTM` 走的是同一条轨迹、同一个配置；
- 第 `12` 个态 `qMerge`（`11`）：从 `qDone` 出发右移扫过刚写的 `W n` 格 `bl`，逐格改写成 `z0`；
  撞到计数位（`z0/z1`，非 `bl` 非空白）就掉头左移，穿过改写后的 `z0` 回到最左空白；
- 落到最左空白即进终态 `qAcc`（`10`）。

⚠️ 诚实口径（12 态预算）：`padTM` 的 `qRej` 槽位让给了终态 `qAcc`；本机**不拒绝**
（`qWalk`/`qAdd` 的兜底边也指向 `qAcc`），故 `reject` 字段与 `accept` 同置 `qAcc` ——
这是形式占位，不是把拒绝伪装成接受。前 `54` 步的轨迹里这两条兜底边从未触发（`decide` 验）。

## 目标态

`tm2Merged = ⟨qAcc, [], blankA, z0^(W 4) ++ scratchW 4 4⟩` —— 左带在最左空白，
右带以 `W 4` 个 `z0` 开头，`readScratchW` 读回 `some 0`。

## 步数（全部 `decide`/`#eval` 实测，不是手填）

- 前段 `54` 步：`run 54 start4' = tm2End`（与 `padTM` 的 `end4` 逐字对齐）；
- 归并段：`run 11 tm2End = tm2Merged`（`1 + W 4 + 1 + (W 4 - 1) + 1 + 1 = 2·W 4 + 3 = 11`）；
- 总计 `54 + 11 = 65` 步：`run 65 start4' = tm2Merged`。

一般 `n` 未证（本卡只交 `n = 4` 实例）：`2·W n + 3` 的参数化扫描引理没做；
机器语义上对任意 `n` 都成立（扫描只区分 `bl` 与非 `bl`），差的是形式归纳。数字：`54 ≠ 0`、`4 ≠ 0`。
-/

import PvsNP.SavitchPadLoop
import PvsNP.SavitchScratchDone

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchPadMerge

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchIncrW SavitchFrameDepth

/-! ## §1 12 个态（`0..10` 沿用 `padTM` 的槽位，`11 = qMerge`） -/

def mZ : Fin 12 := 0
def mWalk : Fin 12 := 1
def mAdd : Fin 12 := 2
def mBack : Fin 12 := 3
def mC0 : Fin 12 := 4
def mC1 : Fin 12 := 5
def mC2 : Fin 12 := 6
def mC3 : Fin 12 := 7
def mR : Fin 12 := 8
def mDone : Fin 12 := 9
/-- 终态（接受；本机不拒绝，`reject` 也指这里）。 -/
def mAcc : Fin 12 := 10
/-- 归并扫：`bl → z0`，遇计数位掉头，遇空白收。 -/
def mMerge : Fin 12 := 11

/-- δ：`0..10` 与 `padDelta` 逐条同义；`qDone` 之后接归并扫。 -/
def padDelta2 (q : Fin 12) (g : Alph) : Fin 12 × Alph × Dir :=
  if q = mZ then
    (if g = blankA then (mWalk, symOf SG.bl, Dir.right) else (mZ, g, Dir.left))
  else if q = mWalk then
    (if g = symOf SG.bl then (mWalk, g, Dir.right)
     else if g = blankA then (mAcc, g, Dir.stay)
     else (mAdd, g, Dir.stay))
  else if q = mAdd then
    (if g = symOf SG.z1 then (mAdd, symOf SG.z0, Dir.right)
     else if g = symOf SG.z0 then (mBack, symOf SG.z1, Dir.left)
     else (mAcc, g, Dir.stay))
  else if q = mBack then
    (if g = symOf SG.z0 then (mBack, g, Dir.left) else (mC0, g, Dir.right))
  else if q = mC0 then
    (if g = symOf SG.z0 then (mC1, g, Dir.right) else (mZ, g, Dir.stay))
  else if q = mC1 then
    (if g = symOf SG.z0 then (mC2, g, Dir.right) else (mZ, g, Dir.stay))
  else if q = mC2 then
    (if g = symOf SG.z1 then (mC3, g, Dir.right) else (mZ, g, Dir.stay))
  else if q = mC3 then
    (if g = symOf SG.z0 then (mR, g, Dir.left) else (mZ, g, Dir.stay))
  else if q = mR then
    (if g = blankA then (mDone, g, Dir.stay) else (mR, g, Dir.left))
  else if q = mDone then
    (mMerge, g, Dir.right)
  else if q = mMerge then
    (if g = symOf SG.bl then (mMerge, symOf SG.z0, Dir.right)
     else if g = blankA then (mAcc, g, Dir.stay)
     else (mMerge, g, Dir.left))
  else (mAcc, g, Dir.stay)

/-- 归并机：`padTM` + 1 态 `qMerge`。 -/
def padTM2 : TM (Fin 12) Alph where
  start := mZ
  accept := mAcc
  reject := mAcc
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := padDelta2

/-! ## §2 三个配置 -/

/-- `n = 4` 起点（与 `padTM` 的 `start4` 同带面）。 -/
def start4 : Cfg (Fin 12) Alph := ⟨mZ, [], blankA, scratchW 4 0⟩

/-- 前 54 步之后：4 格 `bl` + 计数器 `4`，头在最左空白（= `padTM` 的 `end4` 换槽位）。 -/
def tm2End : Cfg (Fin 12) Alph :=
  ⟨mDone, [], blankA, List.replicate 4 (symOf SG.bl) ++ scratchW 4 4⟩

/-- 归并之后：4 格 **`z0`** + 计数器 `4`，头在最左空白。 -/
def tm2Merged : Cfg (Fin 12) Alph :=
  ⟨mAcc, [], blankA, List.replicate 4 (symOf SG.z0) ++ scratchW 4 4⟩

/-! ## §3 机器实例（步数全部 `decide` 数出来） -/

/-- **前段不变量**：`n = 4` 前 `54` 步和 `padTM` 的 `end4` 逐字对齐（只差态槽位的数值相同）。 -/
theorem padTM2_prefix54 : padTM2.run 54 start4 = tm2End := by decide

/-- **归并段**：从 `tm2End` 再走 `11` 步（`= 2·W 4 + 3`）到 `tm2Merged`。 -/
theorem padTM2_merge11 : padTM2.run 11 tm2End = tm2Merged := by decide

/-- **总步数**：`54 + 11 = 65` 步到 `tm2Merged`。 -/
theorem padTM2_total65 : padTM2.run 65 start4 = tm2Merged := by decide

/-- **验收 1（`∃ N, run`，从 `padTM` 的终点起）**：归并段真的走得动。 -/
theorem merge_run4 : ∃ N, padTM2.run N tm2End = tm2Merged := ⟨11, padTM2_merge11⟩

/-- **验收 2（读回）**：归并后右带读回 `some 0`（`z0` 是真零，不是 `bl`）。 -/
theorem merged_reads_zero4 : readScratchW (tm2Merged).right (W 4) = some 0 := by decide

/-- 同一逻辑再走一遍 `readScratchW` 的定义面（不是只靠 `decide` 的黑箱）：取前 `4` 格恰是 4 个 `z0`。 -/
theorem merged_take4 :
    (tm2Merged).right.take (W 4) = List.replicate 4 (symOf SG.z0) := by
  simp [tm2Merged, scratchW_len, W]

/-- **归并段长度**：`tm2Merged.right` 比 `tm2End.right` 长 0（只换符号不改长度）。 -/
theorem merged_len : (tm2Merged).right.length = (tm2End).right.length := by
  simp [tm2End, tm2Merged, scratchW_len]

/-! ## §4 数字（`#eval` 实测） -/

#eval (W 4 : ℕ)
#eval (padTM2.run 54 start4).state.val
#eval (padTM2.run 54 start4).right.length
#eval (padTM2.run 65 start4).state.val
#eval (padTM2.run 11 tm2End).state.val
#eval readScratchW (tm2Merged).right 4
#eval readScratchW (padTM2.run 65 start4).right 4
#eval (padTM2.run 65 start4).left.length
#eval (padTM2.run 65 start4).right.length

/-- **`(54 : ℕ) ≠ 0`**（卡面点名：前段步数）。 -/
theorem fiftyfour_ne_zero : (54 : ℕ) ≠ 0 := by decide

/-- **`(4 : ℕ) ≠ 0`**（卡面点名：`W 4`）。 -/
theorem four_ne_zero : (4 : ℕ) ≠ 0 := by decide

/-- 归并步数 `11` 不是 `0`：真扫了（`2·W 4 + 3`）。 -/
theorem eleven_ne_zero : (11 : ℕ) ≠ 0 := by decide

/-- 归并步数公式在 `n = 4` 上兑现：`2·W 4 + 3 = 11`。 -/
theorem merge_formula4 : 2 * W 4 + 3 = 11 := by decide

/-- 总步数不是前段步数：`65 ≠ 54`（归并段真的要走）。 -/
theorem total_ne_prefix : (65 : ℕ) ≠ 54 := by decide

/-- 归并**不是** `10` 步就到：`run 10 tm2End ≠ tm2Merged`（少一步都不成，`11` 是实测的那个数）。 -/
theorem merge_not_ten : padTM2.run 10 tm2End ≠ tm2Merged := by decide

/-! ## §5 公理表 -/

#print axioms padTM2_prefix54
#print axioms padTM2_merge11
#print axioms padTM2_total65
#print axioms merge_run4
#print axioms merged_reads_zero4
#print axioms merged_take4
#print axioms merged_len
#print axioms fiftyfour_ne_zero
#print axioms four_ne_zero
#print axioms eleven_ne_zero
#print axioms merge_formula4
#print axioms total_ne_prefix
#print axioms merge_not_ten

end SavitchPadMerge
end PvsNP
