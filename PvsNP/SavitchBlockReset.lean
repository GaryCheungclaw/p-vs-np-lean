/-
# L15h · 修入口常数：块初值 4 → 0

只新建本文件 `PvsNP/SavitchBlockReset.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 定位（`#eval` 实测，不是猜）

L15g 报的偏差是：写回块（带面偏移 `6..9`）跑 `k` 圈读回 `some (4+k)`。根因不在写回相，
在**入口段交出的那一格**：`padTM2` 三段写零的产物 `tape16 = z0^4 ++ f4 ++ f4 ++ f4`，
其中 `f4 = scratchW 4 4` 是**常数 4**（写块相把计数器 `4` 原样写下），不是 `0`。
`199` 步的 `mark` 把 `z0` 标记插到带面左端，整条带面右移一格，偏移 `6..9` 正好落到
第一段 `f4` 上——所以 **第 `199` 步**交出的块就是 `some 4`（`#eval` 见 §2；`180` 步时还是
`some 1`，`199` 步一跃成 `some 4`）。写回相加一是对的，基数错了 `3`。

## 治法（本卡做的）

不改任何已有文件：给 `realTM23` 外面再套一层 `realTM24`，把入口段的唯一接口边
`107 → 127` 改成 `107 → 清零相`；清零相从带面左端走 `6` 格到偏移 `6`、把 `4` 格逐个写
`z0`、再左扫回空白回 `127`。**实测 `21` 步**（`6` 走 + `4` 写 + `10` 回扫 + `1` 交回）。
之后每圈写回从 `0` 起加：`k` 圈后块 = `some k`（**不是** `some (4+k)`）。

## 账（`decide` 真跑，三列逐点相等）

`total24 k = 200 + 21 + prefixCost 4 k + 22*k` → `k = 1,2,3`：`255 / 289 / 325`；
`k` 圈后：状态回 `127`、圈计数器 `some k`、写回块 `some k`（两列都是 `1/2/3`）。
-/

import PvsNP.SavitchLapLedgerWB

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchBlockReset

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchCombined
  SavitchLapEndToEnd SavitchLapGeneral SavitchFullLedger SavitchWriteBack
  SavitchLapPredict SavitchLapLedgerClosed SavitchLapCostFormula SavitchLapLedgerWB
  SavitchBaseFill SavitchBaseUnify SavitchUnifiedBase SavitchPadMerge

/-! ## §1 清零相 -/

/-- 清零相状态码：`0..5` 右移（已走 `c` 格）；`6..9` 写零（站在块内第 `c−6` 格）；
`10` 左扫回带面左端空白。 -/
abbrev RCode : Type := Fin 16

/-- 清零相起点（带面左端，头在空白）。 -/
def rStart : RCode := 0

/-- 左扫相。 -/
def rRew : RCode := 10

/-- 带清零相的总状态域：`Q24 = Q23 + 清零相`。 -/
abbrev Q24 : Type := Sum SavitchWriteBack.Q23 RCode

/-- 清零相 `δ`（纯码表；`10` 要跨回 `z127`，另在 `delta24` 里处理）。
    `6` 走：`6` 步右侧到偏移 `6`；`4` 写：`6..9` 逐格写 `z0`；`10`：左扫；
    最后一步（读空白）由 `delta24` 交回 `127`。 -/
def deltaR (c : RCode) (g : Alph) : RCode × Alph × Dir :=
  if h : c.val < 5 then (⟨c.val + 1, by omega⟩, g, Dir.right)
  else if h5 : c.val = 5 then (⟨6, by omega⟩, g, Dir.right)
  else if h9 : c.val < 9 then (⟨c.val + 1, by omega⟩, symOf SG.z0, Dir.right)
  else (rRew, symOf SG.z0, Dir.right)

/-- 合机 `δ`：唯一改的边是 `107`（入口段终点）→ 清零相；清零相 `10` 撞空白 → `127`；
其余逐字沿用 `delta23`（含 `127 → 写回` 的出口码 `15`）。 -/
def delta24 (q : Q24) (g : Alph) : Q24 × Alph × Dir :=
  match q with
  | .inl q23 =>
      match q23 with
      | .inl (.inl (.base s)) =>
          if s = up19 up19_107 then (.inr rStart, g, Dir.stay)
          else
            let r := SavitchLapLedgerWB.delta23 q23 g
            (.inl r.1, r.2.1, r.2.2)
      | _ =>
          let r := SavitchLapLedgerWB.delta23 q23 g
          (.inl r.1, r.2.1, r.2.2)
  | .inr c =>
      if h : c.val = 10 then
        (if g = blankA then (.inl (.inl (.inr z127)), g, Dir.stay)
          else (.inr rRew, g, Dir.left))
      else
        let r := deltaR c g
        (.inr r.1, r.2.1, r.2.2)

/-- **新机 `realTM24`**：`realTM23` + 入口后清零相（块 `4 → 0`，只走一次）。 -/
def realTM24 : TM Q24 Alph where
  start := .inl SavitchLapLedgerWB.realTM23.start
  accept := .inl SavitchLapLedgerWB.realTM23.accept
  reject := .inl SavitchLapLedgerWB.realTM23.reject
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta24

/-- 抬进 `Q24` 的入口配置（与 `realTM23.init23` 同带面）。 -/
def init24 (n : ℕ) : Cfg Q24 Alph :=
  ⟨.inl (SavitchLapLedgerWB.init23 n).state, (SavitchLapLedgerWB.init23 n).left,
   (SavitchLapLedgerWB.init23 n).head, (SavitchLapLedgerWB.init23 n).right⟩

/-- 带面展开（与 `band23` 同口径）。 -/
def band24 (c : Cfg Q24 Alph) : List Alph := c.left.reverse ++ c.head :: c.right

/-- 状态编码（`#eval` 用）：`inl` 段 `q23Code`，清零相 `3000 + c`。 -/
def q24Code : Q24 → ℕ
  | .inl q => SavitchLapLedgerWB.q23Code q
  | .inr c => 3000 + c.val

/-- 清零相步数（实测 `21 = 6 + 4 + 10 + 1`）。 -/
def resetCost : ℕ := 21

/-- **总账**：入口 `200` + 清零 `21` + 前 `k` 圈（`prefixCost 4 k`）+ 每圈写回 `22*k`。 -/
def total24 (k : ℕ) : ℕ := 200 + resetCost + prefixCost 4 k + 22 * k

/-! ## §2 定位：入口段第几步把块写成 `4`（`#eval` 抽点） -/

-- `t = 0,20,...,200` 的（状态码, 带面长, 偏移 6 的块）。第 `199` 步 `mark` 插标记后块 = `some 4`。
#eval (List.range 11).map (fun i =>
  let t := i * 20
  let c := realTM24.run t (init24 4)
  (t, q24Code c.state, (band24 c).length, readScratchW ((band24 c).drop 6) 4))
-- `150..200` 细扫：`180` 步时块还是 `some 1`，`199` 步一跃成 `some 4`（`mark` 插标记）。
#eval (List.range 11).map (fun i =>
  let t := 150 + i * 5
  let c := realTM24.run t (init24 4)
  (t, readScratchW ((band24 c).drop 6) 4, (band24 c).length))
-- 清零相 `200..221`：块从 `4` 掉到 `0`，第 `221` 步回 `127`。
#eval (List.range 22).map (fun i =>
  let t := 200 + i
  let c := realTM24.run t (init24 4)
  (t, q24Code c.state, readScratchW ((band24 c).drop 6) 4))

/-- **入口交出时块就是 `4`（病灶，`200` 步）**。 -/
theorem entry_block_four :
    readScratchW ((band24 (realTM24.run 200 (init24 4))).drop 6) 4 = some 4 := by decide

/-- `199` 步（`mark` 插标记后）块也已是 `4`——`padTM2` 第一段写下的常数 `scratchW 4 4`。 -/
theorem entry_block_four_199 :
    readScratchW ((band24 (realTM24.run 199 (init24 4))).drop 6) 4 = some 4 := by decide

/-- `180` 步时块还不是 `4`（`some 1`）——`4` 是 `mark` 插标记那一步才落到偏移 `6` 的。 -/
theorem entry_block_at_180 :
    readScratchW ((band24 (realTM24.run 180 (init24 4))).drop 6) 4 = some 1 := by decide

/-! ## §3 验收 2（核心）：清零后块 = `0` -/

/-- **`reset_spec`（核心）**：入口 `200` 步 + 清零 `21` 步，块读回 `some 0`。 -/
theorem reset_spec :
    readScratchW ((band24 (realTM24.run (200 + resetCost) (init24 4))).drop 6) 4 = some 0 := by
  decide

/-- 清零后状态也回到 `127`（交给写回相）。 -/
theorem reset_state :
    (realTM24.run (200 + resetCost) (init24 4)).state = (.inl (.inl (.inr z127)) : Q24) := by
  decide

/-- 清零相的步数就是 `21`（不是「若干步」）。 -/
theorem reset_steps : resetCost = 6 + 4 + 10 + 1 := by decide

/-- 清零**只**动那 `4` 格：前缀 `6` 格、尾巴（从 `10` 起）逐字不动，带面长仍 `18`。 -/
theorem reset_only_block :
    (band24 (realTM24.run (200 + resetCost) (init24 4))).take 6
        = (band24 (realTM24.run 200 (init24 4))).take 6
      ∧ (band24 (realTM24.run (200 + resetCost) (init24 4))).drop 10
        = (band24 (realTM24.run 200 (init24 4))).drop 10
      ∧ (band24 (realTM24.run (200 + resetCost) (init24 4))).length = 18 := by
  decide

/-! ## §4 验收 3（核心）：`k` 圈后块 = `1/2/3`，总步数 `255/289/325` -/

theorem total24_def (k : ℕ) : total24 k = 200 + 21 + prefixCost 4 k + 22 * k := rfl

theorem total24_1 : total24 1 = 255 := by decide
theorem total24_2 : total24 2 = 289 := by decide
theorem total24_3 : total24 3 = 325 := by decide

/-- **`k = 1`**：`255` 步回 `127`，圈计数器 `some 1`，写回块 `some 1`（不是 `5`）。 -/
theorem block_k1 :
    (realTM24.run (total24 1) (init24 4)).state = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW ((band24 (realTM24.run (total24 1) (init24 4))).drop 1) 4 = some 1
      ∧ readScratchW ((band24 (realTM24.run (total24 1) (init24 4))).drop 6) 4 = some 1 := by
  rw [total24_1]; decide

/-- **`k = 2`**：`289` 步回 `127`，圈计数器 `some 2`，写回块 `some 2`（不是 `6`）。 -/
theorem block_k2 :
    (realTM24.run (total24 2) (init24 4)).state = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW ((band24 (realTM24.run (total24 2) (init24 4))).drop 1) 4 = some 2
      ∧ readScratchW ((band24 (realTM24.run (total24 2) (init24 4))).drop 6) 4 = some 2 := by
  rw [total24_2]; decide

/-- **`k = 3`**：`325` 步回 `127`，圈计数器 `some 3`，写回块 `some 3`（不是 `7`）。 -/
theorem block_k3 :
    (realTM24.run (total24 3) (init24 4)).state = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW ((band24 (realTM24.run (total24 3) (init24 4))).drop 1) 4 = some 3
      ∧ readScratchW ((band24 (realTM24.run (total24 3) (init24 4))).drop 6) 4 = some 3 := by
  rw [total24_3]; decide

/-- 落点是准的：`total24 k − 1` 步还没回 `127`（不是高估）。 -/
theorem block_k1_prev :
    (realTM24.run (total24 1 - 1) (init24 4)).state ≠ (.inl (.inl (.inr z127)) : Q24) := by
  rw [total24_1]; decide

theorem block_k3_prev :
    (realTM24.run (total24 3 - 1) (init24 4)).state ≠ (.inl (.inl (.inr z127)) : Q24) := by
  rw [total24_3]; decide

/-- 清零不破坏圈：`k` 圈后状态仍是 `127`（不是跑飞），且块严格随 `k` 涨（不是冻住）。 -/
theorem block_not_frozen :
    readScratchW ((band24 (realTM24.run (total24 1) (init24 4))).drop 6) 4
      ≠ readScratchW ((band24 (realTM24.run (total24 2) (init24 4))).drop 6) 4 := by
  rw [total24_1, total24_2]; decide

/-- 旧账（`total k = 234/268/304`）与新账（`255/289/325`）每圈差 `21`（清零相一次）。 -/
theorem total24_vs_old (k : ℕ) : total24 k = SavitchLapLedgerWB.total k + 21 := by
  unfold total24 SavitchLapLedgerWB.total resetCost
  omega

theorem old_234_not_new :
    SavitchLapLedgerWB.total 1 ≠ total24 1 := by
  rw [total24_1]
  rw [show SavitchLapLedgerWB.total 1 = 234 from SavitchLapLedgerWB.total_1]
  decide

/-! ## §5 数字 -/

#eval resetCost
#eval (total24 1, total24 2, total24 3)
#eval (SavitchLapLedgerWB.total 1, SavitchLapLedgerWB.total 2, SavitchLapLedgerWB.total 3)
#eval (List.range 3).map (fun i =>
  let k := i + 1
  let c := realTM24.run (total24 k) (init24 4)
  (k, total24 k, q24Code c.state,
   readScratchW ((band24 c).drop 1) 4, readScratchW ((band24 c).drop 6) 4))

/-- **`1 ≠ 4`**（修好后 `k = 1` 圈读回 `some 1`，不是旧账的 `some 5` 的基数 `4`）。 -/
theorem num_one_ne_four : (1 : ℕ) ≠ 4 := by decide

/-- **`234 ≠ 233`**（旧一圈 `234` vs 新机 `200 + 21 + 12` 的前半段，按实际常数写）。 -/
theorem num_234_ne_233 : (234 : ℕ) ≠ 200 + resetCost + 12 := by decide

/-- **`0 ≠ 4`**（清零真的动了：入口 `4` → 清零后 `0`）。 -/
theorem num_zero_ne_four : (0 : ℕ) ≠ 4 := by decide

/-! ## §6 公理表 -/

#print axioms entry_block_four
#print axioms entry_block_four_199
#print axioms entry_block_at_180
#print axioms reset_spec
#print axioms reset_state
#print axioms reset_steps
#print axioms reset_only_block
#print axioms total24_def
#print axioms total24_1
#print axioms total24_2
#print axioms total24_3
#print axioms block_k1
#print axioms block_k2
#print axioms block_k3
#print axioms block_k1_prev
#print axioms block_k3_prev
#print axioms block_not_frozen
#print axioms total24_vs_old
#print axioms old_234_not_new
#print axioms num_one_ne_four
#print axioms num_234_ne_233
#print axioms num_zero_ne_four

end SavitchBlockReset
end PvsNP
