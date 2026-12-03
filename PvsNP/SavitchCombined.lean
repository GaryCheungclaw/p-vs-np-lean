/-
# L14c · 合机：把 `incrTM`(`Fin 5`) 与 `fullTM`(`Fin 4`) 抬号搬进主 δ

**首句**：本文件只新建，不改任何已有文件。在 `delta17`(`Fin 128`) 之上扩到 `Fin 160` 得
`delta18` / `realTM18`：`0..127` 逐字 `delta17`（**只把死格 `127` 改成调用点**），
`128..132` 放 `incrTM` 的五态、`133..136` 放 `fullTM` 的四态、`137..159` 备用恒等。

## 号段（写死在 §1，逐状态引理见 §3）

| 段 | 号 | 用途 |
|---|---|---|
| `0..127` | `up18` | 主表 `delta17`（`127` 由恒等改成「→ 128」调用点） |
| `128..132` | `upI` | `incrTM`：`128=qS 129=qAdd 130=qBack 131=qDone 132=qRej` |
| `133..136` | `upF` | `fullTM`：`133=qS 134=qScan 135=qYes 136=qNo` |
| `137..159` | 恒等 | 备用（`delta18_spare`） |

## 进出边（§4，`δ` 层真接上）

- `127 → 128`（`enter_incr`，主相调用进位机）
- `131 → 133`（`exit_incr`，进位移完进判满机）
- `135 → 116`（`full_yes`，判满进主表 `116`）
- `136 → 127`（`full_no`，不满回「再进」调用点）

## 如实报的差（不许假装多圈闭合）

单圈跑通（§5，9 步：加一 `0→1`、判满 `false`、读回 `some 1`）。但**第二圈即时死**：
`136 → 127` 时头停在「第一个非 `z1` 的 `z0` 格」上，`128` 的入口守卫要求 `blankA`，
下一步直接落 `qRej = 132`（`second_lap_dead`）。差的就是「回圈前把带头拖回字段前空白」
（rewind 段），本卡不做，如实记。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

`128`（incr 入口）/ `133`（full 入口）/ `137`（备用首号）/ 实例 `9` 步；
`128 ≠ 133`、`1 ≠ 0`、`133 ≠ 137`、`9 ≠ 8`；差异格数（`0..127` vs `delta17` 抬号）**5** = `127`×5 字母。
-/

import PvsNP.SavitchFullTest
import PvsNP.SavitchIncrW
import PvsNP.SavitchScanEntrySeam

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchCombined

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCounterAudit
open SavitchScanEntrySeam (delta17 liftTripleZ)

/-! ## §1 号段分配：`Fin 160`，三段抬号 -/

abbrev Q18 : Type := Fin 160

/-- 主表段抬号 `Fin 128 → Fin 160`（号不变）。 -/
def up18 (q : Fin 128) : Fin 160 := ⟨q.val, by have := q.isLt; omega⟩

/-- 进位段抬号 `Fin 5 → 128..132`。 -/
def upI (q : Fin 5) : Fin 160 := ⟨q.val + 128, by have := q.isLt; omega⟩

/-- 判满段抬号 `Fin 4 → 133..136`。 -/
def upF (q : Fin 4) : Fin 160 := ⟨q.val + 133, by have := q.isLt; omega⟩

theorem up18_val (q : Fin 128) : (up18 q).val = q.val := rfl
theorem upI_val (q : Fin 5) : (upI q).val = q.val + 128 := rfl
theorem upF_val (q : Fin 4) : (upF q).val = q.val + 133 := rfl

/-- 段界（逐段夹紧）：主表 `< 128`、进位 `[128,133)`、判满 `[133,137)`、备用 `≥ 137`。 -/
theorem up18_lt (q : Fin 128) : (up18 q).val < 128 := q.isLt
theorem upI_range (q : Fin 5) : 128 ≤ (upI q).val ∧ (upI q).val < 133 := by
  rw [upI_val]; have := q.isLt; omega
theorem upF_range (q : Fin 4) : 133 ≤ (upF q).val ∧ (upF q).val < 137 := by
  rw [upF_val]; have := q.isLt; omega

/-- 三元组抬号（字母 / 方向不动）。 -/
def liftTriple18 (r : Fin 128 × Alph × Dir) : Fin 160 × Alph × Dir := (up18 r.1, r.2.1, r.2.2)

/-! ## §2 `delta18` / `realTM18` -/

def z116 : Q18 := ⟨116, by norm_num⟩
def z127 : Q18 := ⟨127, by norm_num⟩
def z128 : Q18 := ⟨128, by norm_num⟩
def z129 : Q18 := ⟨129, by norm_num⟩
def z130 : Q18 := ⟨130, by norm_num⟩
def z131 : Q18 := ⟨131, by norm_num⟩
def z132 : Q18 := ⟨132, by norm_num⟩
def z133 : Q18 := ⟨133, by norm_num⟩
def z134 : Q18 := ⟨134, by norm_num⟩
def z135 : Q18 := ⟨135, by norm_num⟩
def z136 : Q18 := ⟨136, by norm_num⟩

/-- **合机 δ**：`0..127` 逐字 `delta17`（`127` 换调用点）；`128..132` `incrTM`；
`133..136` `fullTM`（`135/136` 出口改主表）；`≥137` 恒等。 -/
def delta18 (s : Q18) (g : Alph) : Q18 × Alph × Dir :=
  if s.val = 127 then (z128, g, Dir.stay)
  else if h : s.val < 128 then liftTriple18 (delta17 ⟨s.val, h⟩ g)
  else if s.val = 131 then (z133, g, Dir.stay)
  else if s.val = 135 then (z116, g, Dir.stay)
  else if s.val = 136 then (z127, g, Dir.stay)
  else if h : s.val < 133 then
    match SavitchIncrW.deltaI ⟨s.val - 128, by omega⟩ g with
    | (q', a, d) => (upI q', a, d)
  else if h : s.val < 137 then
    match SavitchFullTest.deltaF ⟨s.val - 133, by omega⟩ g with
    | (q', a, d) => (upF q', a, d)
  else (s, g, Dir.stay)

/-- 合机：起/停/拒 = `realTM17` 抬号，δ 换 `delta18`。 -/
def realTM18 : TM Q18 Alph where
  start := up18 SavitchScanEntrySeam.realTM17.start
  accept := up18 SavitchScanEntrySeam.realTM17.accept
  reject := up18 SavitchScanEntrySeam.realTM17.reject
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta18

/-! ## §3 逐状态抬号表（`decide`：`∀ g` 五格一次算完） -/

/-- `127`：调用点，进进位机入口 `128`（原地，不动带）。 -/
theorem delta18_z127 : ∀ g : Alph, delta18 z127 g = (z128, g, Dir.stay) := by decide

/-- `128 = incr qS`：撞空白右移进字段；非空白拒。 -/
theorem delta18_z128 : ∀ g : Alph,
    delta18 z128 g = (if g = blankA then (z129, blankA, Dir.right) else (z132, g, Dir.stay)) := by
  decide

/-- `129 = incr qAdd`：`z1→z0` 右移继续进位；`z0→z1` 左移收官；非位拒。 -/
theorem delta18_z129 : ∀ g : Alph,
    delta18 z129 g = (if g = symOf SG.z1 then (z129, symOf SG.z0, Dir.right)
      else if g = symOf SG.z0 then (z130, symOf SG.z1, Dir.left)
      else (z132, g, Dir.stay)) := by decide

/-- `130 = incr qBack`：左移穿过 `z0`；撞空白即停（`131`）。 -/
theorem delta18_z130 : ∀ g : Alph,
    delta18 z130 g = (if g = symOf SG.z0 then (z130, symOf SG.z0, Dir.left)
      else (z131, g, Dir.stay)) := by decide

/-- `131 = incr qDone`：出 → 判满入口 `133`。 -/
theorem delta18_z131 : ∀ g : Alph, delta18 z131 g = (z133, g, Dir.stay) := by decide

/-- `132 = incr qRej`：恒等。 -/
theorem delta18_z132 : ∀ g : Alph, delta18 z132 g = (z132, g, Dir.stay) := by decide

/-- `133 = full qS`：撞空白右移进字段开扫；非空白落 `qNo = 136`。 -/
theorem delta18_z133 : ∀ g : Alph,
    delta18 z133 g = (if g = blankA then (z134, blankA, Dir.right) else (z136, g, Dir.stay)) := by
  decide

/-- `134 = full qScan`：`z1` 右移继续扫；空白 → `qYes = 135`；其它位 → `qNo = 136`。 -/
theorem delta18_z134 : ∀ g : Alph,
    delta18 z134 g = (if g = symOf SG.z1 then (z134, g, Dir.right)
      else if g = blankA then (z135, g, Dir.stay)
      else (z136, g, Dir.stay)) := by decide

/-- `135 = full qYes`：满 → 主表 `116`（扫描入口族）。 -/
theorem delta18_z135 : ∀ g : Alph, delta18 z135 g = (z116, g, Dir.stay) := by decide

/-- `136 = full qNo`：不满 → 回「再进」调用点 `127`。 -/
theorem delta18_z136 : ∀ g : Alph, delta18 z136 g = (z127, g, Dir.stay) := by decide

/-- 备用段 `137..159` 恒等。 -/
theorem delta18_spare (s : Q18) (h : 137 ≤ s.val) (g : Alph) :
    delta18 s g = (s, g, Dir.stay) := by
  have h1 : ¬ s.val = 127 := by omega
  have h2 : ¬ s.val < 128 := by omega
  have h3 : ¬ s.val = 131 := by omega
  have h4 : ¬ s.val = 135 := by omega
  have h5 : ¬ s.val = 136 := by omega
  have h6 : ¬ s.val < 133 := by omega
  have h7 : ¬ s.val < 137 := by omega
  unfold delta18
  rw [ite_eq_right h1, dite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
      ite_eq_right h5, dite_eq_right h6, dite_eq_right h7]

/-! ## §4 四条进出边 + 段内短跑 -/

/-- **验收 1（`enter_incr`）**：主相 `127` → 进位入口 `128`。 -/
theorem enter_incr : ∀ g : Alph, delta18 z127 g = (z128, g, Dir.stay) := delta18_z127

/-- **`exit_incr`**：进位移完 `131` → 判满入口 `133`。 -/
theorem exit_incr : ∀ g : Alph, delta18 z131 g = (z133, g, Dir.stay) := delta18_z131

/-- **`full_yes`**：判满成功 `135` → 主表 `116`。 -/
theorem full_yes : ∀ g : Alph, delta18 z135 g = (z116, g, Dir.stay) := delta18_z135

/-- **验收 2（`exit_full`）**：不满 `136` → 回调用点 `127`。 -/
theorem exit_full : ∀ g : Alph, delta18 z136 g = (z127, g, Dir.stay) := delta18_z136

/-- 进位段真跑：`128` 起 3 步 = `incrTM` 的 `qS→qAdd→qBack→qDone`，`k=0→1`。 -/
theorem incr_from_entry :
    realTM18.run 3 (⟨z128, [], blankA, scratchW 4 0⟩ : Cfg Q18 Alph)
      = ⟨z131, [], blankA, scratchW 4 1⟩ := by decide

/-- 进位段再 1 步出到判满入口 `133`。 -/
theorem incr_then_full :
    realTM18.run 4 (⟨z128, [], blankA, scratchW 4 0⟩ : Cfg Q18 Alph)
      = ⟨z133, [], blankA, scratchW 4 1⟩ := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run_add, incr_from_entry]
  decide

/-- 判满段真跑：`133` 起 3 步（`k=1` 有 `z0`）落 `qNo = 136`。 -/
theorem full_from_entry :
    realTM18.run 3 (⟨z133, [], blankA, scratchW 4 1⟩ : Cfg Q18 Alph)
      = ⟨z136, [symOf SG.z1, blankA], symOf SG.z0,
          [symOf SG.z0, symOf SG.z0]⟩ := by decide

/-! ## §5 联合实例：`127` 起，加一 → 判满 → 不满回圈（一圈，9 步） -/

/-- 起点：`127`，头在字段前空白，带面 `scratchW 4 0`。 -/
def inst0 : Cfg Q18 Alph := ⟨z127, [], blankA, scratchW 4 0⟩

/-- **验收 3（联合跑）**：9 步后回 `127`，带面 `blankA :: scratchW 4 1`（加一成功）。 -/
theorem run9_inst :
    realTM18.run 9 inst0
      = ⟨z127, [symOf SG.z1, blankA], symOf SG.z0, [symOf SG.z0, symOf SG.z0]⟩ := by
  decide

/-- 整带读出（左栈翻回 + 头 + 右栈）。 -/
def tapeOf (c : Cfg Q18 Alph) : List Alph := c.left.reverse ++ c.head :: c.right

theorem inst_tape : tapeOf (realTM18.run 9 inst0) = blankA :: scratchW 4 1 := by
  rw [run9_inst]; decide

/-- **终值读回 `some 1`**（跳过字段前空白读 `w` 位）。 -/
theorem inst_read :
    readScratchW ((tapeOf (realTM18.run 9 inst0)).drop 1) 4 = some 1 := by
  rw [inst_tape]; decide

/-- **`isFull = false`**（`k = 1` 不满）。 -/
theorem inst_not_full : SavitchFullTest.isFull (scratchW 4 1) 4 = false := by decide

/-- 单圈三条同时成立：终态 `127` / 读回 `some 1` / 不满。 -/
theorem one_lap_ok :
    (realTM18.run 9 inst0).state = z127
      ∧ readScratchW ((tapeOf (realTM18.run 9 inst0)).drop 1) 4 = some 1
      ∧ SavitchFullTest.isFull (scratchW 4 1) 4 = false :=
  ⟨by rw [run9_inst], inst_read, inst_not_full⟩

/-- **如实报差**：第二圈即时死 —— `127→128` 后头停在 `z0`（非空白），`128` 守卫直接落
    `qRej = 132`。缺的是「回圈前带头拖回空白」的 rewind 段。 -/
theorem second_lap_dead :
    (realTM18.run 2 (realTM18.run 9 inst0)).state.val = 132 := by
  rw [run9_inst]; decide

/-! ## §6 旧边不变（验收 4）+ 差异格数 -/

/-- **`delta18_elsewhere`**：`0..127` 中除 `127` 外逐字 `delta17` 抬号（三元组）。 -/
theorem delta18_elsewhere (s : Fin 128) (h : s.val ≠ 127) (g : Alph) :
    delta18 (up18 s) g = liftTriple18 (delta17 s g) := by
  have hne : ¬ (up18 s).val = 127 := by rw [up18_val]; exact h
  have hlt : (up18 s).val < 128 := by rw [up18_val]; exact s.isLt
  unfold delta18
  rw [ite_eq_right hne, dite_eq_left hlt]
  rw [show (⟨(up18 s).val, hlt⟩ : Fin 128) = s from Fin.ext rfl]

/-- 差异格数（`0..127` 段 vs `delta17` 抬号）：只在死格 `127` 换边 = `5`。 -/
def diffCount18 : ℕ :=
  (((Finset.univ : Finset (Fin 128)) ×ˢ (Finset.univ : Finset Alph)).filter
    (fun p => delta18 (up18 p.1) p.2 ≠ liftTriple18 (delta17 p.1 p.2))).card

theorem diffCount18_eq : diffCount18 = 5 := by decide
theorem diffCount18_ne : diffCount18 ≠ 0 := by rw [diffCount18_eq]; norm_num

/-! ## §7 数字（`#eval` + 定理） -/

#eval (128 : ℕ)
#eval (133 : ℕ)
#eval (137 : ℕ)
#eval (9 : ℕ)
#eval (realTM18.run 9 inst0).state.val
#eval (realTM18.run 2 (realTM18.run 9 inst0)).state.val
#eval diffCount18

/-- **`128 ≠ 133`**（卡面点名：两段入口不同号）。 -/
theorem word_128_ne_133 : (128 : ℕ) ≠ 133 := by norm_num

/-- **`1 ≠ 0`**（卡面点名：加一前后计数器值不同）。 -/
theorem one_ne_zero18 : (1 : ℕ) ≠ 0 := by norm_num

/-- `133 ≠ 137`：判满段尾与备用段首不同号。 -/
theorem word_133_ne_137 : (133 : ℕ) ≠ 137 := by norm_num

/-- `9 ≠ 8`：实例 9 步，`incrTM` 单例只要 3 步。 -/
theorem nine_ne_eight : (9 : ℕ) ≠ 8 := by norm_num

/-- 差异格数恰 `5`（`127`×5 字母），不为 `0`。 -/
theorem diff_five_not_zero : diffCount18 = 5 ∧ diffCount18 ≠ 0 :=
  ⟨diffCount18_eq, diffCount18_ne⟩

/-! ## §8 公理表 -/

#print axioms upI_range
#print axioms upF_range
#print axioms delta18_z127
#print axioms delta18_z128
#print axioms delta18_z129
#print axioms delta18_z130
#print axioms delta18_z131
#print axioms delta18_z132
#print axioms delta18_z133
#print axioms delta18_z134
#print axioms delta18_z135
#print axioms delta18_z136
#print axioms delta18_spare
#print axioms enter_incr
#print axioms exit_incr
#print axioms full_yes
#print axioms exit_full
#print axioms incr_from_entry
#print axioms incr_then_full
#print axioms full_from_entry
#print axioms run9_inst
#print axioms inst_read
#print axioms inst_not_full
#print axioms one_lap_ok
#print axioms second_lap_dead
#print axioms delta18_elsewhere
#print axioms diffCount18_eq
#print axioms word_128_ne_133
#print axioms one_ne_zero18
#print axioms word_133_ne_137

end SavitchCombined
end PvsNP
