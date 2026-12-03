/-
# L13w · 避开 `18` 的出口：扩到 `Fin 128`，重排段尾落新相 `116` 再进 `108/110`

**首句**：本文件新建候选机 `delta17`（`Fin 128`）：旧 `0..115` 逐字 `delta16x`（仅 `107` 换边），
重排段 `107 → 117..123` 逐字 `delta16y`，只把**段尾落点从 `18` 改成新相 `116`**
（`116` 在 `delta16y` 里是死格恒等格），再由 `116` 一步进扫描入口 `110`（`depthTst` 的
carry=`z0` 变体）；另开 `124..127` 四号作入口族其余进位变体（`124→108`、`125→109`、
`126→111`、`127` 恒等保留、**本轮未接线**，如实记）。**`18` 的出口一格没动**。

## 卡面号按源码修正（诚实边界）

卡面写「`Fin 120`、新相 `116..119`」。按源码 `delta16y` 已是 `Fin 124`，重排段占
`117..123`（写相 `117..119`、回相 `120..123`），`116` 恰是唯一没接线的号；`Fin 120`
连 `120..123` 都没有、装不下写/回 8 相。卡面自己也写「按源码定」，故取 `Fin 128`。

## 入口为什么没被动到（验收 4 原理）

入口第 2 步是 `descend z0`（`18`）、第 3 步要落 `pushRd z0`（`10`）。本机只改 `107` 与
`≥116` 的新号，`18` 及各旧相走 `delta16x` 逐字，故入口前 3 步与 `realTM16y` 抬号后
**逐字段相同**（`decide` 证），第 3 步仍是 `10`。

零 `sorry` / `admit` / 新 `axiom`；文末公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

`107`（圈体出口）、`116`（重排新落点）、`110`（扫描入口 carry=z0）、`108`（`depthTst` 裸号）、
`10`（入口第 3 步 `pushRd z0`）：`116 ≠ 108`、`10 ≠ 110`；重排 `8` 步到 `116`、再 `1` 步到 `110`；
差异格 vs `delta16x` 抬号 **5** = `107`×5 字母；vs `delta16y` 抬号 **10** = `{116,123}`×5 字母。
-/

import PvsNP.SavitchRewriteSeg
import PvsNP.SavitchDepthScan
import PvsNP.SavitchDepthEntrySeam

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchScanEntrySeam

open SavitchStackTM SavitchRealTM SavitchBackMerge SavitchDepthBranch SavitchDepthScan
  SavitchDepthEntrySeam SavitchFrameDepth SavitchMachineK0 SavitchCounterAudit
  SavitchRewriteSeg

/-! ## §1 扩状态机 `Fin 128`：抬号 + 4 个新号 `124..127` -/

/-- 新状态空间：`124 + 4`。 -/
abbrev Qz : Type := Fin 128

/-- 旧 `Fin 116` / `Fin 124` 抬进 `Fin 128`（只抬状态号）。 -/
def upQz (q : Fin 116) : Fin 128 := ⟨q.val, by have := q.isLt; omega⟩
def upQzG (q : Fin 124) : Fin 128 := ⟨q.val, by have := q.isLt; omega⟩

theorem upQz_val (q : Fin 116) : (upQz q).val = q.val := rfl

/-- δ 三元组抬号（字母 / 方向不动）。 -/
def liftTripleZ (r : Fin 116 × Alph × Dir) : Fin 128 × Alph × Dir := (upQz r.1, r.2.1, r.2.2)
def liftTripleG (r : Fin 124 × Alph × Dir) : Fin 128 × Alph × Dir := (upQzG r.1, r.2.1, r.2.2)

/-- 构型抬号（带面不动）。 -/
def liftCfgG (c : Cfg (Fin 124) Alph) : Cfg (Fin 128) Alph :=
  ⟨upQzG c.state, c.left, c.head, c.right⟩

def z107 : Qz := ⟨107, by norm_num⟩
def z116 : Qz := ⟨116, by norm_num⟩
def z117 : Qz := ⟨117, by norm_num⟩
def z118 : Qz := ⟨118, by norm_num⟩
def z119 : Qz := ⟨119, by norm_num⟩
def z120 : Qz := ⟨120, by norm_num⟩
def z121 : Qz := ⟨121, by norm_num⟩
def z122 : Qz := ⟨122, by norm_num⟩
def z123 : Qz := ⟨123, by norm_num⟩
def z124 : Qz := ⟨124, by norm_num⟩
def z125 : Qz := ⟨125, by norm_num⟩
def z126 : Qz := ⟨126, by norm_num⟩
def z127 : Qz := ⟨127, by norm_num⟩
def z108 : Qz := ⟨108, by norm_num⟩
def z109 : Qz := ⟨109, by norm_num⟩
def z110 : Qz := ⟨110, by norm_num⟩
def z111 : Qz := ⟨111, by norm_num⟩
def z18 : Qz := ⟨18, by norm_num⟩

/-! ## §2 `delta17`：重排段尾落 `116`，新相再进 `110` -/

/-- **`delta17`**：`107 → 117..123` 逐字 `delta16y` 写/回段，段尾 `123` 落新相 `116`
（原 `18`）；`116 → 110`（stay）；新号 `124→108`、`125→109`、`126→111`、`127` 恒等。
旧状态（`< 116` 且 `≠ 107`）逐字 `delta16x` 抬号。 -/
def delta17 (s : Qz) (g : Alph) : Qz × Alph × Dir :=
  if s.val = 107 then (z117, symOf SG.z0, Dir.right)
  else if h : s.val < 116 then liftTripleZ (delta16x ⟨s.val, h⟩ g)
  else if s.val = 117 then (z118, symOf SG.z0, Dir.right)
  else if s.val = 118 then (z119, symOf SG.z0, Dir.right)
  else if s.val = 119 then (z120, symOf SG.z0, Dir.right)
  else if s.val = 120 then (z121, g, Dir.left)
  else if s.val = 121 then (z122, g, Dir.left)
  else if s.val = 122 then (z123, g, Dir.left)
  else if s.val = 123 then (z116, g, Dir.left)
  else if s.val = 116 then (z110, g, Dir.stay)
  else if s.val = 124 then (z108, g, Dir.stay)
  else if s.val = 125 then (z109, g, Dir.stay)
  else if s.val = 126 then (z111, g, Dir.stay)
  else (s, g, Dir.stay)

/-- 接缝真机：起/停/拒 = `realTM16y` 抬号，只换 `δ`。 -/
def realTM17 : TM Qz Alph where
  start := upQzG realTM16y.start
  accept := upQzG realTM16y.accept
  reject := upQzG realTM16y.reject
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta17

/-- 逐条边（`decide` 在有限字母表上全称量化验证：`∀ g` 五格一次算完）。 -/
theorem delta17_z107 : ∀ g : Alph, delta17 z107 g = (z117, symOf SG.z0, Dir.right) := by decide
theorem delta17_z117 : ∀ g : Alph, delta17 z117 g = (z118, symOf SG.z0, Dir.right) := by decide
theorem delta17_z118 : ∀ g : Alph, delta17 z118 g = (z119, symOf SG.z0, Dir.right) := by decide
theorem delta17_z119 : ∀ g : Alph, delta17 z119 g = (z120, symOf SG.z0, Dir.right) := by decide
theorem delta17_z120 : ∀ g : Alph, delta17 z120 g = (z121, g, Dir.left) := by decide
theorem delta17_z121 : ∀ g : Alph, delta17 z121 g = (z122, g, Dir.left) := by decide
theorem delta17_z122 : ∀ g : Alph, delta17 z122 g = (z123, g, Dir.left) := by decide

/-- **段尾（本卡主改）**：`123 → 116`（`delta16y` 这里是 `→ 18`）。 -/
theorem delta17_z123 : ∀ g : Alph, delta17 z123 g = (z116, g, Dir.left) := by decide

/-- **新相 `116` 一步进扫描入口 `110`**（`depthTst` 的 carry=`z0` 变体）。 -/
theorem delta17_z116 : ∀ g : Alph, delta17 z116 g = (z110, g, Dir.stay) := by decide
theorem delta17_z124 : ∀ g : Alph, delta17 z124 g = (z108, g, Dir.stay) := by decide
theorem delta17_z125 : ∀ g : Alph, delta17 z125 g = (z109, g, Dir.stay) := by decide
theorem delta17_z126 : ∀ g : Alph, delta17 z126 g = (z111, g, Dir.stay) := by decide

/-- **旧边不变（验收 1 `delta17_elsewhere`）**：`s.val ≠ 107` 的旧 116 格上
`delta17 = delta16x`（抬号，三元组逐字）。 -/
theorem delta17_elsewhere (s : Fin 116) (h : s.val ≠ 107) (g : Alph) :
    delta17 (upQz s) g = liftTripleZ (delta16x s g) := by
  have hne : ¬ (upQz s).val = 107 := by rw [upQz_val]; exact h
  have hlt : (upQz s).val < 116 := by rw [upQz_val]; exact s.isLt
  unfold delta17
  rw [ite_eq_right hne, dite_eq_left hlt]
  rw [show (⟨(upQz s).val, hlt⟩ : Fin 116) = s from Fin.ext rfl]

/-- **差异格数（vs `delta16x` 抬号）**：旧 116 格 × 5 字母 = **5**（只在 `107`）。 -/
def diffCountZ : ℕ :=
  (((Finset.univ : Finset (Fin 116)) ×ˢ (Finset.univ : Finset Alph)).filter
    (fun p => delta17 (upQz p.1) p.2 ≠ liftTripleZ (delta16x p.1 p.2))).card

theorem diffCountZ_eq : diffCountZ = 5 := by decide
theorem diffCountZ_ne : diffCountZ ≠ 0 := by rw [diffCountZ_eq]; norm_num

/-- **差异格数（vs `delta16y` 抬号）**：`{116,123}` × 5 字母 = **10**
（`123` 尾改目标、`116` 从恒等格变成分派格）。 -/
def diffCountZvsY : ℕ :=
  (((Finset.univ : Finset (Fin 124)) ×ˢ (Finset.univ : Finset Alph)).filter
    (fun p => delta17 (upQzG p.1) p.2 ≠ liftTripleG (delta16y p.1 p.2))).card

theorem diffCountZvsY_eq : diffCountZvsY = 10 := by decide

/-! ## §3 重排 `8` 步落 `116`，再 `1` 步进 `110` -/

/-- 重排段入口（`107, [3,3,2], blankA, []`）。 -/
def lapExitZ : Cfg Qz Alph := ⟨z107, [3, 3, 2], blankA, []⟩

/-- 重排落点：`116, [3,3,2], z0, [z0,z0,z0,blankA]`（带面与 `delta16y` 落 `18` 时一致）。 -/
def lapDoneZ : Cfg Qz Alph :=
  ⟨z116, [3, 3, 2], symOf SG.z0, [symOf SG.z0, symOf SG.z0, symOf SG.z0, blankA]⟩

/-- 扫描入口：`110`（`depthTst` 的 carry=`z0` 变体），带面不动。 -/
def scanEntryZ : Cfg Qz Alph :=
  ⟨z110, [3, 3, 2], symOf SG.z0, [symOf SG.z0, symOf SG.z0, symOf SG.z0, blankA]⟩

/-- **重排 8 步**：`107 → ... → 123 → 116`（带面与 `delta16y` 落 `18` 时逐字段相同）。 -/
theorem run8_lapExitZ : realTM17.run 8 lapExitZ = lapDoneZ := by decide

/-- **`116` 一步进 `110`**（第 9 步）。 -/
theorem run9_lapExitZ : realTM17.run 9 lapExitZ = scanEntryZ := by
  rw [show (9 : ℕ) = 8 + 1 from rfl, TM.run_add, run8_lapExitZ]
  decide

/-- **验收 2（`scan_entry_from_lap`）**：新落点相 `116` 的下一步值 ∈ `{108,110}`（实为 `110`）。 -/
theorem scan_entry_from_lap : ∀ g : Alph, (delta17 z116 g).1.val ∈ ({108, 110} : Finset ℕ) := by
  decide

/-- **验收 3（`lap_to_scan`）**：∃ `n`（闭式 `9`），重排入口跑完落扫描入口 `110`。 -/
theorem lap_to_scan :
    ∃ n, (realTM17.run n lapExitZ).state.val ∈ ({108, 110} : Finset ℕ) := by
  refine ⟨9, ?_⟩
  rw [run9_lapExitZ]
  decide

/-- 落点相与入口号不同：`116 ≠ 108`。 -/
theorem z116_ne_108 : (116 : ℕ) ≠ 108 := by norm_num
theorem z116_ne_110 : (116 : ℕ) ≠ 110 := by norm_num

/-! ## §4 入口回归（验收 4）：`18` 的出口一格没动，入口前 3 步逐字段不变 -/

/-- 整机 23 步 = 圈体出口（与 `realTM16y` 同一路径，抬号）。 -/
theorem run_23z : realTM17.run 23 (realTM17.init [false]) = lapExitZ := by decide

/-- **入口前 3 步逐字段不变**：`realTM17` 的 `run k`（`k = 1,2,3`）= `realTM16y` 的抬号。 -/
theorem entry_first_three :
    realTM17.run 1 (realTM17.init [false]) = liftCfgG (realTM16y.run 1 (realTM16y.init [false])) ∧
    realTM17.run 2 (realTM17.init [false]) = liftCfgG (realTM16y.run 2 (realTM16y.init [false])) ∧
    realTM17.run 3 (realTM17.init [false]) = liftCfgG (realTM16y.run 3 (realTM16y.init [false])) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **验收 4 主**：入口第 2 步仍是 `descend z0`（`18`）、第 3 步仍落 `pushRd z0`（`10`）；
    新分派从 `116` 走、`18` 的出口仍是 `pushRd`——`10 ≠ 110`。 -/
theorem entry_still_pushRd :
    (realTM17.run 2 (realTM17.init [false])).state.val = 18 ∧
    (realTM17.run 3 (realTM17.init [false])).state.val = 10 ∧
    (10 : ℕ) ≠ 110 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [entry_first_three.2.1]; rfl
  · rw [entry_first_three.2.2]; rfl

/-- 逐字段版：入口第 3 步整条格局与旧机抬号相同（带面不动）。 -/
theorem entry_step3_cfg :
    realTM17.run 3 (realTM17.init [false])
      = ⟨(⟨10, by norm_num⟩ : Qz), (realTM16y.run 3 (realTM16y.init [false])).left,
          (realTM16y.run 3 (realTM16y.init [false])).head,
          (realTM16y.run 3 (realTM16y.init [false])).right⟩ := by
  rw [entry_first_three.2.2]; rfl

/-! ## §5 数字（`#eval` + 定理） -/

#eval (107 : ℕ)
#eval (116 : ℕ)
#eval (108 : ℕ)
#eval (delta17 z107 blankA).1.val
#eval (delta17 z116 blankA).1.val
#eval (realTM17.run 8 lapExitZ).state.val
#eval (realTM17.run 9 lapExitZ).state.val
#eval (realTM17.run 8 lapExitZ).head
#eval (realTM17.run 8 lapExitZ).right
#eval (realTM17.run 1 (realTM17.init [false])).state.val
#eval (realTM17.run 2 (realTM17.init [false])).state.val
#eval (realTM17.run 3 (realTM17.init [false])).state.val
#eval diffCountZ
#eval diffCountZvsY
#eval (realTM17.run 23 (realTM17.init [false])).state.val

theorem word_116_ne_108 : (116 : ℕ) ≠ 108 := by norm_num
theorem word_10_ne_110 : (10 : ℕ) ≠ 110 := by norm_num

/-- 数字总账：`107 ≠ 116`、`116 ≠ 18`（落点换了）。 -/
theorem words_107_116_18 : (107 : ℕ) ≠ 116 ∧ (116 : ℕ) ≠ 18 :=
  ⟨by norm_num, by norm_num⟩

/-! ## §6 公理自检 -/

#print axioms delta17_z107
#print axioms delta17_z117
#print axioms delta17_z118
#print axioms delta17_z119
#print axioms delta17_z120
#print axioms delta17_z121
#print axioms delta17_z122
#print axioms delta17_z123
#print axioms delta17_z116
#print axioms delta17_z124
#print axioms delta17_z125
#print axioms delta17_z126
#print axioms delta17_elsewhere
#print axioms diffCountZ_eq
#print axioms diffCountZvsY_eq
#print axioms run8_lapExitZ
#print axioms run9_lapExitZ
#print axioms scan_entry_from_lap
#print axioms lap_to_scan
#print axioms z116_ne_108
#print axioms z116_ne_110
#print axioms run_23z
#print axioms entry_first_three
#print axioms entry_still_pushRd
#print axioms entry_step3_cfg
#print axioms word_116_ne_108
#print axioms word_10_ne_110
#print axioms words_107_116_18

end SavitchScanEntrySeam
end PvsNP
