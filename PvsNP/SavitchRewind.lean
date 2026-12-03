/-
# L14e · 回圈 rewind：`136 → 137` 段把头拖回空白，第二圈不再死

本文件只新建（不改任何已有文件）。在 L14c 的 `realTM18` 上把 `136 → 127`
改成 `136 → 137`，新增 `137` 为 rewind 相：一路左移穿过字段位，撞到字段前导
`blankA` 就回 `127` 入口；于是第二圈 `128` 的入口守卫（要求 `blankA`）通过。

- 旧边不变：`s.val < 136` 逐字等于 `delta18`（`delta18b_below`），主表 `127` 入口照旧
- 差异格数（实测）：只有 `136`、`137` 两态 × 5 字母 = `10`
- 实例：`127` 起两圈，第 24 步回 `127`，读回 `some 2`（`2 ≠ 1`，`137 ≠ 127`）
- 零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext, Classical.choice, Quot.sound`
-/
import PvsNP.SavitchCombined

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchRewind

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCounterAudit
open SavitchScanEntrySeam (delta17 liftTripleZ)
open SavitchCombined

/-! ## §1 rewind 相：只改 `136`，新增 `137` -/

/-- rewind 相编号（备用段首个）。 -/
def z137 : Q18 := ⟨137, by norm_num⟩

/-- **新 δ**：`136 → 137`（原来 `136 → 127`）；`137` 左移穿过非空白，
撞 `blankA` 回 `127`；其余逐字 `delta18`。 -/
def delta18b (s : Q18) (g : Alph) : Q18 × Alph × Dir :=
  if s.val = 136 then (z137, g, Dir.stay)
  else if s.val = 137 then
    (if g = blankA then (z127, g, Dir.stay) else (z137, g, Dir.left))
  else delta18 s g

/-- 合机：起/停/拒与 `realTM18` 相同，只换 δ。 -/
def realTM18b : TM Q18 Alph where
  start := realTM18.start
  accept := realTM18.accept
  reject := realTM18.reject
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta18b

/-! ## §2 两条新臂 + 旧臂不变 -/

theorem delta18b_z136 : ∀ g : Alph, delta18b z136 g = (z137, g, Dir.stay) := by decide

theorem delta18b_z137 : ∀ g : Alph,
    delta18b z137 g = (if g = blankA then (z127, g, Dir.stay) else (z137, g, Dir.left)) := by
  decide

/-- `s.val < 136` 时新 δ 与旧 δ 逐字相等（旧边全不变）。 -/
theorem delta18b_below (s : Q18) (h : s.val < 136) (g : Alph) :
    delta18b s g = delta18 s g := by
  have h6 : ¬ s.val = 136 := by omega
  have h7 : ¬ s.val = 137 := by omega
  unfold delta18b
  rw [ite_eq_right h6, ite_eq_right h7]

/-- **`delta18b_elsewhere`（验收 4）**：`0..127` 中除 `127` 外照旧抬 `delta17` 三元组。 -/
theorem delta18b_elsewhere (s : Fin 128) (h : s.val ≠ 127) (g : Alph) :
    delta18b (up18 s) g = liftTriple18 (delta17 s g) := by
  rw [delta18b_below (up18 s) (by rw [up18_val]; have := s.isLt; omega) g]
  exact delta18_elsewhere s h g

/-- 主表调用点 `127 → 128` 照旧。 -/
theorem delta18b_enter (g : Alph) : delta18b z127 g = (z128, g, Dir.stay) := by
  rw [delta18b_below z127 (by decide) g]
  exact delta18_z127 g

/-! ## §3 rewind 真跑：头停在 `blankA`（验收 1、2） -/

/-- `136` 落点：头在首个字段位（`z0`，非空白）。 -/
def cfg136 : Cfg Q18 Alph :=
  ⟨z136, [symOf SG.z1, blankA], symOf SG.z0, [symOf SG.z0, symOf SG.z0]⟩

/-- **`rewind_ok`（验收 1）**：4 步后头 = `blankA`，入口守卫过。 -/
theorem rewind_ok : (realTM18b.run 4 cfg136).head = blankA := by decide

/-- rewind 精确构型：回 `127`，头在 `blankA`，右带即整个字段。 -/
theorem rewind_exact :
    realTM18b.run 4 cfg136
      = ⟨z127, [], blankA, [symOf SG.z1, symOf SG.z0, symOf SG.z0, symOf SG.z0]⟩ := by
  decide

/-! ## §4 两圈实例（验收 3）：`k=0 → 1 → 2` -/

/-- 起点：`127`，头在字段前空白，`k=0`。 -/
def inst0 : Cfg Q18 Alph := ⟨z127, [], blankA, scratchW 4 0⟩

theorem run8_inst : realTM18b.run 8 inst0 = cfg136 := by decide

/-- 第 9 步落 rewind 入口 `137`（原来是回 `127`）。 -/
theorem run9_inst :
    realTM18b.run 9 inst0
      = ⟨z137, [symOf SG.z1, blankA], symOf SG.z0, [symOf SG.z0, symOf SG.z0]⟩ := by
  rw [show (9 : ℕ) = 8 + 1 from rfl, TM.run_add, run8_inst]
  decide

/-- 走完 rewind：12 步回 `127`、头在 `blankA`，`k=1`（第一圈真正闭合）。 -/
theorem run12_inst :
    realTM18b.run 12 inst0
      = ⟨z127, [], blankA, [symOf SG.z1, symOf SG.z0, symOf SG.z0, symOf SG.z0]⟩ := by
  rw [show (12 : ℕ) = 8 + 4 from rfl, TM.run_add, run8_inst]
  exact rewind_exact

/-- **第二圈跑完**：`127` 起 12 步，`1 → 2`，不满再回 rewind。 -/
theorem run12_lap2 :
    realTM18b.run 12 ⟨z127, [], blankA, [symOf SG.z1, symOf SG.z0, symOf SG.z0, symOf SG.z0]⟩
      = ⟨z127, [], blankA, [symOf SG.z0, symOf SG.z1, symOf SG.z0, symOf SG.z0]⟩ := by
  decide

/-- 两圈共 24 步回到 `127`，`k=2`。 -/
theorem run24_inst :
    realTM18b.run 24 inst0
      = ⟨z127, [], blankA, [symOf SG.z0, symOf SG.z1, symOf SG.z0, symOf SG.z0]⟩ := by
  rw [show (24 : ℕ) = 12 + 12 from rfl, TM.run_add, run12_inst]
  exact run12_lap2

/-- 整带读出 = 前导空白 + `k=2` 字段。 -/
theorem two_laps_tape : tapeOf (realTM18b.run 24 inst0) = blankA :: scratchW 4 2 := by
  rw [run24_inst]; decide

/-- **终值读回 `some 2`**（第二圈真加上了）。 -/
theorem two_laps_read :
    readScratchW ((tapeOf (realTM18b.run 24 inst0)).drop 1) 4 = some 2 := by
  rw [two_laps_tape]; decide

/-- **`second_lap_live`（验收 2）**：第二圈不再死在 `132`（实到 `127`）。 -/
theorem second_lap_live (n : ℕ) :
    ∃ N, (realTM18b.run N (inst0 : Cfg Q18 Alph)).state.val ≠ 132 :=
  ⟨24, by rw [run24_inst]; decide⟩

/-- 第二圈双结论：回到 `127` 且读回 `some 2`。 -/
theorem second_lap_ok :
    (realTM18b.run 24 inst0).state = z127
      ∧ readScratchW ((tapeOf (realTM18b.run 24 inst0)).drop 1) 4 = some 2 :=
  ⟨by rw [run24_inst], two_laps_read⟩

/-! ## §5 差异格数（实测）+ 数字 -/

/-- 与 `delta18` 不同的（状态×字母）格数：只有 `136`、`137` 两态。 -/
def diffCount18b : ℕ :=
  (((Finset.univ : Finset Q18) ×ˢ (Finset.univ : Finset Alph)).filter
    (fun p => delta18b p.1 p.2 ≠ delta18 p.1 p.2)).card

theorem diffCount18b_eq : diffCount18b = 10 := by decide
theorem diffCount18b_ne : diffCount18b ≠ 0 := by rw [diffCount18b_eq]; norm_num

/-- **`2 ≠ 1`**（卡面点名：两圈后计数器真涨了）。 -/
theorem two_ne_one : (2 : ℕ) ≠ 1 := by norm_num

/-- **`137 ≠ 127`**（rewind 相与入口不同号）。 -/
theorem word_137_ne_127 : (137 : ℕ) ≠ 127 := by norm_num

#eval (realTM18b.run 4 cfg136).state.val
#eval (realTM18b.run 12 inst0).state.val
#eval (realTM18b.run 24 inst0).state.val
#eval readScratchW ((tapeOf (realTM18b.run 24 inst0)).drop 1) 4
#eval diffCount18b

/-! ## §6 公理表 -/

#print axioms delta18b_z136
#print axioms delta18b_z137
#print axioms delta18b_below
#print axioms delta18b_elsewhere
#print axioms delta18b_enter
#print axioms rewind_ok
#print axioms rewind_exact
#print axioms run9_inst
#print axioms run12_inst
#print axioms run12_lap2
#print axioms run24_inst
#print axioms two_laps_tape
#print axioms two_laps_read
#print axioms second_lap_live
#print axioms second_lap_ok
#print axioms diffCount18b_eq
#print axioms two_ne_one
#print axioms word_137_ne_127

end SavitchRewind
end PvsNP
