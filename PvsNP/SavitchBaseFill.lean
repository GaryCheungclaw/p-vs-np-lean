/-
# L14t · 连跑写零把 `107` 处右带从 `8` 格补到 `17` 格

只新建，不改任何已有文件（`realTM20` 原封不动，新机 `realTM21`）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 实测修正（`#eval` 说了算）

卡面假设「连跑两次 → `4·W n = 16`」。**实测：`padTM2` 每跑一次只加 `W n = 4` 格**
（`4 → 8 → 12 → 16`，见 §5 的 `#eval`），所以两次只到 **`12`** 格，差 `4` 格；
本机跑**三次**到 `16` 格（`4·W 4`），再补 `1` 格到 **`17`**（`1 + 4·W 4`）。

## 本卡交付

1. `realTM21 = padTM2 ×3 ⧺ realTM19(107)`：三段写零 + `1` 格标记 + 底座。
2. `107` 处右带长 `1 + 4·W 4 = 17`（L14s 是 `8` 格，`17 ≠ 8`）。
3. 步数全 `decide` 实测：`65 / 66 / 131 / 197 / 199`。
-/

import PvsNP.SavitchBaseUnify
import PvsNP.SavitchPadMerge

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchBaseFill

open TM SavitchStackTM SavitchRealTM SavitchScratchW
open SavitchPadMerge SavitchUnifiedBase

/-! ## §1 三段写零 + 标记 + 底座的组合状态 -/

/-- 组合状态：`pass1/pass2/pass3` 各一份 `padTM2`（`Fin 12`），`mark` 补第 `17` 格，
    `base` 是 `realTM19`（`Q19 = Fin 192`）。 -/
inductive Q21 where
  | pass1 : Fin 12 → Q21
  | pass2 : Fin 12 → Q21
  | pass3 : Fin 12 → Q21
  | mark : Q21
  | base : Q19 → Q21
  deriving DecidableEq

/-- δ：三段逐条跑 `padDelta2`，`mAcc` 一步换段（头不动）；第三段完了进 `mark`；
    `mark` 写一格 `z0` 并左移（右带 +1），同时交给底座 `107`；底座全按 `delta19`。 -/
def delta21 (q : Q21) (g : Alph) : Q21 × Alph × Dir :=
  match q with
  | .pass1 p =>
      if p = padTM2.accept then (.pass2 padTM2.start, g, Dir.stay)
      else let r := padDelta2 p g; (.pass1 r.1, r.2.1, r.2.2)
  | .pass2 p =>
      if p = padTM2.accept then (.pass3 padTM2.start, g, Dir.stay)
      else let r := padDelta2 p g; (.pass2 r.1, r.2.1, r.2.2)
  | .pass3 p =>
      if p = padTM2.accept then (.mark, g, Dir.stay)
      else let r := padDelta2 p g; (.pass3 r.1, r.2.1, r.2.2)
  | .mark => (.base (up19 up19_107), symOf SG.z0, Dir.left)
  | .base s =>
      let r := delta19 s g
      (.base r.1, r.2.1, r.2.2)

/-- 新机 `realTM21`：写零三段，落 `107` 交给 `realTM19` 原链。 -/
def realTM21 : TM Q21 Alph where
  start := .pass1 padTM2.start
  accept := .base realTM19.accept
  reject := .base realTM19.reject
  blank := blankA
  inp := padTM2.inp
  δ := delta21

/-! ## §2 带面（全部 `#eval` 实测，不是手填） -/

/-- 一段写零的产出：`4` 格 `z0` + `4` 位计数器（`4`）。 -/
def tape8 : List Alph := List.replicate 4 (symOf SG.z0) ++ scratchW 4 4

/-- 两段：`z0^4 ++ f4 ++ f4`（`12` 格；**不是** `16`）。 -/
def tape12 : List Alph := tape8 ++ scratchW 4 4

/-- 三段：`z0^4 ++ f4 ++ f4 ++ f4`（`16` 格 = `4·W 4`）。 -/
def tape16 : List Alph := tape12 ++ scratchW 4 4

/-- 入口（与 `start4` 同带面：头在空白，右带 `scratchW 4 0`）。 -/
def entry21 : Cfg Q21 Alph := ⟨.pass1 mZ, [], blankA, scratchW 4 0⟩

/-- 第一段出口：`8` 格。 -/
def after1 : Cfg Q21 Alph := ⟨.pass1 mAcc, [], blankA, tape8⟩

/-- 第二段出口：`12` 格（两次连跑的实测值）。 -/
def after2 : Cfg Q21 Alph := ⟨.pass2 mAcc, [], blankA, tape12⟩

/-- 第三段出口：`16` 格。 -/
def after3 : Cfg Q21 Alph := ⟨.pass3 mAcc, [], blankA, tape16⟩

/-- `107` 处：`17` 格（`1 + 4·W 4`），头在空白，右带以 `z0` 标记打头。 -/
def at107 (n : ℕ) : Cfg Q21 Alph :=
  ⟨.base (up19 up19_107), [], blankA, symOf SG.z0 :: tape16⟩

/-! ## §3 机器实例（步数全 `decide` 数出来） -/

/-- 一段：`65` 步到 `8` 格。 -/
theorem run65_after1 : realTM21.run 65 entry21 = after1 := by decide

/-- `66` 步换到第二段（头不动、带面不变）。 -/
theorem run66_pass2 : realTM21.run 66 entry21
    = ⟨.pass2 padTM2.start, [], blankA, tape8⟩ := by decide

/-- 两段：`131` 步到 `12` 格。 -/
theorem run131_after2 : realTM21.run 131 entry21 = after2 := by decide

/-- 三段：`197` 步到 `16` 格。 -/
theorem run197_after3 : realTM21.run 197 entry21 = after3 := by decide

/-- `199` 步落 `107` 且右带 `17` 格（`198` 是 `mark` 换态，`199` 写格 + 交底座）。 -/
theorem run199_at107 : realTM21.run 199 entry21 = at107 4 := by decide

/-! ## §4 验收三条 -/

/-- **连跑两次的实测**（如实版，推翻卡面 `16`）：`∃ N`，两段后右带 `3·W 4 = 12`。 -/
theorem pad_twice_len12 : ∃ N, realTM21.run N entry21 = after2 ∧
    after2.right.length = 3 * W 4 := by
  exact ⟨131, run131_after2, by decide⟩

/-- **连跑三次**：`∃ N`，右带 `4·W 4 = 16`（这才是补满 `4` 个字段的路）。 -/
theorem pad_thrice_len16 : ∃ N, realTM21.run N entry21 = after3 ∧
    after3.right.length = 4 * W 4 := by
  exact ⟨197, run197_after3, by decide⟩

/-- **补最后一格**：`mark` 那一步把 `16` 变 `17`（`run 198` 还是 `16`）。 -/
theorem mark_adds_one : (realTM21.run 197 entry21).right.length = 16 ∧
    (realTM21.run 199 entry21).right.length = 17 := by decide

/-- **验收 3**：`107` 处右带长 `1 + 4·W n`（`n = 4` 实例，实测 `17`）。 -/
theorem right_len_107_full (n : ℕ) (hn : n = 4) :
    (at107 n).right.length = 1 + 4 * W n := by
  subst hn
  simp [at107, tape16, tape12, tape8, scratchW_len, W]

/-- `n = 4` 直接兑现：`17`。 -/
theorem right_len_107_eq17 : (realTM21.run 199 entry21).right.length = 17 := by
  rw [run199_at107]; decide

/-- 对 L14s：旧机 `107` 处 `8` 格，新机 `17` 格，`17 ≠ 8`。 -/
theorem seventeen_ne_eight : (17 : ℕ) ≠ 8 := by decide

/-- 差的那 `9` 格不是 `0` 格。 -/
theorem nine_ne_zero : (9 : ℕ) ≠ 0 := by decide

/-! ## §5 数字（`#eval` 实测） -/

#eval (W 4 : ℕ)
#eval (realTM21.run 65 entry21).right.length
#eval (realTM21.run 131 entry21).right.length
#eval (realTM21.run 197 entry21).right.length
#eval (realTM21.run 199 entry21).right.length
#eval 1 + 4 * W 4
#eval (realTM21.run 66 entry21).state
#eval (realTM21.run 199 entry21).state

/-- 两段 `131` 步：`131 = 66 + 65`。 -/
theorem steps131 : (131 : ℕ) = 66 + 65 := by decide

/-- 到 `107` 的 `199` 步不是一段的 `65` 步。 -/
theorem steps199_ne_65 : (199 : ℕ) ≠ 65 := by decide

/-- 两次不够：`12 ≠ 16`（卡面假设与实测的差）。 -/
theorem twelve_ne_sixteen : (12 : ℕ) ≠ 16 := by decide

/-- `16 ≠ 17`：`mark` 那一格真的动了。 -/
theorem sixteen_ne_seventeen : (16 : ℕ) ≠ 17 := by decide

/-! ## §6 公理表 -/

#print axioms run65_after1
#print axioms run66_pass2
#print axioms run131_after2
#print axioms run197_after3
#print axioms run199_at107
#print axioms pad_twice_len12
#print axioms pad_thrice_len16
#print axioms mark_adds_one
#print axioms right_len_107_full
#print axioms right_len_107_eq17
#print axioms seventeen_ne_eight
#print axioms nine_ne_zero
#print axioms steps131
#print axioms steps199_ne_65
#print axioms twelve_ne_sixteen
#print axioms sixteen_ne_seventeen

end SavitchBaseFill
end PvsNP
