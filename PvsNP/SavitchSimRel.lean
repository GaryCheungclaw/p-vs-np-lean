/-
# L15c · 剪带这条路之后：向前模拟关系 `R`（投影一致，长度可以不同）

只新建本文件，不改任何已有文件；`realTM18b` / `realTM22` / `startKw` 原封不动。

## 这张卡的判决（先说清楚，不夸大）

1. **`R` 定义成**：状态位对应 ∧ 头位置对应 ∧ 4 位计数器块相等（真机侧取 17 格带面
   绝对偏移 `6`，模型侧就是其字段整体；另钉 `blkModel s = scratchW 4 k` 把 `k` 定住）。
   `Decidable`，`#eval` 可跑。
2. **`R` 只在段首 3 个状态保持**（`127,128,129`），第 3 步（`130` 归位臂）就断：
   左边（真机）那条 `4` 位块**一次都没被碰**（`z0,z0,z1,z0`，绝对偏移 `6`），
   右边（模型）在 `130` 处**原地重写**了自己整块字段（`4 → 5`）。
   **差的就是「4 位计数器块」这一个字段**；状态位、头位置在整整 12 步里**逐步相等**。
3. **圈数传不过去**（如实）：真机跑 `2` 圈，块永远读 `some 4`；`lap` 链 `2` 圈读 `some 6`。
   相等只发生在 `0` 圈。`R` 在 `127` 这一类配置上走 12 步**不**保持（断点与字段如上）。
4. 数字：`some 4` vs `some 5`（一圈）、`some 4` vs `some 6`（两圈）、`12` 步；`4 ≠ 5`、`18 ≠ 5`。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchAlignB
import PvsNP.SavitchLapEndToEnd

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchSimRel

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchCombined
  SavitchParamWidth SavitchBaseFill SavitchLapGeneral SavitchLapClosed SavitchRewind
  SavitchAlignB

/-! ## §1 两个投影函数（与头位置无关） -/

/-- 带面内容（绝对顺序）：`left` 是「最近的在前」，反转回去就还原成从左到右。 -/
def band (c : Cfg Q18 Alph) : List Alph := c.left.reverse ++ c.head :: c.right

/-- 头离带面左端的绝对距离。 -/
def headPos (c : Cfg Q18 Alph) : ℕ := c.left.length

/-- 真机 17 格带面上的 4 位计数器块：`z0` 标记 + `4` 个零之后（绝对偏移 `6`）。 -/
def blkReal (c : Cfg Q18 Alph) : List Alph := (band c).drop 6 |> List.take 4

/-- 模型配置上的 4 位块：头（空白）之后的字段整体（绝对偏移 `1`）。 -/
def blkM (c : Cfg Q18 Alph) : List Alph := (band c).drop 1 |> List.take 4

/-! ## §2 模拟关系（验收 1） -/

/-- **模拟关系 `R`**：状态位对应 ∧ 头位置对应 ∧ 4 位计数器块相等，
    且模型侧这块恰好是 `k` 的编码（把 `k` 钉住）。前缀 / 尾巴 / 零块一律不管。 -/
def R (c s : Cfg Q18 Alph) (k : ℕ) : Prop :=
  c.state.val = s.state.val ∧ headPos c = headPos s ∧
    blkReal c = blkM s ∧ blkM s = scratchW 4 k

instance (c s : Cfg Q18 Alph) (k : ℕ) : Decidable (R c s k) := by
  unfold R; infer_instance

/-- 段首：真机带面与 `startKw 4 4` 在 `k = 4` 上 `R` 成立（块两侧都是 `4` 的编码）。 -/
theorem R_entry : R lapCfg (startKw 4 4) 4 := by decide

/-- 走两步仍然成立（前两步是 `127`/`128` 两个 `Dir.stay` 臂）。 -/
theorem R_two_steps : R (realTM18b.run 2 lapCfg) (realTM18b.run 2 (startKw 4 4)) 4 := by
  decide

/-! ## §3 正向模拟：`Dir.stay` 臂保持 `R`（真定理，不是 `decide`） -/

/-- `127` 不停机。 -/
theorem cfg127_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z127, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

/-- **`stay` 步只换态、带面一字不动**（左/头/右三条等式的合取）。 -/
theorem step_stay_parts (q q' : Q18)
    (hδ : ∀ g : Alph, delta18b q g = (q', g, Dir.stay))
    (hn : ∀ (l : List Alph) (a : Alph) (r : List Alph), ¬ realTM18b.halted ⟨q, l, a, r⟩)
    (c : Cfg Q18 Alph) (hq : c.state = q) :
    (realTM18b.step c).left = c.left ∧ (realTM18b.step c).head = c.head ∧
      (realTM18b.step c).right = c.right ∧ (realTM18b.step c).state = q' := by
  cases c with
  | mk st l a r =>
    subst hq
    unfold TM.step
    rw [ite_eq_right (hn l a r)]
    simp only [realTM18b]
    rw [hδ a]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- **验收 2（能保持的部分）**：两侧同一个 `stay` 状态时，`R` 一步步保持（`k` 不变）。 -/
theorem R_step_stay {c s : Cfg Q18 Alph} {k : ℕ} (h : R c s k) {q q' : Q18}
    (hδ : ∀ g : Alph, delta18b q g = (q', g, Dir.stay))
    (hn : ∀ (l : List Alph) (a : Alph) (r : List Alph), ¬ realTM18b.halted ⟨q, l, a, r⟩)
    (hc : c.state = q) (hs : s.state = q) :
    R (realTM18b.step c) (realTM18b.step s) k := by
  obtain ⟨hl, hh, hr, hst⟩ := step_stay_parts q q' hδ hn c hc
  obtain ⟨hl', hh', hr', hst'⟩ := step_stay_parts q q' hδ hn s hs
  have hb : band (realTM18b.step c) = band c := by simp only [band, hl, hh, hr]
  have hb' : band (realTM18b.step s) = band s := by simp only [band, hl', hh', hr']
  refine ⟨by rw [hst, hst'], ?_, ?_, ?_⟩
  · rw [headPos, headPos, hl, hl']; exact h.2.1
  · simp only [blkReal, blkM, hb, hb']; exact h.2.2.1
  · simp only [blkM, hb']; exact h.2.2.2

/-- 第一步（`127` 臂）实例：`R` 保持。 -/
theorem R_step_one : R (realTM18b.step lapCfg) (realTM18b.step (startKw 4 4)) 4 :=
  R_step_stay R_entry delta18b_enter cfg127_not_halted rfl rfl

/-! ## §4 断点：第 3 步（`130` 归位臂），差的是「4 位计数器块」这一个字段 -/

/-- 逐步判定的 `R` 向量：`127/128/129` 三段 `true`，`130` 起全 `false`。 -/
theorem R_vector :
    (List.range 13).map (fun i =>
      decide (R (realTM18b.run i lapCfg) (realTM18b.run i (startKw 4 4)) 4))
      = [true, true, true, false, false, false, false, false, false, false,
          false, false, false] := by
  decide

/-- **第 3 步就断**（`130` 归位臂）。 -/
theorem R_breaks_at_three :
    ¬ R (realTM18b.run 3 lapCfg) (realTM18b.run 3 (startKw 4 4)) 4 := by decide

/-- 断因精确到字段：状态 ✓、头位置 ✓、真机块仍是 `4` 的编码、模型块已写成 `5` 的编码。 -/
theorem R_break_fields_at_three :
    (realTM18b.run 3 lapCfg).state.val = (realTM18b.run 3 (startKw 4 4)).state.val
      ∧ headPos (realTM18b.run 3 lapCfg) = headPos (realTM18b.run 3 (startKw 4 4))
      ∧ blkReal (realTM18b.run 3 lapCfg) = scratchW 4 4
      ∧ blkM (realTM18b.run 3 (startKw 4 4)) = scratchW 4 5 := by decide

/-- **整圈 12 步：状态位与头位置逐步相等**（两台其实是同一张 `δ` 表，走的步数一致）。 -/
theorem state_head_agree_12 : ∀ i : Fin 13,
    (realTM18b.run i.1 lapCfg).state.val = (realTM18b.run i.1 (startKw 4 4)).state.val
      ∧ headPos (realTM18b.run i.1 lapCfg) = headPos (realTM18b.run i.1 (startKw 4 4)) := by
  decide

/-- **带面上的实写差**：真机把位置 `1` 从 `z0` 写成 `z1`（标记位），它的块在偏移 `6`，不碰。 -/
theorem real_writes_marker :
    (band lapCfg).take 2 = [blankA, symOf SG.z0]
      ∧ (band (realTM18b.run 3 lapCfg)).take 2 = [blankA, symOf SG.z1] := by decide

/-! ## §5 圈数传递：传不过去（真机块是冻的） -/

/-- 真机带面的 4 位块在 `2` 圈（`24` 步）内一格没动，恒为 `4` 的编码。 -/
theorem real_block_frozen : ∀ i : Fin 25,
    blkReal (realTM18b.run i.1 lapCfg) = scratchW 4 4 := by decide

/-- 模型 `1` 圈后块是 `5` 的编码。 -/
theorem model_block_12 : blkM (realTM18b.run 12 (startKw 4 4)) = scratchW 4 5 := by decide

/-- 模型 `2` 圈后块是 `6` 的编码。 -/
theorem model_block_24 : blkM (realTM18b.run 24 (startKw 4 4)) = scratchW 4 6 := by decide

/-- **`laps_agree` 只在 `0` 圈成立**。 -/
theorem laps_agree_zero :
    readScratchW (blkReal (realTM18b.run 0 lapCfg)) 4
      = readScratchW (blkM (realTM18b.run 0 (startKw 4 4))) 4 := by decide

/-- 一圈的数值见证：真机 `some 4`，模型 `some 5`。 -/
theorem laps_agree_one_gap :
    readScratchW (blkReal (realTM18b.run 12 lapCfg)) 4 = some 4
      ∧ readScratchW (blkM (realTM18b.run 12 (startKw 4 4))) 4 = some 5 := by decide

/-- **一圈就传不过去**（`some 4 ≠ some 5`）。 -/
theorem laps_agree_fails :
    readScratchW (blkReal (realTM18b.run 12 lapCfg)) 4
      ≠ readScratchW (blkM (realTM18b.run 12 (startKw 4 4))) 4 := by decide

/-- 两圈：`some 4` vs `some 6`（差距随圈数走，真机永远是 `4`）。 -/
theorem laps_agree_two_gap :
    readScratchW (blkReal (realTM18b.run 24 lapCfg)) 4 = some 4
      ∧ readScratchW (blkM (realTM18b.run 24 (startKw 4 4))) 4 = some 6 := by decide

/-- **`R_preserved` 的精确否决**：段首 `R` 成立，12 步后连「换成 `k = 5`」也接不上——
    因为真机侧的块压根没变成 `5`（模型侧对了，真机侧不对）。 -/
theorem R_preserved_fails :
    R lapCfg (startKw 4 4) 4
      ∧ ¬ R (realTM18b.run 12 lapCfg) (realTM18b.run 12 (startKw 4 4)) 5 := by
  refine ⟨R_entry, ?_⟩
  decide

/-! ## §6 真机 `realTM22` 的接口（同一带面） -/

/-- 真机 `realTM22` 在 `127` 带面上跑一圈 `12` 步（`200 → 212` 的 `+12`）。 -/
theorem real22_lap :
    SavitchLapEndToEnd.realTM22.run 12 SavitchLapEndToEnd.atLap
      = SavitchLapEndToEnd.afterLap := by decide

/-- `realTM22` 交出时的带面 = 本文件 `lapCfg` 的带面。 -/
theorem atLap_right : SavitchLapEndToEnd.atLap.right = lapCfg.right := rfl

/-! ## §7 数字（卡面点名） -/

#eval readScratchW (blkReal (realTM18b.run 12 lapCfg)) 4
#eval readScratchW (blkM (realTM18b.run 12 (startKw 4 4))) 4
#eval readScratchW (blkM (realTM18b.run 24 (startKw 4 4))) 4
#eval (List.range 13).map (fun i =>
  decide (R (realTM18b.run i lapCfg) (realTM18b.run i (startKw 4 4)) 4))
#eval (blkReal (realTM18b.run 12 lapCfg), blkM (realTM18b.run 12 (startKw 4 4)))
#eval (lapCostW 4 4, (12 : ℕ))

/-- **`4 ≠ 5`**（真机块停在 `4`，模型块写成 `5`）。 -/
theorem four_ne_five : (4 : ℕ) ≠ 5 := by decide

/-- **`18 ≠ 5`**（带 `18` 格 vs `startKw` 的 `5` 格：长度不同，投影可以一致）。 -/
theorem eighteen_ne_five : (18 : ℕ) ≠ 5 := by decide

/-- 两圈的差 `4 ≠ 6`。 -/
theorem four_ne_six : (4 : ℕ) ≠ 6 := by decide

/-! ## §8 公理表 -/

#print axioms R_entry
#print axioms R_two_steps
#print axioms cfg127_not_halted
#print axioms step_stay_parts
#print axioms R_step_stay
#print axioms R_step_one
#print axioms R_vector
#print axioms R_breaks_at_three
#print axioms R_break_fields_at_three
#print axioms state_head_agree_12
#print axioms real_writes_marker
#print axioms real_block_frozen
#print axioms model_block_12
#print axioms model_block_24
#print axioms laps_agree_zero
#print axioms laps_agree_one_gap
#print axioms laps_agree_fails
#print axioms laps_agree_two_gap
#print axioms R_preserved_fails
#print axioms real22_lap
#print axioms atLap_right
#print axioms four_ne_five
#print axioms eighteen_ne_five
#print axioms four_ne_six

end SavitchSimRel
end PvsNP
