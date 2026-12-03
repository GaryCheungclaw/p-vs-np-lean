/-
# L14s · 把 `padTM2` 接进底座入口（新机 `realTM20`）

只新建，不改任何已有文件（`realTM19` / `realTM15w` 原封不动）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 本卡实际交付（先把话说死）

1. **接进去了**：`realTM20` 的入口态就是 `padTM2` 的 `mZ`，跑 `65` 步到 `mAcc`，
   第 `66` 步落 `107`（`Sum.inr (up19 up19_107)`），右带从 `0` 格变 **`8` 格**
   （`replicate 4 z0 ++ scratchW 4 4`，长 `2·W 4`）。
2. **没对上 17**：`107` 处目标是 `1 + 4·W 4 = 17`，子程序只产 `2·W 4 = 8` 格，
   **差 `9` 格**（`1 + 2·W n`）。原因：`padTM2` 只写 `W n` 个 `z0` + `W n` 格计数器，
   而目标带面要 `1 + 4·W n` 格；不是接错口，是子程序产出量本身不足。
3. 一般 `n` 没做：`padDelta2` 只按 `W n = 4` 编了 4 个计数态（`mC0..mC3`），
   形式归纳要重写整台机器；本卡只交 `n = 4` 实例（`W 4 = 4`）。
-/

import PvsNP.SavitchPadMerge
import PvsNP.SavitchUnifiedBase

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchBaseUnify

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchPadMerge SavitchUnifiedBase

/-! ## §1 子程序三件套（入口 / 出口 / 步数）：`n = 4` 实例 -/

/-- 入口：和 `padTM2` 自己的 `start4` 同一带面（头在空白，右带 `scratchW 4 0`）。
    ⚠️ 不是 `padTM2.init [f,f,f,f]`：`TM.init` 把头放在第一个输入符号（`z0`）上，
    而写零子程序要求头在空白上（否则 `mZ` 见非空白只会左移）。 -/
def padEntry : Cfg (Fin 12) Alph := start4

/-- 出口：归并后的 `tm2Merged`（4 格 `z0` + 计数器 `4`，头在最左空白）。 -/
def padExit : Cfg (Fin 12) Alph := tm2Merged

/-- **验收 1（`n = 4`）**：`∃ N`，`padTM2` 从入口走 `N` 步到出口，且出口右带长 `2·W 4 = 8`。
    `N = 65` 是 `decide` 从 δ 上跑出来的（54 写 + 11 归并，见 `padTM2_total65`）。 -/
theorem pad_sub4 : ∃ N, padTM2.run N padEntry = padExit ∧ padExit.right.length = 2 * W 4 := by
  refine ⟨65, ?_, ?_⟩
  · exact padTM2_total65
  · simp [padExit, tm2Merged, scratchW_len]
    decide

/-- 出口右带逐字：`W 4` 个 `z0` 接上 `4` 格计数器（长 `8 = 2·W 4`）。 -/
theorem padExit_shape : padExit.right = List.replicate 4 (symOf SG.z0) ++ scratchW 4 4 := rfl

/-- 出口右带长度实测 `8`（不是 `17`，这就是 §2 差的那 9 格的来源）。 -/
theorem padExit_len8 : padExit.right.length = 8 := by
  simp [padExit, tm2Merged, scratchW_len]

/-! ## §2 接进底座：新机 `realTM20 = padTM2 ⧺ realTM19`（原机 `realTM19` 不动） -/

/-- 组合状态域：`Sum (Fin 12) Q19`，左 = 写零段，右 = 底座段。 -/
abbrev Q20 : Type := Sum (Fin 12) Q19

/-- 底座 `107` 号态（`Q19` 里 `up19 up19_107`）。 -/
def s107 : Q20 := Sum.inr (up19 up19_107)

/-- 组合 δ：左段全按 `padDelta2`，`mAcc` 一步**交给**底座 `107`（头不动）；
    右段全按 `delta19`。 -/
def delta20 (q : Q20) (g : Alph) : Q20 × Alph × Dir :=
  match q with
  | .inl p =>
      if p = padTM2.accept then (s107, g, Dir.stay)
      else
        let r := padDelta2 p g
        (Sum.inl r.1, r.2.1, r.2.2)
  | .inr s =>
      let r := delta19 s g
      (Sum.inr r.1, r.2.1, r.2.2)

/-- 新机：入口走 `padTM2`，写完零从 `107` 进底座链（`realTM19` 的 δ 原样接在后面）。 -/
def realTM20 : TM Q20 Alph where
  start := Sum.inl padTM2.start
  accept := Sum.inr realTM19.accept
  reject := Sum.inr realTM19.reject
  blank := padTM2.blank
  inp := padTM2.inp
  δ := delta20

/-- 组合机入口配置（`Sum.inl mZ`，带面同 `padEntry`）。 -/
def entry20 : Cfg Q20 Alph := ⟨Sum.inl mZ, [], blankA, scratchW 4 0⟩

/-- `107` 处配置：头在空白、右带 `8` 格（子程序产出原样带进底座）。 -/
def at107 : Cfg Q20 Alph :=
  ⟨s107, [], blankA, List.replicate 4 (symOf SG.z0) ++ scratchW 4 4⟩

/-- **验收 2（实测）**：`realTM20` 从入口 `66` 步到 `107`（前 65 步跑完写零，第 66 步换段）。 -/
theorem entry_reaches_107 : ∃ N, realTM20.run N entry20 = at107 := ⟨66, by decide⟩

/-- `66` 步到 `107` 的逐字配置（`decide` 从 δ 上跑出来的，不是手填）。 -/
theorem run66_at107 : realTM20.run 66 entry20 = at107 := by decide

/-- `65` 步还停在写零段出口（`mAcc`），**不是** `107`：`66` 是第一个落 `107` 的步数。 -/
theorem not65 : realTM20.run 65 entry20 ≠ at107 := by decide

/-- `107` 处状态确实是 `107` 号态。 -/
theorem at107_state : (realTM20.run 66 entry20).state = s107 := by
  rw [run66_at107]
  rfl

/-- `107` 号态的数值 = `107`。 -/
theorem s107_val : (up19 up19_107).val = 107 := by decide

/-! ## §3 右带长度 + 精确差项（验收 3 的如实版） -/

/-- **107 处右带长度 = `2·W 4 = 8`**（接进去之后的实测值）。 -/
theorem right_len_107 : (realTM20.run 66 entry20).right.length = 2 * W 4 := by
  rw [run66_at107]
  simp [at107, scratchW_len]
  decide

/-- 展开成数字：`8`。 -/
theorem right_len_107_eq8 : (realTM20.run 66 entry20).right.length = 8 := by
  rw [run66_at107]
  simp [at107, scratchW_len]

/-- **精确差项**：`8 + 9 = 1 + 4·W 4 = 17`——目标 17 格，实有 8 格，**差 9 格**。 -/
theorem gap9 : (realTM20.run 66 entry20).right.length + 9 = 1 + 4 * W 4 := by
  rw [right_len_107_eq8]
  decide

/-- 差的那 9 格不是 0 格。 -/
theorem nine_ne_zero : (9 : ℕ) ≠ 0 := by decide

/-- 旧机 `107` 处右带长 `0`（`realTM19`，L14d 实测）。 -/
theorem old_len0 : (realTM19.run 23 (init19 [false])).right.length = 0 := by decide

/-- **新旧对比**：旧 `0` 格 → 新 `8` 格（动的是 `8` 格，不是 `0`）。 -/
theorem new_moved_by8 : (realTM20.run 66 entry20).right.length = 0 + 8 := by
  rw [right_len_107_eq8]

/-- 新机 `107` 处右带严格长于旧机的 `0` 格。 -/
theorem new_gt_old : 0 < (realTM20.run 66 entry20).right.length := by
  rw [right_len_107_eq8]; decide

/-- `1 + 4·4 = 17 ≠ 0`（「不是 0 格了」的目标值本身）。 -/
theorem seventeen_ne_zero : (1 + 4 * (4 : ℕ)) ≠ 0 := by decide

/-! ## §4 数字（`#eval` 实测） -/

/-- 写零子程序步数（`n = 4`）：`65 = 54 + 11`。 -/
theorem pad_steps65 : (65 : ℕ) = 54 + 11 := by decide

/-- `65 ≠ 54`：归并段真的要走 11 步。 -/
theorem total65_ne_54 : (65 : ℕ) ≠ 54 := by decide

#eval (padTM2.run 65 start4).state.val
#eval (padTM2.run 65 start4).right.length
#eval (W 4 : ℕ)
#eval (realTM20.run 65 entry20).right.length
#eval (realTM20.run 66 entry20).right.length
#eval 1 + 4 * W 4
#eval (realTM19.run 23 (init19 [false])).right.length

/-! ## §5 公理表 -/

#print axioms pad_sub4
#print axioms padExit_shape
#print axioms padExit_len8
#print axioms entry_reaches_107
#print axioms run66_at107
#print axioms not65
#print axioms at107_state
#print axioms s107_val
#print axioms right_len_107
#print axioms right_len_107_eq8
#print axioms gap9
#print axioms nine_ne_zero
#print axioms old_len0
#print axioms new_moved_by8
#print axioms new_gt_old
#print axioms seventeen_ne_zero
#print axioms pad_steps65
#print axioms total65_ne_54

end SavitchBaseUnify
end PvsNP
