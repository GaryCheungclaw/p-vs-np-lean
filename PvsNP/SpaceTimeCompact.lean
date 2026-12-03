/-
A20 · 三块拼一条：`t` 步 = 规模 `9·t·(2t+1)` 的截断 DAG

## 本卡做了什么（4 行）
1. **规模闭式**（验收 1）：`spaceTimeSize t = 9·t·(2t+1)`（`t` 层 × `windowCount t = 2t+1` 格
   × 每格 `stepGate` 的 9 门），并与 A16 的 `totalGatesClosed` 对齐（常数项算出来是 0）。
2. **截断求值**（验收 2）：`truncCfg` 只保留时刻 0 的半径 `t` 窗口（`2t+1` 格）+ 状态 + 头；
   `compact_agrees` 用 A19 的 `truncate_ok` 证明它在 `(t,p)`（`|p| ≤ t`）的取值 = 原 `cellAt t p`。
3. **边界不建门**：`|p| > t` 的格由 A19 的 `beyond_reach` 原封不动 ⇒ 截断只需要窗口内的格；
   A16 的「带外格 0 门」在这里从「假设」变成「引用定理」。
4. **数字**：`t=1..5` 为 `[27, 90, 189, 324, 495]`（卡上的 `288/405` → 算错，真值 324/495）；
   `27 ≠ 9`、`495 ≠ 45`、`9 ≠ 19`。

## 拼接口径（诚实边界）
`compact_agrees` 只主张**窗口内** `|p| ≤ t`：窗口外的格在 `t` 步内根本没被动过
（`outside_static` 就是 `beyond_reach` 的直接实例），所以截断 DAG 不为它们建门，
也不声称窗口外的取值一致（截断输入那里是空白）。规模说的是**门槽数** `9t(2t+1)`；
头位置/停机信号由截断输入的状态决定，不另计格门。三条定理（A16 门数、A18 无前提一步、
A19 截断）在这一条里各出一半，不是并列摆放。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeTruncate
import PvsNP.SpaceTimeBridge

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace PvsNP.SpaceTimeCompact

open PvsNP
open PvsNP.SpaceTime
open PvsNP.SpaceTimeBand
open PvsNP.SpaceTimeTruncate

variable {Q Γ : Type} [DecidableEq Q]
variable (M : TM Q Γ)

/-! ## §0 规模：`t` 层 × `2t+1` 格 × 9 门 -/

/-- 截断时空图的规模：`t` 个时刻 × `windowCount t = 2t+1` 格 × 每格 `stepGate` 的 9 门。 -/
def spaceTimeSize (t : ℕ) : ℕ := totalGates t (windowCount t)

/-- **验收 1（核心）**：闭式 `spaceTimeSize t = 9·t·(2t+1)`。 -/
theorem spaceTimeSize_closed (t : ℕ) : spaceTimeSize t = 9 * t * (2 * t + 1) := by
  simp [spaceTimeSize, totalGates, windowCount]

/-- 与 A16 的接桥口径对齐：常数项为 0，闭式总门数就是这个规模。 -/
theorem spaceTimeSize_eq_closed (t : ℕ) :
    spaceTimeSize t = PvsNP.SpaceTimeBridge.totalGatesClosed t (windowCount t) := by
  simp [spaceTimeSize, PvsNP.SpaceTimeBridge.totalGatesClosed,
    PvsNP.SpaceTimeBridge.constantTerm, PvsNP.SpaceTimeBridge.initGates,
    PvsNP.SpaceTimeBridge.edgeGates]

/-- **验收 3（直接可引用）**：多项式形状 `18·t·t + 9·t`。 -/
theorem spaceTimeSize_poly (t : ℕ) : spaceTimeSize t = 18 * t * t + 9 * t := by
  rw [spaceTimeSize_closed]
  ring

/-- 不等式版：`t` 步计算的截断规模不超过 `18t² + 9t`。 -/
theorem spaceTimeSize_le (t : ℕ) : spaceTimeSize t ≤ 18 * t * t + 9 * t := by
  rw [spaceTimeSize_poly]

/-! ## §1 截断初态：时刻 0 只留半径 `t` 窗口 -/

lemma cellAt_zero (c : Cfg Q Γ) (p : ℤ) : cellAt M c 0 p = cellRel M c p := by
  show cellRel M c (p - headAt M c 0) = cellRel M c p
  rw [show headAt M c 0 = (0 : ℤ) from rfl, sub_zero]

lemma cellRel_zero_head (c : Cfg Q Γ) : cellRel M c 0 = c.head := by
  simp [cellRel]

lemma natAbs_neg_succ (n : ℕ) : ((-((n : ℤ) + 1)).natAbs) = n + 1 := by
  omega

lemma natAbs_pos_succ (n : ℕ) : (((n : ℤ) + 1).natAbs) = n + 1 := by
  omega

/-- 截断输入：状态、头、以及时刻 0 半径 `t` 窗口内的格内容；窗口外留空白。 -/
def truncCfg (c : Cfg Q Γ) (t : ℕ) : Cfg Q Γ :=
  { state := c.state
    left := leftCells M c 0 (-1) t
    head := cellAt M c 0 0
    right := rightCells M c 0 1 t }

lemma truncCfg_head (c : Cfg Q Γ) (t : ℕ) : (truncCfg M c t).head = c.head := by
  show cellAt M c 0 0 = c.head
  rw [cellAt_zero, cellRel_zero_head]

/-- **窗口读回**：截断输入在半径 `t` 内的格 = 原初态同格。 -/
lemma truncCfg_window (c : Cfg Q Γ) (t : ℕ) (k : ℤ) (hk : k.natAbs ≤ t) :
    cellRel M (truncCfg M c t) k = cellAt M c 0 k := by
  by_cases h0 : k = 0
  · subst h0
    simp [truncCfg, cellRel]
  · rcases Int.lt_or_gt_of_ne h0 with hlt | hgt
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -((n : ℤ) + 1) := by
        obtain ⟨m, _⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -k by omega)
        exact ⟨m - 1, by omega⟩
      have hn' : n < t := by
        have hk' : ((-((n : ℤ) + 1)).natAbs) ≤ t := by rwa [← hn]
        rw [natAbs_neg_succ] at hk'
        omega
      rw [hn]
      unfold truncCfg
      rw [cellRel_neg, leftCells_getD M c 0 (-1) t n hn']
      have he : (-1 : ℤ) - (n : ℤ) = -((n : ℤ) + 1) := by ring
      rw [he]
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := by
        obtain ⟨m, _⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ k by omega)
        exact ⟨m - 1, by omega⟩
      have hn' : n < t := by
        have hk' : (((n : ℤ) + 1).natAbs) ≤ t := by rwa [← hn]
        rw [natAbs_pos_succ] at hk'
        omega
      rw [hn]
      unfold truncCfg
      rw [cellRel_pos, rightCells_getD M c 0 1 t n hn']
      have he : (1 : ℤ) + (n : ℤ) = (n : ℤ) + 1 := by ring
      rw [he]

/-! ## §2 截断 DAG 的求值：窗口内与原时空图逐格一致 -/

/-- 截断 DAG 的求值：在截断输入上跑 `t` 步，读第 `p` 格。 -/
def compactValue (c : Cfg Q Γ) (t : ℕ) (p : ℤ) : Γ :=
  cellAt M (truncCfg M c t) t p

/-- **验收 2（核心）**：截断 DAG 在 `(t,p)` 的取值 = 原时空图 `cellAt t p`（窗口内）。
用 A19 `truncate_ok` 取「窗口内容决定窗口内取值」这一半。 -/
theorem compact_agrees (c : Cfg Q Γ) (t : ℕ) (p : ℤ) (hp : p.natAbs ≤ t) :
    compactValue M c t p = cellAt M c t p := by
  have hwin : ∀ k : ℤ, k.natAbs ≤ t → cellRel M (truncCfg M c t) k = cellRel M c k := by
    intro k hk
    rw [truncCfg_window M c t k hk, cellAt_zero]
  exact truncate_ok M (truncCfg M c t) c t rfl (truncCfg_head M c t) hwin p hp

/-- **验收 2 的另一半**：`|p| > t` 的格在 `t` 步内原封不动（`beyond_reach` 直接实例），
所以截断 DAG 不建它们的门。 -/
theorem outside_static (c : Cfg Q Γ) (t : ℕ) (p : ℤ) (hp : t < p.natAbs) :
    cellAt M c t p = cellAt M c 0 p := by
  have h0 : headAt M c 0 = (0 : ℤ) := rfl
  exact beyond_reach M c t p (by rw [h0, sub_zero]; exact hp)

/-- **三块拼成一条**：规模 `9t(2t+1)` ∧ 窗口内逐格一致 ∧ 窗口外静止。 -/
theorem compact_bundle (c : Cfg Q Γ) (t : ℕ) :
    spaceTimeSize t = 9 * t * (2 * t + 1) ∧
    (∀ p : ℤ, p.natAbs ≤ t → compactValue M c t p = cellAt M c t p) ∧
    (∀ p : ℤ, t < p.natAbs → cellAt M c t p = cellAt M c 0 p) :=
  ⟨spaceTimeSize_closed t,
   fun p hp => compact_agrees M c t p hp,
   fun p hp => outside_static M c t p hp⟩

/-! ## §3 数字：`t = 1..5` 的规模 -/

#eval [spaceTimeSize 1, spaceTimeSize 2, spaceTimeSize 3, spaceTimeSize 4, spaceTimeSize 5]

/-- **验收 3**：`t=1..5` 为 `[27, 90, 189, 324, 495]`。
（⚠️ 卡上写的 `288/405` 是 `9·4·8`、`9·5·9` 的算错——`9t(2t+1)` 在 `t=4,5` 是 `324`、`495`。
`#eval` 与这里的 `decide` 一致给出真值。） -/
theorem spaceTimeSize_values :
    [spaceTimeSize 1, spaceTimeSize 2, spaceTimeSize 3, spaceTimeSize 4, spaceTimeSize 5]
      = [27, 90, 189, 324, 495] := by decide

theorem twentyseven_ne_nine : (27 : ℕ) ≠ 9 := by decide
theorem four95_ne_45 : (495 : ℕ) ≠ 45 := by decide
theorem nine_ne_nineteen : (9 : ℕ) ≠ 19 := by decide

end PvsNP.SpaceTimeCompact

#print axioms PvsNP.SpaceTimeCompact.spaceTimeSize_closed
#print axioms PvsNP.SpaceTimeCompact.spaceTimeSize_poly
#print axioms PvsNP.SpaceTimeCompact.truncCfg_window
#print axioms PvsNP.SpaceTimeCompact.compact_agrees
#print axioms PvsNP.SpaceTimeCompact.outside_static
#print axioms PvsNP.SpaceTimeCompact.compact_bundle
#print axioms PvsNP.SpaceTimeCompact.spaceTimeSize_values
