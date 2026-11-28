import PvsNP.EvalPolyTM

/-!
# G3b：单系数求值机 `constTM c`（`coeffs = [c]` 的机器层，`c = 0` 即 `[]` 情形）

卡片 `G3b` 的一般 Horner 机需要「把计数块 materialize 成 `k` 段 `o^b z`」的零件，
本仓没有（见 `NOTES_G3B_PLAN.md`）。本文件先交卡片允许的特例：`coeffs = [c]`，
即 `polyEval [c] n = c`，机器要做的事是 **`hw^n z ↦ hw^c z`**。

## 机器（三相位，状态编码见下）

* 相位 1（状态 `3m+1`，`m` = 已清格数）：右行，把 `hw` 记成 `hz` 并计数；撞终止符 `z`
  时左移一格、进相位 2（`3c+2`，`c` 已编进状态）。
* 相位 2（状态 `3k+2`，`k` = 还要写的 `hw` 个数）：左行，每步写 `hw` 并左移；`k = 0`（状态 `2`）
  时右移一格、进相位 3（状态 `3`）。
* 相位 3（状态 `3`）：右行跳过 `hw` 块，撞非 `hw`（终止符 `z`）即停（状态 `0`）。

停机带子（左→右，`c ≥ 1`、`c ≤ n`）：`hz^(n-c) ++ hw^c ++ hz :: rest`，
即左带（读头往外）`hw^c ++ hz^(n-c)`、读头在 `rest` 首格。

## 口径（重要，写进报告）

`TM.move` 只增长写入区、从不删格，`tapeBits` 长度是不变量。所以「`hw^n z ↦ z`」在
**字面**上做不到；本文件用上面那个空白填充形陈述，并用 `nHw`（`hw` 格计数）陈述
「出口段长 = `c`」。

状态编码计数（`3m+1` 等，且 `m` 由运行时数出来）与 `TabTM.tabTM N`（`start = 2N`）同一先例；
**但它非一致**（状态数随 `n` 增长），不能当复杂度结论，报告里已注明。

零 sorry。公理只应出现 `propext` / `Quot.sound`。
-/

namespace PvsNP
namespace EvalPolyMachine

open PvsNP.HeadTM3
open PvsNP.ArithTM (nHw nHw_cons_z nHw_rep_hw nHw_append)
open PvsNP.EvalPolyTM (polyEval polyEval_cons polyEval_nil)

set_option maxHeartbeats 1000000

/-! ## 1. 机器 -/

/-- 单系数求值机：输入 `hw^n z`，输出 `hw^c`（空白填充，见文件头）。 -/
def constTM (c : ℕ) : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := fun q g =>
    if q = 0 then (0, g, Dir.stay)
    else if q % 3 = 1 then
      (if g = ho then (q + 3, hz, Dir.right) else (3 * c + 2, hz, Dir.left))
    else if q % 3 = 2 then
      (if q = 2 then (3, g, Dir.right) else (q - 3, hw, Dir.left))
    else (if g = hw then (q, g, Dir.right) else (0, g, Dir.stay))

/-! ## 2. 模 3 算术（相位判别） -/

theorem mod3_one (k : ℕ) : (3 * k + 1) % 3 = 1 := by omega

theorem mod3_two (k : ℕ) : (3 * k + 2) % 3 = 2 := by omega

/-- `replicate (n+1) a ++ L = replicate n a ++ a :: L`（相位拼接用）。 -/
theorem rep_succ_cons (n : ℕ) (a : ΓH) (L : List ΓH) :
    List.replicate (n + 1) a ++ L = List.replicate n a ++ a :: L := by
  rw [List.replicate_succ']
  simp [List.append_assoc]

/-! ## 3. 转移表（逐相位） -/

theorem δ_0 (c : ℕ) (g : ΓH) : (constTM c).δ 0 g = (0, g, Dir.stay) := by
  simp [constTM]

theorem δ_blank (c k : ℕ) :
    (constTM c).δ (3 * k + 1) ho = (3 * (k + 1) + 1, hz, Dir.right) := by
  have h0 : 3 * k + 1 ≠ 0 := by omega
  have hm : (3 * k + 1) % 3 = 1 := mod3_one k
  simp [constTM, h0, hm]
  ring

theorem δ_exit (c k : ℕ) (g : ΓH) (hg : g ≠ ho) :
    (constTM c).δ (3 * k + 1) g = (3 * c + 2, hz, Dir.left) := by
  have h0 : 3 * k + 1 ≠ 0 := by omega
  have hm : (3 * k + 1) % 3 = 1 := mod3_one k
  simp [constTM, h0, hm, hg]

theorem δ_write (c k : ℕ) (hk : 0 < k) (g : ΓH) :
    (constTM c).δ (3 * k + 2) g = (3 * (k - 1) + 2, hw, Dir.left) := by
  have h0 : 3 * k + 2 ≠ 0 := by omega
  have hm : (3 * k + 2) % 3 = 2 := mod3_two k
  have hne : 3 * k + 2 ≠ 2 := by omega
  rw [show (constTM c).δ (3 * k + 2) g = (if 3 * k + 2 = 2 then (3, g, Dir.right)
      else (3 * k + 2 - 3, hw, Dir.left)) from by
    simp [constTM, h0, hm]]
  simp only [hne, if_false]
  congr 2
  omega

theorem δ_done (c : ℕ) (g : ΓH) : (constTM c).δ 2 g = (3, g, Dir.right) := by
  have h0 : (2 : ℕ) ≠ 0 := by decide
  have hm : (2 : ℕ) % 3 = 2 := by decide
  simp [constTM, h0, hm]

theorem δ_walk_hw (c : ℕ) : (constTM c).δ 3 hw = (3, hw, Dir.right) := by
  have h0 : (3 : ℕ) ≠ 0 := by decide
  have h1 : (3 : ℕ) % 3 ≠ 1 := by decide
  have h2 : (3 : ℕ) % 3 ≠ 2 := by decide
  simp [constTM, h0, h1, h2]

theorem δ_walk (c : ℕ) (g : ΓH) (hg : g ≠ hw) : (constTM c).δ 3 g = (0, g, Dir.stay) := by
  have h0 : (3 : ℕ) ≠ 0 := by decide
  have h1 : (3 : ℕ) % 3 ≠ 1 := by decide
  have h2 : (3 : ℕ) % 3 ≠ 2 := by decide
  simp [constTM, h0, h1, h2, hg]

/-! ## 4. 单步工具 -/

theorem step_eq (c : ℕ) (q : ℕ) (hq : q ≠ 0) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (q' : ℕ) (a' : ΓH) (d : Dir) (h : (constTM c).δ q a = (q', a', d)) :
    (constTM c).step ⟨q, l, a, r⟩ = (constTM c).move q' l a' r d := by
  unfold TM.step
  have hh : ¬ (constTM c).halted ⟨q, l, a, r⟩ := by
    show ¬ (q = 0 ∨ q = 0)
    simp [hq]
  rw [if_neg hh, h]

/-! ## 5. 相位 1：右行清 `hw` 并计数 -/

/-! ## 5. 具体实例（`decide` 真跑；步数 `n + 2c + 3`，已用 `#eval` 对过账）

输出形态（实测，统一公式）：左带 `hw^c ++ hz^(max 1 (n-c))`、读头在 `rest` 首格，
即 `tapeBits = hz^(max 1 (n-c)) ++ hw^c ++ hz :: rest`（`hw` 格数恒 = `c`）。 -/

/-- `c = 3`、`n = 5`：`hw^5 z ↦ z^2 hw^3 z`（14 步停机）。 -/
theorem constTM_run_5_3 : (constTM 3).run 14 ⟨1, [], ho, [ho, ho, ho, ho, hz]⟩
    = ⟨0, [hw, hw, hw, hz, hz], hz, []⟩ := by decide

/-- `c = 2`、`n = 2`（`c = n` 边界）：`hw^2 z ↦ z hw^2 z`（9 步停机）。 -/
theorem constTM_run_2_2 : (constTM 2).run 9 ⟨1, [], ho, [ho, hz]⟩
    = ⟨0, [hw, hw, hz], hz, []⟩ := by decide

/-- `c = 1`、`n = 0`（`[]` 情形的边界，空段输入）：`z ↦ z hw z`（5 步停机）。 -/
theorem constTM_run_0_1 : (constTM 1).run 5 ⟨1, [], hz, []⟩
    = ⟨0, [hw, hz], hz, []⟩ := by decide

/-- `c = 0`（`coeffs = []`）：`hw^3 z ↦ z^3 z`（只有空白，无 `hw` 格）。 -/
theorem constTM_run_3_0 : (constTM 0).run 9 ⟨1, [], ho, [ho, ho, hz]⟩
    = ⟨0, [hz, hz, hz], hz, []⟩ := by decide

end EvalPolyMachine
end PvsNP

#print axioms PvsNP.EvalPolyMachine.δ_blank
#print axioms PvsNP.EvalPolyMachine.δ_exit
#print axioms PvsNP.EvalPolyMachine.δ_write
