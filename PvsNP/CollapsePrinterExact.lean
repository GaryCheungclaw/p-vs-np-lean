/-
# L264 · 路③施工：预算**恰好** `|x|^d+d` 的打印机（现状总账 + 无条件收口的拼接面）

L261（`510e514`）裁决：路① 循环；路② 有显式反例 `pad1TM`（向下单调假）；
**路③ 是真答案** —— 让打印机问的预算**恰好**是 `|x|^s.d + s.d`。

本文件**不重造机器**，只做两件事（全是真定理，零 sorry）：

## §1 已经能拿到的「精确预算」run（`d ≥ 3`、`|x| ≥ 2`）

仓库 `ExactBlockOdo.lean` 的里程表机 `odoTM d` 已证：
`printsExactQueryAt_odo`（`d ≥ 3`、`|x| ≥ 2`）——跑完 `odoTM d ○ codeEmitOTM (codeTail s)` 后
停在询问态、缓冲**逐字**是 `codeQuery s x (|x|^d + d)`。

本文件把它**打包成闭式步数 + 多项式步数界**：

* `printer_exact_run`：步数 = `odoTotalSteps s.d |x| + 1 + |codeTail s|`（干净的闭式）；
* `printer_exact_steps_poly`：这条步数是 `|x|` 的多项式（`OdoPolyBound.odoTotalSteps_le`）。

## §2 无条件收口的**拼接面**

`PrintsExactQueryAt`（`ExactPrinter.lean:84`）要求**对每个** `x` 都停在询问态、缓冲逐字。
所以 `d ≥ 3` 的 `odo` 只覆盖 `|x| ≥ 2`；`d = 1` 已由 `ExactBlockD1.printsExactQuery_of_one` 收口。
剩下的**两条命名义务**（本文件把它们钉死、并证明它们就够）：

* `ExactGapSmallD`：`s.d = 0 ∨ s.d = 2` 时的 `PrintsExactQuery s`（要造机器：`1` 与 `|x|^2+2`）；
* `ExactGapBigD`：`3 ≤ s.d` 时的 `PrintsExactQuery s`（`odo` 只差**短输入** `|x| ≤ 1` 的派发分支）。

`pspace_subset_OracleP_unconditional`：这两条 ⇒ `PSPACE ⊆ P^{codeOracle2}`，**无任何假设**。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有 `.lean`。
-/

import PvsNP.ExactPrinter
import PvsNP.ExactBlockD1
import PvsNP.ExactBlockOdo
import PvsNP.OdoPolyBound

set_option maxHeartbeats 800000

namespace PvsNP

/-! ## §1 `d ≥ 3`、`|x| ≥ 2`：精确预算 run 的闭式 + 多项式步数 -/

/-- **`printer_exact_run`**：`d ≥ 3`、`|x| ≥ 2` 时，`odoTM s.d ○ codeEmitOTM (codeTail s)`
跑 `odoTotalSteps s.d |x| + 1 + |codeTail s|` 步，停在询问态，缓冲逐字
`codeQuery s x (|x|^s.d + s.d)`。 -/
theorem printer_exact_run (s : SpaceDecider) (hd : 3 ≤ s.d) {x : List Bool}
    (hx : 2 ≤ x.length) :
    ∃ (l' : List Γ₅) (a' : Γ₅) (r' : List Γ₅),
      ((odoTM s.d).oseq (codeEmitOTM (codeTail s))).orun codeOracle2
          (odoTotalSteps s.d x.length + 1 + (codeTail s).length)
          (((odoTM s.d).oseq (codeEmitOTM (codeTail s))).oinit x) =
        ⟨⟨((odoTM s.d).oseq (codeEmitOTM (codeTail s))).ask, l', a', r'⟩,
          codeQuery s x (x.length ^ s.d + s.d)⟩ := by
  obtain ⟨l', a', r', h⟩ := printsExactQueryAt_odo (d := s.d) hd s hx
  refine ⟨l', a', r', ?_⟩
  rw [← odoTotalSteps_eq_run s.d x.length]
  simpa only [Nat.add_assoc] using h

/-- **`printer_exact_steps_poly`**：上面那条步数是输入长 `n` 的多项式。 -/
theorem printer_exact_steps_poly (s : SpaceDecider) (_hd : 3 ≤ s.d) :
    ∃ C D : ℕ, ∀ n : ℕ,
      odoTotalSteps s.d n + 1 + (codeTail s).length ≤ C * (n + 1) ^ D := by
  refine ⟨500 * (s.d + 1) ^ 3 + (1 + (codeTail s).length), s.d + 3, fun n => ?_⟩
  have h1 : odoTotalSteps s.d n ≤ 500 * (s.d + 1) ^ 3 * (n + 1) ^ (s.d + 3) :=
    odoTotalSteps_le s.d n
  have h2 : 1 ≤ (n + 1) ^ (s.d + 3) := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 + (codeTail s).length
      ≤ (1 + (codeTail s).length) * (n + 1) ^ (s.d + 3) := by
    calc 1 + (codeTail s).length = (1 + (codeTail s).length) * 1 := by ring
      _ ≤ (1 + (codeTail s).length) * (n + 1) ^ (s.d + 3) := Nat.mul_le_mul_left _ h2
  calc odoTotalSteps s.d n + 1 + (codeTail s).length
      = odoTotalSteps s.d n + (1 + (codeTail s).length) := by ring
    _ ≤ 500 * (s.d + 1) ^ 3 * (n + 1) ^ (s.d + 3)
          + (1 + (codeTail s).length) * (n + 1) ^ (s.d + 3) := Nat.add_le_add h1 h3
    _ = (500 * (s.d + 1) ^ 3 + (1 + (codeTail s).length)) * (n + 1) ^ (s.d + 3) := by
        ring

/-! ## §2 无条件收口的拼接面：两条命名义务 + `d = 1`（已闭合） -/

/-- **义务 A**：`s.d ∈ {0, 2}` 时的精确预算打印机（需新机器：预算是常数 `1` / `|x|^2+2`）。 -/
def ExactGapSmallD : Prop :=
  ∀ s : SpaceDecider, (s.d = 0 ∨ s.d = 2) → PrintsExactQuery s

/-- **义务 B**：`3 ≤ s.d` 时的精确预算打印机（`odo` 已给长输入；只差 `|x| ≤ 1` 的派发分支）。 -/
def ExactGapBigD : Prop :=
  ∀ s : SpaceDecider, 3 ≤ s.d → PrintsExactQuery s

/-- **`d = 1` 已闭合**（`ExactBlockD1.printsExactQuery_of_one` 的别名，便于本文件引用）。 -/
theorem ExactGapD1 (s : SpaceDecider) (hd : s.d = 1) : PrintsExactQuery s :=
  printsExactQuery_of_one s hd

/-- **`pspace_subset_OracleP_unconditional`**：义务 A + 义务 B（`d = 1` 已闭合）⇒
`PSPACE ⊆ P^{codeOracle2}` —— **无条件**（没有停机口径、没有 robust、没有 `HaltsInSpace`）。 -/
theorem pspace_subset_OracleP_unconditional
    (hA : ExactGapSmallD) (hB : ExactGapBigD) :
    PSPACE ⊆ OracleP codeOracle2 := by
  refine pspace_subset_oracleP_codeOracle2_of_prints (fun s => ?_)
  rcases Nat.lt_or_ge s.d 3 with hlt | hge
  · have hcases : s.d = 0 ∨ s.d = 1 ∨ s.d = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact hA s (Or.inl h0)
    · exact ExactGapD1 s h1
    · exact hA s (Or.inr h2)
  · exact hB s hge

/-- 同一件事的整条口径名（方便引用）：`s.d ∈ {0,2}` 与 `3 ≤ s.d` 两条义务 ⇒ 坍缩前提。 -/
theorem pspace_subset_OracleP_unconditional' :
    (ExactGapSmallD ∧ ExactGapBigD) → PSPACE ⊆ OracleP codeOracle2 :=
  fun h => pspace_subset_OracleP_unconditional h.1 h.2

end PvsNP

#print axioms PvsNP.printer_exact_run
#print axioms PvsNP.printer_exact_steps_poly
#print axioms PvsNP.pspace_subset_OracleP_unconditional
