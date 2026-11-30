/-
# L247 · `compactTM` 收尾（1/2）：单轮压实的**全行** `run` 闭式 + 两条 `scan` 记账

本文件**不改任何已存在 `.lean`**（只新增本文件 + NOTES_L247.md）。

L241（`1a18396` / `PvsNP/MvFrontCompact.lean`）已机检单轮本体的**核心**：
`pre_up0_run` / `up_run` / `scan_go` / `core_run`（入口读头在**行尾数据格**）。
本文件补的是 NOTES_L241 §4 的**缺口 1**：从**行首**（`pre` 相位、读头在第 `j` 块块首）
一路跑到 `done` 的**整轮 `run` 闭式**，即「行首 → `pre ▸ up0 ▸ up_run ▸ back ▸ scan_go`」
这串接驳，并把出口带形态钉死。

交付（本文件、全部机检、零 sorry）：
1. `scanHead_tail3`：延迟线任意时，`scanHead (X ++ [d,c,b]) … = d`
   （向左扫**最后三格**决定行首写出的值 —— 这正是「左移 3 格」的记账原点）。
2. `scanRight_tail3`：`scanRight (X ++ [d,c,b]) g d0 d1 d2 r = X.reverse ++ [g,d0,d1,d2] ++ r`
   （写出段 = 被扫过的数据的反序 = 左移 3 格后的整行）。
3. **`round_row_run`**（缺口 1 本体）：入口行 `a::b::c::d::Y.reverse` 全部非空白、
   读头在行首、相位 `pre`；`2·n+3` 步（`n = |行|`）后
   - 出口相位 `done` + 空延迟线（**定义上就是 `accept`**）；
   - 左带空、读头回行首、行首格 = `d`（第 4 格 = 块的**代表格**）；
   - 右带 = `Y.reverse ++ [none,none,none,none]`（整行左移 3 格，尾部 4 格空白）。
4. `round_cost2`：单轮步数 `2n+3 ≤ 2·(n+4)²`（与 L241 `round_cost` 同量级）。

诚实口径（见 NOTES_L247.md §3）：**外层「`m` 轮串接」仍不能写成单个 `TM.run`** ——
`compactTM` 的 `done` 就是 `accept`，一经进入即被 `run_of_halted` 钉死，所以「`m` 轮」
需要一个**驱动/外层机**（每轮结束后重置相位到 `pre` 并把读头右移一格）。
本文件给出的是**每轮的完整语义 + 成本**（真正需要的数学），驱动层如实留缺。
-/

import PvsNP.MvFrontCompact

namespace PvsNP
namespace MvFrontCompact

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option linter.unusedVariables false

open PvsNP.HeadTM3 (ΓH hz ho hw hx)

/-! ## 1. 向左扫的两条记账（延迟线窗口） -/

/-- **行首写出的值**：向左扫过 `X ++ [d,c,b]` 后，界标格上写出的是 `d`
（= 被扫数据的倒数第 3 格 = 左移 3 格后落在行首的那格）。延迟线任意。 -/
theorem scanHead_tail3 (X : List (Option Bool)) (d c b g d0 d1 d2 : Option Bool) :
    scanHead (X ++ [d, c, b]) g d0 d1 d2 = d := by
  induction X generalizing g d0 d1 d2 with
  | nil => rfl
  | cons x X ih =>
      show scanHead (X ++ [d, c, b]) x g d0 d1 = d
      exact ih x g d0 d1

/-- **写出段**：`scanRight` 扫过 `X ++ [d,c,b]` 的完整闭式
（写出段 = 扫过数据的反序，再接延迟线 3 格，再接原右带）。 -/
theorem scanRight_tail3 (X : List (Option Bool)) (d c b g d0 d1 d2 : Option Bool)
    (r : List (Option Bool)) :
    scanRight (X ++ [d, c, b]) g d0 d1 d2 r
      = X.reverse ++ [g, d0, d1, d2] ++ r := by
  induction X generalizing g d0 d1 d2 r with
  | nil => rfl
  | cons x X ih =>
      show scanRight (X ++ [d, c, b]) x g d0 d1 (d2 :: r)
        = (x :: X).reverse ++ [g, d0, d1, d2] ++ r
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 2. 整轮 `run` 闭式：行首 → `done`（缺口 1） -/

/-- **整轮压实 `run` 闭式**（入口读头在**行首**、相位 `pre`）：
行 `a::b::c::d::Y.reverse` 全部非空白、右带恰为整行（远端空白不显式写出）。

`2·|行|+3` 步后：`done`（= `accept`）、空延迟线、左带空、读头回行首、
行首格写出 `d`（第 4 格 = 块的**代表格**）、右带 = `Y.reverse ++ [none×4]`
（即整行**左移 3 格**、尾部 4 格空白）。

`Y` 用**反序**给出，是为了让 `up_run` 的 `T.reverse` 与 `back` 的 head/tail 恰好抵消 ——
这就是 NOTES_L241 §4 缺口 1 说的「`List.reverse` 记账」。 -/
theorem round_row_run (a b c d : Option Bool) (Y : List (Option Bool))
    (ha : a ≠ none) (hb : b ≠ none) (hc : c ≠ none) (hd : d ≠ none)
    (hY : ∀ z ∈ Y, z ≠ none) :
    compactTM.run (2 * (a :: b :: c :: d :: Y.reverse).length + 3)
        ⟨⟨CPh.pre, none, none, none⟩, [], a, b :: c :: d :: Y.reverse⟩
      = ⟨⟨CPh.done, none, none, none⟩, [], d,
          Y.reverse ++ List.replicate 4 none⟩ := by
  have r1 : ∀ c : Cfg CSt (Option Bool), compactTM.run 1 c = compactTM.step c := fun c => rfl
  cases Y with
  | nil =>
      -- 行 = a::b::c::d（4 格），共 11 步 = 2 + 3 + 1 + 1 + 4
      simp only [List.reverse_nil]
      have hnb : ∀ x ∈ (c :: d :: ([] : List (Option Bool))), x ≠ none := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hc
        · exact hd
      have hnb2 : ∀ x ∈ (c :: b :: ([] : List (Option Bool))), x ≠ none := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hc
        · exact hb
      rw [show 2 * (a :: b :: c :: d :: ([] : List (Option Bool))).length + 3
            = 2 + (3 + (1 + (1 + 4))) from by simp]
      rw [TM.run_add, TM.run_add, TM.run_add, TM.run_add]
      rw [r1, r1]
      rw [pre_up0_run a b (c :: d :: [])]
      rw [show (3 : ℕ) = (c :: d :: ([] : List (Option Bool))).length + 1 from rfl]
      rw [up_run [none] b (c :: d :: []) hb hnb]
      rw [show (c :: d :: ([] : List (Option Bool))).reverse ++ (b :: [none])
            = d :: (c :: (b :: [none])) from rfl]
      rw [cmp_up_stop none none none (d :: c :: b :: [none]) []]
      rw [cmp_back none none none (c :: b :: [none]) d none []]
      rw [show (4 : ℕ) = (c :: b :: ([] : List (Option Bool))).length + 2 from rfl]
      rw [show (c :: b :: [none]) = (c :: b :: ([] : List (Option Bool))) ++ [none] from rfl]
      rw [scan_go (c :: b :: []) d none none none [none] hd hnb2]
      rfl
  | cons y Y' =>
      -- 行 = a::b::c::d::(y::Y').reverse，共 2|Y'|+13 步 = 2 + (|Y'|+4) + 1 + 1 + (|Y'|+5)
      have hYhead : y ≠ none := hY y (by simp)
      rw [show (a :: b :: c :: d :: (y :: Y').reverse).length = Y'.length + 5 from by simp]
      rw [show 2 * (Y'.length + 5) + 3
            = 2 + ((Y'.length + 4) + (1 + (1 + (Y'.length + 5)))) from by omega]
      rw [TM.run_add, TM.run_add, TM.run_add, TM.run_add]
      rw [r1, r1]
      rw [pre_up0_run a b (c :: d :: (y :: Y').reverse)]
      have hRn : (c :: d :: (y :: Y').reverse).reverse = (y :: Y') ++ [d, c] := by
        simp [List.reverse_cons, List.reverse_append, List.append_assoc]
      have hnb2 : ∀ z ∈ (c :: d :: (y :: Y').reverse), z ≠ none := by
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz'
        · exact hc
        · exact hd
        · exact hY z (by simpa [List.mem_reverse, or_comm] using hz')
      rw [show Y'.length + 4 = (c :: d :: (y :: Y').reverse).length + 1 from by simp]
      rw [up_run [none] b (c :: d :: (y :: Y').reverse) hb hnb2]
      rw [show (c :: d :: (y :: Y').reverse).reverse ++ (b :: [none])
            = y :: (Y' ++ [d, c, b, none]) from by
            rw [hRn]; simp [List.append_assoc]]
      rw [cmp_up_stop none none none (y :: (Y' ++ [d, c, b, none])) []]
      rw [cmp_back none none none (Y' ++ [d, c, b, none]) y none []]
      have hA : ∀ x ∈ (Y' ++ [d, c, b]), x ≠ none := by
        intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx' | rfl | rfl | rfl
        · exact hY x (by simp [hx'])
        · exact hd
        · exact hc
        · exact hb
      rw [show Y'.length + 5 = (Y' ++ [d, c, b]).length + 2 from by simp]
      rw [show (Y' ++ [d, c, b, none]) = (Y' ++ [d, c, b]) ++ [none] from by
            simp [List.append_assoc]]
      rw [scan_go (Y' ++ [d, c, b]) y none none none [none] hYhead hA]
      rw [scanHead_tail3 Y' d c b y none none none]
      rw [scanRight_tail3 Y' d c b y none none none [none]]
      simp [List.reverse_cons, List.append_assoc, List.replicate_succ]

/-! ## 3. 单轮成本 -/

/-- 单轮步数 `2n+3 ≤ 2·(n+4)²`。 -/
theorem round_cost2 (n : ℕ) : 2 * n + 3 ≤ 2 * (n + 4) ^ 2 := by
  nlinarith [Nat.zero_le n]

end MvFrontCompact
end PvsNP

#print axioms PvsNP.MvFrontCompact.scanHead_tail3
#print axioms PvsNP.MvFrontCompact.scanRight_tail3
#print axioms PvsNP.MvFrontCompact.round_row_run
#print axioms PvsNP.MvFrontCompact.round_cost2
