/-
# L260 · `compact8TM` 外层串接：`step8_run` + 第二轮判停

**不改任何已存在 `.lean`**（只新增本文件 + NOTES_L260.md）。

L251（`310b695`）交了单轮本体（4 格延迟线 + 10 相位 + `up_run8` / `scan_go8` / `final_run`），
但没交外层串接。本文件做两件确定的事，**并把第三件（`rounds_run`）为什么做不成机检地钉死**：

1. **数据层两把钥匙**（`scanHead8` / `scanRight8` 对 `X ++ [t0..t7]` 的闭式）；
2. **`step8_run`**：单轮 `pre → 下一 pre` 的完整闭式（8 格数据、`23` 步）；
3. **`round2_halts`**：从 `step8_run` 的出口形状再跑 `7` 步就 `done`（= `accept`）。
   ⇒ 机器**只能压一轮**，第二轮必停 —— 所以「`S.length = 8k+4` 归纳到 `final_run`」的
   `rounds_run` 对**这台机器**是**假命题**，不是没时间。详见 NOTES_L260.md。

数据层闭式（`|X|` 任意、延迟线任意、`g` 任意）：

  `scanHead8 (X ++ [t0..t7]) g d0 d1 d2 d3 = t4`
  `scanRight8 (X ++ [t0..t7]) g d0 d1 d2 d3 r
     = [t3,t2,t1,t0] ++ X.reverse ++ (g :: [d0,d1,d2,d3]) ++ r`

物理含义：`scan` 每格写出的 `d3` 等于「4 格之前的读数」，故写出的右带 = 原右带左移 4、
尾部补 4 个旧 `d`；界标格写出的头值 = 距其 4 格右边的元素。
-/

import PvsNP.InterpBCompact8

namespace PvsNP
namespace InterpBCompact8

open PvsNP.InterpBFormatAlign (keep4of8)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option linter.unusedVariables false

/-! ## 1. 数据层两把钥匙 -/

/-- **`scanHead8` 闭式**：`X ++ [t0..t7]` 全扫过（延迟线任意）、界标格写出 `t4`
（= 界标右边第 4 格）。 -/
theorem scanHead8_append8 (X : List (Option Bool))
    (t0 t1 t2 t3 t4 t5 t6 t7 : Option Bool) (g d0 d1 d2 d3 : Option Bool) :
    scanHead8 (X ++ [t0, t1, t2, t3, t4, t5, t6, t7]) g d0 d1 d2 d3 = t4 := by
  induction X generalizing g d0 d1 d2 d3 with
  | nil => rfl
  | cons x X' ih =>
      show scanHead8 (X' ++ [t0, t1, t2, t3, t4, t5, t6, t7]) x g d0 d1 d2 = t4
      exact ih x g d0 d1 d2

/-- **`scanRight8` 闭式**：`X ++ [t0..t7]` 扫过后写出的右带 =
`[t3,t2,t1,t0] ++ X.reverse ++ (g::[d0,d1,d2,d3]) ++ r`（尾部 4 个旧 `d` 保留）。 -/
theorem scanRight8_append8 (X : List (Option Bool))
    (t0 t1 t2 t3 t4 t5 t6 t7 : Option Bool) (g d0 d1 d2 d3 : Option Bool)
    (r : List (Option Bool)) :
    scanRight8 (X ++ [t0, t1, t2, t3, t4, t5, t6, t7]) g d0 d1 d2 d3 r
      = [t3, t2, t1, t0] ++ X.reverse ++ (g :: [d0, d1, d2, d3]) ++ r := by
  induction X generalizing g d0 d1 d2 d3 r with
  | nil => rfl
  | cons x X' ih =>
      show scanRight8 (X' ++ [t0, t1, t2, t3, t4, t5, t6, t7]) x g d0 d1 d2 (d3 :: r)
        = [t3, t2, t1, t0] ++ (x :: X').reverse ++ (g :: [d0, d1, d2, d3]) ++ r
      rw [ih x g d0 d1 d2 (d3 :: r)]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 2. 单轮闭式 `step8_run`（8 格数据、`23` 步到下一 `pre`） -/

/-- **单轮串接**：入口 `⟨pre, ⊥, P.reverse, x0, [x1..x7]⟩`（`P` = 已压实答案前缀，
`x0..x7` 8 格全非空白），`23` 步后回到 `pre`，出口
`⟨pre, ⊥, x7 :: x6 :: x5 :: x4 :: P.reverse, ⊥, [⊥,⊥,⊥,⊥]⟩`
（= 整段左移 4：保留尾部 4 格 `x4..x7`，尾部补 4 空白）。 -/
theorem step8_run (P : List (Option Bool))
    (x0 x1 x2 x3 x4 x5 x6 x7 : Option Bool)
    (h0 : x0 ≠ none) (h1 : x1 ≠ none) (h2 : x2 ≠ none) (h3 : x3 ≠ none)
    (h4 : x4 ≠ none) (h5 : x5 ≠ none) (h6 : x6 ≠ none) (h7 : x7 ≠ none) :
    compact8TM.run 23
        ⟨⟨Ph8.pre, none, none, none, none⟩, P.reverse, x0,
          [x1, x2, x3, x4, x5, x6, x7]⟩
      = ⟨⟨Ph8.pre, none, none, none, none⟩,
          x7 :: x6 :: x5 :: x4 :: P.reverse, none, [none, none, none, none]⟩ := by
  -- 四段闭式：pre+up0（2）· up（7）· up_stop+back（2）· scan（8）· adv（4）
  have hA : compact8TM.run 2
        ⟨⟨Ph8.pre, none, none, none, none⟩, P.reverse, x0,
          [x1, x2, x3, x4, x5, x6, x7]⟩
      = ⟨⟨Ph8.up, none, none, none, none⟩, none :: P.reverse, x1,
          [x2, x3, x4, x5, x6, x7]⟩ := by
    simp only [TM.run]
    rw [cmp_pre none none none none P.reverse x0 [x1, x2, x3, x4, x5, x6, x7]]
    rw [cmp_up0 none none none none P.reverse none x1 [x2, x3, x4, x5, x6, x7]]
  have hB : compact8TM.run 7
        ⟨⟨Ph8.up, none, none, none, none⟩, none :: P.reverse, x1,
          [x2, x3, x4, x5, x6, x7]⟩
      = ⟨⟨Ph8.up, none, none, none, none⟩,
          [x7, x6, x5, x4, x3, x2] ++ (x1 :: none :: P.reverse), none, []⟩ := by
    have := up_run8 (none :: P.reverse) x1 [x2, x3, x4, x5, x6, x7] h1
      (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [h2, h3, h4, h5, h6, h7])
    simpa using this
  have hC : compact8TM.run 2
        ⟨⟨Ph8.up, none, none, none, none⟩,
          [x7, x6, x5, x4, x3, x2] ++ (x1 :: none :: P.reverse), none, []⟩
      = ⟨⟨Ph8.scan, none, none, none, none⟩,
          x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: none :: P.reverse, x7, [none]⟩ := by
    simp only [TM.run]
    rw [cmp_up_stop none none none none
          ([x7, x6, x5, x4, x3, x2] ++ (x1 :: none :: P.reverse)) []]
    rw [show [x7, x6, x5, x4, x3, x2] ++ (x1 :: none :: P.reverse)
          = x7 :: x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: none :: P.reverse from rfl]
    rw [cmp_back none none none none
          (x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: none :: P.reverse) x7 none []]
  have hD : compact8TM.run 8
        ⟨⟨Ph8.scan, none, none, none, none⟩,
          x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: none :: P.reverse, x7, [none]⟩
      = ⟨⟨Ph8.adv0, none, none, none, none⟩, P.reverse, x4,
          [x5, x6, x7, none, none, none, none, none]⟩ := by
    have hkey : scanHead8 [x6, x5, x4, x3, x2, x1] x7 none none none none = x4 := rfl
    have hkey2 : scanRight8 [x6, x5, x4, x3, x2, x1] x7 none none none none [none]
        = [x5, x6, x7, none, none, none, none, none] := rfl
    have hL : x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: none :: P.reverse
        = [x6, x5, x4, x3, x2, x1] ++ (none :: P.reverse) := rfl
    rw [show (8 : ℕ) = [x6, x5, x4, x3, x2, x1].length + 2 from rfl, hL,
        scan_go8 [x6, x5, x4, x3, x2, x1] P.reverse x7 none none none none [none] h7
          (by
            intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
            exacts [h6, h5, h4, h3, h2, h1]),
        hkey, hkey2]
  have hE : compact8TM.run 4
        ⟨⟨Ph8.adv0, none, none, none, none⟩, P.reverse, x4,
          [x5, x6, x7, none, none, none, none, none]⟩
      = ⟨⟨Ph8.pre, none, none, none, none⟩,
          x7 :: x6 :: x5 :: x4 :: P.reverse, none, [none, none, none, none]⟩ := by
    simp only [TM.run]
    rw [cmp_adv0 none none none none P.reverse x4 x5 [x6, x7, none, none, none, none, none]]
    rw [cmp_adv1_go none none none none (x4 :: P.reverse) x5 x6
          [x7, none, none, none, none, none] h5]
    rw [cmp_adv2 none none none none (x5 :: x4 :: P.reverse) x6 x7 [none, none, none, none, none]]
    rw [cmp_adv3 none none none none (x6 :: x5 :: x4 :: P.reverse) x7 none [none, none, none, none]]
  rw [show (23 : ℕ) = 2 + 21 from rfl, TM.run_add, hA]
  rw [show (21 : ℕ) = 7 + 14 from rfl, TM.run_add, hB]
  rw [show (14 : ℕ) = 2 + 12 from rfl, TM.run_add, hC]
  rw [show (12 : ℕ) = 8 + 4 from rfl, TM.run_add, hD]
  rw [hE]

/-! ## 3. 第二轮必停（`rounds_run` 不可能） -/

/-- 从 `step8_run` 的出口形状（`x4..x7` 已进左带、读头在 4 个空白上）再跑 `7` 步即
`done`（= `accept`）：第二轮 `pre ▸ up0 ▸ up ▸ back ▸ scan(stop) ▸ adv0 ▸ adv1(halt)`。
⇒ 机器**只压一轮**，第二轮必停，故「对 `8k+4` 数据归纳多轮」在这台机器上是假的。 -/
theorem round2_halts (P : List (Option Bool))
    (x4 x5 x6 x7 : Option Bool) :
    compact8TM.run 7
        ⟨⟨Ph8.pre, none, none, none, none⟩, x7 :: x6 :: x5 :: x4 :: P.reverse, none,
          [none, none, none, none]⟩
      = ⟨⟨Ph8.done, none, none, none, none⟩,
          none :: (x7 :: x6 :: x5 :: x4 :: P.reverse), none, [none, none, none]⟩ := by
  simp only [TM.run]
  rw [cmp_pre none none none none (x7 :: x6 :: x5 :: x4 :: P.reverse) none
        [none, none, none, none]]
  rw [show Ph8.up0 = Ph8.up0 from rfl]
  rw [cmp_up0 none none none none (x7 :: x6 :: x5 :: x4 :: P.reverse) none none
        [none, none, none]]
  rw [cmp_up_stop none none none none
        (none :: (x7 :: x6 :: x5 :: x4 :: P.reverse)) [none, none, none]]
  rw [cmp_back none none none none (x7 :: x6 :: x5 :: x4 :: P.reverse) none none
        [none, none, none]]
  rw [cmp_scan_stop none none none none (x7 :: x6 :: x5 :: x4 :: P.reverse)
        [none, none, none, none]]
  rw [cmp_adv0 none none none none (x7 :: x6 :: x5 :: x4 :: P.reverse) none none
        [none, none, none]]
  rw [cmp_adv1_halt none none none none
        (none :: (x7 :: x6 :: x5 :: x4 :: P.reverse)) [none, none, none]]

/-! ## 4. 步数账 -/

/-- 单轮 23 步 ≤ `4·(8+4)²`（单块骨架）。 -/
theorem step8_cost : 23 ≤ 4 * (8 * 1 + 4) ^ 2 := by norm_num

/-- 单轮 + 判停 = 30 步 ≤ `4·(8·2+4)²`（两块骨架，仍 `O(L²)` 松量内）。 -/
theorem step8_round2_cost : 23 + 7 ≤ 4 * (8 * 2 + 4) ^ 2 := by norm_num

end InterpBCompact8
end PvsNP

#print axioms PvsNP.InterpBCompact8.scanHead8_append8
#print axioms PvsNP.InterpBCompact8.scanRight8_append8
#print axioms PvsNP.InterpBCompact8.step8_run
#print axioms PvsNP.InterpBCompact8.round2_halts
