/-
# L13t · 入口先往右带写 `W n` 个 `0`：给 `scratch` 铺计数器草稿

本文件**只新建**，不改任何已有文件（`realTM15t` 原封不动）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 修法（L13r 的反例之后）

L13r 证明：入口 12 步后右带只是输入的编码 `[2,3]`（长 2），一格草稿 `0` 都没写，
所以 `ScratchHoldsW` 立不住。本卡在 `realTM15t` 的**入口末尾**（接缝第 5 步落点）
插一段写零段：新机 `realTM15v` 把接缝第 5 步的落点由 `popRd z0` 改成 `padQ`，
`padQ` 上加 5 臂自环 `(padQ, g) ↦ (padQ, symOf z0, Dir.left)`。

`padQ` 取 `st13 (.p11 (.p10 .init)) SG.z0`（状态字 `2`，即 `init/z0` 相位）：
入口/圈体所有实跑里都不出现（`.init` 只以 `init/bl` 的起点身份出现），所以旧边一条不动。
接缝原有的 `q1`（`readParent/md`）**不能**用——它在入口第 8 步就被走到，会被自环抢走。

## 位置（按源码定，不猜）

`enc13` 把 `K13.scratch` 编到 `Cfg.right`（`right = s.scratch.map symOf`），近端在表头。
`TM.move` 在 `Dir.left` 时把写出符号**前插**到 `right` 表头；`left` 为空时头格落回 `blankA`、
左带保持空。于是从 `⟨padQ, [], symOf z0, [2,3]⟩` 每走一步，右带**前缀**多一格 `0`、旧草稿往后挪：

| 步 | 左带 | 头 | 右带 |
|---|---|---|---|
| 0 | `[]` | `2` | `[2,3]` |
| 1 | `[]` | `4` | `[2,2,3]` |
| m | `[]` | `4` | `2^m ++ [2,3]` |

⇒ 装置在**右带前缀（紧贴头的近端）**，所以卡面的 `take` 是对的（不需要 `suffix`）。
`m = W n` 步后 `right.take (W n) = scratchW (W n) 0`，旧草稿 `[2,3]` 仍在后面。

## 代价

- 时间：入口 `12 → 12 + W n`（实例 `n = 4`：`12 → 16`，一次性的 `W n` 步）。
- 空间：写零**不加新格**——`W n` 格本来就住在草稿段（`(k+1)·3W` 的草稿项）；
  入口这次只是把每层都有的那 `W n` 格**填成 0**（每层一份是既有账，入口填一次是本次动作）。
- `δ` 差异格数（实测）：`540 = 108·5` 格里只有 **6** 格变——`{padQ} × Alph`（5 格）
  加接缝第 5 步 `(q4, symOf z0)`（1 格）。

## 范围（如实登记）

只对 `x = [false]` 落地：多符号输入入口 12 步不在 `popRd z0`（`x=[false,true]` 12 步是
`st=31, L=[2], h=3, R=[4]`，入口更长，带面形状也不同）；单符号 `true` 的 carry 是 `z1`，
走不到接缝臂（`entry_eq_lap_full` 的臂只认 `z0`）；`x = []` 入口走空白分支到 `peekGo bl`。
本卡沿用 L13r 的 `x = [false]` 口径，不夸大。

## 数字

`scratchW 4 0 = [2,2,2,2]`、入口后右带 `[2,2,2,2,2,3]`、`readScratchW … 4 = some 0`；
`4 ≠ 2`（`W 4` vs 旧草稿 2 格）、`16 ≠ 12`、差异格数 `6 ≠ 5`。
-/

import PvsNP.SavitchScratchW
import PvsNP.SavitchEntrySeam
import PvsNP.SavitchSpaceEntry15

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace PvsNP
namespace SavitchScratchPad

open TM SavitchStackTM SavitchRealTM SavitchDriverBackFix SavitchScratchW SavitchEntrySeam
  SavitchBackMerge

/-! ## §1 入口起点 + 写零态 -/

/-- 入口链起点（与 `SavitchScratchInit.init15` 逐字同义）。 -/
abbrev init15 (x : List Bool) : Cfg (Fin 108) Alph := realTM15.init x

/-- 写零态：`init/z0`（状态字 `2`）。`.init` 只以 `init/bl` 起点出现，本态在入口/圈体实跑里全不出现。 -/
abbrev padQ : Fin 108 := st13 (.p11 (.p10 .init)) SG.z0

/-- 写零态的字面值。 -/
theorem padQ_val : padQ.val = 2 := rfl

/-- `W n ≥ 2`（`W n = log₂ n + 2`）——写零段至少一步，`pad_run_succ` 的分解要用。 -/
theorem W_ge_two (n : ℕ) : 2 ≤ W n := by
  unfold W
  omega

/-- `scratchW w 0` 就是 `w` 格 `symOf z0`（`wField` 的低位全 `0`）。 -/
theorem scratchW_zero (w : ℕ) : scratchW w 0 = List.replicate w (symOf SG.z0) := by
  induction w with
  | zero => rfl
  | succ w ih =>
      have h1 : scratchW (w + 1) 0 = symOf SG.z0 :: scratchW w 0 := by
        show List.map symOf (SavitchWField.wField (w + 1) 0) = _
        rw [SavitchWField.wField_succ]
        simp [scratchW, SavitchCounterAudit.bitAt]
      rw [h1, ih, List.replicate_succ]

/-- `(a^k ++ l).take k = a^k`（前缀读数只到写出的那 `k` 格）。 -/
theorem take_replicate_append (k : ℕ) (a : Alph) (l : List Alph) :
    (List.replicate k a ++ l).take k = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-! ## §2 新机 `realTM15v`：接缝落点改 `padQ`，`padQ` 上 5 臂自环 -/

/-- `δ`：`padQ`（任意符号）→ 写 `0`、左移；否则接缝第 5 步改落 `padQ`；其余照 `delta15t`。 -/
def delta15v (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  if _h : q = padQ then (padQ, symOf SG.z0, Dir.left)
  else if _h : q = q4 ∧ g = symOf SG.z0 then (padQ, symOf SG.z0, Dir.left)
  else delta15t q g

/-- 写零真机：状态/字母表/初末态不动，只换 `δ`（逐字段写，便于 `.δ` 归约）。 -/
def realTM15v : TM (Fin 108) Alph where
  start := realTM15.start
  accept := realTM15.accept
  reject := realTM15.reject
  blank := realTM15.blank
  inp := realTM15.inp
  δ := delta15v

/-! ## §3 验收 1：旧边不变 + 差异格数 -/

/-- **旧边不变**：除 `padQ` 与接缝第 5 步 `(q4, symOf z0)` 外，`delta15v = delta15t`。 -/
theorem delta15v_elsewhere (q : Fin 108) (g : Alph) (hq : q ≠ padQ)
    (h5 : ¬ (q = q4 ∧ g = symOf SG.z0)) :
    delta15v q g = delta15t q g := by
  unfold delta15v
  rw [dite_eq_right hq, dite_eq_right h5]

/-- `padQ` 上的 `δ` 值（任意 `g`）：写 `0`、左移、自环。 -/
theorem delta15v_padQ (g : Alph) :
    delta15v padQ g = (padQ, symOf SG.z0, Dir.left) := by
  unfold delta15v
  rw [dite_eq_left rfl]

/-- **差异格数（实测）**：`108·5 = 540` 格 `δ` 表里只有 `6` 格变。 -/
theorem delta15v_diff_card :
    (Finset.univ.filter
      (fun p : Fin 108 × Alph => delta15v p.1 p.2 ≠ delta15t p.1 p.2)).card = 6 := by
  decide

/-- `6 ≠ 5`（差异 6 格，不是 5 格——`{padQ}×Alph` 只算 5 格时漏掉接缝那 1 格）。 -/
theorem six_ne_five : (6 : ℕ) ≠ 5 := by decide

/-! ## §4 写零段的步进 -/

/-- `padQ` 一步：空左带、任意头/右带 ⇒ 头回 `blankA`、右带前插一格 `0`。 -/
theorem padQ_step (g : Alph) (r : List Alph) :
    realTM15v.step (⟨padQ, [], g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨padQ, [], blankA, symOf SG.z0 :: r⟩ := by
  have hlt : ¬ realTM15v.halted (⟨padQ, [], g, r⟩ : Cfg (Fin 108) Alph) := by
    intro hh
    rcases hh with hh | hh
    · exact absurd (st13_inj (show padQ = st13 (.p11 (.p10 .halt)) .z1 from hh)).1 (by decide)
    · exact absurd (st13_inj (show padQ = st13 (.p11 (.p10 .halt)) .z0 from hh)).1 (by decide)
  simp only [TM.step, hlt, ite_false]
  show realTM15v.move (delta15v padQ g).1 [] (delta15v padQ g).2.1 r (delta15v padQ g).2.2
      = ⟨padQ, [], blankA, symOf SG.z0 :: r⟩
  rw [delta15v_padQ]
  simp [TM.move, realTM15v, realTM15]

/-- 粘接：`a^m ++ (a :: R) = a^(m+1) ++ R`。 -/
theorem append_rep_cons (m : ℕ) (R : List Alph) :
    List.replicate m (symOf SG.z0) ++ symOf SG.z0 :: R
      = List.replicate (m + 1) (symOf SG.z0) ++ R := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

/-- `m` 步写零（头从 `blankA` 起）：`right = replicate m 0 ++ R`。 -/
theorem pad_run_blank (m : ℕ) (R : List Alph) :
    realTM15v.run m ⟨padQ, [], blankA, R⟩
      = ⟨padQ, [], blankA, List.replicate m (symOf SG.z0) ++ R⟩ := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
      show realTM15v.run m (realTM15v.step ⟨padQ, [], blankA, R⟩) = _
      rw [padQ_step, ih (symOf SG.z0 :: R)]
      exact congrArg _ (append_rep_cons m R)

/-- 第一格另算：`padQ` 的头格被写成 `0` 并前插，之后就落到 `pad_run_blank` 的口径。 -/
theorem pad_run_succ (m : ℕ) (g : Alph) (R : List Alph) :
    realTM15v.run (m + 1) ⟨padQ, [], g, R⟩
      = ⟨padQ, [], blankA, List.replicate (m + 1) (symOf SG.z0) ++ R⟩ := by
  show realTM15v.run m (realTM15v.step ⟨padQ, [], g, R⟩) = _
  rw [padQ_step, pad_run_blank]
  exact congrArg _ (append_rep_cons m R)

/-! ## §5 验收 2、3：入口步数后右带前缀 = `W n` 个 0 -/

/-- 入口 12 步：与 `realTM15t` 同一带面，状态落写零态 `padQ`（`decide`）。 -/
theorem entry12_v :
    realTM15v.run 12 (init15 [false])
      = (⟨padQ, [], symOf SG.z0, [symOf SG.z0, symOf SG.z1]⟩
          : Cfg (Fin 108) Alph) := by
  decide

/-- 「写零」到 12 步入口的复合：`12 + W n` 步后右带 = `W n` 个 `0` ++ 旧草稿。 -/
theorem entry_pad_right (n : ℕ) :
    (realTM15v.run (12 + W n) (init15 [false])).right
      = scratchW (W n) 0 ++ [symOf SG.z0, symOf SG.z1] := by
  obtain ⟨m, hm⟩ : ∃ m, W n = m + 1 := ⟨W n - 1, by have := W_ge_two n; omega⟩
  rw [hm, TM.run_add realTM15v 12 (m + 1) (init15 [false]), entry12_v,
    pad_run_succ m (symOf SG.z0) [symOf SG.z0, symOf SG.z1], scratchW_zero]

/-- **验收 2（不变量）**：入口跑完，右带前 `W n` 格恰是 `scratchW (W n) 0`（前缀）。 -/
theorem entry_scratch_pad (x : List Bool) (hx : x = [false]) (n : ℕ) :
    (realTM15v.run (12 + W n) (init15 x)).right.take (W n) = scratchW (W n) 0 := by
  subst hx
  rw [entry_pad_right, scratchW_zero]
  exact take_replicate_append (W n) (symOf SG.z0) [symOf SG.z0, symOf SG.z1]

/-- **验收 3（读回）**：入口后从右带草稿读回 `some 0`（不再是 L13r 的 `none`）。 -/
theorem entry_read_zero (x : List Bool) (hx : x = [false]) (n : ℕ) :
    readScratchW (realTM15v.run (12 + W n) (init15 x)).right (W n) = some 0 := by
  subst hx
  rw [entry_pad_right]
  exact readScratchW_read [symOf SG.z0, symOf SG.z1] (W n) 0 (Nat.two_pow_pos (W n))

/-! ## §6 数字（`#eval` + 定理） -/

#eval scratchW 4 0
#eval (realTM15v.run 16 (init15 [false])).right
#eval readScratchW ((realTM15v.run 16 (init15 [false])).right) 4
#eval W 4
#eval ((realTM15v.run 12 (init15 [false])).right)
#eval padQ.val

theorem W_four : W 4 = 4 := by decide

/-- **`4 ≠ 2`**（`W 4 = 4` 格零 vs 旧草稿 `[2,3]` 那 2 格）。 -/
theorem four_ne_two : (4 : ℕ) ≠ 2 := by decide

/-- 入口步数 `12 + W 4 = 16 ≠ 12`（多出的就是写零的 `W n` 步）。 -/
theorem steps_16_ne_12 : (12 + W 4) ≠ 12 := by
  rw [W_four]
  decide

/-- 实例读数：`W 4 = 4` 格零、旧草稿 2 格，`4 ≠ 2` 再写一遍（长度口径）。 -/
theorem pad_len_vs_old :
    (List.replicate (W 4) (symOf SG.z0)).length = 4 ∧
    ([symOf SG.z0, symOf SG.z1] : List Alph).length = 2 ∧ (4 : ℕ) ≠ 2 := by
  rw [W_four]
  exact ⟨rfl, rfl, by decide⟩

/-! ## §7 公理表 -/

#print axioms padQ_val
#print axioms delta15v_elsewhere
#print axioms delta15v_padQ
#print axioms delta15v_diff_card
#print axioms six_ne_five
#print axioms padQ_step
#print axioms pad_run_blank
#print axioms pad_run_succ
#print axioms entry12_v
#print axioms entry_pad_right
#print axioms entry_scratch_pad
#print axioms entry_read_zero
#print axioms W_four
#print axioms four_ne_two
#print axioms steps_16_ne_12
#print axioms pad_len_vs_old

end SavitchScratchPad
end PvsNP
