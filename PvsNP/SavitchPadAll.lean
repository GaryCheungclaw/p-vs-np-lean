/-
# L13v · 写零段推广：三条入口臂（`false` / `true` / 空输入）都汇到 `padQ` 铺 `W n` 个 `0`

本文件**只新建**，不改任何已有文件（`realTM15v` 原封不动）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 入口三条臂在哪、能不能共用一段

L13t 的写零段只对 `x = [false]` 落地：入口第 7 步停 `popTst z0`，接缝 5 步落到 `padQ`
再写零。实测另两条入口臂（`#eval` 轨迹，见 §4）：

| 输入 | 入口落到 | 步数 | 左带 | 头 |
|---|---|---|---|---|
| `[false]` | `popTst z0`（66）→ 接缝 → `padQ` | 12 | `[]` | `z0` |
| `[true]`  | `popTst z1`（67） | 7 | `[]` | `z1` |
| `[]`      | `popTst bl`（64） | 5 | `[]` | `blankA` |

三条臂的出口不同，但**都能直接落到同一个 `padQ`**：`padQ` 在任何实跑里都不出现
（见 L13t 的 `padQ_val` / 设计说明），所以只要在 `popTst z1`、`popTst bl` 上加两条
`δ` 臂指向 `padQ`，就**共用同一段写零**（`padQ` 自环写 `0` 左移），比分三段省两个状态、
两段自环。本卡就是汇合方案。

## 多符号输入（如实）

`x = [false,true]` **不进** `popTst z0` 接缝臂：它走 `popTst z1`（第 9 步，头 `z1`、
左带 `[z0]`），与单符号 `true` 同一条臂。因此它也被同一段 `padT`→`padQ` 覆盖；
差别只在出口左带非空（`[z0]`），要多花 1 步把左带那一格排掉，入口步数是 `9 + W n`
而非 `7 + W n`。本卡把这条也证了（`pad_multi`），不假装它走 `false` 那条路。

## 代价

- `δ` 差异（实测）：`108·5 = 540` 格里只有 **2** 格变——`(popTst z1, z1)` 与
  `(popTst bl, blankA)`，都改写成 `(padQ, 0, left)`。`delta15v` 的 `padQ` 自环、
  接缝 5 臂全部原样。
- 时间：入口 `12 + W n`（false）／`7 + W n`（true）／`5 + W n`（空）／`9 + W n`（多符号）。
  实例 `n = 4`：`16 / 11 / 9 / 13`。
- 空间：写零不加新格（`W n` 格本就住草稿段，入口只是填 `0`）。

## 数字

`scratchW 4 0 = [2,2,2,2]`；`16 ≠ 12`（写零确实多走 `W n` 步）、`0 ≠ 1`；
差异格数 `2 ≠ 0`。
-/

import PvsNP.SavitchScratchPad
import PvsNP.SavitchEntrySeam
import PvsNP.SavitchScratchW

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace PvsNP
namespace SavitchPadAll

open TM SavitchStackTM SavitchRealTM SavitchDriverBackFix SavitchScratchW SavitchEntrySeam
  SavitchBackMerge SavitchScratchPad

/-! ## §1 三条臂的出口态 + 汇合 `δ` + 新机 `realTM15w` -/

/-- `true` 臂出口：`popTst z1`（状态字 `67`）。 -/
abbrev popTstZ1 : Fin 108 := st13 (.p11 (.p10 .popTst)) SG.z1

/-- 空输入臂出口：`popTst bl`（状态字 `64`）。 -/
abbrev popTstBl : Fin 108 := st13 (.p11 (.p10 .popTst)) SG.bl

theorem popTstZ1_val : popTstZ1.val = 67 := rfl
theorem popTstBl_val : popTstBl.val = 64 := rfl

/-- `δ`：`(popTst z1, z1)`、`(popTst bl, blankA)` 两条臂改落 `padQ` 写零；其余照 `delta15v`。
    `padQ` 自环（L13t 已有）与接缝 5 臂由 `delta15v` 隔在后面，原样不动。 -/
def delta15w (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  if _h : q = popTstZ1 ∧ g = symOf SG.z1 then (padQ, symOf SG.z0, Dir.left)
  else if _h : q = popTstBl ∧ g = blankA then (padQ, symOf SG.z0, Dir.left)
  else delta15v q g

/-- 写零真机：状态/字母表/初末态不动，只换 `δ`（逐字段写）。 -/
def realTM15w : TM (Fin 108) Alph where
  start := realTM15.start
  accept := realTM15.accept
  reject := realTM15.reject
  blank := realTM15.blank
  inp := realTM15.inp
  δ := delta15w

/-! ## §2 验收 1：旧边不变 + 差异格数 -/

/-- **旧边不变**：除两条新臂外，`delta15w = delta15v`。 -/
theorem delta15w_elsewhere (q : Fin 108) (g : Alph)
    (h1 : ¬ (q = popTstZ1 ∧ g = symOf SG.z1))
    (h2 : ¬ (q = popTstBl ∧ g = blankA)) :
    delta15w q g = delta15v q g := by
  unfold delta15w
  rw [dite_eq_right h1, dite_eq_right h2]

/-- 两条新臂的值（逐条）。 -/
theorem delta15w_arm_true :
    delta15w popTstZ1 (symOf SG.z1) = (padQ, symOf SG.z0, Dir.left) := by
  unfold delta15w
  rw [dite_eq_left (by decide)]

theorem delta15w_arm_empty :
    delta15w popTstBl blankA = (padQ, symOf SG.z0, Dir.left) := by
  unfold delta15w
  rw [dite_eq_right (by decide : ¬ (popTstBl = popTstZ1 ∧ blankA = symOf SG.z1)),
    dite_eq_left (by decide)]

/-- **差异格数（实测）**：`540` 格里只有 `2` 格变。 -/
theorem delta15w_diff_card :
    (Finset.univ.filter
      (fun p : Fin 108 × Alph => delta15w p.1 p.2 ≠ delta15v p.1 p.2)).card = 2 := by
  decide

/-! ## §3 共用的写零段（`padQ` 自环） -/

/-- `padQ` 一步：空左带、任意头/右带 ⇒ 头回 `blankA`、右带前插一格 `0`。 -/
theorem padQ_step_w (g : Alph) (r : List Alph) :
    realTM15w.step (⟨padQ, [], g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨padQ, [], blankA, symOf SG.z0 :: r⟩ := by
  have hlt : ¬ realTM15w.halted (⟨padQ, [], g, r⟩ : Cfg (Fin 108) Alph) := by
    intro hh
    rcases hh with hh | hh
    · exact absurd (st13_inj (show padQ = st13 (.p11 (.p10 .halt)) .z1 from hh)).1 (by decide)
    · exact absurd (st13_inj (show padQ = st13 (.p11 (.p10 .halt)) .z0 from hh)).1 (by decide)
  simp only [TM.step, hlt, ite_false]
  show realTM15w.move (delta15w padQ g).1 [] (delta15w padQ g).2.1 r (delta15w padQ g).2.2
      = ⟨padQ, [], blankA, symOf SG.z0 :: r⟩
  rw [delta15w_elsewhere padQ g
    (by intro h; exact absurd h.1 (by decide))
    (by intro h; exact absurd h.1 (by decide))]
  rw [show delta15v padQ g = (padQ, symOf SG.z0, Dir.left) from delta15v_padQ g]
  simp [TM.move, realTM15w, realTM15]

/-- `m` 步写零（头从 `blankA` 起）：`right = replicate m 0 ++ R`。 -/
theorem pad_run_blank_w (m : ℕ) (R : List Alph) :
    realTM15w.run m ⟨padQ, [], blankA, R⟩
      = ⟨padQ, [], blankA, List.replicate m (symOf SG.z0) ++ R⟩ := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
      show realTM15w.run m (realTM15w.step ⟨padQ, [], blankA, R⟩) = _
      rw [padQ_step_w, ih (symOf SG.z0 :: R)]
      exact congrArg _ (append_rep_cons m R)

/-- 头格非空白时的第一格另算：`padQ` 先把头格写成 `0`。 -/
theorem pad_run_succ_w (m : ℕ) (g : Alph) (R : List Alph) :
    realTM15w.run (m + 1) ⟨padQ, [], g, R⟩
      = ⟨padQ, [], blankA, List.replicate (m + 1) (symOf SG.z0) ++ R⟩ := by
  show realTM15w.run m (realTM15w.step ⟨padQ, [], g, R⟩) = _
  rw [padQ_step_w, pad_run_blank_w]
  exact congrArg _ (append_rep_cons m R)

/-! ## §4 验收 2、3、4：三臂各铺 `W n` 个 0（+ 多符号如实补） -/

/-- `[false]` 入口 12 步 = L13t 的同一落点（`decide`）。 -/
theorem entry12_false :
    realTM15w.run 12 (init15 [false])
      = (⟨padQ, [], symOf SG.z0, [symOf SG.z0, symOf SG.z1]⟩
          : Cfg (Fin 108) Alph) := by
  decide

/-- `[true]` 入口 7 步：落 `popTst z1`（`decide`）。 -/
theorem entry7_true :
    realTM15w.run 7 (init15 [true])
      = (⟨popTstZ1, [], symOf SG.z1, [blankA]⟩ : Cfg (Fin 108) Alph) := by
  decide

/-- `[]` 入口 5 步：落 `popTst bl`（`decide`）。 -/
theorem entry5_empty :
    realTM15w.run 5 (init15 ([] : List Bool))
      = (⟨popTstBl, [], blankA, [blankA]⟩ : Cfg (Fin 108) Alph) := by
  decide

/-- `[false,true]` 入口 9 步：落 `popTst z1`，左带已有一格（`decide`）。 -/
theorem entry9_multi :
    realTM15w.run 9 (init15 [false, true])
      = (⟨popTstZ1, [symOf SG.z0], symOf SG.z1, [blankA]⟩
          : Cfg (Fin 108) Alph) := by
  decide

/-- `popTst z1` 一步：写 `0` 左移，落 `padQ`（左带尾前移一格）。 -/
theorem pop67_step (l : List Alph) (r : List Alph) :
    realTM15w.step (⟨popTstZ1, l, symOf SG.z1, r⟩ : Cfg (Fin 108) Alph)
      = ⟨padQ, l.tail, l.headD blankA, symOf SG.z0 :: r⟩ := by
  have hlt : ¬ realTM15w.halted (⟨popTstZ1, l, symOf SG.z1, r⟩ : Cfg (Fin 108) Alph) := by
    intro hh
    rcases hh with hh | hh
    · exact absurd (st13_inj (show popTstZ1 = st13 (.p11 (.p10 .halt)) .z1 from hh)).1 (by decide)
    · exact absurd (st13_inj (show popTstZ1 = st13 (.p11 (.p10 .halt)) .z0 from hh)).1 (by decide)
  simp only [TM.step, hlt, ite_false]
  show realTM15w.move (delta15w popTstZ1 (symOf SG.z1)).1 l
      (delta15w popTstZ1 (symOf SG.z1)).2.1 r (delta15w popTstZ1 (symOf SG.z1)).2.2 = _
  rw [delta15w_arm_true]
  cases l with
  | nil => rfl
  | cons a t => rfl

/-- `popTst bl` 一步：写 `0` 左移，落 `padQ`。 -/
theorem pop64_step (l : List Alph) (r : List Alph) :
    realTM15w.step (⟨popTstBl, l, blankA, r⟩ : Cfg (Fin 108) Alph)
      = ⟨padQ, l.tail, l.headD blankA, symOf SG.z0 :: r⟩ := by
  have hlt : ¬ realTM15w.halted (⟨popTstBl, l, blankA, r⟩ : Cfg (Fin 108) Alph) := by
    intro hh
    rcases hh with hh | hh
    · exact absurd (st13_inj (show popTstBl = st13 (.p11 (.p10 .halt)) .z1 from hh)).1 (by decide)
    · exact absurd (st13_inj (show popTstBl = st13 (.p11 (.p10 .halt)) .z0 from hh)).1 (by decide)
  simp only [TM.step, hlt, ite_false]
  show realTM15w.move (delta15w popTstBl blankA).1 l
      (delta15w popTstBl blankA).2.1 r (delta15w popTstBl blankA).2.2 = _
  rw [delta15w_arm_empty]
  cases l with
  | nil => rfl
  | cons a t => rfl

/-- `popTst z1` 空左带一步（`pop67_step` 的特例）。 -/
theorem pop67_step_nil (r : List Alph) :
    realTM15w.step (⟨popTstZ1, [], symOf SG.z1, r⟩ : Cfg (Fin 108) Alph)
      = ⟨padQ, [], blankA, symOf SG.z0 :: r⟩ := by
  simpa using pop67_step [] r

/-- `popTst z1` 单格左带一步。 -/
theorem pop67_step_cons (a : Alph) (t r : List Alph) :
    realTM15w.step (⟨popTstZ1, a :: t, symOf SG.z1, r⟩ : Cfg (Fin 108) Alph)
      = ⟨padQ, t, a, symOf SG.z0 :: r⟩ := by
  simpa using pop67_step (a :: t) r

/-- `popTst bl` 空左带一步（`pop64_step` 的特例）。 -/
theorem pop64_step_nil (r : List Alph) :
    realTM15w.step (⟨popTstBl, [], blankA, r⟩ : Cfg (Fin 108) Alph)
      = ⟨padQ, [], blankA, symOf SG.z0 :: r⟩ := by
  simpa using pop64_step [] r

/-- 从 `popTst z1`（左带空）起，`1 + k` 步后右带 = `replicate (k+1) 0 ++ [blankA]`。 -/
theorem pad_after_pop67 (k : ℕ) :
    realTM15w.run (1 + k) ⟨popTstZ1, [], symOf SG.z1, [blankA]⟩
      = ⟨padQ, [], blankA,
          List.replicate (k + 1) (symOf SG.z0) ++ [blankA]⟩ := by
  rw [TM.run_add realTM15w 1 k]
  show realTM15w.run k (realTM15w.step ⟨popTstZ1, [], symOf SG.z1, [blankA]⟩) = _
  rw [pop67_step_nil, pad_run_blank_w k [symOf SG.z0, blankA], append_rep_cons k [blankA]]

/-- 从 `popTst bZ`（左带空）起，`1 + k` 步同理。 -/
theorem pad_after_pop64 (k : ℕ) :
    realTM15w.run (1 + k) ⟨popTstBl, [], blankA, [blankA]⟩
      = ⟨padQ, [], blankA,
          List.replicate (k + 1) (symOf SG.z0) ++ [blankA]⟩ := by
  rw [TM.run_add realTM15w 1 k]
  show realTM15w.run k (realTM15w.step ⟨popTstBl, [], blankA, [blankA]⟩) = _
  rw [pop64_step_nil, pad_run_blank_w k [symOf SG.z0, blankA], append_rep_cons k [blankA]]

/-- 多符号：从 `popTst z1`（左带一格）起，`2 + k` 步后右带 = `replicate (k+2) 0 ++ [blankA]`。 -/
theorem pad_after_pop67_left1 (k : ℕ) :
    realTM15w.run (2 + k) ⟨popTstZ1, [symOf SG.z0], symOf SG.z1, [blankA]⟩
      = ⟨padQ, [], blankA,
          List.replicate (k + 2) (symOf SG.z0) ++ [blankA]⟩ := by
  rw [show 2 + k = 1 + (k + 1) by omega, TM.run_add realTM15w 1 (k + 1)]
  show realTM15w.run (k + 1)
      (realTM15w.step ⟨popTstZ1, [symOf SG.z0], symOf SG.z1, [blankA]⟩) = _
  rw [pop67_step_cons (symOf SG.z0) [] [blankA]]
  rw [pad_run_succ_w k (symOf SG.z0) [symOf SG.z0, blankA],
    append_rep_cons (k + 1) [blankA]]

/-- **验收 2（`false`）**：入口 `12 + W n` 步后右带前缀 = `W n` 个 `0`。 -/
theorem false_pad_right (n : ℕ) :
    (realTM15w.run (12 + W n) (init15 [false])).right
      = scratchW (W n) 0 ++ [symOf SG.z0, symOf SG.z1] := by
  obtain ⟨m, hm⟩ : ∃ m, W n = m + 1 := ⟨W n - 1, by have := W_ge_two n; omega⟩
  rw [hm, TM.run_add realTM15w 12 (m + 1) (init15 [false]), entry12_false,
    pad_run_succ_w m (symOf SG.z0) [symOf SG.z0, symOf SG.z1], scratchW_zero]

/-- **验收 3（`true`）**：入口 `7 + W n` 步后右带前缀 = `W n` 个 `0`。 -/
theorem true_pad_right (n : ℕ) :
    (realTM15w.run (7 + W n) (init15 [true])).right
      = scratchW (W n) 0 ++ [blankA] := by
  obtain ⟨m, hm⟩ : ∃ m, W n = m + 1 := ⟨W n - 1, by have := W_ge_two n; omega⟩
  rw [hm, show 7 + (m + 1) = 7 + (1 + m) by omega,
    TM.run_add realTM15w 7 (1 + m) (init15 [true]), entry7_true, pad_after_pop67 m,
    scratchW_zero]

/-- **验收 4（空输入）**：入口 `5 + W n` 步后右带前缀 = `W n` 个 `0`。 -/
theorem empty_pad_right (n : ℕ) :
    (realTM15w.run (5 + W n) (init15 ([] : List Bool))).right
      = scratchW (W n) 0 ++ [blankA] := by
  obtain ⟨m, hm⟩ : ∃ m, W n = m + 1 := ⟨W n - 1, by have := W_ge_two n; omega⟩
  rw [hm, show 5 + (m + 1) = 5 + (1 + m) by omega,
    TM.run_add realTM15w 5 (1 + m) (init15 ([] : List Bool)), entry5_empty,
    pad_after_pop64 m, scratchW_zero]

/-- **验收 5（多符号，如实补）**：`[false,true]` 走 `popTst z1` 臂，`9 + W n` 步后前缀同样是 `W n` 个 `0`。 -/
theorem multi_pad_right (n : ℕ) :
    (realTM15w.run (9 + W n) (init15 [false, true])).right
      = scratchW (W n) 0 ++ [blankA] := by
  obtain ⟨m, hm⟩ : ∃ m, W n = m + 2 := ⟨W n - 2, by have := W_ge_two n; omega⟩
  rw [hm, show 9 + (m + 2) = 9 + (2 + m) by omega,
    TM.run_add realTM15w 9 (2 + m) (init15 [false, true]), entry9_multi,
    pad_after_pop67_left1 m, scratchW_zero]

/-- **`pad_false`**：三臂之 `false`——读回 `some 0`。 -/
theorem pad_false (n : ℕ) :
    readScratchW (realTM15w.run (12 + W n) (init15 [false])).right (W n) = some 0 := by
  rw [false_pad_right]
  exact readScratchW_read [symOf SG.z0, symOf SG.z1] (W n) 0 (Nat.two_pow_pos (W n))

/-- **`pad_true`**：三臂之 `true`——读回 `some 0`。 -/
theorem pad_true (n : ℕ) :
    readScratchW (realTM15w.run (7 + W n) (init15 [true])).right (W n) = some 0 := by
  rw [true_pad_right]
  exact readScratchW_read [blankA] (W n) 0 (Nat.two_pow_pos (W n))

/-- **`pad_empty`**：三臂之空输入——读回 `some 0`。 -/
theorem pad_empty (n : ℕ) :
    readScratchW (realTM15w.run (5 + W n) (init15 ([] : List Bool))).right (W n) = some 0 := by
  rw [empty_pad_right]
  exact readScratchW_read [blankA] (W n) 0 (Nat.two_pow_pos (W n))

/-- 多符号读回（如实：同一段 `padQ`，但不是 `false` 那条路）。 -/
theorem pad_multi (n : ℕ) :
    readScratchW (realTM15w.run (9 + W n) (init15 [false, true])).right (W n) = some 0 := by
  rw [multi_pad_right]
  exact readScratchW_read [blankA] (W n) 0 (Nat.two_pow_pos (W n))

/-! ## §5 数字（`#eval` + 定理） -/

#eval 12 + W 4
#eval 7 + W 4
#eval 5 + W 4
#eval 9 + W 4
#eval scratchW 4 0
#eval (realTM15w.run 16 (init15 [false])).right
#eval readScratchW ((realTM15w.run 11 (init15 [true])).right) 4
#eval readScratchW ((realTM15w.run 9 (init15 ([] : List Bool))).right) 4
#eval (Finset.univ.filter
  (fun p : Fin 108 × Alph => delta15w p.1 p.2 ≠ delta15v p.1 p.2)).card

theorem W_four : W 4 = 4 := by decide

/-- `false` 臂实例入口步数 `12 + W 4 = 16`。 -/
theorem steps_false_16 : 12 + W 4 = 16 := by rw [W_four]

/-- `true` 臂实例入口步数 `7 + W 4 = 11`。 -/
theorem steps_true_11 : 7 + W 4 = 11 := by rw [W_four]

/-- 空输入臂实例入口步数 `5 + W 4 = 9`。 -/
theorem steps_empty_9 : 5 + W 4 = 9 := by rw [W_four]

/-- **`16 ≠ 12`**（`false` 臂写零比不写零多 `W n` 步）。 -/
theorem sixteen_ne_twelve : (16 : ℕ) ≠ 12 := by decide

/-- **`0 ≠ 1`**。 -/
theorem zero_ne_one : (0 : ℕ) ≠ 1 := by decide

/-- 差异格数 `2 ≠ 0`（两条新臂确实动了格子，不是空改动）。 -/
theorem diff_two_ne_zero : (2 : ℕ) ≠ 0 := by decide

/-! ## §6 公理表 -/

#print axioms popTstZ1_val
#print axioms popTstBl_val
#print axioms delta15w_elsewhere
#print axioms delta15w_arm_true
#print axioms delta15w_arm_empty
#print axioms delta15w_diff_card
#print axioms padQ_step_w
#print axioms pad_run_blank_w
#print axioms pad_run_succ_w
#print axioms entry12_false
#print axioms entry7_true
#print axioms entry5_empty
#print axioms entry9_multi
#print axioms pop67_step
#print axioms pop64_step
#print axioms pad_after_pop67
#print axioms pad_after_pop64
#print axioms pad_after_pop67_left1
#print axioms false_pad_right
#print axioms true_pad_right
#print axioms empty_pad_right
#print axioms multi_pad_right
#print axioms pad_false
#print axioms pad_true
#print axioms pad_empty
#print axioms pad_multi
#print axioms steps_false_16
#print axioms steps_true_11
#print axioms steps_empty_9
#print axioms sixteen_ne_twelve
#print axioms zero_ne_one
#print axioms diff_two_ne_zero

end SavitchPadAll
end PvsNP
