import PvsNP.UniversalStep6

/-!
# L88 · `step6` 缺口 (b) 参数化填充段 + (c) 摆头/回锚段

上游（L83 `PvsNP/UniversalEngineLift.lean`，L68 `PvsNP/UniversalStep6.lean`）已给：

* `deltaEngine6_run`（Cfg 级）：跑 `7w+3` 步，终点 **头停在表项之后的空白上**，
  0 步/`7w+3` 步的带子逐字确定。
* `shiftLeft6_gen`（tapeOf 级）：「`mkA` 夹住的块」左移一格，**尾格填 `sym0`**（写死）。

本文件补两件事（都不改任何已存在 `.lean`）：

## (c) 摆头 / 回锚（**完成**）

投影 `dec6` 把锚压成空白（L83），所以引擎的终点带子里，**原来那个左锚的位置上是空的**。
`(fillL s)` 是一台「沿左走 `|k|` 格、在落点写 `s`、停机」的机器（状态用 ℕ 计数器）。
定理 `deltaEngine6_restore_left_anchor`：引擎终点（重贴状态标号后）再跑 `3w+2` 步，
**头正好落回左锚格、并把 `mkA` 写回去**，其余格子一字不动。

## (b) 参数化填充段（**机器已备好，拼装还差一条 Cfg 级 shift 引理**）

`shiftLeft6_gen` 的尾填充是 `shiftTM` 的转移**写死的** `sym0`
（见 `back_run_gen` 里的 `s2`：`… = ⟨carry b, p0, mk4, sym0 :: mk4 :: rest⟩`）——
所以「只把签名里的 `sym0` 换成参数 `s`」是**假陈述**，本文件不写。
替代物：`(fillR s)`「沿右走 `|k|` 格、写 `s`」+ 精确引理 `fillR_run` / `fillR_tape`，
配合 `shiftLeft6_gen` 的落点账，任意 `s` 的填充总步数 = `3|bs|+6`（定理 `shift_fill_steps`）。
拼装时仍缺：`shiftLeft6` 的 **Cfg 级**版（现有只有 `tapeOf` 级，拿不到「头在哪」）。

判据：零 sorry / 零 admit / 零新 axiom。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivStep6BC

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivStep6

/-! ## §0 两台「沿走 + 写一格」的机器（ℕ 计数器状态）

状态语义：`q = 1` ⇒ 写并停机；`q ≥ 2` ⇒ 左/右走一步并把计数器减一；`q = 0` ⇒ 停机。
`blank` 取 `f6 none`（投影下的空白，与 `layOf6` 的填充格一致）。 -/

/-- 沿**左**走 `|k|` 格、在落点写 `s`。 -/
def fillL (s : Sym6) : TM ℕ Sym6 where
  start := 1
  accept := 0
  reject := 0
  blank := f6 (none : Option Bool)
  inp := fun _ => f6 (none : Option Bool)
  δ := fun q a => if q = 1 then (0, s, Dir.stay) else (q - 1, a, Dir.left)

/-- 沿**右**走 `|k|` 格、在落点写 `s`。 -/
def fillR (s : Sym6) : TM ℕ Sym6 where
  start := 1
  accept := 0
  reject := 0
  blank := f6 (none : Option Bool)
  inp := fun _ => f6 (none : Option Bool)
  δ := fun q a => if q = 1 then (0, s, Dir.stay) else (q - 1, a, Dir.right)

theorem fillL_step_walk (s : Sym6) {q : ℕ} (h0 : q ≠ 0) (h1 : q ≠ 1)
    (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (fillL s).step ⟨q, l, h, r⟩ = ⟨q - 1, l.tailD [], l.headD (f6 (none : Option Bool)), h :: r⟩ := by
  have hnh : ¬ (fillL s).halted ⟨q, l, h, r⟩ := by
    simp [TM.halted, fillL, h0]
  simp only [TM.step, if_neg hnh]
  simp only [fillL]
  rw [if_neg h1]
  cases l with
  | nil => simp [TM.move]
  | cons c l' => simp [TM.move, List.headD_cons, List.tailD_cons]

theorem fillL_step_write (s : Sym6) (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (fillL s).step ⟨1, l, h, r⟩ = ⟨0, l, s, r⟩ := by
  have hnh : ¬ (fillL s).halted ⟨1, l, h, r⟩ := by
    simp [TM.halted, fillL]
  simp only [TM.step, if_neg hnh]
  simp [fillL, TM.move]

theorem fillR_step_walk (s : Sym6) {q : ℕ} (h0 : q ≠ 0) (h1 : q ≠ 1)
    (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (fillR s).step ⟨q, l, h, r⟩ = ⟨q - 1, h :: l, r.headD (f6 (none : Option Bool)), r.tailD []⟩ := by
  have hnh : ¬ (fillR s).halted ⟨q, l, h, r⟩ := by
    simp [TM.halted, fillR, h0]
  simp only [TM.step, if_neg hnh]
  simp only [fillR]
  rw [if_neg h1]
  cases r with
  | nil => simp [TM.move]
  | cons c r' => simp [TM.move, List.headD_cons, List.tailD_cons]

theorem fillR_step_write (s : Sym6) (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (fillR s).step ⟨1, l, h, r⟩ = ⟨0, l, s, r⟩ := by
  have hnh : ¬ (fillR s).halted ⟨1, l, h, r⟩ := by
    simp [TM.halted, fillR]
  simp only [TM.step, if_neg hnh]
  simp [fillR, TM.move]

/-! ## §1 精确走位（Cfg 级，`k ++ x :: rest` 分解，无 `headD` 鬼影） -/

/-- 沿左走 `|k|+1` 格：`k` 之后那一格 `x` 成为头。 -/
theorem fillL_walk (s : Sym6) (k : List Sym6) (x h : Sym6) (pre' r : List Sym6) :
    (fillL s).run (k.length + 1) ⟨k.length + 2, k ++ (x :: pre'), h, r⟩
      = ⟨1, pre', x, k.reverse ++ h :: r⟩ := by
  induction k generalizing h r with
  | nil =>
    show (fillL s).step ⟨2, x :: pre', h, r⟩ = ⟨1, pre', x, h :: r⟩
    rw [fillL_step_walk s (by omega) (by omega)]
    simp
  | cons y ks ih =>
    rw [show (y :: ks).length + 1 = 1 + (ks.length + 1) from by rw [List.length_cons]; omega]
    rw [TM.run_add]
    show (fillL s).run (ks.length + 1)
        ((fillL s).step ⟨ks.length + 3, y :: (ks ++ (x :: pre')), h, r⟩) = _
    rw [fillL_step_walk s (by omega) (by omega)]
    simp only [List.tailD_cons, List.headD_cons]
    rw [show ks.length + 3 - 1 = ks.length + 2 from by omega]
    rw [ih (h := y) (r := h :: r)]
    simp [List.reverse_cons, List.append_assoc]

/-- 沿右走 `|k|+1` 格：`k` 之后那一格 `x` 成为头。 -/
theorem fillR_walk (s : Sym6) (k : List Sym6) (x h : Sym6) (l rest : List Sym6) :
    (fillR s).run (k.length + 1) ⟨k.length + 2, l, h, k ++ (x :: rest)⟩
      = ⟨1, k.reverse ++ h :: l, x, rest⟩ := by
  induction k generalizing l h with
  | nil =>
    show (fillR s).step ⟨2, l, h, x :: rest⟩ = ⟨1, h :: l, x, rest⟩
    rw [fillR_step_walk s (by omega) (by omega)]
    simp
  | cons y ks ih =>
    rw [show (y :: ks).length + 1 = 1 + (ks.length + 1) from by rw [List.length_cons]; omega]
    rw [TM.run_add]
    show (fillR s).run (ks.length + 1)
        ((fillR s).step ⟨ks.length + 3, l, h, y :: (ks ++ (x :: rest))⟩) = _
    rw [fillR_step_walk s (by omega) (by omega)]
    simp only [List.tailD_cons, List.headD_cons]
    rw [show ks.length + 3 - 1 = ks.length + 2 from by omega]
    rw [ih (l := h :: l) (h := y)]
    simp [List.reverse_cons, List.append_assoc]

/-! ## §2 全段：走 `|k|+1` 步 + 写 1 步 = `|k|+2` 步 -/

theorem fillL_run (s : Sym6) (k : List Sym6) (x h : Sym6) (pre' r : List Sym6) :
    (fillL s).run (k.length + 2) ⟨k.length + 2, k ++ (x :: pre'), h, r⟩
      = ⟨0, pre', s, k.reverse ++ h :: r⟩ := by
  rw [show k.length + 2 = (k.length + 1) + 1 from rfl, TM.run_add, fillL_walk]
  show (fillL s).step ⟨1, pre', x, k.reverse ++ h :: r⟩ = _
  rw [fillL_step_write]

theorem fillR_run (s : Sym6) (k : List Sym6) (x h : Sym6) (l rest : List Sym6) :
    (fillR s).run (k.length + 2) ⟨k.length + 2, l, h, k ++ (x :: rest)⟩
      = ⟨0, k.reverse ++ h :: l, s, rest⟩ := by
  rw [show k.length + 2 = (k.length + 1) + 1 from rfl, TM.run_add, fillR_walk]
  show (fillR s).step ⟨1, k.reverse ++ h :: l, x, rest⟩ = _
  rw [fillR_step_write]

/-- `tapeOf` 版（(c) 的落点）：头落在写入的 `s` 上，左上下文原样，右上下文 = `k.reverse ++ 旧头 :: r`。 -/
theorem fillL_tape (s : Sym6) (k : List Sym6) (x h : Sym6) (pre' r : List Sym6) :
    PvsNP.UnivFinS4.tapeOf ((fillL s).run (k.length + 2) ⟨k.length + 2, k ++ (x :: pre'), h, r⟩)
      = pre'.reverse ++ s :: (k.reverse ++ h :: r) := by
  rw [fillL_run]
  simp [PvsNP.UnivFinS4.tapeOf]

/-- `tapeOf` 版（(b) 的落点）：填充位被写成 `s`，块内其余格与左锚一字不动。 -/
theorem fillR_tape (s : Sym6) (k : List Sym6) (x h : Sym6) (l rest : List Sym6) :
    PvsNP.UnivFinS4.tapeOf ((fillR s).run (k.length + 2) ⟨k.length + 2, l, h, k ++ (x :: rest)⟩)
      = (k.reverse ++ h :: l).reverse ++ s :: rest := by
  rw [fillR_run]
  simp [PvsNP.UnivFinS4.tapeOf]

/-! ## §3 (c) 摆头 / 回锚：引擎终点 ⇒ 头落回左锚格并把 `mkA` 写回去

引擎终点（`deltaEngine6_run`）的 `left` 是 `(bits.reverse ++ pre).map f6`，
`pre` 首位就是左锚在投影下的样子（`dec6 mkA = none`）。所以只要 `pre = none :: prest`，
沿左走 `3w+1` 格就落在左锚格上；再写 `mkA` 即还原。`3w` 是 `bitsList` 的长度
（`bitsList w e = (padEnt w e).map some`，`padEnt` 三段各 `w`）。 -/

/-- 状态重贴：带子一字不动，只换状态标号（跨机器类型拼接用）。 -/
def recast {Q Q' Γ : Type} (q' : Q') (c : Cfg Q Γ) : Cfg Q' Γ := ⟨q', c.left, c.head, c.right⟩

theorem recast_tape {Q Q' Γ : Type} (q' : Q') (c : Cfg Q Γ) :
    PvsNP.UnivFinS4.tapeOf (recast (Γ := Γ) q' c) = PvsNP.UnivFinS4.tapeOf c := rfl

/-- `bitsList` 长度 = `3w`（本文件自用版本，参数 `Ent` 显式）。 -/
theorem bitsList_length {w : ℕ} (e : Ent) (he : EntFits w e) :
    (UnivDelta.bitsList w e).length = 3 * w := by
  rw [UnivDelta.bitsList, List.length_map, padEnt_length w e he]

/-- **(c) 主定理**：引擎 `7w+3` 步的终点，再跑 `3w+2` 步（左走 `3w+1` + 写 1），
头落回**左锚格**且 `mkA` 被写回；`prest`（左锚左边的全部原上下文）与 `post` 一字不动。 -/
theorem deltaEngine6_restore_left_anchor {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w)
    (prest : List (Option Bool)) (post : List (Option Bool)) :
    (fillL mkA).run (3 * w + 2)
        (recast (3 * w + 2)
          ((deltaEngine6 U w).run (7 * w + 3)
            (PvsNP.UnivFinS5b.cfgSym f6
              (⟨UnivDelta.DSt.go1 0, (none : Option Bool) :: prest, some true,
                (UnivDelta.bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail
                  ++ (none : Option Bool) :: post⟩ : Cfg (UnivDelta.DSt k) (Option Bool)))))
      = ⟨0, prest.map f6, mkA,
          (UnivDelta.bitsList w (entryOf U q a)).map f6 ++ f6 (none : Option Bool) :: post.map f6⟩ := by
  rw [deltaEngine6_run U q a d0 he he' hq ha]
  simp only [recast, PvsNP.UnivFinS5b.cfgSym, List.map_cons, List.map_append]
  have hlen : ((UnivDelta.bitsList w (entryOf U q a)).reverse.map f6).length = 3 * w := by
    rw [List.length_map, List.length_reverse, bitsList_length (entryOf U q a) he']
  rw [show 3 * w + 2
        = ((UnivDelta.bitsList w (entryOf U q a)).reverse.map f6).length + 2 from by
      rw [hlen]]
  rw [fillL_run mkA ((UnivDelta.bitsList w (entryOf U q a)).reverse.map f6)
        (f6 (none : Option Bool)) (f6 (none : Option Bool)) (prest.map f6) (post.map f6)]
  simp [List.map_reverse]

/-- **(c) tape 版**：(c) 之后的整条带子（给「落点=布局」的接口用）。 -/
theorem deltaEngine6_restore_left_anchor_tape {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w)
    (prest : List (Option Bool)) (post : List (Option Bool)) :
    PvsNP.UnivFinS4.tapeOf
        ((fillL mkA).run (3 * w + 2)
          (recast (3 * w + 2)
            ((deltaEngine6 U w).run (7 * w + 3)
              (PvsNP.UnivFinS5b.cfgSym f6
                (⟨UnivDelta.DSt.go1 0, (none : Option Bool) :: prest, some true,
                  (UnivDelta.bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail
                    ++ (none : Option Bool) :: post⟩ : Cfg (UnivDelta.DSt k) (Option Bool))))))
      = (prest.map f6).reverse ++ mkA ::
          ((UnivDelta.bitsList w (entryOf U q a)).map f6 ++ f6 (none : Option Bool) :: post.map f6) := by
  rw [deltaEngine6_restore_left_anchor U q a d0 he he' hq ha]
  simp [PvsNP.UnivFinS4.tapeOf]

/-! ## §4 (b) 参数化填充：步数账 + 与 `shiftLeft6_gen` 的接口

`shiftLeft6_gen`（`PvsNP/UniversalFinS10.lean`）的结论：`2|bs|+4` 步后
`tapeOf = p0.reverse ++ mkA :: ((bs ++ [sym0]) ++ mkA :: rest)`，填充位是 `sym0`。
若需要任意 `s`：先用 `fillR s` 在**块左锚格**起手、沿右走 `|bs|+1` 格到填充位、写 `s`，
总账 `2|bs|+4 + (|bs|+2) = 3|bs|+6`。

⚠️ 本段**没有**把这两台直接串起来，因为 `shiftLeft6_gen` 只有 `tapeOf` 级结论，
拿不到「跑完后头停在块左锚上」这个 Cfg 事实。缺口见 `NOTES_L88_BC.md` §3。 -/

/-- 总步数账：shift 段 `2|bs|+4` + 填充段 `|bs|+2` = `3|bs|+6`。 -/
theorem shift_fill_steps (n : ℕ) : 2 * (n + 1) + 2 + (n + 2) = 3 * n + 6 := by omega

/-- 填充段的接口形态（供总装方实例化：`k := bs`、`h := mkA`、`x := sym0`、`l := p0`）。 -/
theorem fillR_shift_shape (s : Sym6) (bs rest p0 : List Sym6) (fill : Sym6) :
    PvsNP.UnivFinS4.tapeOf
        ((fillR s).run (bs.length + 2) ⟨bs.length + 2, p0, mkA, bs ++ (fill :: rest)⟩)
      = (bs.reverse ++ mkA :: p0).reverse ++ s :: rest :=
  fillR_tape s bs fill mkA p0 rest

end UnivStep6BC
end PvsNP
