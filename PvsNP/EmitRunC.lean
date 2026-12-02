import PvsNP.EmitRun

/-!
# L7ck · 段 C：`eFwd`（3(k+1) 步右走到项尾）+ `eFwdWrite` 预研核对

入口（`eBackWrite_run` 出口）：`left = [start]`，头在 `cellm na` 首格，右带 = 其余。

段 C① 本文件全证：
* `eFwd_run`：恰 `3(k+1)` 步 ⇒ 状态 `⟨eFwdWrite,0,0⟩`，
  `left = (start :: cellm na ++ cellm nq' ++ cellm na').reverse`，
  头 = `(cellm nd)` 首格（**过了 na' 的项尾 `sep` 一格**）。
  步数用「数步」而非「探空」：δ 在 `eFwd` 里恒写原符号 + 右移，
  只有 `cnt` 与 `sep` 的碰撞改变状态，故计 3(k+1) 正好。

段 C②（`eFwdWrite`）预研核对（δ 表手推 + 逐符号模拟，k=0..4）：
* 实际 `5k+7` 步（预研 `5k+8` 多算 1：收尾只有 mode5 一步「写 hd + 右移」即转 `eTail`）；
* 出口 `⟨eTail,0,0⟩`，带面 `start :: cellm na ++ cellm nq' ++ cellm na' ++ hd :: cellm nd`，
  头 = `(cellm nd)` 首格；且与 `nd` 的具体位无关。
本文件只证 ①；② 待后续（未在本文件形式化）。

无 sorry / admit / 新公理。
-/

namespace PvsNP
namespace EmitTM

set_option maxHeartbeats 1000000

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (cellm)

/-! ## 1. 小工具：`blk` 的格都不是 `sep` -/

theorem blkm_ne_sep (k n : ℕ) :
    ∀ g ∈ (PvsNP.TapeV3.blk k n).map some, g ≠ some V3Sym.sep := by
  intro g hg
  rw [List.mem_map] at hg
  obtain ⟨x, hx, hgx⟩ := hg
  have hg' : g = some x := hgx.symm
  rw [hg']
  obtain ⟨a, -, hba⟩ := List.mem_map.mp (show x ∈ (PvsNP.TapeV3.bits k n).map V3Sym.b from hx)
  rw [← hba]
  simp

theorem blkm_length (k n : ℕ) : ((PvsNP.TapeV3.blk k n).map some).length = k := by
  simp [PvsNP.TapeV3.blk_length]

/-- `(blk ++ D).take k = blk`。 -/
theorem take_blkm (k n : ℕ) (D : List Γ) :
    ((PvsNP.TapeV3.blk k n).map some ++ D).take k
      = (PvsNP.TapeV3.blk k n).map some := by
  have h3 := blkm_length k n
  rw [List.take_append_of_le_length (le_of_eq h3.symm)]
  simp [h3]

theorem take_blkm_nonsep (k n : ℕ) (D : List Γ) :
    ∀ g ∈ ((PvsNP.TapeV3.blk k n).map some ++ D).take k, g ≠ some V3Sym.sep := by
  rw [take_blkm]
  exact blkm_ne_sep k n

/-- `(blk ++ D).drop k = D`。 -/
theorem drop_blkm (k n : ℕ) (D : List Γ) :
    ((PvsNP.TapeV3.blk k n).map some ++ D).drop k = D := by
  have h3 := blkm_length k n
  rw [List.drop_append_of_le_length (le_of_eq h3.symm)]
  simp [h3]

/-! ## 2. 纯右走 `m` 步（中途不碰 `sep`） -/

theorem eFwd_walk_nonsep (k s cnt : ℕ) :
    ∀ (m : ℕ) (L : List Γ) (xs : List Γ),
      m ≤ xs.length → (∀ g ∈ xs.take m, g ≠ some V3Sym.sep) →
      (emitTM k s).run m ⟨⟨EPh.eFwd, cnt, 0⟩, L, xs.headD none, xs.tail⟩
        = ⟨⟨EPh.eFwd, cnt, 0⟩, (xs.take m).reverse ++ L,
            (xs.drop m).headD none, (xs.drop m).tail⟩ := by
  intro m
  induction m with
  | zero =>
      intro L xs _ _
      simp [TM.run]
  | succ m ih =>
      intro L xs hlen hns
      obtain ⟨x, xs', rfl⟩ : ∃ x xs', xs = x :: xs' := by
        cases xs with
        | nil => simp at hlen
        | cons x xs' => exact ⟨x, xs', rfl⟩
      have hx : x ≠ some V3Sym.sep := hns x (by simp)
      have hstep : (emitTM k s).step
            ⟨⟨EPh.eFwd, cnt, 0⟩, L, (x :: xs').headD none, (x :: xs').tail⟩
          = ⟨⟨EPh.eFwd, cnt, 0⟩, x :: L, xs'.headD none, xs'.tail⟩ := by
        rw [List.headD_cons, List.tail_cons]
        cases xs' with
        | nil => simp [TM.step, TM.halted, emitTM, emitδ, hx, TM.move]
        | cons b r' => simp [TM.step, TM.halted, emitTM, emitδ, hx, TM.move]
      rw [show (emitTM k s).run (m + 1)
            ⟨⟨EPh.eFwd, cnt, 0⟩, L, (x :: xs').headD none, (x :: xs').tail⟩
          = (emitTM k s).run m ((emitTM k s).step
              ⟨⟨EPh.eFwd, cnt, 0⟩, L, (x :: xs').headD none, (x :: xs').tail⟩) from rfl,
        hstep,
        ih (x :: L) xs' (by simpa using hlen)
          (by intro g hg; exact hns g (List.mem_cons_of_mem x hg))]
      simp [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc]

/-! ## 3. 撞 `sep` 的单步 -/

/-- `eFwd` 撞 `sep` 且 `cnt ≠ 2`：`cnt + 1`，右移（`sep` 写回、进左带）。 -/
theorem eFwd_step_sep (k s cnt : ℕ) (h : cnt ≠ 2) (L : List Γ) (R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eFwd, cnt, 0⟩, L, some V3Sym.sep, R⟩
      = ⟨⟨EPh.eFwd, cnt + 1, 0⟩, some V3Sym.sep :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [TM.step, TM.halted, emitTM, emitδ, h, TM.move]
  | cons b r' => simp [TM.step, TM.halted, emitTM, emitδ, h, TM.move]

/-- `eFwd` 在 `cnt = 2` 撞 `sep`：项尾，右移一格进 `eFwdWrite`。 -/
theorem eFwd_step_stop (k s : ℕ) (L R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eFwd, 2, 0⟩, L, some V3Sym.sep, R⟩
      = ⟨⟨EPh.eFwdWrite, 0, 0⟩, some V3Sym.sep :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [TM.step, TM.halted, emitTM, emitδ, TM.move]
  | cons b r' => simp [TM.step, TM.halted, emitTM, emitδ, TM.move]

/-! ## 4. 三段（块 k 格 + 项尾 `sep` → 下一块）的中间段 -/

/-- 中段 1：`na'` 块 + 项尾 `sep` + `cellm nd`。 -/
def midA (k na' nd : ℕ) : List Γ :=
  (PvsNP.TapeV3.blk k na').map some ++ (some V3Sym.sep :: cellm k nd)

/-- 中段 2：`nq'` 块 + `sep` + `midA`。 -/
def midB (k nq' na' nd : ℕ) : List Γ :=
  (PvsNP.TapeV3.blk k nq').map some ++ (some V3Sym.sep :: midA k na' nd)

/-- 三段分解：`C = blk na ++ sep · midB`。 -/
theorem eFwd_decomp (k na nq' na' nd : ℕ) :
    cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd
      = (PvsNP.TapeV3.blk k na).map some ++ (some V3Sym.sep :: midB k nq' na' nd) := by
  simp [midA, midB, cellm_eq_blk', List.append_assoc]

/-- 终态左带形状 = `(start :: 三段).reverse`。 -/
theorem eFwd_left_shape (k na nq' na' : ℕ) :
    some V3Sym.sep :: (((PvsNP.TapeV3.blk k na').map some).reverse
        ++ (some V3Sym.sep :: (((PvsNP.TapeV3.blk k nq').map some).reverse
          ++ (some V3Sym.sep :: (((PvsNP.TapeV3.blk k na).map some).reverse
            ++ [some V3Sym.start])))))
      = (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na').reverse := by
  simp [cellm_eq_blk', List.reverse_append, List.append_assoc, List.reverse_cons]

/-! ## 5. 段 C① 主定理 -/

theorem eFwd_go (k s na nq' na' nd : ℕ) :
    (emitTM k s).run (3 * (k + 1))
        ⟨⟨EPh.eFwd, 0, 0⟩, [some V3Sym.start],
          (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).headD none,
          (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).tail⟩
      = ⟨⟨EPh.eFwdWrite, 0, 0⟩,
          (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na').reverse,
          (cellm k nd).headD none, (cellm k nd).tail⟩ := by
  -- 第一段：k 步过 `blk na`
  have h1 : (emitTM k s).run (k + 1)
        ⟨⟨EPh.eFwd, 0, 0⟩, [some V3Sym.start],
          (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).headD none,
          (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd).tail⟩
      = ⟨⟨EPh.eFwd, 1, 0⟩,
          some V3Sym.sep :: (((PvsNP.TapeV3.blk k na).map some).reverse
            ++ [some V3Sym.start]),
          (midB k nq' na' nd).headD none, (midB k nq' na' nd).tail⟩ := by
    rw [eFwd_decomp k na nq' na' nd, TM.run_add]
    rw [eFwd_walk_nonsep k s 0 k [some V3Sym.start]
      ((PvsNP.TapeV3.blk k na).map some ++ (some V3Sym.sep :: midB k nq' na' nd))
      (by simp [List.length_append, PvsNP.TapeV3.blk_length])
      (take_blkm_nonsep k na (some V3Sym.sep :: midB k nq' na' nd))]
    rw [take_blkm, drop_blkm, List.headD_cons, List.tail_cons]
    rw [show (emitTM k s).run 1 _ = (emitTM k s).step _ from rfl]
    exact eFwd_step_sep k s 0 (by decide) _ (midB k nq' na' nd)
  -- 第二段：k 步过 `blk nq'`
  have h2 : (emitTM k s).run (k + 1)
        ⟨⟨EPh.eFwd, 1, 0⟩,
          some V3Sym.sep :: (((PvsNP.TapeV3.blk k na).map some).reverse
            ++ [some V3Sym.start]),
          (midB k nq' na' nd).headD none, (midB k nq' na' nd).tail⟩
      = ⟨⟨EPh.eFwd, 2, 0⟩,
          some V3Sym.sep :: (((PvsNP.TapeV3.blk k nq').map some).reverse
            ++ (some V3Sym.sep :: (((PvsNP.TapeV3.blk k na).map some).reverse
              ++ [some V3Sym.start]))),
          (midA k na' nd).headD none, (midA k na' nd).tail⟩ := by
    rw [midB, TM.run_add]
    rw [eFwd_walk_nonsep k s 1 k
      (some V3Sym.sep :: (((PvsNP.TapeV3.blk k na).map some).reverse
        ++ [some V3Sym.start]))
      ((PvsNP.TapeV3.blk k nq').map some ++ (some V3Sym.sep :: midA k na' nd))
      (by simp [List.length_append, PvsNP.TapeV3.blk_length])
      (take_blkm_nonsep k nq' (some V3Sym.sep :: midA k na' nd))]
    rw [take_blkm, drop_blkm, List.headD_cons, List.tail_cons]
    rw [show (emitTM k s).run 1 _ = (emitTM k s).step _ from rfl]
    exact eFwd_step_sep k s 1 (by decide) _ (midA k na' nd)
  -- 第三段：k 步过 `blk na'`，最后一步撞项尾 `sep` 进 `eFwdWrite`
  have h3 : (emitTM k s).run (k + 1)
        ⟨⟨EPh.eFwd, 2, 0⟩,
          some V3Sym.sep :: (((PvsNP.TapeV3.blk k nq').map some).reverse
            ++ (some V3Sym.sep :: (((PvsNP.TapeV3.blk k na).map some).reverse
              ++ [some V3Sym.start]))),
          (midA k na' nd).headD none, (midA k na' nd).tail⟩
      = ⟨⟨EPh.eFwdWrite, 0, 0⟩,
          some V3Sym.sep :: (((PvsNP.TapeV3.blk k na').map some).reverse
            ++ (some V3Sym.sep :: (((PvsNP.TapeV3.blk k nq').map some).reverse
              ++ (some V3Sym.sep :: (((PvsNP.TapeV3.blk k na).map some).reverse
                ++ [some V3Sym.start]))))),
          (cellm k nd).headD none, (cellm k nd).tail⟩ := by
    rw [midA, TM.run_add]
    rw [eFwd_walk_nonsep k s 2 k
      (some V3Sym.sep :: (((PvsNP.TapeV3.blk k nq').map some).reverse
        ++ (some V3Sym.sep :: (((PvsNP.TapeV3.blk k na).map some).reverse
          ++ [some V3Sym.start]))))
      ((PvsNP.TapeV3.blk k na').map some ++ (some V3Sym.sep :: cellm k nd))
      (by simp [List.length_append, PvsNP.TapeV3.blk_length])
      (take_blkm_nonsep k na' (some V3Sym.sep :: cellm k nd))]
    rw [take_blkm, drop_blkm, List.headD_cons, List.tail_cons]
    rw [show (emitTM k s).run 1 _ = (emitTM k s).step _ from rfl]
    exact eFwd_step_stop k s _ (cellm k nd)
  rw [show 3 * (k + 1) = (k + 1) + ((k + 1) + (k + 1)) from by omega]
  rw [TM.run_add, TM.run_add, h1, h2, h3]
  rw [eFwd_left_shape]

/-- **段 C①**：`eFwd` 恰 `3(k+1)` 步到底（`left` 三段反序 + `start`；头过 `na'` 项尾一格）。 -/
theorem eFwd_run (k s na nq' na' nd : ℕ) :
    (emitTM k s).run (3 * (k + 1) + 1 + 3 * (k + 1)) (entryCfg k na nq' na' nd)
      = ⟨⟨EPh.eFwdWrite, 0, 0⟩,
          (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na').reverse,
          (cellm k nd).headD none, (cellm k nd).tail⟩ := by
  rw [TM.run_add, eBackWrite_run, eFwd_go]

#print axioms blkm_ne_sep
#print axioms eFwd_walk_nonsep
#print axioms eFwd_step_sep
#print axioms eFwd_step_stop
#print axioms eFwd_go
#print axioms eFwd_run

end EmitTM
end PvsNP
