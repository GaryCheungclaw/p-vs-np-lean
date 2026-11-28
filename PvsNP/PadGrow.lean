import PvsNP.SetupTMRun

/-!
# E5 `padRTM`：把 `TOut` 的右边距补到 `j` 格（插垫机，右侧）

`E3`（`SetupTM.setupTM`）摊出来的带子 `TOut`，边距是「左 2 格、右 0 格」：

```
hz · ho^(q₀+1) · hz^(P−q₀) | hs | 格 格 | 头格 格…格 | hm
```

而 `sim_acc`/`sim_rej` 的入口是 `initEncR M W (P−M.start.val) j x`，即左右各 `j` 格空白。
本文件造**右侧**插垫机 `padRTM M W j`：在 `hm` 之前插入 `j` 格空白（`cellsOf W (replicate j blank)`），
读头从内墙 `hs` 出发，最终回到同一位置、左边全空。

## 输出

```
TOutPadR M W j v₀ vs
  = hz · ho^(q₀+1) · hz^(P−q₀) | hs | 格 格 | 头格 格…格 | 空白×j | hm
```

即 `TOut` 里 `cellsOf W vs ++ [hm]` 换成 `cellsOf W vs ++ cellsOf W (replicate j blank) ++ [hm]`
（`cellsBlank`）。这与 `EncTape W (P−start) start v₀ (replicate j blank) (vs ++ replicate j blank) []`
的格区逐字一致。

## 四相（每相一条规格）

1. `start`：右行到 `hm`（撞 `hm` 停，`walkHit`）；
2. `wr A`（`A = cellsBlank`）：把 `A` 写进 `hm` 及其右侧空白区，最后一步把 `hm` 写回并**停住**
   （`wr []` 只切相不写；`wrhm` 写 `hm` 且 `stay`，故不会留下尾随空白）；
3. `back`：左行到内墙 `hs`（`walkHomeL`）；
4. `lk (2k+4)`：再左行 `2k+4` 格回到最左的外墙（`writeL`），`done`。

## 步数

`padRSteps M W j v₀ vs = |TOutPre| + 2·j·W + 2·W + |cellsOf W vs| + 2k + 11`，
在 `K+3 ≤ W`、`v₀+2 ≤ W`、`∀ v ∈ vs, v+2 ≤ W` 下等于闭式
`4k + 15 + 6W + 2W|vs| + 2jW`（`padRSteps_eq`）。

零 sorry、零 admit。
-/

namespace PvsNP
namespace PadGrow

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.SetupTM
open PvsNP.ShiftTM

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {k K : ℕ}

/-! ## 1. 状态与转移表 -/

/-- 状态：`start` 右行找 `hm`；`wr A` 把 `A` 写进空白区（每步右移）；`wrhm` 写 `hm` 并停；
`back` 左行找内墙；`lk c` 计数左行 `c` 格后停；`done` 停机（`accept = reject`）。 -/
inductive StP (k : ℕ) : Type where
  | start
  | wr (pat : List ΓH)
  | wrhm
  | back
  | lk (c : ℕ)
  | done
  deriving DecidableEq

/-- `j` 格空白格（`cellP` 拼 `j` 次）。 -/
def cellsBlank (M : TM (Fin k) (Fin K)) (W j : ℕ) : List ΓH :=
  cellsOf W (List.replicate j M.blank.val)

/-- 转移表。 -/
def padRδ (M : TM (Fin k) (Fin K)) (W j : ℕ) : StP k → ΓH → StP k × ΓH × Dir
  | .start, g =>
      if g = hm then (.wr (cellsBlank M W j), g, Dir.stay) else (.start, g, Dir.right)
  | .wr [], g => (.wrhm, g, Dir.stay)
  | .wr (x :: xs), g => (.wr xs, x, Dir.right)
  | .wrhm, g => (.back, hm, Dir.stay)
  | .back, g => if g = hs then (.lk (2 * k + 4), g, Dir.stay) else (.back, g, Dir.left)
  | .lk 0, g => (.done, g, Dir.stay)
  | .lk (c + 1), g => (.lk c, g, Dir.left)
  | .done, g => (.done, g, Dir.stay)

/-- **右侧插垫机**。 -/
def padRTM (M : TM (Fin k) (Fin K)) (W j : ℕ) : TM (StP k) ΓH where
  start := .start
  accept := .done
  reject := .done
  blank := hz
  inp := inpB
  δ := padRδ M W j

theorem padRTM_accept (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    (padRTM M W j).accept = .done := rfl

theorem padRTM_reject (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    (padRTM M W j).reject = .done := rfl

theorem padRTM_blank (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    (padRTM M W j).blank = hz := rfl

/-! ## 2. 转移表逐条 -/

theorem dStartHm (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    (padRTM M W j).δ .start hm = (.wr (cellsBlank M W j), hm, Dir.stay) := by
  simp [padRTM, padRδ]

theorem dStartOther (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) (h : g ≠ hm) :
    (padRTM M W j).δ .start g = (.start, g, Dir.right) := by
  simp [padRTM, padRδ, h]

theorem dWrNil (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) :
    (padRTM M W j).δ (.wr []) g = (.wrhm, g, Dir.stay) := by
  simp [padRTM, padRδ]

theorem dWrCons (M : TM (Fin k) (Fin K)) (W j : ℕ) (x : ΓH) (xs : List ΓH) (g : ΓH) :
    (padRTM M W j).δ (.wr (x :: xs)) g = (.wr xs, x, Dir.right) := by
  simp [padRTM, padRδ]

theorem dWrhm (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) :
    (padRTM M W j).δ .wrhm g = (.back, hm, Dir.stay) := by
  simp [padRTM, padRδ]

theorem dBackWall (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    (padRTM M W j).δ .back hs = (.lk (2 * k + 4), hs, Dir.stay) := by
  simp [padRTM, padRδ]

theorem dBackOther (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) (h : g ≠ hs) :
    (padRTM M W j).δ .back g = (.back, g, Dir.left) := by
  simp [padRTM, padRδ, h]

theorem dLkZero (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) :
    (padRTM M W j).δ (.lk 0) g = (.done, g, Dir.stay) := by
  simp [padRTM, padRδ]

theorem dLkSucc (M : TM (Fin k) (Fin K)) (W j : ℕ) (c : ℕ) (g : ΓH) :
    (padRTM M W j).δ (.lk (c + 1)) g = (.lk c, g, Dir.left) := by
  simp [padRTM, padRδ]

/-! ## 3. 物理写法与单步 -/

/-- 配置的物理写法：`P` 是读头左边那串格子（左→右）。 -/
def CfP (q : StP k) (P : List ΓH) (a : ΓH) (S : List ΓH) : Cfg (StP k) ΓH :=
  ⟨q, P.reverse, a, S⟩

theorem notDone {k : ℕ} (q : StP k) (hq : q ≠ .done) : q ≠ (.done : StP k) := hq

theorem cfS (M : TM (Fin k) (Fin K)) (W j : ℕ)
    {q q' : StP k} {a a' : ΓH} {S : List ΓH}
    (hq : q ≠ (padRTM M W j).accept) (hr : q ≠ (padRTM M W j).reject)
    (h : (padRTM M W j).δ q a = (q', a', Dir.stay)) (P : List ΓH) :
    (padRTM M W j).run 1 (CfP q P a S) = CfP q' P a' S := by
  rw [show CfP q P a S = (⟨q, P.reverse, a, S⟩ : Cfg (StP k) ΓH) from rfl]
  rw [stepOf (padRTM M W j) q q' a a' Dir.stay hq hr h P.reverse S, mvStay]
  rfl

/-- 右一步（右侧走完，补空白）。物理写法。 -/
theorem cfRnil (M : TM (Fin k) (Fin K)) (W j : ℕ)
    {q q' : StP k} {a a' : ΓH}
    (hq : q ≠ (padRTM M W j).accept) (hr : q ≠ (padRTM M W j).reject)
    (h : (padRTM M W j).δ q a = (q', a', Dir.right)) (P : List ΓH) :
    (padRTM M W j).run 1 (CfP q P a []) = CfP q' (P ++ [a']) hz [] := by
  show (padRTM M W j).run 1 ⟨q, P.reverse, a, []⟩
    = (⟨q', (P ++ [a']).reverse, hz, []⟩ : Cfg (StP k) ΓH)
  rw [stepOf (padRTM M W j) q q' a a' Dir.right hq hr h P.reverse []]
  show (⟨q', a' :: P.reverse, hz, []⟩ : Cfg (StP k) ΓH)
    = ⟨q', (P ++ [a']).reverse, hz, []⟩
  simp

/-! ## 4. 输出：`TOutPre`（去掉末尾 `hm`）与 `TOutPadR` -/

/-- `TOut` 去掉末尾的 `hm`。 -/
def TOutPre (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) : List ΓH :=
  hz :: (List.replicate (M.start.val + 1) ho ++
    (List.replicate (2 * k + 1 - M.start.val) hz ++
      (hs :: (cellP M W ++ (cellP M W ++ (headcell W v₀ ++ cellsOf W vs))))))

/-- 右侧补过 `j` 格空白的 `TOut`。 -/
def TOutPadR (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) : List ΓH :=
  hz :: (List.replicate (M.start.val + 1) ho ++
    (List.replicate (2 * k + 1 - M.start.val) hz ++
      (hs :: (cellP M W ++ (cellP M W ++ (headcell W v₀ ++
        (cellsOf W vs ++ (cellsBlank M W j ++ [hm]))))))))

theorem TOut_eq_pre (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) :
    TOut M W v₀ vs = TOutPre M W v₀ vs ++ [hm] := by
  simp [TOut, TOutPre]

theorem TOutPre_eq (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) :
    TOutPre M W v₀ vs = preCell M ++
      (hs :: (cellP M W ++ (cellP M W ++ (headcell W v₀ ++ cellsOf W vs)))) := by
  simp [TOutPre, preCell_eq, List.append_assoc]

theorem TOutPadR_eq (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) :
    TOutPadR M W j v₀ vs = TOutPre M W v₀ vs ++ (cellsBlank M W j ++ [hm]) := by
  simp [TOutPadR, TOutPre, List.append_assoc]

/-! ## 5. 长度与非成员小件 -/

theorem cellsBlank_length (M : TM (Fin k) (Fin K)) (W j : ℕ) (hK : K + 3 ≤ W) :
    (cellsBlank M W j).length = j * W := by
  have h := cellsOfLen W (List.replicate j M.blank.val)
    (fun v hv => by
      have hv' : v = M.blank.val := List.eq_of_mem_replicate hv
      subst hv'; have := M.blank.isLt; omega)
  simp only [cellsBlank, h, List.length_replicate]
  ring

theorem hs_notMem_cellsBlank (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    hs ∉ cellsBlank M W j := by
  simp only [cellsBlank]
  exact hs_notMem_cellsOf W _

theorem hhd_ne_hm : hhd ≠ hm := by decide

theorem hm_notMem_cbody (W v : ℕ) : hm ∉ cbody W v := by
  simp only [cbody]
  intro h
  rcases List.mem_append.mp h with h1 | h1
  · exact ho_ne_hm (List.eq_of_mem_replicate h1).symm
  · exact hm_ne_hz (List.eq_of_mem_replicate h1)

theorem hm_notMem_cell (W v : ℕ) : hm ∉ cell W v := by
  simp only [cell]
  intro h
  rcases List.mem_cons.mp h with h1 | h1
  · exact hm_ne_hz h1
  · exact hm_notMem_cbody W v h1

theorem hm_notMem_headcell (W v : ℕ) : hm ∉ headcell W v := by
  simp only [headcell]
  intro h
  rcases List.mem_cons.mp h with h1 | h1
  · exact hhd_ne_hm h1.symm
  · exact hm_notMem_cbody W v h1

theorem hm_notMem_cellsOf (W : ℕ) : ∀ vs : List ℕ, hm ∉ cellsOf W vs
  | [] => by simp [cellsOf]
  | v :: vs => by
    simp only [cellsOf, List.flatMap_cons]
    intro h
    rcases List.mem_append.mp h with h1 | h1
    · exact hm_notMem_cell W v h1
    · exact hm_notMem_cellsOf W vs h1

theorem hm_notMem_preCell (M : TM (Fin k) (Fin K)) : hm ∉ preCell M := by
  rw [preCell_eq]
  intro h
  rcases List.mem_cons.mp h with h1 | h1
  · exact hm_ne_hz h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · exact ho_ne_hm (List.eq_of_mem_replicate h2).symm
    · exact hm_ne_hz (List.eq_of_mem_replicate h2)

theorem hm_notMem_cellP (M : TM (Fin k) (Fin K)) (W : ℕ) : hm ∉ cellP M W := by
  simp only [cellP]
  exact hm_notMem_cell W M.blank.val

theorem hm_notMem_TOutPre (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) :
    hm ∉ TOutPre M W v₀ vs := by
  rw [TOutPre_eq]
  intro h
  rcases List.mem_append.mp h with h1 | h1
  · exact hm_notMem_preCell M h1
  · rcases List.mem_cons.mp h1 with h1 | h1
    · exact hs_ne_hm h1.symm
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact hm_notMem_cellP M W h2
      · rcases List.mem_append.mp h2 with h2 | h2
        · exact hm_notMem_cellP M W h2
        · rcases List.mem_append.mp h2 with h2 | h2
          · exact hm_notMem_headcell W v₀ h2
          · exact hm_notMem_cellsOf W vs h2


/-! ## 6. 格区（`TOutPre` / `TOutPadR` 的写法） -/

/-- `hs` 右边那一段：左 2 格 + 头格 + 右格区。 -/
def cellRegion (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) : List ΓH :=
  cellP M W ++ (cellP M W ++ (headcell W v₀ ++ cellsOf W vs))

theorem TOutPre_eq_region (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) :
    TOutPre M W v₀ vs = preCell M ++ (hs :: cellRegion M W v₀ vs) := by
  simp [TOutPre, cellRegion, preCell_eq, List.append_assoc]

theorem TOutPadR_eq_region (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) :
    TOutPadR M W j v₀ vs
      = preCell M ++ (hs :: (cellRegion M W v₀ vs ++ (cellsBlank M W j ++ [hm]))) := by
  simp [TOutPadR, cellRegion, preCell_eq, List.append_assoc]

theorem cellRegion_length (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ)
    (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W) (hvs : ∀ v ∈ vs, v + 2 ≤ W) :
    (cellRegion M W v₀ vs).length = 3 * W + W * vs.length := by
  simp only [cellRegion, List.length_append, cellP_length M hK, headcellLen hv₀,
    cellsOfLen W vs hvs]
  ring

theorem hs_notMem_cellRegion (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) :
    hs ∉ cellRegion M W v₀ vs := by
  simp only [cellRegion, List.mem_append, not_or]
  exact ⟨cellP_notMem M W, cellP_notMem M W, hs_notMem_headcell W v₀,
    hs_notMem_cellsOf W vs⟩

theorem TOutPre_length (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ)
    (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W) (hvs : ∀ v ∈ vs, v + 2 ≤ W) :
    (TOutPre M W v₀ vs).length = 2 * k + 4 + 3 * W + W * vs.length := by
  rw [TOutPre_eq_region, List.length_append, List.length_cons, preCell_length,
    cellRegion_length M W v₀ vs hK hv₀ hvs]
  ring

/-! ## 7. 相 1：右行到 `hm` -/

theorem walk_to_hm (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) :
    (padRTM M W j).run ((TOutPre M W v₀ vs).length + 2)
      (CfP .start [] hs (TOut M W v₀ vs))
      = CfP (.wr (cellsBlank M W j)) (hs :: TOutPre M W v₀ vs) hm [] := by
  have hne : (.start : StP k) ≠ (padRTM M W j).accept := by
    rw [padRTM_accept]; intro h; cases h
  have hne' : (.start : StP k) ≠ (padRTM M W j).reject := by
    rw [padRTM_reject]; intro h; cases h
  rw [TOut_eq_pre]
  show (padRTM M W j).run ((TOutPre M W v₀ vs).length + 2)
      ⟨.start, [], hs, TOutPre M W v₀ vs ++ hm :: []⟩
    = (⟨.wr (cellsBlank M W j), (hs :: TOutPre M W v₀ vs).reverse, hm, []⟩ : Cfg (StP k) ΓH)
  rw [walkHit (padRTM M W j) hm .start (.wr (cellsBlank M W j)) hm Dir.stay hne hne'
    (fun g hg => dStartOther M W j g hg) (dStartHm M W j) (TOutPre M W v₀ vs)
    (hm_notMem_TOutPre M W v₀ vs) hs hs_ne_hm [] []]
  simpa using mvStay (padRTM M W j) (.wr (cellsBlank M W j))
    ((TOutPre M W v₀ vs).reverse ++ [hs]) [] hm

/-! ## 8. 相 2：把 `A` 写进空白区（`hm` 收尾且停） -/

/-- 把 `A` 逐符号写进「读头及其右侧空白区」，再把 `hm` 写回并停住。 -/
theorem wr_void_run (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    ∀ (A P : List ΓH) (x : ΓH),
      (padRTM M W j).run (A.length + 2) (CfP (.wr A) P x [])
        = CfP .back (P ++ A) hm []
  | [], P, x => by
    have hne : (.wr [] : StP k) ≠ (padRTM M W j).accept := by
      rw [padRTM_accept]; intro h; cases h
    have hne' : (.wr [] : StP k) ≠ (padRTM M W j).reject := by
      rw [padRTM_reject]; intro h; cases h
    have hne2 : (.wrhm : StP k) ≠ (padRTM M W j).accept := by
      rw [padRTM_accept]; intro h; cases h
    have hne2' : (.wrhm : StP k) ≠ (padRTM M W j).reject := by
      rw [padRTM_reject]; intro h; cases h
    rw [show ([] : List ΓH).length + 2 = 1 + 1 from rfl, TM.run_add (M := padRTM M W j),
      cfS M W j hne hne' (dWrNil M W j x) P,
      cfS M W j hne2 hne2' (dWrhm M W j x) P]
    simp
  | a :: A', P, x => by
    have hne : (.wr (a :: A') : StP k) ≠ (padRTM M W j).accept := by
      rw [padRTM_accept]; intro h; cases h
    have hne' : (.wr (a :: A') : StP k) ≠ (padRTM M W j).reject := by
      rw [padRTM_reject]; intro h; cases h
    rw [show (a :: A').length + 2 = 1 + (A'.length + 2) from by
        simp only [List.length_cons]; omega,
      TM.run_add (M := padRTM M W j),
      cfRnil M W j hne hne' (dWrCons M W j a A' x) P,
      wr_void_run M W j A' (P ++ [a]) hz]
    simp

/-! ## 9. 相 3：左行到内墙 `hs` -/

/-- 左行穿过 `C ++ A` 撞内墙 `hs`（`hs ∉ C`、`hs ∉ A`），停在 `hs`，左侧只剩外壁 `hs` 与 `preCell`。 -/
theorem back_to_wall (M : TM (Fin k) (Fin K)) (W j : ℕ) (A C : List ΓH)
    (hA : hs ∉ A) (hC : hs ∉ C) :
    (padRTM M W j).run (A.length + C.length + 2)
      (CfP .back (hs :: (preCell M ++ hs :: (C ++ A))) hm [])
      = CfP (.lk (2 * k + 4)) (hs :: preCell M) hs ((C ++ A) ++ [hm]) := by
  have hne : (.back : StP k) ≠ (padRTM M W j).accept := by
    rw [padRTM_accept]; intro h; cases h
  have hne' : (.back : StP k) ≠ (padRTM M W j).reject := by
    rw [padRTM_reject]; intro h; cases h
  have hnot : hs ∉ A.reverse ++ C.reverse := by
    simp only [List.mem_reverse, List.mem_append, not_or]
    exact ⟨hA, hC⟩
  have h := walkHomeL (padRTM M W j) hs .back (.lk (2 * k + 4)) hne hne'
    (fun g hg => dBackOther M W j g hg) (dBackWall M W j)
    (A.reverse ++ C.reverse) hnot hm (fun hh => hs_ne_hm hh.symm)
    ((preCell M).reverse ++ [hs]) []
  have hL : CfP .back (hs :: (preCell M ++ hs :: (C ++ A))) hm []
      = (⟨.back, A.reverse ++ C.reverse ++ (hs :: ((preCell M).reverse ++ [hs])), hm, []⟩
          : Cfg (StP k) ΓH) := by
    simp [CfP, List.append_assoc]
  rw [show A.length + C.length + 2 = (A.reverse ++ C.reverse).length + 2 from by
      simp only [List.length_reverse, List.length_append],
    hL, h]
  simp [CfP]

/-! ## 10. 相 4：左行 `2k+4` 回外墙并停机 -/

theorem lk_home (M : TM (Fin k) (Fin K)) (W j : ℕ) (R : List ΓH) :
    (padRTM M W j).run (2 * k + 4 + 1) (CfP (.lk (2 * k + 4)) (hs :: preCell M) hs R)
      = CfP .done [] hs (preCell M ++ (hs :: R)) := by
  have hne : ∀ c, 1 ≤ c → ((.lk c : StP k) ≠ (padRTM M W j).accept) := by
    intro c _ h; rw [padRTM_accept] at h; cases h
  have hne' : ∀ c, 1 ≤ c → ((.lk c : StP k) ≠ (padRTM M W j).reject) := by
    intro c _ h; rw [padRTM_reject] at h; cases h
  have hδ : ∀ (c : ℕ) (g : ΓH), 1 ≤ c →
      (padRTM M W j).δ (.lk c) g = (.lk (c - 1), g, Dir.left) := by
    intro c g hc
    rw [show c = (c - 1) + 1 from by omega]
    exact dLkSucc M W j (c - 1) g
  have hne0 : (.lk 0 : StP k) ≠ (padRTM M W j).accept := by
    rw [padRTM_accept]; intro h; cases h
  have hne0' : (.lk 0 : StP k) ≠ (padRTM M W j).reject := by
    rw [padRTM_reject]; intro h; cases h
  rw [show 2 * k + 4 + 1 = (2 * k + 4) + 1 from rfl, TM.run_add (M := padRTM M W j),
    show CfP (.lk (2 * k + 4)) (hs :: preCell M) hs R
      = (⟨.lk (2 * k + 4), (preCell M).reverse ++ (hs :: []), hs, R⟩ : Cfg (StP k) ΓH) from by
      simp [CfP],
    writeL (padRTM M W j) (fun c => (.lk c : StP k)) hne hne' hδ (2 * k + 4) (by omega)
      (preCell M).reverse (by rw [List.length_reverse, preCell_length]; omega) hs [] R hs]
  rw [List.reverse_reverse]
  show (padRTM M W j).run 1 (CfP (.lk 0) [] hs (preCell M ++ (hs :: R)))
    = CfP .done [] hs (preCell M ++ (hs :: R))
  rw [cfS M W j hne0 hne0' (dLkZero M W j hs) []]


/-! ## 11. 步数闭式（写死） -/

/-- 右侧插垫机总步数：`4k + 15 + 6W + 2W|vs| + 2jW`。 -/
def padRSteps (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) : ℕ :=
  4 * k + 15 + 6 * W + 2 * W * vs.length + 2 * j * W

/-- 闭式的「分相」写法（与四相规格逐项对齐）。 -/
theorem padRSteps_eq (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ)
    (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W) (hvs : ∀ v ∈ vs, v + 2 ≤ W) :
    padRSteps M W j v₀ vs
      = ((TOutPre M W v₀ vs).length + 2) + (((cellsBlank M W j).length + 2) +
          (((cellsBlank M W j).length + (cellRegion M W v₀ vs).length + 2) + (2 * k + 4 + 1))) := by
  rw [padRSteps, TOutPre_length M W v₀ vs hK hv₀ hvs, cellsBlank_length M W j hK,
    cellRegion_length M W v₀ vs hK hv₀ hvs]
  ring

/-! ## 12. 主定理 -/

/-- **右侧插垫机主定理**：`TOut` 补 `j` 格右空白，`padRSteps` 步后停机。 -/
theorem padR_run (M : TM (Fin k) (Fin K)) (W j : ℕ) (v₀ : ℕ) (vs : List ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W)
    (hvs : ∀ v ∈ vs, v + 2 ≤ W) (hj : 1 ≤ j) :
    (padRTM M W j).run (padRSteps M W j v₀ vs) ⟨.start, [], hs, TOut M W v₀ vs⟩
      = ⟨.done, [], hs, TOutPadR M W j v₀ vs⟩ := by
  set A := cellsBlank M W j with hAdef
  set C := cellRegion M W v₀ vs with hCdef
  have hA_nm : hs ∉ A := by rw [hAdef]; exact hs_notMem_cellsBlank M W j
  have hC_nm : hs ∉ C := by rw [hCdef]; exact hs_notMem_cellRegion M W v₀ vs
  have s1 := walk_to_hm M W j v₀ vs
  have s2 : (padRTM M W j).run (A.length + 2)
      (CfP (.wr A) (hs :: TOutPre M W v₀ vs) hm [])
      = CfP .back (hs :: (preCell M ++ hs :: (C ++ A))) hm [] := by
    have h := wr_void_run M W j A (hs :: TOutPre M W v₀ vs) hm
    rw [h, TOutPre_eq_region, ← hCdef]
    simp only [List.cons_append, List.append_assoc]
  have s3 := back_to_wall M W j A C hA_nm hC_nm
  have s4 := lk_home M W j ((C ++ A) ++ [hm])
  have key : (padRTM M W j).run (padRSteps M W j v₀ vs) (CfP .start [] hs (TOut M W v₀ vs))
      = CfP .done [] hs (TOutPadR M W j v₀ vs) := by
    rw [padRSteps_eq M W j v₀ vs hK hv₀ hvs, ← hAdef, ← hCdef, TM.run_add (M := padRTM M W j), s1,
      TM.run_add (M := padRTM M W j), s2, TM.run_add (M := padRTM M W j), s3, s4]
    show CfP .done [] hs (preCell M ++ (hs :: ((C ++ A) ++ [hm])))
      = CfP .done [] hs (TOutPadR M W j v₀ vs)
    rw [hAdef, hCdef, TOutPadR_eq_region]
    simp only [List.append_assoc]
  simpa [CfP] using key

/-! ## 13. 实测对账（`decide`：真表 + 闭式） -/

/-- 见证机：1 态 1 符、`inp _ = 0`、恒 `stay`。 -/
def M1p : TM (Fin 1) (Fin 1) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

example : padRSteps M1p 5 1 0 [] = 59 := by decide
example : padRSteps M1p 5 1 0 [1] = 69 := by decide

/-- 真表实测：`k=K=1, W=5, j=1, vs=[]`，59 步整条跑到终点。 -/
example : (padRTM M1p 5 1).run 59 ⟨.start, [], hs, TOut M1p 5 0 []⟩
    = ⟨.done, [], hs, TOutPadR M1p 5 1 0 []⟩ := by decide

/-- 真表实测：`vs=[1]`，69 步。 -/
example : (padRTM M1p 5 1).run 69 ⟨.start, [], hs, TOut M1p 5 0 [1]⟩
    = ⟨.done, [], hs, TOutPadR M1p 5 1 0 [1]⟩ := by decide


/-! # 交付 B：左侧插垫机 `padLTM`

把左边距从 `cellP · cellP`（2 格）补到 `j` 格（`3 ≤ j`；`j = 2` 是恒等，见 `TOutPadL_two`）。

思路：TOut 是 `preCell · hs(内墙) · cellP · cellP · hhd · cbody · cellsOf · hm`。
`shiftRTM` 要在「内墙与格区之间」插空白，所以右侧得先有墙：

1. 右行到最右的 `hm`，**就地把它改写成临时尾墙 `hs`**（于是 `hm` 已被移除，后面全程不碰它）；
2. 左行回内墙，跑一次 `shiftRTM (lw W j)`（`lw = (j−2)W`）——右侧哨兵是刚立的临时墙，
   于是 `(j−2)W` 个空白正好插在内墙与 `cellP · cellP` 之间；
3. 从第一个空白起就地写 `cellsBlank M W j`（`j` 格，长度 `jW`），它正好覆盖
   「`(j−2)W` 个空白 + 原来的两个 `cellP`」，停在 `hhd` 上，再把 `hhd` 原地写回；
4. 右行扫过 `cbody · cellsOf` 到临时墙，把 `hs` 写回 `hm`，再左行回内墙、回最外墙停机。

于是带子变成 `… 内墙 · j 格 · 头格 · 格区 · hm`，临时墙还原成 `hm`。

相（`|cellRegion| = 3W + W|vs|`，`|cbody| = W−1`）：
1. `walk`：右行 `2k+3W+W|vs|+6` 步到 `hm`，写临时墙 `hs` 并左移一格；
2. `homeSh`：左行 `|cellRegion|+1` 步回内墙；
3. `sh`：模拟 `shiftRTM (lw W j)`（`shiftSteps (lw W j) cellRegion` 步），再 1 步退出；
4. `bw`：右移一格；
5. `wr`/`wrhhd`：就地写 `cellsBlank M W j`（`jW+2` 步），末位后把 `hhd` 原地写回；
6. `findTail`：右行 `|cbody|+W|vs|+2` 步撞临时墙，把 `hs` 写回 `hm`；
7. `homeLk`：左行 `jW+|cbody|+W|vs|+3` 步回内墙；
8. `lk (2k+4)`：左行 `2k+4` 格回最外 `hs`，1 步停机。

步数：`padLSteps = 4k + 11W + 2jW + 5W|vs| + (3W+W|vs|+1)·(2·lw W j+1) + 22`；
`vs = []` 时化简为 `4k + 2jW + 6(j−2)W² + 2(j−2)W + 14W + 23`
（`k=K=1, W=5, j=3, vs=[]` → 287，见文末 `decide` 实测）。
-/

/-- 左侧补过 `j` 格空白的 `TOut`（`j ≥ 2`）。 -/
def TOutPadL (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) : List ΓH :=
  hz :: (List.replicate (M.start.val + 1) ho ++
    (List.replicate (2 * k + 1 - M.start.val) hz ++
      (hs :: (cellsBlank M W j ++ (headcell W v₀ ++ (cellsOf W vs ++ [hm]))))))

theorem TOutPadL_eq_region (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) :
    TOutPadL M W j v₀ vs = preCell M ++
      (hs :: (cellsBlank M W j ++ (headcell W v₀ ++ (cellsOf W vs ++ [hm])))) := by
  simp [TOutPadL, preCell_eq, List.append_assoc]

theorem TOutPadL_two (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) :
    TOutPadL M W 2 v₀ vs = TOut M W v₀ vs := by
  simp [TOutPadL, TOut, cellsBlank, cellP, List.replicate_succ, cellsOf, List.flatMap_cons,
    List.append_assoc]

/-- 左侧机器状态。 -/
inductive StQ (k : ℕ) : Type where
  | walk
  | homeSh
  | sh (s : StSh)
  | bw
  | wr (pat : List ΓH)
  | wrhhd
  | findTail
  | homeLk
  | lk (c : ℕ)
  | done
  deriving DecidableEq

/-- 左移宽度：`(j−2)·W`。 -/
def lw (W j : ℕ) : ℕ := (j - 2) * W

def padLδ (M : TM (Fin k) (Fin K)) (W j : ℕ) : StQ k → ΓH → StQ k × ΓH × Dir
  | .walk, g =>
      if g = hm then (.homeSh, hs, Dir.left) else (.walk, g, Dir.right)
  | .homeSh, g =>
      if g = hs then (.sh StSh.go, g, Dir.stay) else (.homeSh, g, Dir.left)
  | .sh .halt, g => (.bw, g, Dir.stay)
  | .sh s, g =>
      let r := shδ (lw W j) s g
      (.sh r.1, r.2.1, r.2.2)
  | .bw, g => (.wr (cellsBlank M W j), g, Dir.right)
  | .wr [], g => (.wrhhd, g, Dir.stay)
  | .wr (x :: xs), g => (.wr xs, x, Dir.right)
  | .wrhhd, g => (.findTail, hhd, Dir.stay)
  | .findTail, g =>
      if g = hs then (.homeLk, hm, Dir.stay) else (.findTail, g, Dir.right)
  | .homeLk, g =>
      if g = hs then (.lk (2 * k + 4), g, Dir.stay) else (.homeLk, g, Dir.left)
  | .lk 0, g => (.done, g, Dir.stay)
  | .lk (c + 1), g => (.lk c, g, Dir.left)
  | .done, g => (.done, g, Dir.stay)

/-- **左侧插垫机**。 -/
def padLTM (M : TM (Fin k) (Fin K)) (W j : ℕ) : TM (StQ k) ΓH where
  start := .walk
  accept := .done
  reject := .done
  blank := hz
  inp := inpB
  δ := padLδ M W j

theorem padLTM_accept (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    (padLTM M W j).accept = .done := rfl

theorem padLTM_reject (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    (padLTM M W j).reject = .done := rfl

/-! ## B.2 转移表逐条 -/

theorem dqWalkHm (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    (padLTM M W j).δ .walk hm = (.homeSh, hs, Dir.left) := by
  simp [padLTM, padLδ]

theorem dqWalkOther (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) (h : g ≠ hm) :
    (padLTM M W j).δ .walk g = (.walk, g, Dir.right) := by
  simp [padLTM, padLδ, h]

theorem dqHomeShWall (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    (padLTM M W j).δ .homeSh hs = (.sh StSh.go, hs, Dir.stay) := by
  simp [padLTM, padLδ]

theorem dqHomeShOther (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) (h : g ≠ hs) :
    (padLTM M W j).δ .homeSh g = (.homeSh, g, Dir.left) := by
  simp [padLTM, padLδ, h]

theorem dqFindWall (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    (padLTM M W j).δ .findTail hs = (.homeLk, hm, Dir.stay) := by
  simp [padLTM, padLδ]

theorem dqFindOther (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) (h : g ≠ hs) :
    (padLTM M W j).δ .findTail g = (.findTail, g, Dir.right) := by
  simp [padLTM, padLδ, h]

theorem dqShHalt (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) :
    (padLTM M W j).δ (.sh StSh.halt) g = (.bw, g, Dir.stay) := rfl

theorem dqShOther (M : TM (Fin k) (Fin K)) (W j : ℕ) (s : StSh)
    (h : s ≠ StSh.halt) (g : ΓH) :
    (padLTM M W j).δ (.sh s) g
      = (.sh (shδ (lw W j) s g).1, (shδ (lw W j) s g).2.1, (shδ (lw W j) s g).2.2) := by
  match s, h with
  | .go, _ => rfl
  | .seek, _ => rfl
  | .procH, _ => rfl
  | .proc, _ => rfl
  | .carr c kk, _ => rfl
  | .ret kk, _ => rfl

theorem dqBw (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) :
    (padLTM M W j).δ .bw g = (.wr (cellsBlank M W j), g, Dir.right) := by
  simp [padLTM, padLδ]

theorem dqWrNil (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) :
    (padLTM M W j).δ (.wr []) g = (.wrhhd, g, Dir.stay) := by
  simp [padLTM, padLδ]

theorem dqWrCons (M : TM (Fin k) (Fin K)) (W j : ℕ) (x : ΓH) (xs : List ΓH) (g : ΓH) :
    (padLTM M W j).δ (.wr (x :: xs)) g = (.wr xs, x, Dir.right) := by
  simp [padLTM, padLδ]

theorem dqWrhhd (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) :
    (padLTM M W j).δ .wrhhd g = (.findTail, hhd, Dir.stay) := by
  simp [padLTM, padLδ]

theorem dqHomeLkWall (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    (padLTM M W j).δ .homeLk hs = (.lk (2 * k + 4), hs, Dir.stay) := by
  simp [padLTM, padLδ]

theorem dqHomeLkOther (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) (h : g ≠ hs) :
    (padLTM M W j).δ .homeLk g = (.homeLk, g, Dir.left) := by
  simp [padLTM, padLδ, h]

theorem dqLkZero (M : TM (Fin k) (Fin K)) (W j : ℕ) (g : ΓH) :
    (padLTM M W j).δ (.lk 0) g = (.done, g, Dir.stay) := by
  simp [padLTM, padLδ]

theorem dqLkSucc (M : TM (Fin k) (Fin K)) (W j : ℕ) (c : ℕ) (g : ΓH) :
    (padLTM M W j).δ (.lk (c + 1)) g = (.lk c, g, Dir.left) := by
  simp [padLTM, padLδ]

/-- 物理写法。 -/
def CfQ (q : StQ k) (P : List ΓH) (a : ΓH) (S : List ΓH) : Cfg (StQ k) ΓH :=
  ⟨q, P.reverse, a, S⟩

theorem qStepR (M : TM (Fin k) (Fin K)) (W j : ℕ)
    {q q' : StQ k} {a a' b : ΓH} {S : List ΓH}
    (hq : q ≠ (padLTM M W j).accept) (hr : q ≠ (padLTM M W j).reject)
    (h : (padLTM M W j).δ q a = (q', a', Dir.right)) (L : List ΓH) :
    (padLTM M W j).run 1 ⟨q, L, a, b :: S⟩ = ⟨q', a' :: L, b, S⟩ := by
  rw [stepOf (padLTM M W j) q q' a a' Dir.right hq hr h L (b :: S), mvRight]

theorem qStepL (M : TM (Fin k) (Fin K)) (W j : ℕ)
    {q q' : StQ k} {a a' b : ΓH} {S : List ΓH}
    (hq : q ≠ (padLTM M W j).accept) (hr : q ≠ (padLTM M W j).reject)
    (h : (padLTM M W j).δ q a = (q', a', Dir.left)) (L : List ΓH) :
    (padLTM M W j).run 1 ⟨q, b :: L, a, S⟩ = ⟨q', L, b, a' :: S⟩ := by
  rw [stepOf (padLTM M W j) q q' a a' Dir.left hq hr h (b :: L) S, mvLeft]

theorem qStepS (M : TM (Fin k) (Fin K)) (W j : ℕ)
    {q q' : StQ k} {a a' : ΓH} {S : List ΓH}
    (hq : q ≠ (padLTM M W j).accept) (hr : q ≠ (padLTM M W j).reject)
    (h : (padLTM M W j).δ q a = (q', a', Dir.stay)) (L : List ΓH) :
    (padLTM M W j).run 1 (⟨q, L, a, S⟩ : Cfg (StQ k) ΓH) = ⟨q', L, a', S⟩ := by
  rw [stepOf (padLTM M W j) q q' a a' Dir.stay hq hr h L S, mvStay]

/-- 右一步（物理写法）。 -/
theorem qCfR (M : TM (Fin k) (Fin K)) (W j : ℕ)
    {q q' : StQ k} {a a' b : ΓH} {S : List ΓH}
    (hq : q ≠ (padLTM M W j).accept) (hr : q ≠ (padLTM M W j).reject)
    (h : (padLTM M W j).δ q a = (q', a', Dir.right)) (P : List ΓH) :
    (padLTM M W j).run 1 (CfQ q P a (b :: S)) = CfQ q' (P ++ [a']) b S := by
  have h1 := qStepR M W j (a := a) (a' := a') (b := b) (S := S) hq hr h P.reverse
  rw [show CfQ q P a (b :: S) = (⟨q, P.reverse, a, b :: S⟩ : Cfg (StQ k) ΓH) from rfl,
    h1]
  simp [CfQ, List.reverse_append]

/-- 左一步（物理写法，左边有格）。 -/
theorem qCfL (M : TM (Fin k) (Fin K)) (W j : ℕ)
    {q q' : StQ k} {a a' c : ΓH} {S : List ΓH}
    (hq : q ≠ (padLTM M W j).accept) (hr : q ≠ (padLTM M W j).reject)
    (h : (padLTM M W j).δ q a = (q', a', Dir.left)) (P : List ΓH) :
    (padLTM M W j).run 1 (CfQ q (P ++ [c]) a S) = CfQ q' P c (a' :: S) := by
  have h1 : (padLTM M W j).run 1 (CfQ q (P ++ [c]) a S) = ⟨q', P.reverse, c, a' :: S⟩ := by
    rw [show CfQ q (P ++ [c]) a S = (⟨q, (P ++ [c]).reverse, a, S⟩ : Cfg (StQ k) ΓH) from rfl,
      show (P ++ [c]).reverse = c :: P.reverse from by simp]
    exact qStepL M W j (a := a) (a' := a') (b := c) (S := S) hq hr h P.reverse
  rw [h1]; rfl

/-- 左一步（物理写法，左边全空白）。 -/
theorem qCfLnil (M : TM (Fin k) (Fin K)) (W j : ℕ)
    {q q' : StQ k} {a a' : ΓH} {S : List ΓH}
    (hq : q ≠ (padLTM M W j).accept) (hr : q ≠ (padLTM M W j).reject)
    (h : (padLTM M W j).δ q a = (q', a', Dir.left)) :
    (padLTM M W j).run 1 (CfQ q [] a S) = CfQ q' [] hz (a' :: S) := by
  show (padLTM M W j).run 1 (⟨q, [], a, S⟩ : Cfg (StQ k) ΓH) = ⟨q', [], hz, a' :: S⟩
  rw [stepOf (padLTM M W j) q q' a a' Dir.left hq hr h [] S]
  rfl

/-- 不动（物理写法）。 -/
theorem qCfS (M : TM (Fin k) (Fin K)) (W j : ℕ)
    {q q' : StQ k} {a a' : ΓH} {S : List ΓH}
    (hq : q ≠ (padLTM M W j).accept) (hr : q ≠ (padLTM M W j).reject)
    (h : (padLTM M W j).δ q a = (q', a', Dir.stay)) (P : List ΓH) :
    (padLTM M W j).run 1 (CfQ q P a S) = CfQ q' P a' S := by
  show (padLTM M W j).run 1 (⟨q, P.reverse, a, S⟩ : Cfg (StQ k) ΓH)
    = (⟨q', P.reverse, a', S⟩ : Cfg (StQ k) ΓH)
  rw [stepOf (padLTM M W j) q q' a a' Dir.stay hq hr h P.reverse S, mvStay]


/-! ## B.3 相规格 -/

theorem TOut_eq_region_hm (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) :
    TOut M W v₀ vs = preCell M ++ (hs :: cellRegion M W v₀ vs) ++ [hm] := by
  simp [TOut, cellRegion, preCell_eq, List.append_assoc]

theorem cellRegion_ne_nil (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) :
    cellRegion M W v₀ vs ≠ [] := by
  simp [cellRegion, cellP, cell]

/-- `hm` 不在格区。 -/
theorem hm_notMem_cellRegion (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) :
    hm ∉ cellRegion M W v₀ vs := by
  simp only [cellRegion, List.mem_append, not_or]
  exact ⟨hm_notMem_cellP M W, hm_notMem_cellP M W, hm_notMem_headcell W v₀,
    hm_notMem_cellsOf W vs⟩

theorem hm_notMem_dropLast_cellRegion (M : TM (Fin k) (Fin K)) (W v₀ : ℕ) (vs : List ℕ) :
    hm ∉ (cellRegion M W v₀ vs).dropLast := by
  intro h
  exact hm_notMem_cellRegion M W v₀ vs (List.mem_of_mem_dropLast h)

/-- 内墙 `hs` 左边那串（不含内墙本身）。 -/
def wallLeft (M : TM (Fin k) (Fin K)) : List ΓH := (preCell M).reverse ++ [hs]

/-- 相 A：右行到 `hm`，就地写 `hs`（临时尾墙）并左移一格（通用串 `A ++ S ++ [hm]`）。 -/
theorem walk_hm_gen (M : TM (Fin k) (Fin K)) (W j : ℕ) (A S : List ΓH)
    (hSne : S ≠ []) (hA : hm ∉ A) (hS : hm ∉ S) :
    (padLTM M W j).run ((A ++ S).length + 2) ⟨.walk, [], hs, A ++ S ++ [hm]⟩
      = ⟨.homeSh, (A ++ S.dropLast).reverse ++ [hs], S.getLast hSne, [hs]⟩ := by
  have hne : (.walk : StQ k) ≠ (padLTM M W j).accept := by
    rw [padLTM_accept]; intro h; cases h
  have hne' : (.walk : StQ k) ≠ (padLTM M W j).reject := by
    rw [padLTM_reject]; intro h; cases h
  have hsplit : S = S.dropLast ++ [S.getLast hSne] :=
    (List.dropLast_append_getLast hSne).symm
  have hA' : (A ++ S.dropLast) ++ [S.getLast hSne] = A ++ S := by
    rw [List.append_assoc, List.dropLast_append_getLast hSne]
  have hA_nm : hm ∉ (A ++ S.dropLast) ++ [S.getLast hSne] := by
    rw [hA']
    exact fun h => (List.mem_append.mp h).elim hA hS
  rw [← hA']
  rw [walkHit (padLTM M W j) hm .walk .homeSh hs Dir.left hne hne'
    (fun g hg => dqWalkOther M W j g hg) (dqWalkHm M W j)
    ((A ++ S.dropLast) ++ [S.getLast hSne]) hA_nm hs hs_ne_hm [] []]
  simp only [List.reverse_append, List.append_assoc]
  rfl

/-- 相 C：左行撞内墙（`L` = 内墙左边的那串）。 -/
theorem homeSh_run (M : TM (Fin k) (Fin K)) (W j : ℕ) (S L : List ΓH)
    (hS : hs ∉ S) (hSne : S ≠ []) :
    (padLTM M W j).run (S.length + 1)
      ⟨.homeSh, S.dropLast.reverse ++ (hs :: L), S.getLast hSne, [hs]⟩
      = ⟨.sh StSh.go, L, hs, S ++ [hs]⟩ := by
  have hne : (.homeSh : StQ k) ≠ (padLTM M W j).accept := by
    rw [padLTM_accept]; intro h; cases h
  have hne' : (.homeSh : StQ k) ≠ (padLTM M W j).reject := by
    rw [padLTM_reject]; intro h; cases h
  have hnot : hs ∉ S.dropLast := fun h => hS (List.mem_of_mem_dropLast h)
  have hx : S.getLast hSne ≠ hs := fun h => hS (h ▸ List.getLast_mem hSne)
  have h := walkHomeL (padLTM M W j) hs .homeSh (.sh StSh.go) hne hne'
    (fun g hg => dqHomeShOther M W j g hg) (dqHomeShWall M W j)
    S.dropLast.reverse (by simpa using hnot) (S.getLast hSne) hx L [hs]
  have hsteps : S.length + 1 = S.dropLast.reverse.length + 2 := by
    rw [List.length_reverse, List.length_dropLast]
    cases S with
    | nil => exact absurd rfl hSne
    | cons a as => simp
  have hfin : S.dropLast ++ (S.getLast hSne :: [hs]) = S ++ [hs] := by
    rw [show (S.getLast hSne :: [hs]) = [S.getLast hSne] ++ [hs] from rfl, ← List.append_assoc,
      List.dropLast_append_getLast hSne]
  rw [hsteps, h]
  simp only [List.reverse_reverse]
  rw [hfin]

/-! ### 模拟 `shiftRTM` -/

theorem qMoveSh (M : TM (Fin k) (Fin K)) (W j : ℕ)
    (q : StSh) (L : List ΓH) (a : ΓH) (R : List ΓH) (d : Dir) :
    (padLTM M W j).move (.sh q) L a R d
      = ⟨.sh q, ((shiftRTM (lw W j)).move q L a R d).left,
          ((shiftRTM (lw W j)).move q L a R d).head,
          ((shiftRTM (lw W j)).move q L a R d).right⟩ := by
  cases d with
  | stay => rfl
  | left => cases L <;> rfl
  | right => cases R <;> rfl

theorem qShStep (M : TM (Fin k) (Fin K)) (W j : ℕ)
    (s : StSh) (h : s ≠ StSh.halt)
    (L : List ΓH) (a : ΓH) (R : List ΓH) :
    (padLTM M W j).step ⟨.sh s, L, a, R⟩
      = ⟨.sh ((shiftRTM (lw W j)).step ⟨s, L, a, R⟩).state,
          ((shiftRTM (lw W j)).step ⟨s, L, a, R⟩).left,
          ((shiftRTM (lw W j)).step ⟨s, L, a, R⟩).head,
          ((shiftRTM (lw W j)).step ⟨s, L, a, R⟩).right⟩ := by
  have hne : (.sh s : StQ k) ≠ (padLTM M W j).accept := by
    rw [padLTM_accept]; intro hh; cases hh
  have hne' : (.sh s : StQ k) ≠ (padLTM M W j).reject := by
    rw [padLTM_reject]; intro hh; cases hh
  have h1 : (padLTM M W j).step ⟨.sh s, L, a, R⟩
      = (padLTM M W j).move (.sh (shδ (lw W j) s a).1) L (shδ (lw W j) s a).2.1 R
          (shδ (lw W j) s a).2.2 :=
    stepAt _ _ _ _ _ _ hne hne' (dqShOther M W j s h a) L R
  have h2 : (shiftRTM (lw W j)).step ⟨s, L, a, R⟩
      = (shiftRTM (lw W j)).move (shδ (lw W j) s a).1 L (shδ (lw W j) s a).2.1 R
          (shδ (lw W j) s a).2.2 :=
    stepAt (shiftRTM (lw W j)) s _ a _ _ h h rfl L R
  rw [h1, h2]
  cases hd : shδ (lw W j) s a with
  | mk s' ad =>
    cases ad with
    | mk a' d =>
      cases d <;> (cases L <;> cases R <;> rfl)

theorem qShRun (M : TM (Fin k) (Fin K)) (W j : ℕ)
    (jj : ℕ) (s : StSh) (L : List ΓH) (a : ΓH) (R : List ΓH)
    (hh : ∀ i < jj, ((shiftRTM (lw W j)).run i ⟨s, L, a, R⟩).state ≠ StSh.halt) :
    (padLTM M W j).run jj ⟨.sh s, L, a, R⟩
      = ⟨.sh ((shiftRTM (lw W j)).run jj ⟨s, L, a, R⟩).state,
          ((shiftRTM (lw W j)).run jj ⟨s, L, a, R⟩).left,
          ((shiftRTM (lw W j)).run jj ⟨s, L, a, R⟩).head,
          ((shiftRTM (lw W j)).run jj ⟨s, L, a, R⟩).right⟩ := by
  induction jj generalizing s L a R with
  | zero => rfl
  | succ jj ih =>
    have hs : s ≠ StSh.halt := hh 0 (by omega)
    have hstep : ∀ i < jj,
        ((shiftRTM (lw W j)).run i ((shiftRTM (lw W j)).step ⟨s, L, a, R⟩)).state ≠ StSh.halt := by
      intro i hi
      have h2 := hh (i + 1) (by omega)
      rw [show (shiftRTM (lw W j)).run (i + 1) ⟨s, L, a, R⟩
        = (shiftRTM (lw W j)).run i ((shiftRTM (lw W j)).step ⟨s, L, a, R⟩) from rfl] at h2
      exact h2
    rw [show (padLTM M W j).run (jj + 1) ⟨.sh s, L, a, R⟩
        = (padLTM M W j).run jj ((padLTM M W j).step ⟨.sh s, L, a, R⟩) from rfl,
      show (shiftRTM (lw W j)).run (jj + 1) ⟨s, L, a, R⟩
        = (shiftRTM (lw W j)).run jj ((shiftRTM (lw W j)).step ⟨s, L, a, R⟩) from rfl,
      qShStep M W j s hs L a R]
    exact ih _ _ _ _ hstep

/-- 相 D：一段 `shiftRTM (lw W j)` + 退出。 -/
theorem qShPhase (M : TM (Fin k) (Fin K)) (W j : ℕ) (hw : 1 ≤ lw W j)
    (L S : List ΓH) (hS : hs ∉ S) :
    (padLTM M W j).run (shiftSteps (lw W j) S + 1)
      ⟨.sh StSh.go, L, hs, S ++ [hs]⟩
      = ⟨.bw, L, hs, List.replicate (lw W j) hz ++ S ++ [hs]⟩ := by
  have hne : (.sh StSh.halt : StQ k) ≠ (padLTM M W j).accept := by
    rw [padLTM_accept]; intro h; cases h
  have hne' : (.sh StSh.halt : StQ k) ≠ (padLTM M W j).reject := by
    rw [padLTM_reject]; intro h; cases h
  have h1 : (padLTM M W j).run (shiftSteps (lw W j) S)
      (⟨.sh StSh.go, L, hs, S ++ [hs]⟩ : Cfg (StQ k) ΓH)
      = (⟨.sh StSh.halt, L, hs, List.replicate (lw W j) hz ++ S ++ [hs]⟩
          : Cfg (StQ k) ΓH) := by
    have h := qShRun M W j (shiftSteps (lw W j) S) StSh.go L hs (S ++ [hs])
      (shiftRTM_safe (lw W j) hw S L hS)
    simpa only [shiftRTM_run (lw W j) hw S L hS] using h
  rw [TM.run_add, h1]
  exact qStepS M W j (S := List.replicate (lw W j) hz ++ S ++ [hs]) hne hne'
    (dqShHalt M W j hs) L

/-- 相 E：把 `pat` 就地写进「空白区 + 原来两格」，末尾 `hhd` 盖掉临时墙。 -/
theorem qWr_run (M : TM (Fin k) (Fin K)) (W j : ℕ) :
    ∀ (pat : List ΓH), pat ≠ [] → ∀ (B : List ΓH), B.length + 1 = pat.length →
      ∀ (L : List ΓH) (x z : ΓH) (t : List ΓH),
      (padLTM M W j).run (pat.length + 2)
        ⟨.wr pat, L, x, B ++ z :: t⟩ = ⟨.findTail, pat.reverse ++ L, hhd, t⟩
  | [], hne, B, hB, L, x, z, t => absurd rfl hne
  | [y], hne, B, hB, L, x, z, t => by
    have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_cons, List.length_nil] at hB; omega)
    subst hB0
    have hne1 : (.wr [y] : StQ k) ≠ (padLTM M W j).accept := by
      rw [padLTM_accept]; intro h; cases h
    have hne1' : (.wr [y] : StQ k) ≠ (padLTM M W j).reject := by
      rw [padLTM_reject]; intro h; cases h
    have hne2 : (.wr [] : StQ k) ≠ (padLTM M W j).accept := by
      rw [padLTM_accept]; intro h; cases h
    have hne2' : (.wr [] : StQ k) ≠ (padLTM M W j).reject := by
      rw [padLTM_reject]; intro h; cases h
    have hne3 : (.wrhhd : StQ k) ≠ (padLTM M W j).accept := by
      rw [padLTM_accept]; intro h; cases h
    have hne3' : (.wrhhd : StQ k) ≠ (padLTM M W j).reject := by
      rw [padLTM_reject]; intro h; cases h
    have e1 := qStepR M W j (a := x) (a' := y) (b := z) (S := t) hne1 hne1'
      (dqWrCons M W j y [] x) L
    have e2 := qStepS M W j (S := t) hne2 hne2' (dqWrNil M W j z) (y :: L)
    have e3 := qStepS M W j (S := t) hne3 hne3' (dqWrhhd M W j z) (y :: L)
    rw [show ([y] : List ΓH).length + 2 = 1 + (1 + 1) from rfl, TM.run_add, TM.run_add,
      show ([] ++ (z :: t) : List ΓH) = z :: t from rfl, e1, e2, e3]
    simp
  | y :: z0 :: zs, hne0, B, hB, L, x, z, t => by
    obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, B = b0 :: b1 := by
      cases B with
      | nil => simp at hB
      | cons a t' => exact ⟨a, t', rfl⟩
    have hB' : b1.length + 1 = (z0 :: zs).length := by
      simp only [List.length_cons] at hB ⊢; omega
    have hne1 : (.wr (y :: z0 :: zs) : StQ k) ≠ (padLTM M W j).accept := by
      rw [padLTM_accept]; intro h; cases h
    have hne1' : (.wr (y :: z0 :: zs) : StQ k) ≠ (padLTM M W j).reject := by
      rw [padLTM_reject]; intro h; cases h
    rw [show (y :: z0 :: zs : List ΓH).length + 2 = 1 + ((z0 :: zs).length + 2) from by
        simp only [List.length_cons]; omega,
      TM.run_add,
      show ((b0 :: b1) ++ (z :: t) : List ΓH) = b0 :: (b1 ++ (z :: t)) from rfl,
      qStepR M W j (a := x) (a' := y) (b := b0) (S := b1 ++ z :: t) hne1 hne1'
        (dqWrCons M W j y (z0 :: zs) x) L,
      qWr_run M W j (z0 :: zs) (by simp) b1 hB' (y :: L) b0 z t]
    simp

/-- 相 F：右行找临时尾墙 `hs`，写回 `hm`。 -/
theorem findTail_run (M : TM (Fin k) (Fin K)) (W j : ℕ) (L : List ΓH)
    (A2 : List ΓH) (hA2 : hs ∉ A2) :
    (padLTM M W j).run (A2.length + 2) ⟨.findTail, L, hhd, A2 ++ [hs]⟩
      = ⟨.homeLk, A2.reverse ++ (hhd :: L), hm, []⟩ := by
  have hne : (.findTail : StQ k) ≠ (padLTM M W j).accept := by
    rw [padLTM_accept]; intro h; cases h
  have hne' : (.findTail : StQ k) ≠ (padLTM M W j).reject := by
    rw [padLTM_reject]; intro h; cases h
  rw [walkHit (padLTM M W j) hs .findTail .homeLk hm Dir.stay hne hne'
    (fun g hg => dqFindOther M W j g hg) (dqFindWall M W j)
    A2 hA2 hhd hhd_ne_hs L []]
  rfl

/-- 相 G：左行撞内墙。 -/
theorem homeLk_run (M : TM (Fin k) (Fin K)) (W j : ℕ) (L C : List ΓH)
    (hC : hs ∉ C) :
    (padLTM M W j).run (C.length + 2) ⟨.homeLk, C.reverse ++ (hs :: L), hm, []⟩
      = ⟨.lk (2 * k + 4), L, hs, C ++ [hm]⟩ := by
  have hne : (.homeLk : StQ k) ≠ (padLTM M W j).accept := by
    rw [padLTM_accept]; intro h; cases h
  have hne' : (.homeLk : StQ k) ≠ (padLTM M W j).reject := by
    rw [padLTM_reject]; intro h; cases h
  have hx : hm ≠ hs := fun h => hs_ne_hm h.symm
  simpa only [List.length_reverse, List.reverse_reverse] using
    walkHomeL (padLTM M W j) hs .homeLk (.lk (2 * k + 4)) hne hne'
      (fun g hg => dqHomeLkOther M W j g hg) (dqHomeLkWall M W j)
      C.reverse (by simpa using hC) hm hx L []

/-- 相 H：左行 `2k+4` 回最外 `hs` 并停机。 -/
theorem lk_home_q (M : TM (Fin k) (Fin K)) (W j : ℕ) (R : List ΓH) :
    (padLTM M W j).run (2 * k + 4 + 1)
      ⟨.lk (2 * k + 4), wallLeft M, hs, R⟩
      = ⟨.done, [], hs, preCell M ++ (hs :: R)⟩ := by
  have hne : ∀ c, 1 ≤ c → ((.lk c : StQ k) ≠ (padLTM M W j).accept) := by
    intro c _ h; rw [padLTM_accept] at h; cases h
  have hne' : ∀ c, 1 ≤ c → ((.lk c : StQ k) ≠ (padLTM M W j).reject) := by
    intro c _ h; rw [padLTM_reject] at h; cases h
  have hδ : ∀ (c : ℕ) (g : ΓH), 1 ≤ c →
      (padLTM M W j).δ (.lk c) g = (.lk (c - 1), g, Dir.left) := by
    intro c g hc
    rw [show c = (c - 1) + 1 from by omega]
    exact dqLkSucc M W j (c - 1) g
  have hne0 : (.lk 0 : StQ k) ≠ (padLTM M W j).accept := by
    rw [padLTM_accept]; intro h; cases h
  have hne0' : (.lk 0 : StQ k) ≠ (padLTM M W j).reject := by
    rw [padLTM_reject]; intro h; cases h
  rw [show 2 * k + 4 + 1 = (2 * k + 4) + 1 from rfl, TM.run_add,
    show wallLeft M = (preCell M).reverse ++ (hs :: ([] : List ΓH)) from by
      simp [wallLeft],
    writeL (padLTM M W j) (fun c => (.lk c : StQ k)) hne hne' hδ (2 * k + 4) (by omega)
      (preCell M).reverse (by rw [List.length_reverse, preCell_length]; omega) hs [] R hs]
  simp only [List.reverse_reverse]
  exact qStepS M W j (S := preCell M ++ (hs :: R)) hne0 hne0' (dqLkZero M W j hs) []

/-! ## B.4 步数闭式与主定理 -/

theorem lw_add (W j : ℕ) (hj : 3 ≤ j) : lw W j + 2 * W = j * W := by
  show (j - 2) * W + 2 * W = j * W
  rw [← Nat.add_mul]
  congr 1
  omega

/-- 左侧插垫机总步数。 -/
def padLSteps (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) : ℕ :=
  4 * k + 11 * W + 2 * j * W + 5 * W * vs.length
    + (3 * W + W * vs.length + 1) * (2 * lw W j + 1) + 22

/-- **左侧插垫机主定理**（`3 ≤ j`；`j = 2` 见 `TOutPadL_two`）。 -/
theorem padL_run (M : TM (Fin k) (Fin K)) (W j : ℕ) (v₀ : ℕ) (vs : List ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W)
    (hvs : ∀ v ∈ vs, v + 2 ≤ W) (hj : 3 ≤ j) :
    (padLTM M W j).run (padLSteps M W j v₀ vs) ⟨.walk, [], hs, TOut M W v₀ vs⟩
      = ⟨.done, [], hs, TOutPadL M W j v₀ vs⟩ := by
  set S := cellRegion M W v₀ vs with hSdef
  set pat := cellsBlank M W j with hpatdef
  set A2 := cbody W v₀ ++ cellsOf W vs with hA2def
  have hSne : S ≠ [] := cellRegion_ne_nil M W v₀ vs
  have hS_nm : hs ∉ S := hs_notMem_cellRegion M W v₀ vs
  have hSlen : S.length = 3 * W + W * vs.length := cellRegion_length M W v₀ vs hK hv₀ hvs
  have hpatlen : pat.length = j * W := cellsBlank_length M W j hK
  have hpat_nm : hs ∉ pat := hs_notMem_cellsBlank M W j
  have hA2_nm : hs ∉ A2 := by
    rw [hA2def]; simp only [List.mem_append, not_or]
    exact ⟨hs_notMem_cbody W v₀, hs_notMem_cellsOf W vs⟩
  have hcblen : (cbody W v₀).length = W - 1 := cbody_length W v₀ (by omega)
  have hA2len : A2.length = W - 1 + W * vs.length := by
    rw [hA2def, List.length_append, hcblen, cellsOfLen W vs hvs]
  have hlw1 : 1 ≤ lw W j := by
    show 1 ≤ (j - 2) * W
    have h1 : 1 ≤ j - 2 := by omega
    calc 1 = 1 * 1 := by ring
      _ ≤ (j - 2) * W := Nat.mul_le_mul h1 (by omega)
  have hHead : S = cellP M W ++ cellP M W ++ hhd :: A2 := by
    rw [hSdef, hA2def]; simp [cellRegion, headcell, List.append_assoc]
  have hsteps : padLSteps M W j v₀ vs
      = ((preCell M ++ hs :: S).length + 2) + ((S.length + 1)
        + ((shiftSteps (lw W j) S + 1) + (1 + ((pat.length + 2)
        + ((A2.length + 2) + ((pat.length + (A2.length + 1) + 2) + (2 * k + 4 + 1))))))) := by
    simp only [padLSteps, shiftSteps, List.length_append, List.length_cons,
      preCell_length, hSlen, hpatlen, hA2len]
    ring_nf
    omega
  -- 各相
  have s1 : (padLTM M W j).run ((preCell M ++ hs :: S).length + 2)
      ⟨.walk, [], hs, preCell M ++ hs :: S ++ [hm]⟩
      = ⟨.homeSh, S.dropLast.reverse ++ (hs :: ((preCell M).reverse ++ [hs])),
          S.getLast hSne, [hs]⟩ := by
    have h := walk_hm_gen M W j (preCell M ++ [hs]) S hSne
      (by
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨hm_notMem_preCell M, fun h => hs_ne_hm h.symm⟩)
      (hm_notMem_cellRegion M W v₀ vs)
    have hind : preCell M ++ hs :: S = (preCell M ++ [hs]) ++ S := by simp
    have hout : ((preCell M ++ [hs]) ++ S.dropLast).reverse ++ [hs]
        = S.dropLast.reverse ++ (hs :: ((preCell M).reverse ++ [hs])) := by simp
    rw [hind, h, hout]
  have s2 := homeSh_run M W j S (wallLeft M) hS_nm hSne
  have s3 := qShPhase M W j hlw1 (wallLeft M) S hS_nm
  have s4a : (padLTM M W j).run 1
      ⟨.bw, wallLeft M, hs, List.replicate (lw W j) hz ++ S ++ [hs]⟩
      = ⟨.wr pat, hs :: wallLeft M, hz,
          List.replicate (lw W j - 1) hz ++ cellP M W ++ cellP M W ++ hhd :: (A2 ++ [hs])⟩ := by
    have hne : (.bw : StQ k) ≠ (padLTM M W j).accept := by
      rw [padLTM_accept]; intro h; cases h
    have hne' : (.bw : StQ k) ≠ (padLTM M W j).reject := by
      rw [padLTM_reject]; intro h; cases h
    have hrep : List.replicate (lw W j) hz = hz :: List.replicate (lw W j - 1) hz :=
      repW hlw1
    have hsplit : S = cellP M W ++ cellP M W ++ hhd :: A2 := hHead
    have hin : (⟨.bw, wallLeft M, hs, List.replicate (lw W j) hz ++ S ++ [hs]⟩
        : Cfg (StQ k) ΓH)
        = ⟨.bw, wallLeft M, hs,
            hz :: (List.replicate (lw W j - 1) hz ++ (cellP M W ++ cellP M W ++ hhd :: A2)
              ++ [hs])⟩ := by
      rw [hrep, hsplit]
      simp only [List.cons_append, List.append_assoc]
    rw [hin]
    rw [qStepR M W j (a := hs) (a' := hs) (b := hz)
      (S := List.replicate (lw W j - 1) hz ++ (cellP M W ++ cellP M W ++ hhd :: A2) ++ [hs])
      hne hne' (dqBw M W j hs) (wallLeft M)]
    simp only [List.cons_append, List.append_assoc, hpatdef]
  have s4b : (padLTM M W j).run (pat.length + 2)
      ⟨.wr pat, hs :: wallLeft M, hz,
        List.replicate (lw W j - 1) hz ++ (cellP M W ++ cellP M W ++ hhd :: A2) ++ [hs]⟩
      = ⟨.findTail, pat.reverse ++ (hs :: wallLeft M), hhd, A2 ++ [hs]⟩ := by
    have hB : (List.replicate (lw W j - 1) hz ++ cellP M W ++ cellP M W).length + 1
        = pat.length := by
      simp only [List.length_append, List.length_replicate, cellP_length M hK, hpatlen]
      have := lw_add W j hj
      omega
    have h := qWr_run M W j pat (by
        intro hcon
        have : pat.length = 0 := by rw [hcon]; rfl
        rw [hpatlen] at this; omega)
      (List.replicate (lw W j - 1) hz ++ cellP M W ++ cellP M W) hB
      (hs :: wallLeft M) hz hhd (A2 ++ [hs])
    simpa only [List.append_assoc, List.cons_append] using h
  have s4b' : (padLTM M W j).run (pat.length + 2)
      ⟨.wr pat, hs :: wallLeft M, hz,
        List.replicate (lw W j - 1) hz ++ cellP M W ++ cellP M W ++ hhd :: (A2 ++ [hs])⟩
      = ⟨.findTail, pat.reverse ++ hs :: wallLeft M, hhd, A2 ++ [hs]⟩ := by
    simpa only [List.append_assoc, List.cons_append] using s4b
  have s5 := findTail_run M W j (pat.reverse ++ (hs :: wallLeft M)) A2 hA2_nm
  have s6 := homeLk_run M W j (wallLeft M) (pat ++ (hhd :: A2))
    (by
      simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hpat_nm, hs_ne_hhd, hA2_nm⟩)
  have s6' : (padLTM M W j).run (pat.length + (A2.length + 1) + 2)
      ⟨.homeLk, A2.reverse ++ hhd :: (pat.reverse ++ hs :: wallLeft M), hm, []⟩
      = ⟨.lk (2 * k + 4), wallLeft M, hs, pat ++ hhd :: A2 ++ [hm]⟩ := by
    have h := s6
    rw [show (pat ++ (hhd :: A2)).length = pat.length + (A2.length + 1) from by
      simp only [List.length_append, List.length_cons]] at h
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.cons_append, List.append_assoc] using h
  have s7 := lk_home_q M W j (pat ++ hhd :: A2 ++ [hm])
  have key : (padLTM M W j).run (padLSteps M W j v₀ vs)
      ⟨.walk, [], hs, TOut M W v₀ vs⟩
      = ⟨.done, [], hs, TOutPadL M W j v₀ vs⟩ := by
    have hin : TOut M W v₀ vs = preCell M ++ hs :: S ++ [hm] := by
      rw [TOut_eq_region_hm, hSdef]
    rw [hin, hsteps]
    conv_lhs => rw [TM.run_add]
    rw [s1]
    rw [show (preCell M).reverse ++ [hs] = wallLeft M from rfl]
    conv_lhs => rw [TM.run_add]
    rw [s2]
    conv_lhs => rw [TM.run_add]
    rw [s3]
    conv_lhs => rw [TM.run_add]
    rw [s4a]
    conv_lhs => rw [TM.run_add]
    rw [s4b']
    conv_lhs => rw [TM.run_add]
    rw [s5]
    conv_lhs => rw [TM.run_add]
    rw [s6']
    rw [s7]
    rw [TOutPadL_eq_region, hpatdef, hA2def]
    simp only [headcell, List.cons_append, List.append_assoc]
  exact key

/-- 左侧插垫机步数实测：`k=K=1, W=5, j=3, vs=[]` → 287。 -/
example : padLSteps M1p 5 3 0 [] = 287 := by decide

/-- 真表实测：`k=K=1, W=5, j=3, vs=[]`，287 步整条跑到终点（左补 3 格空白）。 -/
example : (padLTM M1p 5 3).run 287 ⟨.walk, [], hs, TOut M1p 5 0 []⟩
    = ⟨.done, [], hs, TOutPadL M1p 5 3 0 []⟩ := by decide

/-- 真表实测：`vs=[1]`，`j=3` → 进 `TOutPadL` 收尾。 -/
example : (padLTM M1p 5 3).run (padLSteps M1p 5 3 0 [1]) ⟨.walk, [], hs, TOut M1p 5 0 [1]⟩
    = ⟨.done, [], hs, TOutPadL M1p 5 3 0 [1]⟩ := by decide

end PadGrow
end PvsNP
