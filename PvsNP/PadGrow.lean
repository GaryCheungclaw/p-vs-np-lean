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

end PadGrow
end PvsNP
