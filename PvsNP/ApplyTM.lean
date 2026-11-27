import PvsNP.ApplyTMWalk

/-!
# S4 写符号 + 挪头标：`applyTM`

按 `NOTES_S4_LAYOUT.md` 的布局：配置段 = 定宽 `W` 的格数组，头格占位写 `hhd = 6`（全带唯一）。

```
物理左→右：  … 状态段 | hs | 格₀ 格₁ … 格ₙ | hm | 表项区 …
格 (v, 非头) = hz  :: ho^(v+1) ++ hz^(W−v−2)
格 (v, 头)   = hhd :: ho^(v+1) ++ hz^(W−v−2)
```

机器四个相位：`.scan`（右行撞 `hhd`，写占位）→ `.wr`（覆写格体 `W−1` 位）→
方向步（`right`：下一格首写 `hhd`；`stay`：占位已是 `hhd`；`left`：`.seekL 2W` 后写 `hhd`）
→ `.home`（左行撞 `hs`）。

主规格步数（`S := |cellsL|`）：`2·S + 2W + {4,5,4}` —— 任务要求的 `C + 系数·S` 形状。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace ApplyTM

open PvsNP.HeadTM3

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 头标与格子 -/

/-- 头标：`ΓH` 的 `6`。格子字母表 `{hz,ho}`、表段 `{ho,hz,hx,hm,hw}`、副本区 `{hw,2,4,hs}` 都不含它。 -/
abbrev hhd : ΓH := 6

theorem hhd_ne_hz : hhd ≠ hz := by decide
theorem hhd_ne_ho : hhd ≠ ho := by decide
theorem hhd_ne_hs : hhd ≠ hs := by decide
theorem hs_ne_hhd : hs ≠ hhd := fun h => hhd_ne_hs h.symm
theorem hs_ne_ho : hs ≠ ho := by decide

/-- 格体（后 `W−1` 位）：一元 `ho^(v+1)` + 填充 `hz^(W−v−2)`。 -/
def cbody (W v : ℕ) : List ΓH := List.replicate (v + 1) ho ++ List.replicate (W - (v + 2)) hz

/-- 普通格。 -/
def cell (W v : ℕ) : List ΓH := hz :: cbody W v

/-- 头格。 -/
def headcell (W v : ℕ) : List ΓH := hhd :: cbody W v

/-- 一串格的物理拼接。 -/
def cellsOf (W : ℕ) (vs : List ℕ) : List ΓH := vs.flatMap (cell W)

theorem cbody_cons (W v : ℕ) :
    cbody W v = ho :: (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) := by
  simp [cbody, List.replicate_succ]

theorem cbody_length (W v : ℕ) (h : v + 2 ≤ W) : (cbody W v).length = W - 1 := by
  simp [cbody]; omega

theorem hhd_notMem_cbody (W v : ℕ) : hhd ∉ cbody W v := by
  simp only [cbody]
  intro h
  rcases List.mem_append.mp h with h1 | h1
  · exact hhd_ne_ho (List.eq_of_mem_replicate h1)
  · exact hhd_ne_hz (List.eq_of_mem_replicate h1)

theorem hs_notMem_cbody (W v : ℕ) : hs ∉ cbody W v := by
  simp only [cbody]
  intro h
  rcases List.mem_append.mp h with h1 | h1
  · exact hs_ne_ho (List.eq_of_mem_replicate h1)
  · exact hs_ne_hz (List.eq_of_mem_replicate h1)

theorem hhd_notMem_cell (W v : ℕ) : hhd ∉ cell W v := by
  simp only [cell]
  intro h
  rcases List.mem_cons.mp h with h1 | h1
  · exact hhd_ne_hz h1
  · exact hhd_notMem_cbody W v h1

theorem hs_notMem_cell (W v : ℕ) : hs ∉ cell W v := by
  simp only [cell]
  intro h
  rcases List.mem_cons.mp h with h1 | h1
  · exact hs_ne_hz h1
  · exact hs_notMem_cbody W v h1

theorem hhd_notMem_cellsOf (W : ℕ) : ∀ vs : List ℕ, hhd ∉ cellsOf W vs
  | [] => by simp [cellsOf]
  | v :: vs => by
    simp only [cellsOf, List.flatMap_cons]
    intro h
    rcases List.mem_append.mp h with h1 | h1
    · exact hhd_notMem_cell W v h1
    · exact hhd_notMem_cellsOf W vs h1

theorem hs_notMem_cellsOf (W : ℕ) : ∀ vs : List ℕ, hs ∉ cellsOf W vs
  | [] => by simp [cellsOf]
  | v :: vs => by
    simp only [cellsOf, List.flatMap_cons]
    intro h
    rcases List.mem_append.mp h with h1 | h1
    · exact hs_notMem_cell W v h1
    · exact hs_notMem_cellsOf W vs h1

theorem cellsOf_append (W : ℕ) (a b : List ℕ) :
    cellsOf W (a ++ b) = cellsOf W a ++ cellsOf W b := by
  simp [cellsOf, List.flatMap_append]

theorem cellsOf_singleton (W : ℕ) (v : ℕ) : cellsOf W [v] = cell W v := by
  simp [cellsOf]

/-! ## 2. 机器 -/

/-- 状态：`halt`（= accept = reject）、扫头标、覆写格体、左行寻上一格、回墙。 -/
inductive St : Type where
  | halt
  | scan
  | wr (c : ℕ)
  | seekL (c : ℕ)
  | home
  deriving DecidableEq

/-- 覆写格体时第 `c` 步（还剩 `c` 位）写的符号。 -/
def wsym (W g' : ℕ) (c : ℕ) : ΓH := if c ≤ W - (g' + 2) then hz else ho

/-- 占位：`stay` 是头格，其它是普通格。 -/
def aph (d : Dir) : ΓH := if d = Dir.stay then hhd else hz

/-- 转移表。 -/
def aδ (W g' : ℕ) (d : Dir) : St → ΓH → St × ΓH × Dir
  | .halt, g => (.halt, g, Dir.stay)
  | .scan, g =>
      if g = hhd then (.wr (W - 1), aph d, Dir.right) else (.scan, g, Dir.right)
  | .wr c, g =>
      if c = 0 then
        (match d with
         | Dir.right => (.home, hhd, Dir.right)
         | Dir.stay => (.home, g, Dir.stay)
         | Dir.left => (.seekL (2 * W), g, Dir.stay))
      else (.wr (c - 1), wsym W g' c, Dir.right)
  | .seekL c, g => if c = 0 then (.home, hhd, Dir.left) else (.seekL (c - 1), g, Dir.left)
  | .home, g => if g = hs then (.halt, hs, Dir.stay) else (.home, g, Dir.left)

/-- 写符号 + 挪头标机。 -/
def applyTM (W g' : ℕ) (d : Dir) : TM St ΓH where
  start := .scan
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := aδ W g' d

theorem applyTM_blank (W g' : ℕ) (d : Dir) : (applyTM W g' d).blank = hz := rfl

theorem applyTM_accept (W g' : ℕ) (d : Dir) : (applyTM W g' d).accept = St.halt := rfl

/-! ## 3. 转移表 -/

theorem dScanHit (W g' : ℕ) (d : Dir) :
    (applyTM W g' d).δ St.scan hhd = (St.wr (W - 1), aph d, Dir.right) := by
  simp [applyTM, aδ]

theorem dScanOther (W g' : ℕ) (d : Dir) (g : ΓH) (h : g ≠ hhd) :
    (applyTM W g' d).δ St.scan g = (St.scan, g, Dir.right) := by
  simp [applyTM, aδ, h]

theorem dWrPos (W g' : ℕ) (d : Dir) (c : ℕ) (hc : c ≠ 0) (g : ΓH) :
    (applyTM W g' d).δ (St.wr c) g = (St.wr (c - 1), wsym W g' c, Dir.right) := by
  simp [applyTM, aδ, hc]

theorem dWrZeroRight (W g' : ℕ) (g : ΓH) :
    (applyTM W g' Dir.right).δ (St.wr 0) g = (St.home, hhd, Dir.right) := by
  simp [applyTM, aδ]

theorem dWrZeroStay (W g' : ℕ) (g : ΓH) :
    (applyTM W g' Dir.stay).δ (St.wr 0) g = (St.home, g, Dir.stay) := by
  simp [applyTM, aδ]

theorem dWrZeroLeft (W g' : ℕ) (g : ΓH) :
    (applyTM W g' Dir.left).δ (St.wr 0) g = (St.seekL (2 * W), g, Dir.stay) := by
  simp [applyTM, aδ]

theorem dSeekLPos (W g' : ℕ) (d : Dir) (c : ℕ) (hc : c ≠ 0) (g : ΓH) :
    (applyTM W g' d).δ (St.seekL c) g = (St.seekL (c - 1), g, Dir.left) := by
  simp [applyTM, aδ, hc]

theorem dSeekLZero (W g' : ℕ) (d : Dir) (g : ΓH) :
    (applyTM W g' d).δ (St.seekL 0) g = (St.home, hhd, Dir.left) := by
  simp [applyTM, aδ]

theorem dHomeWall (W g' : ℕ) (d : Dir) :
    (applyTM W g' d).δ St.home hs = (St.halt, hs, Dir.stay) := by
  simp [applyTM, aδ]

theorem dHomeOther (W g' : ℕ) (d : Dir) (g : ΓH) (h : g ≠ hs) :
    (applyTM W g' d).δ St.home g = (St.home, g, Dir.left) := by
  simp [applyTM, aδ, h]

/-! ## 4. 格体覆写后的左带形状 -/

theorem wsym_hz {W g' : ℕ} {c : ℕ} (h : c ≤ W - (g' + 2)) : wsym W g' c = hz := by
  simp [wsym, h]

theorem wsym_ho {W g' : ℕ} {c : ℕ} (h : ¬ c ≤ W - (g' + 2)) : wsym W g' c = ho := by
  simp [wsym, h]

/-- **格体覆写的结果**：`written (wsym W g') (W−1) = hz^(W−g'−2) ++ ho^(g'+1)`。 -/
theorem written_wsym (W g' : ℕ) (hW : 1 ≤ W) (hg : g' + 3 ≤ W) :
    written (wsym W g') (W - 1)
      = List.replicate (W - (g' + 2)) hz ++ List.replicate (g' + 1) ho := by
  set c := W - (g' + 2) with hc
  have hkey : c + (g' + 1) = W - 1 := by omega
  have h1 : ∀ k, k ≤ c → written (wsym W g') k = List.replicate k hz := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ j ih =>
      intro hk
      have hj : j ≤ c := by omega
      show written (wsym W g') j ++ [wsym W g' (j + 1)] = List.replicate (j + 1) hz
      rw [ih hj, wsym_hz (by omega), List.replicate_succ']
  have h2 : ∀ j, j ≤ g' + 1 →
      written (wsym W g') (c + j) = List.replicate c hz ++ List.replicate j ho := by
    intro j
    induction j with
    | zero => intro _; simpa using h1 c (by omega)
    | succ k ih =>
      intro hk
      have hk' : k ≤ g' + 1 := by omega
      have hstep : c + (k + 1) = (c + k) + 1 := rfl
      rw [hstep]
      show written (wsym W g') (c + k) ++ [wsym W g' ((c + k) + 1)]
        = List.replicate c hz ++ List.replicate (k + 1) ho
      rw [ih hk', wsym_ho (by omega), List.replicate_succ', List.append_assoc]
  rw [show W - 1 = c + (g' + 1) from by omega, h2 (g' + 1) (by omega), hc]

theorem written_wsym_rev (W g' : ℕ) (hW : 1 ≤ W) (hg : g' + 3 ≤ W) :
    (written (wsym W g') (W - 1)).reverse
      = List.replicate (g' + 1) ho ++ List.replicate (W - (g' + 2)) hz := by
  rw [written_wsym W g' hW hg, List.reverse_append, rev_rep, rev_rep]

/-- 格体覆写后的整格（含占位 `ph`）。 -/
theorem cell_rev (W g' : ℕ) (ph : ΓH) (hW : 1 ≤ W) (hg : g' + 3 ≤ W) :
    (written (wsym W g') (W - 1) ++ [ph]).reverse
      = ph :: (List.replicate (g' + 1) ho ++ List.replicate (W - (g' + 2)) hz) := by
  rw [List.reverse_append, written_wsym_rev W g' hW hg, List.reverse_singleton,
    List.singleton_append]


/-! ## 5. 主规格（`right` / `stay`） -/

/-- `dir = right`：写新值到当前格、头标移到**右邻格**首符号、回 `hs`。
步数 `2·|cellsL| + 2W + 5`。 -/
theorem applyTM_right (W g' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (applyTM W g' Dir.right).run (2 * (cellsOf W vsL).length + 2 * W + 5)
      ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.halt, L1, hs, cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  have hne : ∀ c : ℕ, 1 ≤ c → St.wr c ≠ (applyTM W g' Dir.right).accept := by
    intro c _ h; cases h
  have hsw : ∀ k : ℕ, wsym W g' k ≠ hs := by
    intro k
    by_cases h : k ≤ W - (g' + 2)
    · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
    · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm
  -- (1) 扫到头标，写占位
  have h1 : (applyTM W g' Dir.right).run ((cellsOf W vsL).length + 2)
      ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.wr (W - 1), hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hform : cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
        = cellsOf W vsL ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [headcell]
    rw [hform,
      walkHit (applyTM W g' Dir.right) hhd St.scan (St.wr (W - 1)) (aph Dir.right) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => dScanOther W g' Dir.right g hg) (dScanHit W g' Dir.right)
        (cellsOf W vsL) (hhd_notMem_cellsOf W vsL) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    rfl
  -- (2) 覆写格体
  have h2 : (applyTM W g' Dir.right).run (W - 1)
      ⟨St.wr (W - 1), hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.wr 0, written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length = (W - 1) - 1 := by
      simp; omega
    have htap : List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest
        = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
          ++ hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [cell, List.append_assoc]
    rw [htap,
      writePat (applyTM W g' Dir.right) (wsym W g') St.wr hne hne
        (fun c g hc => dWrPos W g' Dir.right c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  -- (3) 方向步
  have h3 : (applyTM W g' Dir.right).run 1
      ⟨St.wr 0, written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.home, hhd :: (written (wsym W g') (W - 1)
            ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)))), ho,
          List.replicate u ho ++ List.replicate (W - (u + 2)) hz ++ cellsOf W vsR ++ hm :: rest⟩ := by
    rw [stepOf (applyTM W g' Dir.right) (St.wr 0) St.home hz hhd Dir.right
        (by intro h; cases h) (by intro h; cases h) (dWrZeroRight W g' hz)
        (written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))))
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
  -- (4) 回墙
  have hnotmem : hs ∉ (hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))) := by
    intro h
    rcases List.mem_cons.mp h with h1 | h1
    · exact hs_ne_hhd h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact written_notMem (wsym W g') hs hsw (W - 1) h2
      · rcases List.mem_cons.mp h2 with h3 | h3
        · exact hs_ne_hz h3
        · exact hs_notMem_cellsOf W vsL (List.mem_reverse.mp h3)
  have h4 := walkHomeL (applyTM W g' Dir.right) hs St.home St.halt
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dHomeOther W g' Dir.right g hg) (dHomeWall W g' Dir.right)
    (hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse)))
    hnotmem ho (fun h => hs_ne_ho h.symm) L1
    (List.replicate u ho ++ List.replicate (W - (u + 2)) hz ++ cellsOf W vsR ++ hm :: rest)
  have hlenA : (hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))).length
      = W + (cellsOf W vsL).length + 1 := by
    simp [written_length]; omega
  rw [show 2 * (cellsOf W vsL).length + 2 * W + 5
      = ((cellsOf W vsL).length + 2)
        + ((W - 1) + (1 + ((hhd :: (written (wsym W g') (W - 1)
            ++ (hz :: (cellsOf W vsL).reverse))).length + 2))) from by rw [hlenA]; omega,
    TM.run_add (M := applyTM W g' Dir.right) ((cellsOf W vsL).length + 2)
      ((W - 1) + (1 + ((hhd :: (written (wsym W g') (W - 1)
        ++ (hz :: (cellsOf W vsL).reverse))).length + 2))),
    h1,
    TM.run_add (M := applyTM W g' Dir.right) (W - 1)
      (1 + ((hhd :: (written (wsym W g') (W - 1)
        ++ (hz :: (cellsOf W vsL).reverse))).length + 2)),
    h2,
    TM.run_add (M := applyTM W g' Dir.right) 1
      ((hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))).length + 2),
    h3,
    show (hhd :: (written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)))))
        = (hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))) ++ (hs :: L1) from by
      simp [List.append_assoc],
    h4]
  rw [show (hhd :: (written (wsym W g') (W - 1) ++ (hz :: (cellsOf W vsL).reverse))).reverse
        ++ (ho :: (List.replicate u ho ++ List.replicate (W - (u + 2)) hz
            ++ cellsOf W vsR ++ hm :: rest))
      = cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: rest from by
    rw [List.reverse_cons, List.reverse_append, List.reverse_cons, List.reverse_reverse,
      written_wsym_rev W g' (by omega) hWg]
    simp [cell, cbody, headcell, List.replicate_succ, List.append_assoc]]

/-- `dir = stay`：写新值、占位改成头标（位置不动）、回 `hs`。步数 `2·|cellsL| + 2W + 4`。 -/
theorem applyTM_stay (W g' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (applyTM W g' Dir.stay).run (2 * (cellsOf W vsL).length + 2 * W + 4)
      ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.halt, L1, hs, cellsOf W vsL ++ headcell W g' ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  have hne : ∀ c : ℕ, 1 ≤ c → St.wr c ≠ (applyTM W g' Dir.stay).accept := by
    intro c _ h; cases h
  have hsw : ∀ k : ℕ, wsym W g' k ≠ hs := by
    intro k
    by_cases h : k ≤ W - (g' + 2)
    · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
    · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm
  have h1 : (applyTM W g' Dir.stay).run ((cellsOf W vsL).length + 2)
      ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.wr (W - 1), hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hform : cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
        = cellsOf W vsL ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [headcell]
    rw [hform,
      walkHit (applyTM W g' Dir.stay) hhd St.scan (St.wr (W - 1)) (aph Dir.stay) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => dScanOther W g' Dir.stay g hg) (dScanHit W g' Dir.stay)
        (cellsOf W vsL) (hhd_notMem_cellsOf W vsL) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    rfl
  have h2 : (applyTM W g' Dir.stay).run (W - 1)
      ⟨St.wr (W - 1), hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.wr 0, written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length = (W - 1) - 1 := by
      simp; omega
    have htap : List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest
        = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
          ++ hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [cell, List.append_assoc]
    rw [htap,
      writePat (applyTM W g' Dir.stay) (wsym W g') St.wr hne hne
        (fun c g hc => dWrPos W g' Dir.stay c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  have h3 : (applyTM W g' Dir.stay).run 1
      ⟨St.wr 0, written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.home, written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    rw [stepOf (applyTM W g' Dir.stay) (St.wr 0) St.home hz hz Dir.stay
        (by intro h; cases h) (by intro h; cases h) (dWrZeroStay W g' hz)
        (written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))))
        (cbody W u ++ cellsOf W vsR ++ hm :: rest),
      mvStay]
  have hnotmem : hs ∉ (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)) := by
    intro h
    rcases List.mem_append.mp h with h2 | h2
    · exact written_notMem (wsym W g') hs hsw (W - 1) h2
    · rcases List.mem_cons.mp h2 with h3 | h3
      · exact hs_ne_hhd h3
      · exact hs_notMem_cellsOf W vsL (List.mem_reverse.mp h3)
  have h4 := walkHomeL (applyTM W g' Dir.stay) hs St.home St.halt
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dHomeOther W g' Dir.stay g hg) (dHomeWall W g' Dir.stay)
    (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse))
    hnotmem hz (fun h => hs_ne_hz h.symm) L1
    (cbody W u ++ cellsOf W vsR ++ hm :: rest)
  have hlenA : (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).length
      = W + (cellsOf W vsL).length := by
    simp [written_length]; omega
  rw [show 2 * (cellsOf W vsL).length + 2 * W + 4
      = ((cellsOf W vsL).length + 2)
        + ((W - 1) + (1 + ((written (wsym W g') (W - 1)
            ++ (hhd :: (cellsOf W vsL).reverse)).length + 2))) from by rw [hlenA]; omega,
    TM.run_add (M := applyTM W g' Dir.stay) ((cellsOf W vsL).length + 2)
      ((W - 1) + (1 + ((written (wsym W g') (W - 1)
        ++ (hhd :: (cellsOf W vsL).reverse)).length + 2))),
    h1,
    TM.run_add (M := applyTM W g' Dir.stay) (W - 1)
      (1 + ((written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).length + 2)),
    h2,
    TM.run_add (M := applyTM W g' Dir.stay) 1
      ((written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).length + 2),
    h3,
    show (written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))))
        = (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)) ++ (hs :: L1) from by
      simp [List.append_assoc],
    h4]
  rw [show (written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).reverse
        ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest))
      = cellsOf W vsL ++ headcell W g' ++ cell W u ++ cellsOf W vsR ++ hm :: rest from by
    rw [List.reverse_append, List.reverse_cons, List.reverse_reverse,
      written_wsym_rev W g' (by omega) hWg]
    simp [cell, cbody, headcell, List.replicate_succ, List.append_assoc]]


/-! ## 6. 主规格（`left`） -/

theorem cell_length (W v : ℕ) (h : v + 2 ≤ W) : (cell W v).length = W := by
  simp [cell, cbody]; omega

theorem cellsOf_ne_nil (W : ℕ) (vs : List ℕ) (h : vs ≠ []) : cellsOf W vs ≠ [] := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs => simp [cellsOf, cell]

/-- `dir = left`：写新值到当前格、头标移到**左邻格**首符号、回 `hs`。步数 `2·|cellsL| + 2W + 4`。
（要求头格左边还有格：`vsL' ≠ []`，否则头标会走到墙 `hs` 上。） -/
theorem applyTM_left (W g' v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hw : w + 2 ≤ W) (hne0 : vsL' ≠ []) :
    (applyTM W g' Dir.left).run (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4)
      ⟨St.scan, L1, hs, cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
      = ⟨St.halt, L1, hs, cellsOf W vsL' ++ headcell W w ++ cell W g' ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩ := by
  have hne : ∀ c : ℕ, 1 ≤ c → St.wr c ≠ (applyTM W g' Dir.left).accept := by
    intro c _ h; cases h
  have hneS : ∀ c : ℕ, 1 ≤ c → St.seekL c ≠ (applyTM W g' Dir.left).accept := by
    intro c _ h; cases h
  have hsw : ∀ k : ℕ, wsym W g' k ≠ hs := by
    intro k
    by_cases h : k ≤ W - (g' + 2)
    · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
    · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm
  have hcl : (cell W w).length = W := cell_length W w hw
  have hC0 : (cellsOf W (vsL' ++ [w])).length = (cellsOf W vsL').length + W := by
    rw [cellsOf_append, cellsOf_singleton, List.length_append, hcl]
  have hrev1 : (cellsOf W (vsL' ++ [w])).reverse
      = (cbody W w).reverse ++ [hz] ++ (cellsOf W vsL').reverse := by
    rw [cellsOf_append, cellsOf_singleton, cell, List.reverse_append, List.reverse_cons,
      List.append_assoc]
  -- (1) 扫到头标
  have h1 : (applyTM W g' Dir.left).run ((cellsOf W (vsL' ++ [w])).length + 2)
      ⟨St.scan, L1, hs, cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
      = ⟨St.wr (W - 1), hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hform : cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
        = cellsOf W (vsL' ++ [w]) ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [headcell]
    rw [hform,
      walkHit (applyTM W g' Dir.left) hhd St.scan (St.wr (W - 1)) (aph Dir.left) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => dScanOther W g' Dir.left g hg) (dScanHit W g' Dir.left)
        (cellsOf W (vsL' ++ [w])) (hhd_notMem_cellsOf W _) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    rfl
  -- (2) 覆写格体
  have h2 : (applyTM W g' Dir.left).run (W - 1)
      ⟨St.wr (W - 1), hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.wr 0, written (wsym W g') (W - 1)
            ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length = (W - 1) - 1 := by
      simp; omega
    have htap : List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest
        = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
          ++ hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [cell, List.append_assoc]
    rw [htap,
      writePat (applyTM W g' Dir.left) (wsym W g') St.wr hne hne
        (fun c g hc => dWrPos W g' Dir.left c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  -- (3) 方向步：转 .seekL (2W)，不动
  have h3 : (applyTM W g' Dir.left).run 1
      ⟨St.wr 0, written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.seekL (2 * W), written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    rw [stepOf (applyTM W g' Dir.left) (St.wr 0) (St.seekL (2 * W)) hz hz Dir.stay
        (by intro h; cases h) (by intro h; cases h) (dWrZeroLeft W g' hz)
        (written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))))
        (cbody W u ++ cellsOf W vsR ++ hm :: rest),
      mvStay]
  -- (4) 左行 2W 步，落到上一格占位
  have h4 : (applyTM W g' Dir.left).run (2 * W)
      ⟨St.seekL (2 * W), written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨St.seekL 0, (cellsOf W vsL').reverse ++ (hs :: L1), hz,
          cbody W w ++ [hz] ++ cbody W g' ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest))⟩ := by
    have hA : (written (wsym W g') (W - 1) ++ [hz] ++ (cbody W w).reverse).length = 2 * W - 1 := by
      simp only [List.length_append, List.length_reverse, List.length_singleton, written_length,
        cbody_length W w hw]
      omega
    have hnorm : written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse
          ++ (hs :: L1)))
        = (written (wsym W g') (W - 1) ++ [hz] ++ (cbody W w).reverse)
          ++ (hz :: ((cellsOf W vsL').reverse ++ (hs :: L1))) := by
      rw [hrev1]
      simp [List.append_assoc]
    rw [hnorm,
      writeL (applyTM W g' Dir.left) St.seekL hneS hneS
        (fun c g hc => dSeekLPos W g' Dir.left c (by omega) g) (2 * W) (by omega)
        (written (wsym W g') (W - 1) ++ [hz] ++ (cbody W w).reverse) hA
        hz ((cellsOf W vsL').reverse ++ (hs :: L1))
        (cbody W u ++ cellsOf W vsR ++ hm :: rest) hz,
      List.reverse_append, List.reverse_append, List.reverse_singleton,
      written_wsym_rev W g' (by omega) hWg]
    simp [List.append_assoc, List.reverse_reverse, cbody]
  -- (5) 在上一格首写头标
  obtain ⟨x0, r, hx0⟩ : ∃ x0 r, (cellsOf W vsL').reverse = x0 :: r := by
    cases h : (cellsOf W vsL').reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp h) (cellsOf_ne_nil W vsL' hne0)
    | cons x r => exact ⟨x, r, rfl⟩
  have h5 : (applyTM W g' Dir.left).run 1
      ⟨St.seekL 0, (cellsOf W vsL').reverse ++ (hs :: L1), hz,
        cbody W w ++ [hz] ++ cbody W g' ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest))⟩
      = ⟨St.home, r ++ (hs :: L1), x0,
          hhd :: (cbody W w ++ [hz] ++ cbody W g'
            ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest)))⟩ := by
    have hL : (cellsOf W vsL').reverse ++ (hs :: L1) = x0 :: (r ++ (hs :: L1)) := by
      rw [hx0]; rfl
    rw [hL, stepOf (applyTM W g' Dir.left) (St.seekL 0) St.home hz hhd Dir.left
        (by intro h; cases h) (by intro h; cases h) (dSeekLZero W g' Dir.left hz)
        (x0 :: (r ++ (hs :: L1)))
        (cbody W w ++ [hz] ++ cbody W g' ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest)))]
    rw [mvLeft]
  -- (6) 回墙
  have hnotmem : hs ∉ r := by
    intro h
    have hmem : hs ∈ (cellsOf W vsL').reverse := by rw [hx0]; exact List.mem_cons_of_mem x0 h
    exact hs_notMem_cellsOf W vsL' (List.mem_reverse.mp hmem)
  have hx0mem : x0 ∈ cellsOf W vsL' := by
    have hmem : x0 ∈ (cellsOf W vsL').reverse := by rw [hx0]; simp
    simpa using hmem
  have hx0ne : x0 ≠ hs := fun h => hs_notMem_cellsOf W vsL' (h ▸ hx0mem)
  have h6 := walkHomeL (applyTM W g' Dir.left) hs St.home St.halt
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dHomeOther W g' Dir.left g hg) (dHomeWall W g' Dir.left)
    r hnotmem x0 hx0ne L1
    (hhd :: (cbody W w ++ [hz] ++ cbody W g'
      ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest))))
  have hpos : 1 ≤ (cellsOf W vsL').length := by
    cases vsL' with
    | nil => exact absurd rfl hne0
    | cons v vs =>
      rw [cellsOf, List.flatMap_cons, List.length_append]
      have hv0 : 0 < (cell W v).length := by simp [cell]
      omega
  have hlenr : r.length = (cellsOf W vsL').length - 1 := by
    have h : (cellsOf W vsL').length = r.length + 1 := by
      have := congrArg List.length hx0
      simpa using this
    omega
  rw [show 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4
      = ((cellsOf W (vsL' ++ [w])).length + 2)
        + ((W - 1) + (1 + (2 * W + (1 + (r.length + 2))))) from by
      rw [hC0, hlenr]; omega,
    TM.run_add (M := applyTM W g' Dir.left) ((cellsOf W (vsL' ++ [w])).length + 2)
      ((W - 1) + (1 + (2 * W + (1 + (r.length + 2))))),
    h1,
    TM.run_add (M := applyTM W g' Dir.left) (W - 1) (1 + (2 * W + (1 + (r.length + 2)))),
    h2,
    TM.run_add (M := applyTM W g' Dir.left) 1 (2 * W + (1 + (r.length + 2))),
    h3,
    TM.run_add (M := applyTM W g' Dir.left) (2 * W) (1 + (r.length + 2)),
    h4,
    TM.run_add (M := applyTM W g' Dir.left) 1 (r.length + 2),
    h5,
    h6]
  apply congrArg (fun R : List ΓH => (⟨St.halt, L1, hs, R⟩ : Cfg St ΓH))
  have step1 : ∀ (Y : List ΓH), r.reverse ++ (x0 :: Y) = (x0 :: r).reverse ++ Y := by
    intro Y
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [step1, ← hx0, List.reverse_reverse]
  simp [headcell, cell, cbody, List.replicate_succ, List.append_assoc]

end ApplyTM
end PvsNP

#print axioms PvsNP.ApplyTM.applyTM_left
