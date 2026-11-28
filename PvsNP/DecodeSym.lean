import PvsNP.RoundTM2
import PvsNP.ClosedSafe

/-!
# D1b 头格符号解码机 `decSymTM`

外循环每轮要把**表格里当前头格的值**读回控制状态。头格在带子上写成
`ho^(v+1) hx`（`hx` = 头标），本文件造这台纯读机：扫到 `hx`、往左数 `ho`
得到 `v+1`，直接把控制状态置成 `symsel v`（**不是** `symsel (v+1)`：出口取 `c−1`），
带子一字不动、读头回到墙 `hs`。

```
左带 L（任意，原样不动） ‖ hs(读头) ‖ hz ‖ ho^(q+1) ‖ hz^n' ‖ hs ‖ table
table = cellsH vsL ++ headcellH v ++ cellsH vsR ++ hm :: rest
```

四段：

| 相 | 动作 | 步数 |
|---|---|---|
| `s0 → go2` | 写回 `hs`、右移（落到 `hz` 上） | 1 |
| `go2` | 右行撞 `hx`（沿途 `hs` 只是路过：分隔墙不停），读 `hx` 时**左移**一步（站到 `ho` 上） | `\|A''\| + 3` |
| `cnt c` | 左行数 `ho`，撞到非 `ho`（`hz` 或分隔 `hs`）停住 → `sep (c−1)` | `v + 2` |
| `sep i → goW i` | 左行跨过分隔墙 `hs`（跳过它），再左行撞墙 `hs` 停住 → `symsel i` | `b + \|segA\| + 2` |

总步数 `2·(n'+q+2) + 2·|table 里 hx 之前的格串| + 2v + 8`。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace DecodeSym

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.ClosedSafe

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-! ## 1. 字母表不等式 -/

theorem hx_ne_hz : hx ≠ hz := by decide
theorem hz_ne_hx : hz ≠ hx := fun h => hx_ne_hz h.symm
theorem hx_ne_hs : hx ≠ hs := fun h => hs_ne_hx h.symm
theorem hs_ne_ho' : hs ≠ ho := hs_ne_ho

/-! ## 2. 表格段（与 `Lookup.CfgH.encCellH` 同规约：`ho^(v+1) hz` / `ho^(v+1) hx`） -/

/-- 普通格：一元 `ho^(v+1)` + 边界 `hz`。 -/
def cellH (v : ℕ) : List ΓH := List.replicate (v + 1) ho ++ [hz]

/-- 头格：一元 `ho^(v+1)` + 头标 `hx`。 -/
def headcellH (v : ℕ) : List ΓH := List.replicate (v + 1) ho ++ [hx]

/-- 一串格子的物理拼接。 -/
def cellsH (vs : List ℕ) : List ΓH := vs.flatMap cellH

theorem cellsH_append (a b : List ℕ) : cellsH (a ++ b) = cellsH a ++ cellsH b := by
  simp [cellsH, List.flatMap_append]

theorem cellsH_concat (vs : List ℕ) (u : ℕ) :
    cellsH (vs ++ [u]) = cellsH vs ++ cellH u := by
  rw [cellsH_append]; simp [cellsH]

theorem hs_notMem_cellH (v : ℕ) : hs ∉ cellH v := by
  simp only [cellH]
  intro h
  rcases List.mem_append.mp h with h1 | h1
  · exact hs_ne_ho (List.eq_of_mem_replicate h1)
  · exact hs_ne_hz (List.mem_singleton.mp h1)

theorem hs_notMem_cellsH (vs : List ℕ) : hs ∉ cellsH vs := by
  induction vs with
  | nil => simp [cellsH]
  | cons u us ih =>
    simp only [cellsH, List.flatMap_cons]
    intro h
    rcases List.mem_append.mp h with h1 | h1
    · exact hs_notMem_cellH u h1
    · exact ih h1

theorem hx_notMem_cellH (v : ℕ) : hx ∉ cellH v := by
  simp only [cellH]
  intro h
  rcases List.mem_append.mp h with h1 | h1
  · exact hx_ne_ho (List.eq_of_mem_replicate h1)
  · exact hx_ne_hz (List.mem_singleton.mp h1)

theorem hx_notMem_cellsH (vs : List ℕ) : hx ∉ cellsH vs := by
  induction vs with
  | nil => simp [cellsH]
  | cons u us ih =>
    simp only [cellsH, List.flatMap_cons]
    intro h
    rcases List.mem_append.mp h with h1 | h1
    · exact hx_notMem_cellH u h1
    · exact ih h1

/-! ## 3. 状态与转移表 -/

/-- 状态：入口 `s0` → 右行 `go2` → 数数 `cnt c` → 跳过分隔 `sep i` → 回墙 `goW i`
→ 出口 `symsel v`。`halt` = accept = reject；`fail` 是形状不对的兜底（正确前提下不可达）。 -/
inductive StS : Type where
  | halt
  | s0
  | go2
  | cnt (c : ℕ)
  | sep (i : ℕ)
  | goW (i : ℕ)
  | symsel (v : ℕ)
  | fail
  deriving DecidableEq

/-- 转移表。`cnt` 数出的是 `v+1`，出口取 `c−1 = v`。 -/
def dsδ : StS → ΓH → StS × ΓH × Dir
  | .halt, g => (.halt, g, Dir.stay)
  | .s0, g => (.go2, hs, Dir.right)
  | .go2, g => if g = hx then (.cnt 0, hx, Dir.left) else (.go2, g, Dir.right)
  | .cnt c, g => if g = ho then (.cnt (c+1), ho, Dir.left) else (.sep (c-1), g, Dir.stay)
  | .sep i, g => if g = hs then (.goW i, hs, Dir.left) else (.sep i, g, Dir.left)
  | .goW i, g => if g = hs then (.symsel i, hs, Dir.stay) else (.goW i, g, Dir.left)
  | .symsel v, g => (.symsel v, g, Dir.stay)
  | .fail, g => (.fail, g, Dir.stay)

/-- 头格符号解码机。 -/
def decSymTM (W : ℕ) : TM StS ΓH where
  start := .s0
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := dsδ

/-! ## 4. 转移表引理 -/

theorem dS0 (W : ℕ) (g : ΓH) : (decSymTM W).δ StS.s0 g = (StS.go2, hs, Dir.right) := by
  simp [decSymTM, dsδ]

theorem dGo2Hit (W : ℕ) : (decSymTM W).δ StS.go2 hx = (StS.cnt 0, hx, Dir.left) := by
  simp [decSymTM, dsδ]

theorem dGo2Other (W : ℕ) (g : ΓH) (h : g ≠ hx) :
    (decSymTM W).δ StS.go2 g = (StS.go2, g, Dir.right) := by
  simp [decSymTM, dsδ, h]

theorem dCntHo (W : ℕ) (c : ℕ) :
    (decSymTM W).δ (StS.cnt c) ho = (StS.cnt (c+1), ho, Dir.left) := by
  simp [decSymTM, dsδ]

theorem dCntOther (W : ℕ) (c : ℕ) (g : ΓH) (h : g ≠ ho) :
    (decSymTM W).δ (StS.cnt c) g = (StS.sep (c-1), g, Dir.stay) := by
  simp [decSymTM, dsδ, h]

theorem dSepHs (W : ℕ) (i : ℕ) : (decSymTM W).δ (StS.sep i) hs = (StS.goW i, hs, Dir.left) := by
  simp [decSymTM, dsδ]

theorem dSepOther (W : ℕ) (i : ℕ) (g : ΓH) (h : g ≠ hs) :
    (decSymTM W).δ (StS.sep i) g = (StS.sep i, g, Dir.left) := by
  simp [decSymTM, dsδ, h]

theorem dGoWHs (W : ℕ) (i : ℕ) : (decSymTM W).δ (StS.goW i) hs = (StS.symsel i, hs, Dir.stay) := by
  simp [decSymTM, dsδ]

theorem dGoWOther (W : ℕ) (i : ℕ) (g : ΓH) (h : g ≠ hs) :
    (decSymTM W).δ (StS.goW i) g = (StS.goW i, g, Dir.left) := by
  simp [decSymTM, dsδ, h]

/-- 除 `halt` 外都不是接受/拒绝态。 -/
theorem ne_accept (W : ℕ) {s : StS} (h : s ≠ StS.halt) : s ≠ (decSymTM W).accept := h
theorem ne_reject (W : ℕ) {s : StS} (h : s ≠ StS.halt) : s ≠ (decSymTM W).reject := h

/-! ## 5. 第 1+2 段：从墙右行到 `hx`（中途路过分隔墙 `hs`），落在最后一个 `ho` 上 -/

/-- **扫到头标**：`s0` 一步写回 `hs` 落到 `hz` 上，随后 `go2` 右行（`hs` 只是路过），
读 `hx` 时左移一步站到 `ho` 上。右带 `hz :: (A'' ++ (ho :: hx :: tn))`、
`hx ∉ A''`，共 `|A''| + 4` 步。 -/
theorem p12_run (W : ℕ) (L tn A'' : List ΓH) (hA : hx ∉ A'') :
    (decSymTM W).run (A''.length + 4)
      ⟨StS.s0, L, hs, hz :: (A'' ++ (ho :: (hx :: tn)))⟩
    = ⟨StS.cnt 0, A''.reverse ++ (hz :: hs :: L), ho, hx :: tn⟩ := by
  have h1 : (decSymTM W).run 1
      ⟨StS.s0, L, hs, hz :: (A'' ++ (ho :: (hx :: tn)))⟩
      = ⟨StS.go2, hs :: L, hz, A'' ++ (ho :: (hx :: tn))⟩ := by
    rw [stepOf (decSymTM W) StS.s0 StS.go2 hs hs Dir.right
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dS0 W hs) L (hz :: (A'' ++ (ho :: (hx :: tn)))), mvRight]
  have hA' : hx ∉ A'' ++ [ho] := by
    intro h
    rcases List.mem_append.mp h with h1' | h1'
    · exact hA h1'
    · exact hx_ne_ho (List.mem_singleton.mp h1')
  rw [show A''.length + 4 = 1 + (A''.length + 3) from by omega,
    TM.run_add (M := decSymTM W) 1 (A''.length + 3), h1,
    show A''.length + 3 = (A'' ++ [ho]).length + 2 from by simp,
    show A'' ++ (ho :: (hx :: tn)) = (A'' ++ [ho]) ++ (hx :: tn) from by
      rw [List.append_assoc]; rfl,
    walkHit (decSymTM W) hx StS.go2 (StS.cnt 0) hx Dir.left
      (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
      (fun g hg => dGo2Other W g hg) (dGo2Hit W) (A'' ++ [ho]) hA' hz hz_ne_hx
      (hs :: L) tn,
    show (A'' ++ [ho]).reverse ++ (hz :: hs :: L)
        = ho :: (A''.reverse ++ (hz :: hs :: L)) from by
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons_append],
    mvLeft]

/-! ## 6. 第 3 段：左行数 `ho` -/

/-- **数数相**：读头在 `ho` 上、左带 `ho^m ++ (b :: L)`（即左边还有 `m` 个 `ho`，
再往左是边界 `b ≠ ho`），右带 `t`。`m + 2` 步后读头停在 `b` 上，状态 `sep (c + m)`
——数出来的是 `m + 1` 个 `ho`，出口取 `c + m = (c + m + 1) − 1`。带子原样。 -/
theorem cntL : ∀ (m : ℕ) (W : ℕ),
    ∀ (c : ℕ) (L t : List ΓH) (b : ΓH), b ≠ ho →
      (decSymTM W).run (m + 2)
        ⟨StS.cnt c, List.replicate m ho ++ (b :: L), ho, t⟩
      = ⟨StS.sep (c + m), L, b, List.replicate (m+1) ho ++ t⟩
  | 0, W, c, L, t, b, hb => by
    show (decSymTM W).run 2 ⟨StS.cnt c, b :: L, ho, t⟩
        = ⟨StS.sep c, L, b, ho :: t⟩
    rw [show 2 = 1 + 1 from rfl, TM.run_add (M := decSymTM W) 1 1,
      stepOf (decSymTM W) (StS.cnt c) (StS.cnt (c+1)) ho ho Dir.left
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dCntHo W c) (b :: L) t, mvLeft,
      stepOf (decSymTM W) (StS.cnt (c+1)) (StS.sep ((c+1)-1)) b b Dir.stay
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dCntOther W (c+1) b hb) L (ho :: t), mvStay]
    rw [show (c+1)-1 = c from by omega]
  | m + 1, W, c, L, t, b, hb => by
    have hrec := cntL m W (c+1) L (ho :: t) b hb
    rw [show m + 1 + 2 = 1 + (m + 2) from by omega,
      TM.run_add (M := decSymTM W) 1 (m + 2),
      show List.replicate (m + 1) ho ++ (b :: L)
          = ho :: (List.replicate m ho ++ (b :: L)) from by
        rw [List.replicate_succ, List.cons_append],
      stepOf (decSymTM W) (StS.cnt c) (StS.cnt (c+1)) ho ho Dir.left
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dCntHo W c) (ho :: (List.replicate m ho ++ (b :: L))) t, mvLeft,
      hrec,
      rep_cons_append (m + 1) ho t]
    rw [show c + 1 + m = c + (m + 1) from by omega]

/-! ## 7. 第 4a 段：左行跨过分隔墙 -/

/-- **跨过分隔墙**：读头在 `x` 上、左带 `A ++ (hs :: C)`（`A` 是「读头与分隔墙之间」
那段**近者在前**的列表，`hs ∉ A`、`x ≠ hs`）。`|A| + 1` 步后读头停在分隔墙 `hs` 上
（状态 `sep i` 不变），左带 `C`。 -/
theorem sepToHs : ∀ (A : List ΓH) (W : ℕ) (i : ℕ),
    ∀ (x : ΓH) (C t : List ΓH), hs ∉ A → x ≠ hs →
      (decSymTM W).run (A.length + 1) ⟨StS.sep i, A ++ (hs :: C), x, t⟩
      = ⟨StS.sep i, C, hs, A.reverse ++ (x :: t)⟩
  | [], W, i, x, C, t, _, hx => by
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0:ℕ) + 1 = 1 from rfl,
      stepOf (decSymTM W) (StS.sep i) (StS.sep i) x x Dir.left
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dSepOther W i x hx) (hs :: C) t, mvLeft]
  | a :: A', W, i, x, C, t, hA, hx => by
    have ha : a ≠ hs := fun h => hA (by simp [h])
    have hA' : hs ∉ A' := fun h => hA (by simp [h])
    rw [show (a :: A').length + 1 = 1 + (A'.length + 1) from by
        simp only [List.length_cons]; omega,
      TM.run_add (M := decSymTM W) 1 (A'.length + 1),
      show (a :: A') ++ (hs :: C) = a :: (A' ++ (hs :: C)) from List.cons_append,
      stepOf (decSymTM W) (StS.sep i) (StS.sep i) x x Dir.left
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dSepOther W i x hx) (a :: (A' ++ (hs :: C))) t, mvLeft,
      sepToHs A' W i a C (x :: t) hA' ha,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 8. 第 4b 段：从分隔墙左行撞墙 -/

/-- **回墙**：读头在分隔墙 `hs` 上、左带 `S^rev ++ (hs :: L)`（`hs ∉ S`）。
`|S| + 2` 步后读头停在墙 `hs` 上、状态 `symsel i`。 -/
theorem hsToWall (S : List ΓH) (W : ℕ) (i : ℕ) (L t : List ΓH) (hS : hs ∉ S) :
    (decSymTM W).run (S.length + 2) ⟨StS.sep i, S.reverse ++ (hs :: L), hs, t⟩
      = ⟨StS.symsel i, L, hs, S ++ (hs :: t)⟩ := by
  rcases List.eq_nil_or_concat' S with rfl | ⟨S', y, rfl⟩
  · -- `S = []`：一步跳到 `goW`（站到墙上），再一步转 `symsel`
    rw [show ([] : List ΓH).length + 2 = 1 + 1 from rfl, TM.run_add (M := decSymTM W) 1 1,
      show ([] : List ΓH).reverse ++ (hs :: L) = hs :: L from by simp,
      stepOf (decSymTM W) (StS.sep i) (StS.goW i) hs hs Dir.left
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dSepHs W i) (hs :: L) t, mvLeft,
      stepOf (decSymTM W) (StS.goW i) (StS.symsel i) hs hs Dir.stay
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dGoWHs W i) L (hs :: t), mvStay,
      List.nil_append]
  · -- `S = S' ++ [y]`：一步跳到 `goW`（站到 `y` 上），再用 `walkHomeL`
    have hS' : hs ∉ S' := fun h => hS (by simp [h])
    have hy : y ≠ hs := fun h => hS (by simp [h])
    rw [show (S' ++ [y]).length + 2 = 1 + (S'.reverse.length + 2) from by
        simp only [List.length_append, List.length_singleton, List.length_reverse]; omega,
      TM.run_add (M := decSymTM W) 1 (S'.reverse.length + 2),
      show (S' ++ [y]).reverse ++ (hs :: L) = y :: (S'.reverse ++ (hs :: L)) from by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons_append],
      stepOf (decSymTM W) (StS.sep i) (StS.goW i) hs hs Dir.left
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (dSepHs W i) (y :: (S'.reverse ++ (hs :: L))) t, mvLeft,
      walkHomeL (decSymTM W) hs (StS.goW i) (StS.symsel i)
        (ne_accept W (by intro h; cases h)) (ne_reject W (by intro h; cases h))
        (fun g hg => dGoWOther W i g hg) (dGoWHs W i) S'.reverse
        (fun h => hS' (List.mem_reverse.mp h)) y hy L (hs :: t)]
    simp only [List.reverse_reverse, List.append_assoc, List.cons_append, List.nil_append]

end DecodeSym
end PvsNP
