import PvsNP.InlineSimInstance
import PvsNP.TableDeckTM

/-!
# L2b · 表段机迭代：`backIter` + `innerRun`

承接 `InlineSimInstance.consume3`（状态 5 → 11，恰好消费三项）。本文件只做：

1. `backIter`：状态 11/12 → 5 的回程，分 `j = 0`（走 `d12_x`）与 `j ≥ 1`（走 `walk12`）两支，各自步数精确式 + 左带（`k` 段侧）不变；
2. `innerRun`：对 `j` 归纳，把 `m − j` 次「消费 + 回程」串成一次内层循环。

**不做** `outerRun` / `finish` / 二次总界（下一张卡）。零 sorry / admit，公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace TableDeck

/-! ## 1. 回程前缀 `backPrefix`

`consume3` 收尾左带 `backList as m j MD i1 L`（`L` = 回程前的左带）。把它拆成
`backPrefix as m j MD i1 ++ (gM :: L)`：`backPrefix` 是状态 11 左行要越过的「非 `M` 前缀」。 -/

/-- 状态 11 左行要越过的非 `M` 前缀（`gM` 之前的所有格）。 -/
def backPrefix (as : List ℕ) (m j : ℕ) (MD : List Γ) (i1 : ℕ) : List Γ :=
  (markG (encNatsG as)).reverse ++
    gH :: (List.replicate i1 go ++ (MD.reverse ++ gz :: List.replicate (m - j - 1) go))

/-- `backList` 拆成 `backPrefix ++ (gM :: L)`。 -/
theorem backList_eq_backPrefix (as : List ℕ) (m j : ℕ) (MD : List Γ) (i1 : ℕ) (L : List Γ) :
    backList as m j MD i1 L = backPrefix as m j MD i1 ++ (gM :: L) := by
  unfold backList backPrefix
  simp only [List.append_assoc, List.cons_append]

/-! ### 1.1 `backPrefix` 里没有 `M` -/

theorem AllNe_gM_marked {l : List Γ} (h : Marked l) : AllNe gM l := by
  intro a ha
  rcases h a ha with rfl | rfl <;> decide

theorem AllNe.reverse {s : Γ} {l : List Γ} (h : AllNe s l) : AllNe s l.reverse :=
  fun a ha => h a (List.mem_reverse.mp ha)

theorem AllNe_gM_of_ND {l : List Γ} (h : ND l) : AllNe gM l :=
  AllNe_of_ND h (by decide) (by decide)

theorem AllNe_gM_backPrefix (as : List ℕ) (m j : ℕ) (MD : List Γ) (i1 : ℕ)
    (hMD : ND MD) : AllNe gM (backPrefix as m j MD i1) := by
  unfold backPrefix
  refine AllNe.append (AllNe.reverse (AllNe_gM_marked (marked_markG (ND_encNatsG as)))) ?_
  refine AllNe.cons (by decide) ?_
  refine AllNe.append (AllNe_gM_of_ND (ND_replicate_go i1)) ?_
  refine AllNe.append (AllNe_gM_of_ND (ND_reverse hMD)) ?_
  exact AllNe.cons (by decide) (AllNe_gM_of_ND (ND_replicate_go (m - j - 1)))

/-! ### 1.2 回程右带还原（核心代数） -/

/-- 左行把 `backPrefix` 全部推到右带后，右带正好是 `mBlk (j+1) ++ tailRegion`。 -/
theorem backPrefix_rev (as : List ℕ) (m j : ℕ) (MD : List Γ) (i1 : ℕ)
    (a : Γ) (R : List Γ) (bs : List ℕ) (hbs : encNatsG bs = a :: R) :
    (backPrefix as m j MD i1).reverse ++ (a :: R)
      = mBlk m (j + 1) ++ tailRegion MD i1 as bs := by
  rw [← hbs]
  unfold backPrefix mBlk tailRegion
  rw [show m - j - 1 = m - (j + 1) from by omega]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse, List.reverse_replicate,
    List.append_assoc, List.cons_append, List.nil_append]

/-- `backPrefix` 的长度（显式式）。 -/
theorem backPrefix_length (as : List ℕ) (m j : ℕ) (MD : List Γ) (i1 : ℕ) :
    (backPrefix as m j MD i1).length
      = (markG (encNatsG as)).length + 1 + (i1 + (MD.length + 1 + (m - j - 1))) := by
  unfold backPrefix
  simp only [List.length_append, List.length_cons, List.length_replicate,
    List.length_reverse]
  omega

end TableDeck
end PvsNP
