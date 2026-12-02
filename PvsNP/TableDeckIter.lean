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

/-! ## 2. `backIter`：状态 11/12 → 5 -/

/-- 空右带还原：只要 `bs ≠ []`，`encNatsG bs` 有头，可拆成 `a :: R`。 -/
theorem encNatsG_ne_nil {bs : List ℕ} (hbs : bs ≠ []) : encNatsG bs ≠ [] := by
  obtain ⟨b0, bs', rfl⟩ := List.exists_cons_of_ne_nil hbs
  intro h
  have hlen : (encNatsG (b0 :: bs')).length = 0 := by rw [h]; rfl
  simp only [encNatsG, encNatG, List.length_append, List.length_replicate,
    List.length_singleton] at hlen
  omega

/-- **回程（`j = 0` 分支）**：走 `12` 的 `d12_x`。步数 `|backPrefix|+3`，`k` 段侧左带 `gz :: K`
还原不变。 -/
theorem backIter_j0 (as : List ℕ) (m : ℕ) (MD : List Γ) (i1 : ℕ) (K : List Γ)
    (bs : List ℕ) (hbs : bs ≠ []) (hMD : ND MD) :
    tblTM.run ((backPrefix as m 0 MD i1).length + 3)
      (cf 11 (backList as m 0 MD i1 (gz :: K)) (encNatsG bs))
      = ⟨5, gz :: K, gM, mBlk m 1 ++ tailRegion MD i1 as bs⟩ := by
  have hne : encNatsG bs ≠ [] := encNatsG_ne_nil hbs
  obtain ⟨a, R, hX⟩ : ∃ a R, encNatsG bs = a :: R := ⟨_, _, eq_headD_tail hne⟩
  have ha : a ≠ gM :=
    AllNe_gM_of_ND (ND_encNatsG bs) a (by rw [hX]; exact List.mem_cons_self ..)
  have hAllNe : AllNe gM (backPrefix as m 0 MD i1) := AllNe_gM_backPrefix as m 0 MD i1 hMD
  have hgz : gz ≠ gM := by decide
  rw [hX]
  rw [cf_cons 11 (backList as m 0 MD i1 (gz :: K)) a R]
  rw [backList_eq_backPrefix]
  rw [show (backPrefix as m 0 MD i1).length + 3
        = (backPrefix as m 0 MD i1).length + 2 + 1 from by omega, TM.run_add]
  rw [walk11 (backPrefix as m 0 MD i1) gz K a R ha hAllNe]
  rw [step1 12 (by decide) (by decide) K gz
        (gM :: ((backPrefix as m 0 MD i1).reverse ++ a :: R)) 5 gz Dir.right (d12_x gz hgz)]
  rw [mv_r_cons (a := gz)]
  rw [backPrefix_rev as m 0 MD i1 a R bs hX]

/-- **回程（`j ≥ 1` 分支）**：走 `walk12`（吃 `M` 阵）。步数 `(|backPrefix|+2)+(j+1)`，`k` 段侧左带
还原不变，`M` 阵移到右带（供状态 5 跳过）。 -/
theorem backIter_pos (as : List ℕ) (m j : ℕ) (MD : List Γ) (i1 : ℕ) (K : List Γ)
    (bs : List ℕ) (hj : 1 ≤ j) (hbs : bs ≠ []) (hMD : ND MD) :
    tblTM.run (((backPrefix as m j MD i1).length + 2) + (j + 1))
      (cf 11 (backList as m j MD i1 (List.replicate j gM ++ gz :: K)) (encNatsG bs))
      = ⟨5, gz :: K, gM,
          List.replicate j gM ++ mBlk m (j + 1) ++ tailRegion MD i1 as bs⟩ := by
  have hne : encNatsG bs ≠ [] := encNatsG_ne_nil hbs
  obtain ⟨a, R, hX⟩ : ∃ a R, encNatsG bs = a :: R := ⟨_, _, eq_headD_tail hne⟩
  have ha : a ≠ gM :=
    AllNe_gM_of_ND (ND_encNatsG bs) a (by rw [hX]; exact List.mem_cons_self ..)
  have hAllNe : AllNe gM (backPrefix as m j MD i1) := AllNe_gM_backPrefix as m j MD i1 hMD
  have hsplit : List.replicate j gM ++ gz :: K
      = gM :: (List.replicate (j - 1) gM ++ gz :: K) := by
    conv_lhs => rw [show j = (j - 1) + 1 from (Nat.sub_add_cancel hj).symm]
    rw [rep_succ_cons]
  rw [hX, cf_cons 11 (backList as m j MD i1 (List.replicate j gM ++ gz :: K)) a R,
    backList_eq_backPrefix, hsplit,
    TM.run_add (m := (backPrefix as m j MD i1).length + 2) (n := j + 1),
    walk11 (backPrefix as m j MD i1) gM (List.replicate (j - 1) gM ++ gz :: K) a R ha hAllNe]
  conv_lhs => rw [show j + 1 = (j - 1) + 2 from by omega]
  rw [walk12 (j - 1) gz K (gM :: ((backPrefix as m j MD i1).reverse ++ a :: R)) (by decide)]
  rw [rep_cons_succ, show (j - 1) + 1 = j from Nat.sub_add_cancel hj,
    backPrefix_rev as m j MD i1 a R bs hX, List.append_assoc]

/-! ## 3. 内层迭代 ----

内层状态（第 `j` 个未消费位置）：左带 `M^j gz K`，右带 `mBlk j ++ tailRegion`。 -/
def Icfg (m j : ℕ) (MD : List Γ) (i1 : ℕ) (as bs : List ℕ) (K : List Γ) : Cfg ℕ Γ :=
  cf 5 (List.replicate j gM ++ gz :: K) (mBlk m j ++ tailRegion MD i1 as bs)

/-- 状态 5 跳过 `j+1` 个 `M` 记号，落回 `m` 段首格（`M` 阵进左带）。 -/
theorem skipM (j : ℕ) (H : List Γ) (a : Γ) (rest : List Γ) :
    tblTM.run (j + 1) ⟨5, H, gM, List.replicate j gM ++ a :: rest⟩
      = ⟨5, List.replicate (j + 1) gM ++ H, a, rest⟩ := by
  induction j generalizing H with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
    rw [step1 5 (by decide) (by decide) H gM (a :: rest) 5 gM Dir.right d5_M]
    rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append,
      show (k + 1) + 1 = 1 + (k + 1) from by omega, TM.run_add,
      step1 5 (by decide) (by decide) H gM (gM :: (List.replicate k gM ++ a :: rest)) 5 gM
        Dir.right d5_M,
      show tblTM.move 5 H gM (gM :: (List.replicate k gM ++ a :: rest)) Dir.right
        = ⟨5, gM :: H, gM, List.replicate k gM ++ a :: rest⟩ from rfl,
      ih (gM :: H)]
    rw [rep_cons_succ, show (k + 1) + 1 = 1 + (k + 1) from by omega]

/-- `m` 块 + `MD` + `i1` 前缀与 `consume3` 输入右带一致（`j < m`）。 -/
theorem mBlk_midTail_eq (m j : ℕ) (MD : List Γ) (i1 : ℕ) (R : List Γ) (hj : j < m) :
    mBlk m j ++ (MD ++ List.replicate i1 go ++ gH :: R)
      = go :: (midTail m j MD i1 ++ gH :: R) := by
  have hrep : List.replicate (m - j) go = go :: List.replicate (m - j - 1) go := by
    have h : m - j = (m - j - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [List.replicate_succ]
  unfold mBlk midTail
  rw [hrep]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

def iterCost (m j : ℕ) (MD : List Γ) (i1 : ℕ) (as : List ℕ) (t1 t2 t3 : ℕ) : ℕ :=
  ((midTail m j MD i1).length + 2
      + ((markG (encNatsG as)).length + 1 + (t1 + 1 + (t2 + 1 + (t3 + 1)))))
  + ((backPrefix (as ++ [t1, t2, t3]) m j MD i1).length + j + 3)
  + (j + 1)

/-- 回程后「跳 `M` 阵 + 回到 `Icfg (j+1)`」：`j+1` 步。 -/
theorem finishIter (m j : ℕ) (MD : List Γ) (i1 : ℕ) (as' bs' : List ℕ) (K : List Γ) :
    tblTM.run (j + 1)
      ⟨5, gz :: K, gM, List.replicate j gM ++ mBlk m (j + 1) ++ tailRegion MD i1 as' bs'⟩
      = Icfg m (j + 1) MD i1 as' bs' K := by
  have hne : mBlk m (j + 1) ++ tailRegion MD i1 as' bs' ≠ [] := by
    intro h
    have hlen : (mBlk m (j + 1) ++ tailRegion MD i1 as' bs').length = 0 := by rw [h]; rfl
    have hpos : 0 < (mBlk m (j + 1) ++ tailRegion MD i1 as' bs').length :=
      by rw [List.length_append]; unfold mBlk; simp only [List.length_append,
        List.length_replicate, List.length_singleton]; omega
    omega
  obtain ⟨a0, rest, hsplit⟩ : ∃ a0 rest,
      mBlk m (j + 1) ++ tailRegion MD i1 as' bs' = a0 :: rest := ⟨_, _, eq_headD_tail hne⟩
  rw [show List.replicate j gM ++ mBlk m (j + 1) ++ tailRegion MD i1 as' bs'
        = List.replicate j gM ++ (a0 :: rest) from by rw [List.append_assoc, hsplit],
    skipM j (gz :: K) a0 rest]
  unfold Icfg
  rw [hsplit, cf_cons]

/-- **一次内层迭代**：状态 5 → 消费三项（`consume3`）→ 回程（`backIter`）→ 跳 `M` 阵（`skipM`）
回到下一个状态 5。步数精确 `iterCost`。要求 `bs' ≠ []`（回程右带有头）。 -/
theorem oneIter (m j : ℕ) (MD : List Γ) (i1 : ℕ) (as : List ℕ)
    (t1 t2 t3 : ℕ) (bs' : List ℕ) (K : List Γ) (hMD : ND MD) (hj : j < m) (hb : bs' ≠ []) :
    tblTM.run (iterCost m j MD i1 as t1 t2 t3)
      (Icfg m j MD i1 as (t1 :: t2 :: t3 :: bs') K)
      = Icfg m (j + 1) MD i1 (as ++ [t1, t2, t3]) bs' K := by
  have hbridge : Icfg m j MD i1 as (t1 :: t2 :: t3 :: bs') K
      = cf 5 (List.replicate j gM ++ gz :: K)
          (go :: (midTail m j MD i1 ++ gH ::
            (markG (encNatsG as) ++ encNatsG (t1 :: t2 :: t3 :: bs')))) := by
    unfold Icfg tailRegion
    rw [mBlk_midTail_eq m j MD i1
      (markG (encNatsG as) ++ encNatsG (t1 :: t2 :: t3 :: bs')) hj]
  unfold iterCost
  rw [show ((midTail m j MD i1).length + 2
          + ((markG (encNatsG as)).length + 1 + (t1 + 1 + (t2 + 1 + (t3 + 1)))))
        + ((backPrefix (as ++ [t1, t2, t3]) m j MD i1).length + j + 3) + (j + 1)
      = ((midTail m j MD i1).length + 2
          + ((markG (encNatsG as)).length + 1 + (t1 + 1 + (t2 + 1 + (t3 + 1)))))
        + (((backPrefix (as ++ [t1, t2, t3]) m j MD i1).length + j + 3) + (j + 1))
      from by omega, TM.run_add,
    hbridge,
    consume3 m j MD i1 hMD as t1 t2 t3 bs' (List.replicate j gM ++ gz :: K)]
  rcases j with _ | j'
  · rw [show List.replicate 0 gM ++ gz :: K = gz :: K from by rw [List.replicate_zero, List.nil_append]]
    rw [show (backPrefix (as ++ [t1, t2, t3]) m 0 MD i1).length + 0 + 3 + (0 + 1)
          = ((backPrefix (as ++ [t1, t2, t3]) m 0 MD i1).length + 3) + 1 from by omega, TM.run_add,
        backIter_j0 (as ++ [t1, t2, t3]) m MD i1 K bs' hb hMD]
    exact finishIter m 0 MD i1 (as ++ [t1, t2, t3]) bs' K
  · rw [show (backPrefix (as ++ [t1, t2, t3]) m (j' + 1) MD i1).length + (j' + 1) + 3 + ((j' + 1) + 1)
          = (((backPrefix (as ++ [t1, t2, t3]) m (j' + 1) MD i1).length + 2) + ((j' + 1) + 1))
            + ((j' + 1) + 1) from by omega, TM.run_add,
        backIter_pos (as ++ [t1, t2, t3]) m (j' + 1) MD i1 K bs' (by omega) hb hMD]
    exact finishIter m (j' + 1) MD i1 (as ++ [t1, t2, t3]) bs' K

/-! ## 5. 内层循环 `innerRun`（对剩余迭代数归纳） -/

/-- 从第 `j` 位置起把 `bs`（每 3 个一组）消费完的总步数（精确递归式）。 -/
def innerCost (m : ℕ) (MD : List Γ) (i1 : ℕ) (j : ℕ) (as bs : List ℕ) : ℕ :=
  match bs with
  | t1 :: t2 :: t3 :: bs' =>
      iterCost m j MD i1 as t1 t2 t3 + innerCost m MD i1 (j + 1) (as ++ [t1, t2, t3]) bs'
  | _ => 0

/-- `(t1::t2::t3::L).take (3+K) = [t1,t2,t3] ++ L.take K`。 -/
theorem take_three (t1 t2 t3 : ℕ) (L : List ℕ) (K : ℕ) :
    (t1 :: t2 :: t3 :: L).take (3 + K) = [t1, t2, t3] ++ L.take K := by
  have h : 3 + K = ((0 + K) + 1) + 1 + 1 := by omega
  rw [h, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, Nat.zero_add]
  rfl

/-- `(t1::t2::t3::L).drop (3+K) = L.drop K`。 -/
theorem drop_three (t1 t2 t3 : ℕ) (L : List ℕ) (K : ℕ) :
    (t1 :: t2 :: t3 :: L).drop (3 + K) = L.drop K := by
  have h : 3 + K = ((0 + K) + 1) + 1 + 1 := by omega
  rw [h, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, Nat.zero_add]

/-- **内层循环**：从第 `j` 位置起走完剩余 `m-j` 次（`bs` 预留 1 个看头项），
步数精确为 `innerCost`；对剩余迭代数归纳。 -/
theorem innerRun (m : ℕ) (MD : List Γ) (i1 : ℕ) (hMD : ND MD) :
    ∀ (j : ℕ) (as bs : List ℕ) (K : List Γ), j ≤ m → bs.length = 3 * (m - j) + 1 →
      tblTM.run (innerCost m MD i1 j as bs) (Icfg m j MD i1 as bs K)
        = Icfg m m MD i1 (as ++ bs.take (3 * (m - j))) (bs.drop (3 * (m - j))) K := by
  have aux : ∀ (r : ℕ) (j : ℕ) (as bs : List ℕ) (K : List Γ),
      m - j = r → j ≤ m → bs.length = 3 * (m - j) + 1 →
        tblTM.run (innerCost m MD i1 j as bs) (Icfg m j MD i1 as bs K)
          = Icfg m m MD i1 (as ++ bs.take (3 * (m - j))) (bs.drop (3 * (m - j))) K := by
    intro r
    induction r with
    | zero =>
      intro j as bs K hr hj hbs
      have hjm : j = m := by omega
      subst hjm
      have h1 : bs.length = 1 := by omega
      obtain ⟨x, rfl⟩ : ∃ x, bs = [x] := by
        cases bs with
        | nil => simp only [List.length_nil] at h1; exfalso; omega
        | cons x xs =>
          cases xs with
          | nil => exact ⟨x, rfl⟩
          | cons y ys => simp only [List.length_cons] at h1; exfalso; omega
      simp only [innerCost, Nat.sub_self, Nat.mul_zero, List.take_zero, List.drop_zero,
        List.append_nil]
      rfl
    | succ r ih =>
      intro j as bs K hr hj hbs
      have hjm : j < m := by omega
      cases bs with
      | nil => simp only [List.length_nil] at hbs; exfalso; omega
      | cons t1 r1 =>
        cases r1 with
        | nil => simp only [List.length_cons, List.length_nil] at hbs; exfalso; omega
        | cons t2 r2 =>
          cases r2 with
          | nil => simp only [List.length_cons, List.length_nil] at hbs; exfalso; omega
          | cons t3 bs' =>
            simp only [List.length_cons] at hbs
            have hlen : bs'.length = 3 * (m - (j + 1)) + 1 := by omega
            have hne : bs' ≠ [] := by intro h; rw [h] at hlen; simp at hlen
            have h3 : 3 * (m - j) = 3 + 3 * (m - (j + 1)) := by omega
            rw [show innerCost m MD i1 j as (t1 :: t2 :: t3 :: bs')
                  = iterCost m j MD i1 as t1 t2 t3
                    + innerCost m MD i1 (j + 1) (as ++ [t1, t2, t3]) bs' from rfl,
              TM.run_add,
              oneIter m j MD i1 as t1 t2 t3 bs' K hMD hjm hne,
              ih (j + 1) (as ++ [t1, t2, t3]) bs' K (by omega) (by omega) hlen]
            rw [h3, take_three, drop_three, List.append_assoc]
  intro j as bs K hj hbs
  exact aux (m - j) j as bs K rfl hj hbs

/-! ## 6. 公理检查 -/

#print axioms backList_eq_backPrefix
#print axioms backPrefix_rev
#print axioms AllNe_gM_backPrefix
#print axioms backIter_j0
#print axioms backIter_pos
#print axioms skipM
#print axioms mBlk_midTail_eq
#print axioms take_three
#print axioms drop_three
#print axioms finishIter
#print axioms oneIter
#print axioms innerRun

end TableDeck
end PvsNP
