import PvsNP.MarkerSwapH
import PvsNP.ApplyTMWalk
import PvsNP.WallRoundH

/-!
# P31 第十八棒 A —— `WallHeadH`：两条走头腿（墙 ⇄ 模拟区首格）

## 先比对（见 `scratch/diff_A.md`）

* **② 模拟区首格 → 墙**：= 已有 `WallRoundH.retWalk` **逐字**（`A := (cellsOf vsL).reverse`）。
  本文件只给 corollary `simRegion_to_wall`，**不新建回墙机**。
* **① 墙 → 模拟区首格**：右扫段 = 已有通用 `ApplyTMWalk.walkHit` 的实例（`μ := hhd`，撞到后按
  `(dec1, hhd, left)` 走一步）；**真缺的只有「解块体」一相位**（站在 `hhd` 上左行解
  `cbody a = ho^(a+1) ++ hz^(W-a-2)`，退回 `cell a` 首格 `hz`）——本文件新建这台 3 态小机 `wh1TM`。

## ① 的闭式

`|cellsOf vsL| + W + 2`（`walkHit` 右扫，含撞 `hhd` 那一步）+ `W + 1`（解块体：hz 串 → ho 串 → 读 hz 停）
= **`|cellsOf vsL| + 2W + 2`**（`wh1Steps`）。`W`、`a`、`u`、`vsL` 都不进状态。

## 交付（零 sorry、零 admit；不改任何已绿件）

| 内容 | 定理 |
|---|---|
| 解块体小机 + δ 查表 | `wh1TM`、`wh1δ_*` |
| ① 右扫（引用 `walkHit`） | `wh1_scan` |
| ① 解块体两相位（含沿途不停机） | `wh1_dec_hz_aux`、`wh1_dec_ho_aux` |
| ① 主定理 / 带形投影 / 整串不变 | `wh1_run`、`wh1_out_shape`、`wh1_tapeStr` |
| 「不踩坏态」：δ 从不改符号 | `wh1_noWrite` |
| ② 引用 `retWalk` | `simRegion_to_wall`、`wallSteps` |
| `decide` 实例 | `wh1_demo`、`wh1_demo_raw`、`simRegion_to_wall_demo` |
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

namespace PvsNP
namespace WallHeadH

open PvsNP.HeadTM3
open PvsNP.ApplyTM (hhd cell headcell cbody cellsOf)
open PvsNP.ApplyTM (mvLeft mvStay mvRight stepOf)

/-! ## 0. 符号与成员小件 -/

theorem wh_hs_ne_hhd : hs ≠ hhd := PvsNP.ApplyTM.hs_ne_hhd
theorem wh_hs_ne_ho : hs ≠ ho := PvsNP.ApplyTM.hs_ne_ho
theorem wh_hhd_ne_hz : hhd ≠ hz := PvsNP.ApplyTM.hhd_ne_hz
theorem wh_hhd_ne_ho : hhd ≠ ho := PvsNP.ApplyTM.hhd_ne_ho

theorem ne_hhd_of_mem_cellsOf (W : ℕ) (vsL : List ℕ) :
    ∀ z ∈ cellsOf W vsL, z ≠ hhd :=
  fun z hz hzz => PvsNP.ApplyTM.hhd_notMem_cellsOf W vsL (hzz ▸ hz)

theorem ne_hhd_of_mem_cell (W a : ℕ) : ∀ z ∈ cell W a, z ≠ hhd :=
  fun z hz hzz => PvsNP.ApplyTM.hhd_notMem_cell W a (hzz ▸ hz)

theorem not_mem_of_region (W a : ℕ) (vsL : List ℕ) : hhd ∉ cellsOf W vsL ++ cell W a := by
  intro h
  rcases List.mem_append.mp h with h' | h'
  · exact PvsNP.ApplyTM.hhd_notMem_cellsOf W vsL h'
  · exact PvsNP.ApplyTM.hhd_notMem_cell W a h'

/-! ## 1. 解块体小机 `wh1TM`（唯一新建的走位机） -/

/-- 状态：`scan`（被 `walkHit` 当右扫态用）；`dec1` 左行过块体尾部 `hz` 串；
`dec2` 左行过一元 `ho` 串；`done` 停在 `cell a` 首格 `hz`；`bad` 兜底。 -/
inductive WH1 : Type
  | scan | dec1 | dec2 | done | bad
  deriving DecidableEq, Repr

def wh1δ : WH1 → ΓH → WH1 × ΓH × Dir
  | WH1.scan, g => if g = hhd then (WH1.dec1, g, Dir.left) else (WH1.scan, g, Dir.right)
  | WH1.dec1, g => if g = hhd then (WH1.dec1, g, Dir.left)
                   else if g = hz then (WH1.dec1, g, Dir.left)
                   else if g = ho then (WH1.dec2, g, Dir.left) else (WH1.bad, g, Dir.stay)
  | WH1.dec2, g => if g = ho then (WH1.dec2, g, Dir.left)
                   else if g = hz then (WH1.done, g, Dir.stay) else (WH1.bad, g, Dir.stay)
  | WH1.done, g => (WH1.done, g, Dir.stay)
  | WH1.bad, g => (WH1.bad, g, Dir.stay)

def wh1TM : TM WH1 ΓH where
  start := WH1.scan
  accept := WH1.done
  reject := WH1.bad
  blank := hz
  inp := inpB
  δ := wh1δ

theorem wh1_blank : wh1TM.blank = hz := rfl

theorem wh1δ_scan_hhd : wh1δ WH1.scan hhd = (WH1.dec1, hhd, Dir.left) := by decide

theorem wh1δ_scan_other (g : ΓH) (h : g ≠ hhd) :
    wh1δ WH1.scan g = (WH1.scan, g, Dir.right) := by
  simp [wh1δ, h]

theorem wh1δ_dec1_hhd : wh1δ WH1.dec1 hhd = (WH1.dec1, hhd, Dir.left) := by decide
theorem wh1δ_dec1_hz : wh1δ WH1.dec1 hz = (WH1.dec1, hz, Dir.left) := by decide
theorem wh1δ_dec1_ho : wh1δ WH1.dec1 ho = (WH1.dec2, ho, Dir.left) := by decide
theorem wh1δ_dec2_ho : wh1δ WH1.dec2 ho = (WH1.dec2, ho, Dir.left) := by decide
theorem wh1δ_dec2_hz : wh1δ WH1.dec2 hz = (WH1.done, hz, Dir.stay) := by decide

/-! ## 2. ① 右扫：直接引用通用 `walkHit` -/

/-- **① 右扫（引用既有 `ApplyTMWalk.walkHit`，零新归纳）**：头压 `hs`，右方 `P` 无 `hhd`，
`|P| + 2` 步后撞上 `hhd` 并按 `(dec1, hhd, left)` 走一步 —— 出口是 `TM.move` 形状。 -/
theorem wh1_scan (P : List ΓH) (hP : hhd ∉ P) (T L : List ΓH) :
    wh1TM.run (P.length + 2) ⟨WH1.scan, L, hs, P ++ hhd :: T⟩
      = TM.move (M := wh1TM) WH1.dec1 (P.reverse ++ hs :: L) hhd T Dir.left :=
  PvsNP.ApplyTM.walkHit wh1TM hhd WH1.scan WH1.dec1 hhd Dir.left (by decide) (by decide)
    (fun g hg => wh1δ_scan_other g hg) wh1δ_scan_hhd P hP hs wh_hs_ne_hhd L T

theorem wh1_run_one (c : Cfg WH1 ΓH) : wh1TM.run 1 c = wh1TM.step c := rfl

/-! ## 3. ① 解块体：hz 串相位 -/

/-- 若 `wh1δ q x` 落在 `q' ≠ done`，则 `q ≠ done`（`done` 是原地自环）。 -/
theorem wh1_not_done_of {q q' : WH1} {x x' : ΓH} {d : Dir}
    (h : wh1δ q x = (q', x', d)) (hq' : q' ≠ WH1.done) : q ≠ WH1.done := by
  rintro rfl
  rw [show wh1δ WH1.done x = (WH1.done, x, Dir.stay) from by simp [wh1δ]] at h
  simp only [Prod.mk.injEq] at h
  exact hq' h.1.symm

theorem wh1_not_bad_of {q q' : WH1} {x x' : ΓH} {d : Dir}
    (h : wh1δ q x = (q', x', d)) (hq' : q' ≠ WH1.bad) : q ≠ WH1.bad := by
  rintro rfl
  rw [show wh1δ WH1.bad x = (WH1.bad, x, Dir.stay) from by simp [wh1δ]] at h
  simp only [Prod.mk.injEq] at h
  exact hq' h.1.symm

/-- **左扫 hz**：头压 `x0`，左带 `Z ++ y :: V`（`Z` 全 `hz`、`y = ho`）；
`|Z| + 1` 步后头压 `y`、左带回到 `V`、右带 `Z.reverse ++ x0 :: T`。
conjunct 1：这 `|Z|` 步里状态是 `scan` 或 `dec1`（不停机）。 -/
theorem wh1_dec_hz_aux (Z : List ΓH) (hZ : ∀ z ∈ Z, z = hz) (q0 : WH1) (x0 : ΓH)
    (hδ0 : wh1δ q0 x0 = (WH1.dec1, x0, Dir.left))
    (hq0 : q0 = WH1.scan ∨ q0 = WH1.dec1)
    (V : List ΓH) (y : ΓH) (hy : y = ho) (T : List ΓH) :
    (∀ i ≤ Z.length, (wh1TM.run i ⟨q0, Z ++ (y :: V), x0, T⟩).state = WH1.scan
        ∨ (wh1TM.run i ⟨q0, Z ++ (y :: V), x0, T⟩).state = WH1.dec1)
      ∧ wh1TM.run (Z.length + 1) ⟨q0, Z ++ (y :: V), x0, T⟩
          = ⟨WH1.dec1, V, y, Z.reverse ++ (x0 :: T)⟩ := by
  induction Z generalizing q0 x0 T with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      exact hq0
    · show wh1TM.run 1 ⟨q0, y :: V, x0, T⟩ = _
      rw [stepOf wh1TM q0 WH1.dec1 x0 x0 Dir.left (wh1_not_done_of hδ0 (by decide))
        (wh1_not_bad_of hδ0 (by decide)) hδ0 (y :: V) T, mvLeft]
      simp
  | cons z Z' ih =>
    have hzeq : z = hz := hZ z (by simp)
    have hZ' : ∀ w ∈ Z', w = hz := fun w hw => hZ w (by simp [hw])
    subst hzeq
    obtain ⟨ihstate, ihrun⟩ := ih hZ' WH1.dec1 hz wh1δ_dec1_hz (Or.inr rfl) (x0 :: T)
    have hstep : wh1TM.run 1 (⟨q0, (hz :: Z') ++ (y :: V), x0, T⟩ : Cfg WH1 ΓH)
        = ⟨WH1.dec1, Z' ++ y :: V, hz, x0 :: T⟩ := by
      rw [List.cons_append,
        stepOf wh1TM q0 WH1.dec1 x0 x0 Dir.left (wh1_not_done_of hδ0 (by decide))
        (wh1_not_bad_of hδ0 (by decide)) hδ0 (hz :: (Z' ++ y :: V)) T, mvLeft]
    refine ⟨?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hq0
      | succ j =>
        rw [show j + 1 = 1 + j by omega, TM.run_add, hstep]
        exact ihstate j (by simp at hi; omega)
    · rw [show (hz :: Z').length + 1 = 1 + (Z'.length + 1) from by
          rw [List.length_cons]; omega,
        TM.run_add, hstep, ihrun]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 4. ① 解块体：ho 串相位，落到块首 -/

/-- **左扫 ho**：头压 `ho`，左带 `Ho ++ hz :: V`（`Ho` 全 `ho`），入口状态 `dec1`/`dec2`；
`|Ho| + 1` 步后头压 `hz`（块首）、左带回到 `V`、右带 `Ho.reverse ++ ho :: T`。
conjunct 1：这 `|Ho|` 步里状态是 `dec1` 或 `dec2`（不停机）。 -/
theorem wh1_dec_ho_aux (Ho : List ΓH) (hHo : ∀ z ∈ Ho, z = ho) (q0 : WH1)
    (hq0 : q0 = WH1.dec1 ∨ q0 = WH1.dec2) (V : List ΓH) (T : List ΓH) :
    (∀ i ≤ Ho.length,
        (wh1TM.run i ⟨q0, Ho ++ (hz :: V), ho, T⟩).state = WH1.dec1
        ∨ (wh1TM.run i ⟨q0, Ho ++ (hz :: V), ho, T⟩).state = WH1.dec2)
      ∧ wh1TM.run (Ho.length + 1) ⟨q0, Ho ++ (hz :: V), ho, T⟩
          = ⟨WH1.dec2, V, hz, Ho.reverse ++ (ho :: T)⟩ := by
  induction Ho generalizing q0 T with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      exact hq0
    · rcases hq0 with h | h
      · subst h
        show wh1TM.run 1 ⟨WH1.dec1, hz :: V, ho, T⟩ = _
        rw [stepOf wh1TM WH1.dec1 WH1.dec2 ho ho Dir.left (by decide) (by decide) wh1δ_dec1_ho
          (hz :: V) T, mvLeft]
        simp
      · subst h
        show wh1TM.run 1 ⟨WH1.dec2, hz :: V, ho, T⟩ = _
        rw [stepOf wh1TM WH1.dec2 WH1.dec2 ho ho Dir.left (by decide) (by decide) wh1δ_dec2_ho
          (hz :: V) T, mvLeft]
        simp
  | cons z Ho' ih =>
    have hzeq : z = ho := hHo z (by simp)
    have hHo' : ∀ w ∈ Ho', w = ho := fun w hw => hHo w (by simp [hw])
    subst hzeq
    obtain ⟨ihstate, ihrun⟩ := ih hHo' WH1.dec2 (Or.inr rfl) (ho :: T)
    have hstep : wh1TM.run 1 (⟨q0, (ho :: Ho') ++ (hz :: V), ho, T⟩ : Cfg WH1 ΓH)
        = ⟨WH1.dec2, Ho' ++ hz :: V, ho, ho :: T⟩ := by
      rcases hq0 with h | h
      · subst h
        rw [List.cons_append,
          stepOf wh1TM WH1.dec1 WH1.dec2 ho ho Dir.left (by decide) (by decide) wh1δ_dec1_ho
          (ho :: (Ho' ++ hz :: V)) T, mvLeft]
      · subst h
        rw [List.cons_append,
          stepOf wh1TM WH1.dec2 WH1.dec2 ho ho Dir.left (by decide) (by decide) wh1δ_dec2_ho
          (ho :: (Ho' ++ hz :: V)) T, mvLeft]
    refine ⟨?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hq0
      | succ j =>
        rw [show j + 1 = 1 + j by omega, TM.run_add, hstep]
        exact ihstate j (by simp at hi; omega)
    · rw [show (ho :: Ho').length + 1 = 1 + (Ho'.length + 1) from by
          rw [List.length_cons]; omega,
        TM.run_add, hstep, ihrun]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 5. ① 主定理 -/

theorem wh1_cell_reverse (W a : ℕ) :
    (cell W a).reverse
      = List.replicate (W - (a + 2)) hz ++ List.replicate (a + 1) ho ++ [hz] := by
  rw [cell, cbody, List.reverse_cons, List.reverse_append, List.reverse_replicate,
    List.reverse_replicate]

/-- 块体两段拼接：`ho^a ++ ho :: (hz^k ++ Y) = cbody a ++ Y`。 -/
theorem wh1_body_comb (W a k : ℕ) (hk : k = W - (a + 2)) (Y : List ΓH) :
    List.replicate a ho ++ ho :: (List.replicate k hz ++ Y) = cbody W a ++ Y := by
  subst hk
  rw [cbody, List.replicate_succ']
  simp [List.append_assoc]

/-- 走头收尾：`(ho^a).reverse ++ ho :: (hz^k ++ Y) = cbody a ++ Y`。 -/
theorem wh1_tail_comb (W a k : ℕ) (hk : k = W - (a + 2)) (Y : List ΓH) :
    (List.replicate a ho).reverse ++ ho :: (List.replicate k hz ++ Y) = cbody W a ++ Y := by
  rw [List.reverse_replicate]
  exact wh1_body_comb W a k hk Y

/-- `c^k ++ c :: X = c^(k+1) ++ X`。 -/
theorem wh1_rep_shift (c : ΓH) (k : ℕ) (X : List ΓH) :
    List.replicate k c ++ c :: X = List.replicate (k + 1) c ++ X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show c :: (List.replicate k c ++ c :: X) = c :: (List.replicate (k + 1) c ++ X)
    rw [ih]

theorem wh1_hz_k (k : ℕ) (X : List ΓH) :
    List.replicate k hz ++ hz :: X = List.replicate (k + 1) hz ++ X :=
  wh1_rep_shift hz k X

/-- 走头收尾（`k ≥ 1` 支的实际形态）。 -/
theorem wh1_tail_comb_pos (W a k : ℕ) (hk : k = W - (a + 2)) (hkp : 1 ≤ k) (Y : List ΓH) :
    (List.replicate a ho).reverse ++ ho :: (List.replicate (k - 1) hz ++ hz :: Y)
      = cbody W a ++ Y := by
  rw [wh1_hz_k (k - 1) Y, show (k - 1) + 1 = k from by omega]
  exact wh1_tail_comb W a k hk Y

/-- 走头收尾（`k = 0` 支）。 -/
theorem wh1_tail_comb_zero (W a : ℕ) (hk : W - (a + 2) = 0) (Y : List ΓH) :
    (List.replicate a ho).reverse ++ ho :: Y = cbody W a ++ Y := by
  rw [List.reverse_replicate, cbody, hk, List.replicate_zero, List.append_nil,
    ← wh1_rep_shift ho a Y]

/-- ① 的步数闭式：`|cellsOf vsL| + 2W + 2`。 -/
def wh1Steps (W nL : ℕ) : ℕ := nL + 2 * W + 2

/-- **① 主定理**：入口 `⟨hs, L, cellsOf vsL ++ cell a ++ headcell u ++ rest⟩`
→ `|cellsOf vsL| + 2W + 2` 步 → 读头落在 `cell a` 首格 `hz`，
左带 = `(cellsOf vsL).reverse ++ hs :: L`，右带 = `cbody a ++ hhd :: (cbody u ++ rest)`
（正好是 `mswapTM` 的入口带形）。 -/
theorem wh1_run (W a u : ℕ) (vsL : List ℕ) (rest L : List ΓH) (ha : a + 2 ≤ W) :
    wh1TM.run (wh1Steps W (cellsOf W vsL).length)
      ⟨WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩
    = ⟨WH1.done, (cellsOf W vsL).reverse ++ hs :: L, hz,
        cbody W a ++ hhd :: (cbody W u ++ rest)⟩ := by
  set k := W - (a + 2) with hk
  clear_value k
  set P := cellsOf W vsL ++ cell W a with hP
  have hPmem : hhd ∉ P := by
    rw [hP]; exact not_mem_of_region W a vsL
  have hentry : cellsOf W vsL ++ cell W a ++ headcell W u ++ rest
      = P ++ hhd :: (cbody W u ++ rest) := by
    rw [hP, headcell, cell]; simp [List.append_assoc]
  have hPlen : P.length = (cellsOf W vsL).length + W := by
    rw [hP, List.length_append, PvsNP.ApplyTM.cell_length W a ha]
  have hrev0 : P.reverse ++ hs :: L
      = List.replicate k hz
        ++ (List.replicate (a + 1) ho ++ hz :: ((cellsOf W vsL).reverse ++ hs :: L)) := by
    rw [hP, List.reverse_append, wh1_cell_reverse W a]
    simp only [List.reverse_append, List.reverse_reverse, List.singleton_append,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show W - (a + 2) = k from by omega]
  by_cases hk0 : k = 0
  · -- 块体无尾部 hz 串：撞 `hhd` 后头就在 ho 串末格，直接进 ho 相位
    have hrev00 : P.reverse ++ hs :: L
        = ho :: (List.replicate a ho ++ hz :: ((cellsOf W vsL).reverse ++ hs :: L)) := by
      rw [hrev0, hk0, List.replicate_zero, List.nil_append, List.replicate_succ]
      simp
    obtain ⟨-, hdec⟩ := wh1_dec_ho_aux (List.replicate a ho)
      (fun z hz => List.eq_of_mem_replicate hz) WH1.dec1 (Or.inl rfl)
      ((cellsOf W vsL).reverse ++ hs :: L) (hhd :: (cbody W u ++ rest))
    rw [List.length_replicate] at hdec
    have hcnt : wh1Steps W (cellsOf W vsL).length = (P.length + 2) + ((a + 1) + 1) := by
      show (cellsOf W vsL).length + 2 * W + 2 = (P.length + 2) + ((a + 1) + 1)
      rw [hPlen]
      have hW : W = a + 2 := by omega
      omega
    rw [hentry, hcnt, TM.run_add, wh1_scan P hPmem (cbody W u ++ rest) L, hrev00, mvLeft]
    rw [TM.run_add, hdec]
    rw [stepOf wh1TM WH1.dec2 WH1.done hz hz Dir.stay (by decide) (by decide) wh1δ_dec2_hz
        ((cellsOf W vsL).reverse ++ hs :: L) _, wh1_tail_comb_zero W a (by omega)]
    rfl
  · -- k ≥ 1：先是 hz 串相位，再是 ho 串相位
    have hkpos : 1 ≤ k := by omega
    have hrev1 : P.reverse ++ hs :: L
        = hz :: ((List.replicate (k - 1) hz)
            ++ (ho :: (List.replicate a ho ++ hz :: ((cellsOf W vsL).reverse ++ hs :: L)))) := by
      rw [hrev0, show k = (k - 1) + 1 by omega, List.replicate_succ]
      simp [List.cons_append, List.append_assoc, Nat.add_sub_cancel, List.replicate_succ]
    obtain ⟨-, hdec1⟩ := wh1_dec_hz_aux (List.replicate (k - 1) hz)
      (fun z hz => List.eq_of_mem_replicate hz) WH1.dec1 hz wh1δ_dec1_hz (Or.inr rfl)
      (List.replicate a ho ++ hz :: ((cellsOf W vsL).reverse ++ hs :: L)) ho rfl
      (hhd :: (cbody W u ++ rest))
    rw [List.length_replicate] at hdec1
    obtain ⟨-, hdec2⟩ := wh1_dec_ho_aux (List.replicate a ho)
      (fun z hz => List.eq_of_mem_replicate hz) WH1.dec1 (Or.inl rfl)
      ((cellsOf W vsL).reverse ++ hs :: L)
      (List.replicate (k - 1) hz ++ hz :: (hhd :: (cbody W u ++ rest)))
    rw [List.length_replicate] at hdec2
    have hcnt : wh1Steps W (cellsOf W vsL).length
        = (P.length + 2) + ((k - 1) + 1 + ((a + 1) + 1)) := by
      show (cellsOf W vsL).length + 2 * W + 2
          = (P.length + 2) + ((k - 1) + 1 + ((a + 1) + 1))
      rw [hPlen]
      omega
    rw [hentry, hcnt, TM.run_add, wh1_scan P hPmem (cbody W u ++ rest) L, hrev1, mvLeft]
    rw [TM.run_add, hdec1, List.reverse_replicate, TM.run_add, hdec2]
    rw [stepOf wh1TM WH1.dec2 WH1.done hz hz Dir.stay (by decide) (by decide) wh1δ_dec2_hz
        ((cellsOf W vsL).reverse ++ hs :: L) _, wh1_tail_comb_pos W a k hk hkpos]
    rfl

/-- **① 出口投影**。 -/
theorem wh1_out_shape (W a u : ℕ) (vsL : List ℕ) (rest L : List ΓH) (ha : a + 2 ≤ W) :
    (wh1TM.run (wh1Steps W (cellsOf W vsL).length)
      ⟨WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩).left
        = (cellsOf W vsL).reverse ++ hs :: L
      ∧ (wh1TM.run (wh1Steps W (cellsOf W vsL).length)
      ⟨WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩).head = hz
      ∧ (wh1TM.run (wh1Steps W (cellsOf W vsL).length)
      ⟨WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩).right
        = cbody W a ++ hhd :: (cbody W u ++ rest) := by
  rw [wh1_run W a u vsL rest L ha]
  exact ⟨rfl, rfl, rfl⟩

/-- **① 整条带子逐字不变**（走头不写任何东西）。 -/
theorem wh1_tapeStr (W a u : ℕ) (vsL : List ℕ) (rest L : List ΓH) (ha : a + 2 ≤ W) :
    (wh1TM.run (wh1Steps W (cellsOf W vsL).length)
      ⟨WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩).left.reverse
      ++ (wh1TM.run (wh1Steps W (cellsOf W vsL).length)
      ⟨WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩).head
        :: (wh1TM.run (wh1Steps W (cellsOf W vsL).length)
      ⟨WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩).right
      = L.reverse ++ (hs :: (cellsOf W vsL ++ cell W a ++ headcell W u ++ rest)) := by
  rw [wh1_run W a u vsL rest L ha]
  simp [List.reverse_append, List.reverse_reverse, List.append_assoc, headcell, cell]

/-- **「不踩坏态」（δ 层）**：`wh1TM` 从不改写符号。 -/
theorem wh1_noWrite (q : WH1) (g : ΓH) : (wh1δ q g).2.1 = g := by
  cases q <;> (simp only [wh1δ] <;> (try split_ifs) <;> rfl)

/-! ## 6. ② 模拟区首格 → 墙：引用既有 `retWalk` -/

/-- ② 的步数闭式：`|cellsOf vsL| + 2`（= `retWalk` 的 `|A| + 2`）。 -/
def wallSteps (nL : ℕ) : ℕ := nL + 2

/-- **② 主定理（引用 `WallRoundH.retWalk`，零新归纳）**：从区首（任意非 `hs` 符号 `x`）
左行 `|cellsOf vsL| + 2` 步回到墙上 `hs`，一字不写，左带回 `L`、右带 = `cellsOf vsL ++ x :: T`。 -/
theorem simRegion_to_wall (W : ℕ) (vsL : List ℕ) (L T : List ΓH) (x : ΓH) (hx : x ≠ hs) :
    WallRoundH.retTM.run (wallSteps (cellsOf W vsL).length)
      ⟨WallRoundH.RT.walk, (cellsOf W vsL).reverse ++ hs :: L, x, T⟩
    = ⟨WallRoundH.RT.done, L, hs, cellsOf W vsL ++ x :: T⟩ := by
  have hmem : hs ∉ (cellsOf W vsL).reverse := by
    intro h
    exact PvsNP.ApplyTM.hs_notMem_cellsOf W vsL (List.mem_reverse.mp h)
  have h := WallRoundH.retWalk (cellsOf W vsL).reverse hmem x hx L T
  rw [show wallSteps (cellsOf W vsL).length = ((cellsOf W vsL).reverse).length + 2 from by
    simp [wallSteps]]
  rw [show (⟨WallRoundH.RT.walk, (cellsOf W vsL).reverse ++ hs :: L, x, T⟩ : Cfg WallRoundH.RT ΓH)
      = WallRoundH.cfR WallRoundH.RT.walk ((cellsOf W vsL).reverse ++ hs :: L) (x :: T)
      from rfl]
  rw [h, List.reverse_reverse]
  rw [show WallRoundH.cfR WallRoundH.RT.done L (hs :: (cellsOf W vsL ++ x :: T))
      = (⟨WallRoundH.RT.done, L, hs, cellsOf W vsL ++ x :: T⟩ : Cfg WallRoundH.RT ΓH)
      from rfl]

/-! ## 7. `decide` 实例 -/

theorem wh1_demo :
    wh1TM.run 10 ⟨WH1.scan, [], hs, cell 4 0 ++ headcell 4 0⟩
      = ⟨WH1.done, [hs], hz, cbody 4 0 ++ hhd :: cbody 4 0⟩ := by
  decide

/-- 逐字写出带子（`cell 4 0 = [hz, ho, hz, hz]`）。 -/
theorem wh1_demo_raw :
    wh1TM.run 10 (⟨WH1.scan, [], hs, [hz, ho, hz, hz, hhd, ho, hz, hz]⟩ : Cfg WH1 ΓH)
      = ⟨WH1.done, [hs], hz, [ho, hz, hz, hhd, ho, hz, hz]⟩ := by
  decide

theorem simRegion_to_wall_demo :
    WallRoundH.retTM.run 2
        (⟨WallRoundH.RT.walk, hs :: [], hhd, [ho, hz]⟩ : Cfg WallRoundH.RT ΓH)
      = ⟨WallRoundH.RT.done, [], hs, [hhd, ho, hz]⟩ := by
  decide

/-! ## 8. 通用的「停机是吸收态」小件（P33 A3）

停机后一步不动（`TM.step_of_halted`），所以「第 `n` 步没停」⇒「前 `n` 步全没停」。
这条把逐相位不停机压成**一个端点检查**：只要跑到最后一步之前的状态不是停机态，
整趟都没停。 -/

/-- **停机吸收**：第 `n` 步没停机 ⇒ 前面 `j ≤ n` 步都没停机。 -/
theorem not_halted_run_le {Q : Type} [DecidableEq Q] (M : TM Q ΓH) {c : Cfg Q ΓH} {n j : ℕ}
    (h : ¬ M.halted (M.run n c)) (hj : j ≤ n) : ¬ M.halted (M.run j c) := by
  intro hh
  have e : M.run n c = M.run j c := by
    rw [show n = j + (n - j) by omega, TM.run_add, TM.run_of_halted M hh]
  exact h (e ▸ hh)

/-! ## 9. `wh1TM` 的满义务不停机（末尾那步之前状态是 `dec2`） -/

/-- **`wh1TM` 的倒数一格**：`wh1Steps - 1` 步后状态是 `dec2`（还没读块首 `hz` 落 `done`）。
证明 = `wh1_run` 的相位账减掉最后一步（`stepOf`）。 -/
theorem wh1_penult (W a u : ℕ) (vsL : List ℕ) (rest L : List ΓH) (ha : a + 2 ≤ W) :
    (wh1TM.run (wh1Steps W (cellsOf W vsL).length - 1)
      ⟨WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩).state
      = WH1.dec2 := by
  set k := W - (a + 2) with hk
  clear_value k
  set P := cellsOf W vsL ++ cell W a with hP
  have hPmem : hhd ∉ P := by rw [hP]; exact not_mem_of_region W a vsL
  have hentry : cellsOf W vsL ++ cell W a ++ headcell W u ++ rest
      = P ++ hhd :: (cbody W u ++ rest) := by
    rw [hP, headcell, cell]; simp [List.append_assoc]
  have hPlen : P.length = (cellsOf W vsL).length + W := by
    rw [hP, List.length_append, PvsNP.ApplyTM.cell_length W a ha]
  have hrev0 : P.reverse ++ hs :: L
      = List.replicate k hz
        ++ (List.replicate (a + 1) ho ++ hz :: ((cellsOf W vsL).reverse ++ hs :: L)) := by
    rw [hP, List.reverse_append, wh1_cell_reverse W a]
    simp only [List.reverse_append, List.reverse_reverse, List.singleton_append,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show W - (a + 2) = k from by omega]
  by_cases hk0 : k = 0
  · have hrev00 : P.reverse ++ hs :: L
        = ho :: (List.replicate a ho ++ hz :: ((cellsOf W vsL).reverse ++ hs :: L)) := by
      rw [hrev0, hk0, List.replicate_zero, List.nil_append, List.replicate_succ]
      simp
    obtain ⟨-, hdec⟩ := wh1_dec_ho_aux (List.replicate a ho)
      (fun z hz => List.eq_of_mem_replicate hz) WH1.dec1 (Or.inl rfl)
      ((cellsOf W vsL).reverse ++ hs :: L) (hhd :: (cbody W u ++ rest))
    rw [List.length_replicate] at hdec
    have hcnt : wh1Steps W (cellsOf W vsL).length - 1 = (P.length + 2) + (a + 1) := by
      show (cellsOf W vsL).length + 2 * W + 2 - 1 = P.length + 2 + (a + 1)
      rw [hPlen]
      have hW : W = a + 2 := by omega
      omega
    rw [hentry, hcnt, TM.run_add, wh1_scan P hPmem (cbody W u ++ rest) L, hrev00, mvLeft]
    rw [hdec]
  · have hkpos : 1 ≤ k := by omega
    have hrev1 : P.reverse ++ hs :: L
        = hz :: ((List.replicate (k - 1) hz)
            ++ (ho :: (List.replicate a ho ++ hz :: ((cellsOf W vsL).reverse ++ hs :: L)))) := by
      rw [hrev0, show k = (k - 1) + 1 by omega, List.replicate_succ]
      simp [List.cons_append, List.append_assoc, Nat.add_sub_cancel, List.replicate_succ]
    obtain ⟨-, hdec1⟩ := wh1_dec_hz_aux (List.replicate (k - 1) hz)
      (fun z hz => List.eq_of_mem_replicate hz) WH1.dec1 hz wh1δ_dec1_hz (Or.inr rfl)
      (List.replicate a ho ++ hz :: ((cellsOf W vsL).reverse ++ hs :: L)) ho rfl
      (hhd :: (cbody W u ++ rest))
    rw [List.length_replicate] at hdec1
    obtain ⟨-, hdec2⟩ := wh1_dec_ho_aux (List.replicate a ho)
      (fun z hz => List.eq_of_mem_replicate hz) WH1.dec1 (Or.inl rfl)
      ((cellsOf W vsL).reverse ++ hs :: L)
      (List.replicate (k - 1) hz ++ hz :: (hhd :: (cbody W u ++ rest)))
    rw [List.length_replicate] at hdec2
    have hcnt : wh1Steps W (cellsOf W vsL).length - 1
        = (P.length + 2) + ((k - 1) + 1 + (a + 1)) := by
      show (cellsOf W vsL).length + 2 * W + 2 - 1
          = (P.length + 2) + ((k - 1) + 1 + (a + 1))
      rw [hPlen]
      omega
    rw [hentry, hcnt, TM.run_add, wh1_scan P hPmem (cbody W u ++ rest) L, hrev1, mvLeft]
    rw [TM.run_add, hdec1, List.reverse_replicate, hdec2]

/-- **`h1nh`（`wh1TM` 满义务）**：`wh1Steps` 步之内状态既不落 `done` 也不落 `bad`。 -/
theorem wh1_noHalt (W a u : ℕ) (vsL : List ℕ) (rest L : List ΓH) (ha : a + 2 ≤ W) :
    ∀ i < wh1Steps W (cellsOf W vsL).length,
      (wh1TM.run i ⟨WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩).state
        ≠ WH1.done
      ∧ (wh1TM.run i ⟨WH1.scan, L, hs,
          cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩).state ≠ WH1.bad := by
  intro i hi
  have hpen : ¬ wh1TM.halted
      (wh1TM.run (wh1Steps W (cellsOf W vsL).length - 1)
        ⟨WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩) := by
    unfold TM.halted
    rw [wh1_penult W a u vsL rest L ha]
    simp [wh1TM]
  have hh := not_halted_run_le wh1TM hpen (j := i) (by omega)
  unfold TM.halted at hh
  exact ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩

/-! ## 10. 搬标记机 `mswapTM` 的满义务不停机（末尾那步之前状态是 `3`）-/

/-- **`mswapTM` 的倒数一格**：`mswapSteps - 1` 步后状态是 `3`（还没读 `a` 块首 `hhd` 落 `0`）。 -/
theorem ms_penult (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) (L R : List ΓH) :
    (MarkerSwapH.mswapTM.run (MarkerSwapH.mswapSteps W - 1)
      (MarkerSwapH.mswapIn W a b L R)).state = 3 := by
  have hsplit := MarkerSwapH.cbody_split W a ha
  set Z := List.replicate a ho ++ List.replicate (W - (a + 2)) hz with hZ
  have hZmem : ∀ z ∈ Z, z = ho ∨ z = hz := by
    intro z hz
    rw [hZ] at hz
    rcases List.mem_append.mp hz with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact Or.inr (List.eq_of_mem_replicate h)
  have hZlen : Z.length = W - 2 := by
    rw [hZ, List.length_append, List.length_replicate, List.length_replicate]
    omega
  have hVmem : ∀ z ∈ (ho :: Z).reverse, z = ho ∨ z = hz := by
    intro z hz
    rw [List.mem_reverse] at hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact Or.inl rfl
    · exact hZmem z h
  unfold MarkerSwapH.mswapIn
  rw [hsplit, List.cons_append]
  rw [show MarkerSwapH.mswapSteps W - 1
      = 1 + ((Z.length + 1) + (1 + (((ho :: Z).reverse).length + 1))) from by
    rw [MarkerSwapH.mswapSteps, hZlen, List.length_reverse, List.length_cons]
    omega]
  rw [TM.run_add, MarkerSwapH.mswap_run_one,
    MarkerSwapH.step_R 1 2 (by decide) (by decide) hz hhd L ho
      (Z ++ hhd :: (cbody W b ++ R)) MarkerSwapH.msδ_1_hz]
  rw [TM.run_add,
    MarkerSwapH.ms_scan_right_aux Z hZmem ho (Or.inl rfl) (hhd :: L) hhd (cbody W b ++ R)]
  rw [TM.run_add, MarkerSwapH.mswap_run_one,
    MarkerSwapH.step_S 2 3 (by decide) (by decide) hhd hz
      ((ho :: Z).reverse ++ (hhd :: L)) (cbody W b ++ R) MarkerSwapH.msδ_2_hhd]
  rw [
    MarkerSwapH.ms_scan_left_aux (ho :: Z).reverse hVmem hz (Or.inr rfl) hhd L
      (cbody W b ++ R)]

/-- **`h2nh`（`mswapTM` 满义务）**：`mswapSteps` 步之内状态既不落 `0` 也不落 `4`。 -/
theorem ms_noHalt (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) (L R : List ΓH) :
    ∀ i < MarkerSwapH.mswapSteps W,
      (MarkerSwapH.mswapTM.run i (MarkerSwapH.mswapIn W a b L R)).state ≠ 0
      ∧ (MarkerSwapH.mswapTM.run i (MarkerSwapH.mswapIn W a b L R)).state ≠ 4 := by
  intro i hi
  have hpen : ¬ MarkerSwapH.mswapTM.halted
      (MarkerSwapH.mswapTM.run (MarkerSwapH.mswapSteps W - 1)
        (MarkerSwapH.mswapIn W a b L R)) := by
    unfold TM.halted
    rw [ms_penult W a b ha hb L R]
    simp [MarkerSwapH.mswapTM]
  have hh := not_halted_run_le MarkerSwapH.mswapTM hpen (j := i) (by omega)
  unfold TM.halted at hh
  simp only [MarkerSwapH.mswapTM] at hh
  exact ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩

/-! ## 11. 回墙机 `retTM` 的满义务不停机（末尾那步之前状态是 `walk`）-/

/-- **`retTM` 的倒数一格（`walk` 相位版）**：头压 `a0`（左带 `A ++ hs :: L`），
`|A| + 1` 步后头到墙上 `hs`、左带吃空成 `L`、状态仍是 `walk`。 -/
theorem retWalk_penult (A : List ΓH) (hA : hs ∉ A) (a0 : ΓH) (ha0 : a0 ≠ hs)
    (L t : List ΓH) :
    WallRoundH.retTM.run (A.length + 1)
        (WallRoundH.cfR WallRoundH.RT.walk (A ++ hs :: L) (a0 :: t))
      = WallRoundH.cfR WallRoundH.RT.walk L (hs :: (A.reverse ++ a0 :: t)) := by
  induction A generalizing a0 t with
  | nil =>
    rw [show ([] : List ΓH).length + 1 = 1 from rfl, List.nil_append,
      WallRoundH.s_walk_other a0 ha0 hs L t, List.reverse_nil, List.nil_append]
  | cons b A' ih =>
    have hb : b ≠ hs := fun h => hA (by simp [h])
    have hA' : hs ∉ A' := fun h => hA (by simp [h])
    rw [show (b :: A').length + 1 = 1 + (A'.length + 1) from by
        rw [List.length_cons]; omega,
      TM.run_add, List.cons_append,
      WallRoundH.s_walk_other a0 ha0 b (A' ++ hs :: L) t,
      ih hA' b hb (a0 :: t)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **`retTM` 的倒数一格（`turn` 起步整条）**：`|A| + 2` 步后状态仍是 `walk`（读头已到 `hs`）。 -/
theorem rt_penult (A : List ΓH) (hA : hs ∉ A) (a0 : ΓH) (ha0 : a0 ≠ hs)
    (L t : List ΓH) :
    (WallRoundH.retTM.run (A.length + 2)
      (WallRoundH.cfR WallRoundH.RT.turn (A ++ hs :: L) (a0 :: t))).state
      = WallRoundH.RT.walk := by
  rw [show A.length + 2 = 1 + (A.length + 1) from by omega, TM.run_add,
    WallRoundH.s_turn a0 (A ++ hs :: L) t, retWalk_penult A hA a0 ha0 L t]
  rfl

/-- **`h3nh`（`retTM` 满义务）**：`|A| + 3` 步之内状态不落 `done`（= 接受 = 拒绝）。 -/
theorem ret_noHalt (A : List ΓH) (hA : hs ∉ A) (a0 : ΓH) (ha0 : a0 ≠ hs)
    (L t : List ΓH) :
    ∀ i < A.length + 3,
      (WallRoundH.retTM.run i
        (WallRoundH.cfR WallRoundH.RT.turn (A ++ hs :: L) (a0 :: t))).state
        ≠ WallRoundH.RT.done := by
  intro i hi
  have hpen : ¬ WallRoundH.retTM.halted
      (WallRoundH.retTM.run (A.length + 2)
        (WallRoundH.cfR WallRoundH.RT.turn (A ++ hs :: L) (a0 :: t))) := by
    unfold TM.halted
    rw [rt_penult A hA a0 ha0 L t]
    simp [WallRoundH.retTM]
  have hh := not_halted_run_le WallRoundH.retTM hpen (j := i) (by omega)
  unfold TM.halted at hh
  simp only [WallRoundH.retTM] at hh
  intro h
  exact hh (Or.inl h)

end WallHeadH
end PvsNP

#print axioms PvsNP.WallHeadH.wh1_scan
#print axioms PvsNP.WallHeadH.wh1_dec_hz_aux
#print axioms PvsNP.WallHeadH.wh1_run
#print axioms PvsNP.WallHeadH.wh1_tapeStr
#print axioms PvsNP.WallHeadH.simRegion_to_wall
#print axioms PvsNP.WallHeadH.wh1_demo
#print axioms PvsNP.WallHeadH.not_halted_run_le
#print axioms PvsNP.WallHeadH.wh1_penult
#print axioms PvsNP.WallHeadH.wh1_noHalt
#print axioms PvsNP.WallHeadH.ms_penult
#print axioms PvsNP.WallHeadH.ms_noHalt
#print axioms PvsNP.WallHeadH.retWalk_penult
#print axioms PvsNP.WallHeadH.rt_penult
#print axioms PvsNP.WallHeadH.ret_noHalt
