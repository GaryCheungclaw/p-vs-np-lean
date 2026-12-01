import PvsNP.PatchSymTM

/-!
# 洞#4 · A2：`patchSymFrom` —— `W` 从带上数出来的写符号 + 挪头标机

判定见 `GAP_DECISION_1_20261129.md` §3 第 2 行（A2，400–500 行，风险最高）。
与 `ApplyTM.applyTM W g' d` 的唯一区别：**`W` 不再是 `δ` 的参数**，而是运行期从
带上的一元计数器 `hw^W` 数出来（计数器由 A1 `WReadTM.wReadTM` 写在带左端）；
符号值 `a` 从一元块 `ho^a` 读出，方向从三格标志块（恰一格是 `dfl`）读出。

## 几何（物理带子，左→右）

```
L1 | hw^W | hz | ho^a | hz | f₀ f₁ f₂ | hs | cellsOf W vsL ++ headcell W v ++ cell W u ++ …
     ^起手(cnt 0)               ^方向块      ^格区左墙
```

* `cnt c`：右行数 `hw`，撞非 `hw`（= `hz`）时 `c` 即 `W`，转 `ra W 0`；
* `ra W j`：右行数 `ho`（= 符号值 `a`），撞 `hz` 转 `dird W j 0`；
* `dird W a j`：读三格标志块，第 `j` 格是 `dfl` 就定为第 `j` 个方向（0=right,1=stay,2=left）；
* `scan W a d` → `wr W a d c` → 方向步 → `home`：与 `applyTM` 逐字同构，只是 `W` 来自计数器。

出口（`right` 支，见 `patchSymFrom_run_right`）：格体已改、头标已挪，
`exit` 左带 = `hz :: hz :: dfl :: hz :: ho^a ++ hz :: hw^W ++ L1`，右带 = 格区出口形状。

零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace PvsNP
namespace PatchSymFrom

open PvsNP.HeadTM3
open PvsNP.ApplyTM
  (hhd wsym aph written written_length written_notMem stepOf walkHit writePat walkHomeL
   mvRight mvStay mvLeft hz_ne_ho hhd_ne_hz hhd_ne_ho hs_ne_hhd hs_ne_ho hs_ne_hz
   hhd_notMem_cellsOf hhd_notMem_cell hhd_notMem_cbody hs_notMem_cellsOf hs_notMem_cell
   hs_notMem_cbody hs_notMem_dblk cell headcell cellsOf cbody cbody_cons)

/-- 方向标志块里的标记：`ΓH` 的 `3`（= `hx`，与 `DirDecodeTM.dfl` 同一个符号）。 -/
abbrev dfl : ΓH := 3

theorem dfl_ne_hhd : dfl ≠ hhd := by decide
theorem dfl_ne_hz : dfl ≠ hz := by decide
theorem dfl_ne_ho : dfl ≠ ho := by decide
theorem dfl_ne_hs : dfl ≠ hs := by decide
theorem hs_ne_hw : hs ≠ hw := by decide
theorem hhd_ne_hw : hhd ≠ hw := by decide

/-! ## 1. 状态与机器 -/

/-- 相位：
- `cnt c`：数 `hw^W` 计数器（`c` = 已数到）；
- `ra W j`：数 `ho^a` 符号块（`j` = 已数到，即符号值）；
- `dird W a j`：读三格方向块第 `j` 格；
- `scan W a d` / `wr W a d c` / `seekL c` / `home`：与 `applyTM` 同构；
- `err` / `halt`（= accept = reject）。 -/
inductive PS : Type
  | cnt (c : ℕ)
  | ra (W j : ℕ)
  | dird (W a j : ℕ)
  | scan (W a : ℕ) (d : Dir)
  | wr (W a : ℕ) (d : Dir) (c : ℕ)
  | seekL (c : ℕ)
  | home
  | err
  | halt
  deriving DecidableEq

/-- 转移表：`W a d` 全部来自带上，`δ` 里没有任何常量。 -/
def pδ : PS → ΓH → PS × ΓH × Dir
  | .cnt c, g => if g = hw then (.cnt (c + 1), g, Dir.right) else (.ra c 0, g, Dir.right)
  | .ra W j, g => if g = ho then (.ra W (j + 1), g, Dir.right) else (.dird W j 0, g, Dir.right)
  | .dird W a 0, g =>
      if g = dfl then (.scan W a Dir.right, g, Dir.right) else (.dird W a 1, g, Dir.right)
  | .dird W a 1, g =>
      if g = dfl then (.scan W a Dir.stay, g, Dir.right) else (.dird W a 2, g, Dir.right)
  | .dird W a 2, g =>
      if g = dfl then (.scan W a Dir.left, g, Dir.right) else (.err, g, Dir.stay)
  | .scan W a d, g =>
      if g = hhd then (.wr W a d (W - 1), aph d, Dir.right) else (.scan W a d, g, Dir.right)
  | .wr W a d c, g =>
      if c = 0 then
        (match d with
         | Dir.right => (.home, hhd, Dir.right)
         | Dir.stay => (.home, g, Dir.stay)
         | Dir.left => (.seekL (2 * W), g, Dir.stay))
      else (.wr W a d (c - 1), wsym W a c, Dir.right)
  | .seekL c, g => if c = 0 then (.home, hhd, Dir.left) else (.seekL (c - 1), g, Dir.left)
  | .home, g => if g = hs then (.halt, hs, Dir.stay) else (.home, g, Dir.left)
  | .err, g => (.err, g, Dir.stay)
  | .halt, g => (.halt, g, Dir.stay)

/-- **一致版写符号 + 挪头标机**：`W`、`a`、`d` 全从带上读。 -/
def patchSymFrom : TM PS ΓH where
  start := .cnt 0
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := pδ

theorem patchSymFrom_blank : patchSymFrom.blank = hz := rfl
theorem patchSymFrom_accept : patchSymFrom.accept = PS.halt := rfl

/-! ## 2. 配置构造器与单步 -/

/-- 空表当读空白 `hz`。 -/
def cf (q : PS) (L t : List ΓH) : Cfg PS ΓH :=
  match t with
  | [] => ⟨q, L, hz, []⟩
  | a :: r => ⟨q, L, a, r⟩

theorem cf_cons (q : PS) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    cf q L (a :: r) = ⟨q, L, a, r⟩ := rfl

theorem cf_state (q : PS) (L t : List ΓH) : (cf q L t).state = q := by cases t <;> rfl

theorem cf_left (q : PS) (L t : List ΓH) : (cf q L t).left = L := by cases t <;> rfl

theorem cf_tape (q : PS) (L t : List ΓH) (ht : t ≠ []) :
    (cf q L t).left ++ (cf q L t).head :: (cf q L t).right = L ++ t := by
  cases t with
  | nil => exact absurd rfl ht
  | cons a r => rfl

/-- 单步（`accept = reject = halt`）。 -/
theorem step_run (st : PS) (hst : st ≠ PS.halt)
    (l : List ΓH) (a : ΓH) (r : List ΓH) (q' : PS) (a' : ΓH) (dd : Dir)
    (h : patchSymFrom.δ st a = (q', a', dd)) :
    patchSymFrom.run 1 ⟨st, l, a, r⟩ = patchSymFrom.move q' l a' r dd := by
  have hh : ¬ patchSymFrom.halted ⟨st, l, a, r⟩ := by
    show ¬ (st = PS.halt ∨ st = PS.halt)
    simp [hst]
  have hstep : patchSymFrom.step ⟨st, l, a, r⟩ = patchSymFrom.move q' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show patchSymFrom.run 1 ⟨st, l, a, r⟩ = patchSymFrom.step ⟨st, l, a, r⟩ from rfl, hstep]

theorem run_succ (n : ℕ) (c : Cfg PS ΓH) :
    patchSymFrom.run (n + 1) c = patchSymFrom.run n (patchSymFrom.run 1 c) := rfl

/-! ## 3. 转移表的值 -/

theorem dCnt_hw (c : ℕ) :
    patchSymFrom.δ (PS.cnt c) hw = (PS.cnt (c + 1), hw, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dCnt_other (c : ℕ) (g : ΓH) (h : g ≠ hw) :
    patchSymFrom.δ (PS.cnt c) g = (PS.ra c 0, g, Dir.right) := by
  show (if g = hw then (PS.cnt (c + 1), g, Dir.right) else (PS.ra c 0, g, Dir.right)) = _
  rw [if_neg h]

theorem dRa_ho (W j : ℕ) :
    patchSymFrom.δ (PS.ra W j) ho = (PS.ra W (j + 1), ho, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dRa_other (W j : ℕ) (g : ΓH) (h : g ≠ ho) :
    patchSymFrom.δ (PS.ra W j) g = (PS.dird W j 0, g, Dir.right) := by
  show (if g = ho then (PS.ra W (j + 1), g, Dir.right) else (PS.dird W j 0, g, Dir.right)) = _
  rw [if_neg h]

theorem dDird0_dfl (W a : ℕ) :
    patchSymFrom.δ (PS.dird W a 0) dfl = (PS.scan W a Dir.right, dfl, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dDird0_other (W a : ℕ) (g : ΓH) (h : g ≠ dfl) :
    patchSymFrom.δ (PS.dird W a 0) g = (PS.dird W a 1, g, Dir.right) := by
  show (if g = dfl then (PS.scan W a Dir.right, g, Dir.right)
    else (PS.dird W a 1, g, Dir.right)) = _
  rw [if_neg h]

theorem dDird1_dfl (W a : ℕ) :
    patchSymFrom.δ (PS.dird W a 1) dfl = (PS.scan W a Dir.stay, dfl, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dDird1_other (W a : ℕ) (g : ΓH) (h : g ≠ dfl) :
    patchSymFrom.δ (PS.dird W a 1) g = (PS.dird W a 2, g, Dir.right) := by
  show (if g = dfl then (PS.scan W a Dir.stay, g, Dir.right)
    else (PS.dird W a 2, g, Dir.right)) = _
  rw [if_neg h]

theorem dDird2_dfl (W a : ℕ) :
    patchSymFrom.δ (PS.dird W a 2) dfl = (PS.scan W a Dir.left, dfl, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dDird2_other (W a : ℕ) (g : ΓH) (h : g ≠ dfl) :
    patchSymFrom.δ (PS.dird W a 2) g = (PS.err, g, Dir.stay) := by
  show (if g = dfl then (PS.scan W a Dir.left, g, Dir.right) else (PS.err, g, Dir.stay)) = _
  rw [if_neg h]

theorem dScanHit (W a : ℕ) (d : Dir) :
    patchSymFrom.δ (PS.scan W a d) hhd = (PS.wr W a d (W - 1), aph d, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dScanOther (W a : ℕ) (d : Dir) (g : ΓH) (h : g ≠ hhd) :
    patchSymFrom.δ (PS.scan W a d) g = (PS.scan W a d, g, Dir.right) := by
  show (if g = hhd then (PS.wr W a d (W - 1), aph d, Dir.right)
    else (PS.scan W a d, g, Dir.right)) = _
  rw [if_neg h]

theorem dWrPos (W a : ℕ) (d : Dir) (c : ℕ) (hc : c ≠ 0) (g : ΓH) :
    patchSymFrom.δ (PS.wr W a d c) g = (PS.wr W a d (c - 1), wsym W a c, Dir.right) := by
  show (if c = 0 then _ else (PS.wr W a d (c - 1), wsym W a c, Dir.right)) = _
  rw [if_neg hc]

theorem dWrZeroRight (W a : ℕ) (g : ΓH) :
    patchSymFrom.δ (PS.wr W a Dir.right 0) g = (PS.home, hhd, Dir.right) := by
  show (if (0 : ℕ) = 0 then _ else _) = _
  rw [if_pos rfl]

theorem dWrZeroStay (W a : ℕ) (g : ΓH) :
    patchSymFrom.δ (PS.wr W a Dir.stay 0) g = (PS.home, g, Dir.stay) := by
  show (if (0 : ℕ) = 0 then _ else _) = _
  rw [if_pos rfl]

theorem dWrZeroLeft (W a : ℕ) (g : ΓH) :
    patchSymFrom.δ (PS.wr W a Dir.left 0) g = (PS.seekL (2 * W), g, Dir.stay) := by
  show (if (0 : ℕ) = 0 then _ else _) = _
  rw [if_pos rfl]

theorem dSeekLPos (c : ℕ) (hc : c ≠ 0) (g : ΓH) :
    patchSymFrom.δ (PS.seekL c) g = (PS.seekL (c - 1), g, Dir.left) := by
  show (if c = 0 then _ else (PS.seekL (c - 1), g, Dir.left)) = _
  rw [if_neg hc]

theorem dSeekLZero (g : ΓH) :
    patchSymFrom.δ (PS.seekL 0) g = (PS.home, hhd, Dir.left) := by
  show (if (0 : ℕ) = 0 then _ else _) = _
  rw [if_pos rfl]

theorem dHomeWall :
    patchSymFrom.δ PS.home hs = (PS.halt, hs, Dir.stay) := by
  simp [patchSymFrom, pδ]

theorem dHomeOther (g : ΓH) (h : g ≠ hs) :
    patchSymFrom.δ PS.home g = (PS.home, g, Dir.left) := by
  show (if g = hs then _ else (PS.home, g, Dir.left)) = _
  rw [if_neg h]

/-! ## 4. 序段：数 `W`、数 `a` -/

theorem st_cnt_hw (c : ℕ) (L t : List ΓH) :
    patchSymFrom.run 1 (cf (PS.cnt c) L (hw :: t)) = cf (PS.cnt (c + 1)) (hw :: L) t := by
  have hδ := dCnt_hw c
  cases t with
  | nil =>
    rw [cf_cons, step_run (PS.cnt c) (by simp) L hw [] (PS.cnt (c + 1)) hw Dir.right hδ]
    simp [TM.move, cf, patchSymFrom]
  | cons a r =>
    rw [cf_cons,
      step_run (PS.cnt c) (by simp) L hw (a :: r) (PS.cnt (c + 1)) hw Dir.right hδ]
    simp [TM.move, cf, patchSymFrom]

theorem st_cnt_other (c : ℕ) (g : ΓH) (hg : g ≠ hw) (L t : List ΓH) :
    patchSymFrom.run 1 (cf (PS.cnt c) L (g :: t)) = cf (PS.ra c 0) (g :: L) t := by
  have hδ := dCnt_other c g hg
  cases t with
  | nil =>
    rw [cf_cons, step_run (PS.cnt c) (by simp) L g [] (PS.ra c 0) g Dir.right hδ]
    simp [TM.move, cf, patchSymFrom]
  | cons a r =>
    rw [cf_cons, step_run (PS.cnt c) (by simp) L g (a :: r) (PS.ra c 0) g Dir.right hδ]
    simp [TM.move, cf, patchSymFrom]

theorem st_ra_ho (W j : ℕ) (L t : List ΓH) :
    patchSymFrom.run 1 (cf (PS.ra W j) L (ho :: t)) = cf (PS.ra W (j + 1)) (ho :: L) t := by
  have hδ := dRa_ho W j
  cases t with
  | nil =>
    rw [cf_cons, step_run (PS.ra W j) (by simp) L ho [] (PS.ra W (j + 1)) ho Dir.right hδ]
    simp [TM.move, cf, patchSymFrom]
  | cons a r =>
    rw [cf_cons, step_run (PS.ra W j) (by simp) L ho (a :: r) (PS.ra W (j + 1)) ho Dir.right hδ]
    simp [TM.move, cf, patchSymFrom]

theorem st_ra_other (W j : ℕ) (g : ΓH) (hg : g ≠ ho) (L t : List ΓH) :
    patchSymFrom.run 1 (cf (PS.ra W j) L (g :: t)) = cf (PS.dird W j 0) (g :: L) t := by
  have hδ := dRa_other W j g hg
  cases t with
  | nil =>
    rw [cf_cons, step_run (PS.ra W j) (by simp) L g [] (PS.dird W j 0) g Dir.right hδ]
    simp [TM.move, cf, patchSymFrom]
  | cons a r =>
    rw [cf_cons, step_run (PS.ra W j) (by simp) L g (a :: r) (PS.dird W j 0) g Dir.right hδ]
    simp [TM.move, cf, patchSymFrom]

theorem rep_append_hw (n : ℕ) (L : List ΓH) :
    List.replicate n hw ++ hw :: L = List.replicate (n + 1) hw ++ L := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

theorem rep_append_ho (n : ℕ) (L : List ΓH) :
    List.replicate n ho ++ ho :: L = List.replicate (n + 1) ho ++ L := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-- 数 `W`：`run W` 把 `hw^W` 数进状态，落到 `cnt W`。 -/
theorem cnt_run :
    ∀ (W : ℕ) (L t : List ΓH),
      patchSymFrom.run W (cf (PS.cnt 0) L (List.replicate W hw ++ t))
        = cf (PS.cnt W) L t
  | 0, L, t => rfl
  | W + 1, L, t => by
    rw [run_succ W,
      show List.replicate (W + 1) hw ++ t = hw :: (List.replicate W hw ++ t) from by
        rw [List.replicate_succ, List.cons_append],
      st_cnt_hw 0 L (List.replicate W hw ++ t), cnt_run W (hw :: L) t, rep_append_hw W L]

/-- 数 `a`：`run a` 把 `ho^a` 数进状态，`ra W a`。 -/
theorem ra_run :
    ∀ (a j W : ℕ) (L t : List ΓH),
      patchSymFrom.run a (cf (PS.ra W j) L (List.replicate a ho ++ t))
        = cf (PS.ra W (j + a)) L t
  | 0, j, W, L, t => by
    rw [show j + 0 = j from by omega]
    rfl
  | a + 1, j, W, L, t => by
    rw [run_succ a,
      show List.replicate (a + 1) ho ++ t = ho :: (List.replicate a ho ++ t) from by
        rw [List.replicate_succ, List.cons_append],
      st_ra_ho W j L (List.replicate a ho ++ t),
      ra_run a (j + 1) W (ho :: L) t, rep_append_ho a L,
      show j + 1 + a = j + (a + 1) from by omega]

/-- **序段**：`run (W + a + 2)` 从入口走到 `scan W a`（已定方向前），读头落 `dird W a 0`。 -/
theorem prologue_run (W a : ℕ) (L1 : List ΓH) (t : List ΓH) :
    patchSymFrom.run (W + a + 2)
      (cf (PS.cnt 0) L1
        (List.replicate W hw ++ (hz :: (List.replicate a ho ++ (hz :: t)))))
      = cf (PS.dird W a 0)
          (hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1)))) t := by
  rw [show W + a + 2 = W + (1 + (a + 1)) from by omega,
    patchSymFrom.run_add W (1 + (a + 1)),
    cnt_run W L1 (hz :: (List.replicate a ho ++ (hz :: t))),
    patchSymFrom.run_add 1 (a + 1),
    st_cnt_other W hz (by decide) (List.replicate W hw ++ L1)
      (List.replicate a ho ++ (hz :: t)),
    patchSymFrom.run_add a 1,
    ra_run a 0 W (hz :: (List.replicate W hw ++ L1)) (hz :: t),
    show 0 + a = a from by omega,
    st_ra_other W a hz (by decide)
      (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1))) t]

/-! ## 5. 方向块三步 -/

theorem dir_right (W a : ℕ) (L : List ΓH) (t : List ΓH) :
    patchSymFrom.run 1 (cf (PS.dird W a 0) L (dfl :: hz :: hz :: t))
      = cf (PS.scan W a Dir.right) (dfl :: L) (hz :: hz :: t) := by
  rw [cf_cons, step_run (PS.dird W a 0) (by simp) L dfl (hz :: hz :: t)
    (PS.scan W a Dir.right) dfl Dir.right (dDird0_dfl W a)]
  simp [TM.move, cf, patchSymFrom]

theorem dir_stay (W a : ℕ) (L : List ΓH) (t : List ΓH) :
    patchSymFrom.run 2 (cf (PS.dird W a 0) L (hz :: dfl :: hz :: t))
      = cf (PS.scan W a Dir.stay) (dfl :: hz :: L) (hz :: t) := by
  rw [show 2 = 1 + 1 from by omega, patchSymFrom.run_add 1 1,
    cf_cons, step_run (PS.dird W a 0) (by simp) L hz (dfl :: hz :: t)
      (PS.dird W a 1) hz Dir.right (dDird0_other W a hz (by decide)),
    mvRight, cf_cons,
    step_run (PS.dird W a 1) (by simp) (hz :: L) dfl (hz :: t)
      (PS.scan W a Dir.stay) dfl Dir.right (dDird1_dfl W a),
    mvRight]

theorem dir_left (W a : ℕ) (L : List ΓH) (t : List ΓH) :
    patchSymFrom.run 3 (cf (PS.dird W a 0) L (hz :: hz :: dfl :: t))
      = cf (PS.scan W a Dir.left) (dfl :: hz :: hz :: L) t := by
  rw [show 3 = 1 + (1 + 1) from by omega, patchSymFrom.run_add 1 (1 + 1),
    cf_cons, step_run (PS.dird W a 0) (by simp) L hz (hz :: dfl :: t)
      (PS.dird W a 1) hz Dir.right (dDird0_other W a hz (by decide)),
    mvRight,
    show 1 + 1 = 1 + 1 from rfl, patchSymFrom.run_add 1 1,
    cf_cons, step_run (PS.dird W a 1) (by simp) (hz :: L) hz (dfl :: t)
      (PS.dird W a 2) hz Dir.right (dDird1_other W a hz (by decide)),
    mvRight, cf_cons,
    step_run (PS.dird W a 2) (by simp) (hz :: hz :: L) dfl t
      (PS.scan W a Dir.left) dfl Dir.right (dDird2_dfl W a),
    mvRight]

/-! ## 6. 主规格：`right` -/

theorem wsym_ne_hs (W a : ℕ) : ∀ k : ℕ, wsym W a k ≠ hs := by
  intro k
  by_cases h : k ≤ W - (a + 2)
  · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
  · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm

/-- **右移主规格**：计数器段 + 方向块 + 扫描 + 覆写 + 方向步 + 回墙，逐字落点。
左侧尾巴 `L1` 原样（`X.reverse ++ x :: L0` 那部分由 `home` 摊到左带）。 -/
theorem patchSymFrom_run_right (W a v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWa : a + 3 ≤ W) (hv : v + 2 ≤ W) :
    patchSymFrom.run (2 * (cellsOf W vsL).length + 3 * W + a + 8)
      (cf (PS.cnt 0) L1
        (List.replicate W hw ++ (hz :: (List.replicate a ho ++ (hz ::
          dfl :: hz :: hz :: hs ::
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)))))
      = ⟨PS.halt,
          hz :: hz :: dfl :: hz :: (List.replicate a ho ++ (hz ::
            (List.replicate W hw ++ L1))),
          hs,
          cellsOf W vsL ++ cell W a ++ headcell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  -- 序段
  have hp := prologue_run W a L1
    (dfl :: hz :: hz :: hs :: cellsOf W vsL ++ headcell W v ++ cell W u
      ++ cellsOf W vsR ++ hm :: rest)
  -- 方向块
  have hd := dir_right W a
    (hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1))))
    (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest))
  rw [show 2 * (cellsOf W vsL).length + 3 * W + a + 8
      = (W + a + 2) + (1 + ((cellsOf W vsL).length + 2 + (W - 1 + 1)
        + ((cellsOf W vsL).length + 2 + W))) from by omega,
    patchSymFrom.run_add (W + a + 2) (1 + ((cellsOf W vsL).length + 2 + (W - 1 + 1)
      + ((cellsOf W vsL).length + 2 + W))), hp, hd,
    patchSymFrom.run_add 1 ((cellsOf W vsL).length + 2 + (W - 1 + 1)
      + ((cellsOf W vsL).length + 2 + W))]
  -- 扫描相（`walkHit`）
  rw [show cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
      = cellsOf W vsL ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) from by
    simp [headcell],
    walkHit patchSymFrom hhd (PS.scan W a Dir.right) (PS.wr W a Dir.right (W - 1))
      (aph Dir.right) Dir.right (by intro h; cases h) (by intro h; cases h)
      (fun g hg => dScanOther W a Dir.right g hg) (dScanHit W a Dir.right)
      (hz :: (hs :: cellsOf W vsL)) (by
        simp [hhd_ne_hz, dfl_ne_hhd, hs_ne_hhd, hhd_notMem_cellsOf]) hz (by decide)
      (dfl :: (hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1)))))
      (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest),
    mvRight]
  -- 覆写相（`writePat`）
  rw [patchSymFrom.run_add (W - 1) (1 + ((cellsOf W vsL).length + 2 + W))]
  have hne : ∀ c : ℕ, 1 ≤ c → PS.wr W a Dir.right c ≠ patchSymFrom.accept := by
    intro c _ h; cases h
  have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length
      = (W - 1) - 1 := by simp; omega
  rw [show cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
      = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
        ++ hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest) from by
    simp [cbody_cons, cell, List.append_assoc],
    writePat patchSymFrom (wsym W a) (fun c => PS.wr W a Dir.right c) hne hne
      (fun c g hc => dWrPos W a Dir.right c (by omega) g) (W - 1) (by omega)
      (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
      (dfl :: (hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1))))) ho hz
      (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  -- 方向步
  rw [patchSymFrom.run_add 1 ((cellsOf W vsL).length + 2 + W),
    step_run (PS.wr W a Dir.right 0) (by simp)
      (hz :: ((hz :: (hs :: cellsOf W vsL)).reverse
        ++ (dfl :: (hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1)))))))
      hz (cbody W u ++ cellsOf W vsR ++ hm :: rest) PS.home hhd Dir.right
      (dWrZeroRight W a hz),
    mvRight]
  -- 回墙相（`walkHomeL`）
  have hsA : hs ∉ (written (wsym W a) (W - 1)
      ++ hz :: (hz :: (hs :: cellsOf W vsL)).reverse) := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨written_notMem (wsym W a) hs (wsym_ne_hs W a) (W - 1), by decide, by decide,
      by simp [hs_ne_hhd, hs_ne_hz, hs_ne_ho, hs_notMem_cellsOf]⟩
  exact walkHomeL patchSymFrom hs PS.home PS.halt (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dHomeOther g hg) dHomeWall
    (written (wsym W a) (W - 1) ++ hz :: (hz :: (hs :: cellsOf W vsL)).reverse) hsA ho
    (by decide) ((dfl :: (hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1))))))
    (cbody W u ++ cellsOf W vsR ++ hm :: rest)

/-! ## 7. 主规格：`stay` -/

theorem patchSymFrom_run_stay (W a v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWa : a + 3 ≤ W) (hv : v + 2 ≤ W) :
    patchSymFrom.run (2 * (cellsOf W vsL).length + 3 * W + a + 9)
      (cf (PS.cnt 0) L1
        (List.replicate W hw ++ (hz :: (List.replicate a ho ++ (hz ::
          hz :: dfl :: hz :: hs ::
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)))))
      = ⟨PS.halt,
          hz :: dfl :: hz :: hz :: (List.replicate a ho ++ (hz ::
            (List.replicate W hw ++ L1))),
          hs,
          cellsOf W vsL ++ headcell W a ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  have hp := prologue_run W a L1
    (hz :: dfl :: hz :: hs :: cellsOf W vsL ++ headcell W v ++ cell W u
      ++ cellsOf W vsR ++ hm :: rest)
  have hd := dir_stay W a
    (hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1))))
    (hs :: (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest))
  rw [show 2 * (cellsOf W vsL).length + 3 * W + a + 9
      = (W + a + 2) + (2 + ((cellsOf W vsL).length + 2 + (W - 1 + 1)
        + ((cellsOf W vsL).length + 2 + W + 1))) from by omega,
    patchSymFrom.run_add (W + a + 2) (2 + ((cellsOf W vsL).length + 2 + (W - 1 + 1)
      + ((cellsOf W vsL).length + 2 + W + 1))), hp, hd,
    patchSymFrom.run_add 2 ((cellsOf W vsL).length + 2 + (W - 1 + 1)
      + ((cellsOf W vsL).length + 2 + W + 1))]
  rw [show cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
      = cellsOf W vsL ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) from by
    simp [headcell],
    walkHit patchSymFrom hhd (PS.scan W a Dir.stay) (PS.wr W a Dir.stay (W - 1))
      (aph Dir.stay) Dir.right (by intro h; cases h) (by intro h; cases h)
      (fun g hg => dScanOther W a Dir.stay g hg) (dScanHit W a Dir.stay)
      (hz :: (hs :: cellsOf W vsL)) (by
        simp [hhd_ne_hz, dfl_ne_hhd, hs_ne_hhd, hhd_notMem_cellsOf]) hz (by decide)
      (dfl :: (hz :: hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1)))))
      (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest),
    mvRight]
  rw [patchSymFrom.run_add (W - 1) (1 + ((cellsOf W vsL).length + 2 + W + 1))]
  have hne : ∀ c : ℕ, 1 ≤ c → PS.wr W a Dir.stay c ≠ patchSymFrom.accept := by
    intro c _ h; cases h
  have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length
      = (W - 1) - 1 := by simp; omega
  rw [show cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
      = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
        ++ hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest) from by
    simp [cbody_cons, cell, List.append_assoc],
    writePat patchSymFrom (wsym W a) (fun c => PS.wr W a Dir.stay c) hne hne
      (fun c g hc => dWrPos W a Dir.stay c (by omega) g) (W - 1) (by omega)
      (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
      (dfl :: (hz :: hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1)))))
      ho hz (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  rw [patchSymFrom.run_add 1 ((cellsOf W vsL).length + 2 + W + 1),
    step_run (PS.wr W a Dir.stay 0) (by simp)
      (hz :: ((hz :: (hs :: cellsOf W vsL)).reverse
        ++ (dfl :: (hz :: hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1)))))))
      hz (cbody W u ++ cellsOf W vsR ++ hm :: rest) PS.home hz Dir.stay
      (dWrZeroStay W a hz),
    mvStay]
  have hsA : hs ∉ (written (wsym W a) (W - 1)
      ++ hz :: (hz :: (hs :: cellsOf W vsL)).reverse) := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨written_notMem (wsym W a) hs (wsym_ne_hs W a) (W - 1), by decide, by decide,
      by simp [hs_ne_hhd, hs_ne_hz, hs_ne_ho, hs_notMem_cellsOf]⟩
  exact walkHomeL patchSymFrom hs PS.home PS.halt (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dHomeOther g hg) dHomeWall
    (written (wsym W a) (W - 1) ++ hz :: (hz :: (hs :: cellsOf W vsL)).reverse) hsA hz
    (by decide)
    (dfl :: (hz :: hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1)))))
    (cbody W u ++ cellsOf W vsR ++ hm :: rest)

/-! ## 8. 与定值版对照（`W` 取定值时落点一致） -/

/-- **对照**：同一条物理带子上，本机（读完计数器后）与定值版 `applyTM W a d`
走完落成**同一条带子**。`right` 支；左带尾巴只差「计数器 + 符号块 + 方向块」那段原样保留。 -/
theorem patchSymFrom_eq_patchSymTM (W a v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWa : a + 3 ≤ W) (hv : v + 2 ≤ W) :
    let c1 := patchSymFrom.run (2 * (cellsOf W vsL).length + 3 * W + a + 8)
      (cf (PS.cnt 0) L1
        (List.replicate W hw ++ (hz :: (List.replicate a ho ++ (hz ::
          dfl :: hz :: hz :: hs ::
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)))))
    let L1' := dfl :: hz :: hz :: hz :: (List.replicate a ho ++ (hz ::
      (List.replicate W hw ++ L1)))
    let c2 := (ApplyTM.applyTM W a Dir.right).run (ApplyTM.patchSymSteps W Dir.right
      (cellsOf W vsL).length)
      ⟨ApplyTM.St.scan, L1', hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
    c1.left ++ c1.head :: c1.right = c2.left ++ c2.head :: c2.right := by
  intro c1 L1' c2
  rw [patchSymFrom_run_right W a v u vsL vsR L1 rest hW hWa hv]
  rw [show (⟨PS.halt,
        hz :: hz :: dfl :: hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1))),
        hs,
        cellsOf W vsL ++ cell W a ++ headcell W u ++ cellsOf W vsR ++ hm :: rest⟩
      : Cfg PS ΓH).left
      = hz :: hz :: dfl :: hz :: (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1)))
      from rfl]
  rw [PatchSymTM.patchSym_run_right W a v u vsL vsR L1' rest hW hWa hv]
  rfl

/-! ## 9. 序段不停机 -/

/-- `cnt` 相：`t ≤ W` 时还在数（`cnt`）。 -/
theorem cnt_le (W t : ℕ) (ht : t ≤ W) (L t1 : List ΓH) :
    patchSymFrom.run t (cf (PS.cnt 0) L (List.replicate W hw ++ t1))
      = cf (PS.cnt t) (List.replicate t hw ++ L) (List.replicate (W - t) hw ++ t1) := by
  have h : W = t + (W - t) := (Nat.add_sub_of_le ht).symm
  conv_lhs => rw [h, List.replicate_add, List.append_assoc]
  exact cnt_run t L (List.replicate (W - t) hw ++ t1)

/-- `ra` 相：`t ≤ a` 时还在数（`ra`）。 -/
theorem ra_le (W a t : ℕ) (ht : t ≤ a) (L t1 : List ΓH) :
    patchSymFrom.run t (cf (PS.ra W 0) L (List.replicate a ho ++ t1))
      = cf (PS.ra W t) (List.replicate t ho ++ L) (List.replicate (a - t) ho ++ t1) := by
  have h : a = t + (a - t) := (Nat.add_sub_of_le ht).symm
  conv_lhs => rw [h, List.replicate_add, List.append_assoc]
  have := ra_run t 0 W L (List.replicate (a - t) ho ++ t1)
  simpa [show 0 + t = t from by omega] using this

/-- **序段不停机**：`t < W + a + 2` 时状态不是 `halt`（喂 `seq` 的第一步）。 -/
theorem patchSymFrom_notHalted_prologue (W a : ℕ) (L1 : List ΓH) (t1 : List ΓH) :
    ∀ t, t < W + a + 2 →
      ¬ patchSymFrom.halted
        (patchSymFrom.run t (cf (PS.cnt 0) L1
          (List.replicate W hw ++ (hz :: (List.replicate a ho ++ (hz :: t1)))))) := by
  intro t ht
  by_cases h1 : t ≤ W
  · rw [cnt_le W t h1 L1 (hz :: (List.replicate a ho ++ (hz :: t1)))]
    simp [TM.halted, cf_state, patchSymFrom]
  · push_neg at h1
    obtain ⟨j, rfl⟩ : ∃ j, t = W + 1 + j := ⟨t - W - 1, by omega⟩
    rw [show W + 1 + j = W + (1 + j) from by omega,
      patchSymFrom.run_add W (1 + j),
      cnt_run W L1 (hz :: (List.replicate a ho ++ (hz :: t1))),
      patchSymFrom.run_add 1 j,
      st_cnt_other W hz (by decide) (List.replicate W hw ++ L1)
        (List.replicate a ho ++ (hz :: t1))]
    by_cases h2 : j ≤ a
    · rw [ra_le W a j h2 (hz :: (List.replicate W hw ++ L1)) (hz :: t1)]
      simp [TM.halted, cf_state, patchSymFrom]
    · push_neg at h2
      obtain ⟨j2, rfl⟩ : ∃ j2, j = a + 1 + j2 := ⟨j - a - 1, by omega⟩
      have hj2 : j2 < 1 := by omega
      rw [show a + 1 + j2 = a + (1 + j2) from by omega,
        patchSymFrom.run_add a (1 + j2),
        ra_run a 0 W (hz :: (List.replicate W hw ++ L1)) (hz :: t1),
        show 0 + a = a from by omega,
        patchSymFrom.run_add 1 j2,
        st_ra_other W a hz (by decide)
          (List.replicate a ho ++ (hz :: (List.replicate W hw ++ L1))) t1]
      have hz0 : j2 = 0 := by omega
      subst hz0
      simp [TM.halted, cf_state, patchSymFrom]

end PatchSymFrom
end PvsNP

#print axioms PvsNP.PatchSymFrom.prologue_run
#print axioms PvsNP.PatchSymFrom.patchSymFrom_run_right
#print axioms PvsNP.PatchSymFrom.patchSymFrom_run_stay
#print axioms PvsNP.PatchSymFrom.patchSymFrom_eq_patchSymTM
#print axioms PvsNP.PatchSymFrom.patchSymFrom_notHalted_prologue
