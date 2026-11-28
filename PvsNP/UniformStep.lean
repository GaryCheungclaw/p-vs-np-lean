import PvsNP.UniformApply

/-!
# 一致版单步机 `patchSymFrom`（③）

起点：`b41fb8c`（`UniformApply` 全绿）。本文件只**新增**，不动任何旧文件。

## 拍板的三条

**(1) 参数区常驻布局（不再逐字对齐 `applyTM` 的出口）。**
`applyTM` 把 `W g'` 烧进 `δ`、出口带里没有参数残留。一致版没这个奢侈：参数必须在带上、
且一整回合里不能动。所以本文件定义**自己的**出口：带子最右端有一块固定的**参数区**

```
   … cells …  hm  ⟨ pRegion W g' q' d ⟩  hz :: rest
pRegion W g' q' d = hw^W ++ [ho] ++ hw^g' ++ [ho] ++ hw^q' ++ [ho] ++ dblk d
```

（`hm` 是格区结束标记；参数区用 `ho` 分隔三段一元块 + 一块方向，`hz` 收尾。）
机器每回合**只读**这一区（`.pre → .rW/.rG/.rQ/.rD0/.rD1 → .back`），一个符号都不写，
于是「残留 `hz` 谁吃」的问题不存在：参数区原样留在那里，下游一致版单步机按同一布局读。

**(2) `g' = 0` 补上**（照 `UniformPatch.posIn_zero` 的补法）：`wsymFrom_run_zero`。

**(3) 方向 `d` 走运行期读**：三向块 `dblk` 复用 `UniformState.dirDecode` 的两向编码
（`ho::hw` = 左、`hw::ho` = 右），加一个 stay 编码 `ho::ho`（`dirDecode` 会判 `err`，
故不冲突）。`.rD0/.rD1` 两相把块读进状态里的 `d`。

## 交付

`patchSymFrom`：`posIn`（定位，用 `walkHit`）→ 读参数区 → `back`（回 `hs`）→
`wsymFrom` 同款写格体（`scan/wr`，用 `ApplyTM.wsym` + `ApplyTMWalk.writePat`）→
按 `d` 摆头（`home` / `right` / `left`）。

出口（`d = right`，其它两向见对应定理）：

```
⟨halt, L1, hs, cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: pRegion W g' q' d ++ hz :: rest⟩
```

即「格体符号已改 + 头已按方向摆好 + 参数区原样」。

零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace UniformStep

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.UniformPatch (runOneR runOneS repc)
open PvsNP.UniformApply (WS wδ wsymFrom scanWstep scanGstep wrStep_go wsIn dWsG_ho dWrZero)

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem ho_ne_hz' : ho ≠ hz := fun h => hz_ne_ho h.symm

/-! ## 0. 参数区与方向块 -/

/-- 方向编码块（读头在块首，两符号）：
`ho::hw` = 左、`hw::ho` = 右（这两条与 `UniformState.DirDecode` 逐字一致）、
`ho::ho` = 原地（`dirDecode` 视作坏块，故不冲突）。 -/
def dblk : Dir → List ΓH
  | Dir.left => [ho, hw]
  | Dir.right => [hw, ho]
  | Dir.stay => [ho, ho]

/-- 常驻**参数区**：`W`、`g'`、`q'` 三段一元块（`ho` 分隔）+ 方向块。
接在 `hm` 之后、`hz :: rest` 之前；一整回合内机器只读不写。 -/
def pRegion (W g' q' : ℕ) (d : Dir) : List ΓH :=
  List.replicate W hw ++ [ho] ++ List.replicate g' hw ++ [ho] ++ List.replicate q' hw
    ++ [ho] ++ dblk d

theorem dblk_length (d : Dir) : (dblk d).length = 2 := by cases d <;> rfl

theorem pRegion_length (W g' q' : ℕ) (d : Dir) :
    (pRegion W g' q' d).length = W + g' + q' + 5 := by
  simp [pRegion, dblk_length]
  omega

/-- 参数区里没有 `hm` / `hs`（机器在区里走左行时才敢用它们当墙）。 -/
theorem hm_notMem_dblk : ∀ d : Dir, hm ∉ dblk d
  | Dir.left => by decide
  | Dir.right => by decide
  | Dir.stay => by decide

theorem hs_notMem_dblk : ∀ d : Dir, hs ∉ dblk d
  | Dir.left => by decide
  | Dir.right => by decide
  | Dir.stay => by decide

theorem hm_notMem_pRegion : ∀ (W g' q' : ℕ) (d : Dir), hm ∉ pRegion W g' q' d
  | W, g', q', Dir.left => by
    simp [pRegion, dblk, (show (hm : ΓH) ≠ hw from by decide),
      (show (hm : ΓH) ≠ ho from by decide)]
  | W, g', q', Dir.right => by
    simp [pRegion, dblk, (show (hm : ΓH) ≠ hw from by decide),
      (show (hm : ΓH) ≠ ho from by decide)]
  | W, g', q', Dir.stay => by
    simp [pRegion, dblk, (show (hm : ΓH) ≠ hw from by decide),
      (show (hm : ΓH) ≠ ho from by decide)]

theorem hs_notMem_pRegion : ∀ (W g' q' : ℕ) (d : Dir), hs ∉ pRegion W g' q' d
  | W, g', q', Dir.left => by
    simp [pRegion, dblk, (show (hs : ΓH) ≠ hw from by decide),
      (show (hs : ΓH) ≠ ho from by decide)]
  | W, g', q', Dir.right => by
    simp [pRegion, dblk, (show (hs : ΓH) ≠ hw from by decide),
      (show (hs : ΓH) ≠ ho from by decide)]
  | W, g', q', Dir.stay => by
    simp [pRegion, dblk, (show (hs : ΓH) ≠ hw from by decide),
      (show (hs : ΓH) ≠ ho from by decide)]

/-! ## 1. 状态与转移表 -/

/-- 相位：
- `pre`：右行撞 `hm`（定位格区终点）；
- `rW k` / `rG W j` / `rQ W g' j`：读参数区三段一元块；
- `rD0 / rD1`：读方向块两符号；
- `back W g' d`：左行回 `hs`；
- `scan / wr c / seekL c`：`wsymFrom` 同款写格体；
- `home`：左行回 `hs` 收；
- `err` / `halt`。 -/
inductive PS
  | pre
  | rW (k : ℕ)
  | rG (W j : ℕ)
  | rQ (W g' j : ℕ)
  | rD0 (W g' q' : ℕ)
  | rD1 (W g' q' : ℕ) (b0 : ΓH)
  | back (W g' : ℕ) (d : Dir)
  | scan (W g' : ℕ) (d : Dir)
  | wr (W g' : ℕ) (d : Dir) (c : ℕ)
  | seekL (W g' : ℕ) (d : Dir) (c : ℕ)
  | home
  | err
  | halt
  deriving DecidableEq, Repr

/-- 转移表。参数一律在状态计数器里（从带上读），`δ` 里没有 `W g' q' d` 常量。 -/
def pδ : PS → ΓH → PS × ΓH × Dir
  | .pre, g => if g = hm then (.rW 0, g, Dir.right) else (.pre, g, Dir.right)
  | .rW k, g => if g = hw then (.rW (k + 1), g, Dir.right) else (.rG k 0, g, Dir.right)
  | .rG W j, g => if g = hw then (.rG W (j + 1), g, Dir.right) else (.rQ W j 0, g, Dir.right)
  | .rQ W g' j, g =>
      if g = hw then (.rQ W g' (j + 1), g, Dir.right) else (.rD0 W g' j, g, Dir.right)
  | .rD0 W g' q', g => (.rD1 W g' q' g, g, Dir.right)
  | .rD1 W g' q' b0, g =>
      if b0 = ho then
        (if g = hw then (.back W g' Dir.left, g, Dir.right)
         else if g = ho then (.back W g' Dir.stay, g, Dir.right) else (.err, g, Dir.stay))
      else if b0 = hw then
        (if g = ho then (.back W g' Dir.right, g, Dir.right) else (.err, g, Dir.stay))
      else (.err, g, Dir.stay)
  | .back W g' d, g => if g = hs then (.scan W g' d, g, Dir.stay) else (.back W g' d, g, Dir.left)
  | .scan W g' d, g =>
      if g = hhd then (.wr W g' d (W - 1), aph d, Dir.right) else (.scan W g' d, g, Dir.right)
  | .wr W g' d c, g =>
      if c = 0 then
        (match d with
         | Dir.right => (.home, hhd, Dir.right)
         | Dir.stay => (.home, g, Dir.stay)
         | Dir.left => (.seekL W g' d (2 * W), g, Dir.stay))
      else (.wr W g' d (c - 1), wsym W g' c, Dir.right)
  | .seekL W g' d c, g =>
      if c = 0 then (.home, hhd, Dir.left) else (.seekL W g' d (c - 1), g, Dir.left)
  | .home, g => if g = hs then (.halt, hs, Dir.stay) else (.home, g, Dir.left)
  | .err, g => (.err, g, Dir.stay)
  | .halt, g => (.halt, g, Dir.stay)

/-- 一致版单步机：`posIn`（定位）→ 读参数区 → `wsymFrom` 写格体 → 按方向摆头。 -/
def patchSymFrom : TM PS ΓH where
  start := .pre
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := pδ

theorem patchSymFrom_blank : patchSymFrom.blank = hz := rfl
theorem patchSymFrom_accept : patchSymFrom.accept = PS.halt := rfl

/-! ## 2. 转移表的值 -/

theorem dPre_hit : patchSymFrom.δ PS.pre hm = (PS.rW 0, hm, Dir.right) := by
  show (if hm = hm then (PS.rW 0, hm, Dir.right) else (PS.pre, hm, Dir.right)) = _ 
  rw [if_pos rfl]

theorem dPre_other (g : ΓH) (h : g ≠ hm) :
    patchSymFrom.δ PS.pre g = (PS.pre, g, Dir.right) := by
  show (if g = hm then (PS.rW 0, g, Dir.right) else (PS.pre, g, Dir.right)) = _
  rw [if_neg h]

theorem dRW_hw (k : ℕ) : patchSymFrom.δ (PS.rW k) hw = (PS.rW (k + 1), hw, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dRW_ho (k : ℕ) : patchSymFrom.δ (PS.rW k) ho = (PS.rG k 0, ho, Dir.right) := by
  show (if ho = hw then (PS.rW (k + 1), ho, Dir.right) else (PS.rG k 0, ho, Dir.right)) = _
  rw [if_neg (by decide : ¬ (ho : ΓH) = hw)]

theorem dRG_hw (W j : ℕ) :
    patchSymFrom.δ (PS.rG W j) hw = (PS.rG W (j + 1), hw, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dRG_ho (W j : ℕ) :
    patchSymFrom.δ (PS.rG W j) ho = (PS.rQ W j 0, ho, Dir.right) := by
  show (if ho = hw then (PS.rG W (j + 1), ho, Dir.right) else (PS.rQ W j 0, ho, Dir.right)) = _
  rw [if_neg (by decide : ¬ (ho : ΓH) = hw)]

theorem dRQ_hw (W g' j : ℕ) :
    patchSymFrom.δ (PS.rQ W g' j) hw = (PS.rQ W g' (j + 1), hw, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dRQ_ho (W g' j : ℕ) :
    patchSymFrom.δ (PS.rQ W g' j) ho = (PS.rD0 W g' j, ho, Dir.right) := by
  show (if ho = hw then (PS.rQ W g' (j + 1), ho, Dir.right)
      else (PS.rD0 W g' j, ho, Dir.right)) = _
  rw [if_neg (by decide : ¬ (ho : ΓH) = hw)]

theorem dRD0 (W g' q' : ℕ) (g : ΓH) :
    patchSymFrom.δ (PS.rD0 W g' q') g = (PS.rD1 W g' q' g, g, Dir.right) := by
  simp [patchSymFrom, pδ]

/-! 方向块的两步（三个好块各一条 + 坏块落 `err`） -/

theorem dRD1_left : patchSymFrom.δ (PS.rD1 0 0 0 ho) hw = (PS.back 0 0 Dir.left, hw, Dir.right) := by
  decide

theorem dRD1_right : patchSymFrom.δ (PS.rD1 0 0 0 hw) ho = (PS.back 0 0 Dir.right, ho, Dir.right) := by
  decide

theorem dRD1_stay : patchSymFrom.δ (PS.rD1 0 0 0 ho) ho = (PS.back 0 0 Dir.stay, ho, Dir.right) := by
  decide

theorem dRD1_err (b0 g : ΓH) (h : ¬ ((b0 = ho ∧ g = hw) ∨ (b0 = ho ∧ g = ho)
    ∨ (b0 = hw ∧ g = ho))) :
    patchSymFrom.δ (PS.rD1 0 0 0 b0) g = (PS.err, g, Dir.stay) := by
  unfold patchSymFrom pδ
  simp only
  split
  · rename_i hb
    split
    · rename_i hg; exact absurd (Or.inl ⟨hb, hg⟩) h
    · split
      · rename_i hg; exact absurd (Or.inr (Or.inl ⟨hb, hg⟩)) h
      · rfl
  · split
    · rename_i hb
      split
      · rename_i hg; exact absurd (Or.inr (Or.inr ⟨hb, hg⟩)) h
      · rfl
    · rfl

theorem dBack_hs (W g' : ℕ) (d : Dir) :
    patchSymFrom.δ (PS.back W g' d) hs = (PS.scan W g' d, hs, Dir.stay) := by
  simp [patchSymFrom, pδ]

theorem dBack_other (W g' : ℕ) (d : Dir) (g : ΓH) (h : g ≠ hs) :
    patchSymFrom.δ (PS.back W g' d) g = (PS.back W g' d, g, Dir.left) := by
  simp [patchSymFrom, pδ, h]

theorem dScanHit (W g' : ℕ) (d : Dir) :
    patchSymFrom.δ (PS.scan W g' d) hhd = (PS.wr W g' d (W - 1), aph d, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dScanOther (W g' : ℕ) (d : Dir) (g : ΓH) (h : g ≠ hhd) :
    patchSymFrom.δ (PS.scan W g' d) g = (PS.scan W g' d, g, Dir.right) := by
  simp [patchSymFrom, pδ, h]

theorem dWrPos (W g' : ℕ) (d : Dir) (c : ℕ) (hc : c ≠ 0) (g : ΓH) :
    patchSymFrom.δ (PS.wr W g' d c) g = (PS.wr W g' d (c - 1), wsym W g' c, Dir.right) := by
  simp [patchSymFrom, pδ, hc]

theorem dWrZeroRight (W g' : ℕ) (g : ΓH) :
    patchSymFrom.δ ((PS.wr W g' Dir.right) 0) g = (PS.home, hhd, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dWrZeroStay (W g' : ℕ) (g : ΓH) :
    patchSymFrom.δ ((PS.wr W g' Dir.stay) 0) g = (PS.home, g, Dir.stay) := by
  simp [patchSymFrom, pδ]

theorem dWrZeroLeft (W g' : ℕ) (g : ΓH) :
    patchSymFrom.δ ((PS.wr W g' Dir.left) 0) g = ((PS.seekL W g' Dir.left) (2 * W), g, Dir.stay) := by
  simp [patchSymFrom, pδ]

theorem dSeekLPos (W g' : ℕ) (d : Dir) (c : ℕ) (hc : c ≠ 0) (g : ΓH) :
    patchSymFrom.δ (PS.seekL W g' d c) g = (PS.seekL W g' d (c - 1), g, Dir.left) := by
  simp [patchSymFrom, pδ, hc]

theorem dSeekLZero (W g' : ℕ) (d : Dir) (g : ΓH) :
    patchSymFrom.δ (PS.seekL W g' d 0) g = (PS.home, hhd, Dir.left) := by
  simp [patchSymFrom, pδ]

theorem dHomeWall (g : ΓH) (h : g = hs) :
    patchSymFrom.δ PS.home g = (PS.halt, hs, Dir.stay) := by
  subst h; simp [patchSymFrom, pδ]

theorem dHomeOther (g : ΓH) (h : g ≠ hs) :
    patchSymFrom.δ PS.home g = (PS.home, g, Dir.left) := by
  simp [patchSymFrom, pδ, h]

/-! ## 3. ② `g' = 0` 的写格体（照 `UniformPatch.posIn_zero` 的补法） -/

/-!
`UniformApply.wsymFrom_run` 要求 `1 ≤ g'`（要数 `g'` 块得有个 `hw` 当头）。
`g' = 0` 时 `g'` 块是空的：数完 `W` 块后读头直接落在**分隔 `ho`** 上，
`scanG W 0` 一步进 `wr (W−1) 1`（只写 1 个 `ho`），其余照抄。
与 `wsym W 0 c = if c ≤ W−2 then hz else ho` 一致。步数 `2W + 2`。
-/

theorem wsymFrom_run_zero (W : ℕ) (hW : 2 ≤ W) (hg : 3 ≤ W) (L : List ΓH) (x : ΓH)
    (C1 : List ΓH) (hC1 : C1.length = W - 2) (y : ΓH) (rest : List ΓH) :
    wsymFrom.run (2 * W + 2) (wsIn W 0 L x C1 y rest)
      = ⟨WS.done,
          List.replicate 1 ho
            ++ (List.replicate (W - 1 - 1) hz
                ++ (ho :: (List.replicate 0 hw ++ (ho :: (List.replicate W hw ++ L))))),
          y, rest⟩ := by
  have h1 : wsymFrom.run (W + 1)
      ⟨WS.scanW 0, L, hw,
        List.replicate (W - 1) hw ++ (ho :: (ho :: (x :: (C1 ++ (y :: rest)))))⟩
      = ⟨WS.scanG W 0, ho :: (List.replicate W hw ++ L), ho,
          x :: (C1 ++ (y :: rest))⟩ := by
    have h := scanWstep 0 (W - 1) L ho (x :: (C1 ++ (y :: rest)))
    rw [show W - 1 + 2 = W + 1 from by omega, show W - 1 + 1 = W from by omega,
      show 0 + (W - 1) + 1 = W from by omega] at h
    exact h
  have h2 : wsymFrom.run 1
      ⟨WS.scanG W 0, ho :: (List.replicate W hw ++ L), ho, x :: (C1 ++ (y :: rest))⟩
      = ⟨WS.wr (W - 1) 1, ho :: (ho :: (List.replicate W hw ++ L)), x,
          C1 ++ (y :: rest)⟩ :=
    runOneR wsymFrom (WS.scanG W 0) (WS.wr (W - 1) 1) ho ho (by intro h; cases h)
      (by intro h; cases h) (dWsG_ho W 0) (ho :: (List.replicate W hw ++ L)) x
      (C1 ++ (y :: rest))
  have h3 := wrStep_go 1 (ho :: (ho :: (List.replicate W hw ++ L))) x C1 y rest (by omega)
  have h4 : wsymFrom.run 1
      ⟨WS.wr 0 (1 - (C1.length + 1)),
        List.replicate 1 ho ++ List.replicate (C1.length + 1 - 1) hz
          ++ (ho :: (ho :: (List.replicate W hw ++ L))), y, rest⟩
      = ⟨WS.done,
          List.replicate 1 ho ++ List.replicate (C1.length + 1 - 1) hz
            ++ (ho :: (ho :: (List.replicate W hw ++ L))), y, rest⟩ :=
    runOneS wsymFrom (WS.wr 0 (1 - (C1.length + 1))) WS.done y y (by intro h; cases h)
      (by intro h; cases h) (dWrZero (1 - (C1.length + 1)) y) _ rest
  rw [show 2 * W + 2 = (W + 1) + (1 + ((C1.length + 1) + 1)) from by omega,
    TM.run_add, TM.run_add, TM.run_add,
    show wsIn W 0 L x C1 y rest
      = ⟨WS.scanW 0, L, hw,
          List.replicate (W - 1) hw ++ (ho :: (ho :: (x :: (C1 ++ (y :: rest)))))⟩ from rfl,
    h1, h2, show W - 1 = C1.length + 1 from by omega, h3, h4, hC1,
    show W - 2 + 1 - 1 = W - 1 - 1 from by omega,
    List.replicate_zero, List.nil_append, List.append_assoc]

/-- `g' = 0` 时出口左带前缀正是 `(written (wsym W 0) (W−1)).reverse`
（`UniformApply.wsymFrom_run_written` 的零版）。 -/
theorem wsymFrom_run_zero_written (W : ℕ) (hW : 2 ≤ W) (hg : 3 ≤ W) (L : List ΓH) (x : ΓH)
    (C1 : List ΓH) (hC1 : C1.length = W - 2) (y : ΓH) (rest : List ΓH) :
    wsymFrom.run (2 * W + 2) (wsIn W 0 L x C1 y rest)
      = ⟨WS.done,
          (PvsNP.ApplyTM.written (PvsNP.ApplyTM.wsym W 0) (W - 1)).reverse
            ++ (ho :: (ho :: (List.replicate W hw ++ L))),
          y, rest⟩ := by
  rw [wsymFrom_run_zero W hW hg L x C1 hC1 y rest,
    PvsNP.ApplyTM.written_wsym_rev W 0 (show 1 ≤ W by omega) hg,
    show W - 2 = W - 1 - 1 from by omega, List.replicate_zero, List.nil_append,
    List.append_assoc]


/-! ## 4. ① 参数区的读机（只读、不写，区原样） -/

theorem rev_repH (n : ℕ) (c : ΓH) : (List.replicate n c).reverse = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.reverse_cons, ih, ← List.replicate_succ']
    exact List.replicate_succ

/-- **数 `W` 块**（`m + 1` 个 `hw`）：`m+2` 步后落在分隔 `ho` 之后，状态 `rG (k+m+1) 0`。 -/
theorem rWstep (k m : ℕ) (L : List ΓH) (x : ΓH) (rest : List ΓH) :
    patchSymFrom.run (m + 2)
        ⟨PS.rW k, L, hw, List.replicate m hw ++ (ho :: (x :: rest))⟩
      = ⟨PS.rG (k + m + 1) 0, ho :: (List.replicate (m + 1) hw ++ L), x, rest⟩ := by
  induction m generalizing k L with
  | zero =>
    show patchSymFrom.run 2 ⟨PS.rW k, L, hw, ho :: (x :: rest)⟩
      = ⟨PS.rG (k + 0 + 1) 0, ho :: (List.replicate 1 hw ++ L), x, rest⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
      runOneR patchSymFrom (PS.rW k) (PS.rW (k + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dRW_hw k) L ho (x :: rest),
      runOneR patchSymFrom (PS.rW (k + 1)) (PS.rG (k + 1) 0) ho ho (by intro h; cases h)
        (by intro h; cases h) (dRW_ho (k + 1)) (hw :: L) x rest]
    rfl
  | succ i ih =>
    have hstep : patchSymFrom.run 1
        ⟨PS.rW k, L, hw, List.replicate (i + 1) hw ++ (ho :: (x :: rest))⟩
        = ⟨PS.rW (k + 1), hw :: L, hw, List.replicate i hw ++ (ho :: (x :: rest))⟩ := by
      rw [List.replicate_succ]
      exact runOneR patchSymFrom (PS.rW k) (PS.rW (k + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dRW_hw k) L hw (List.replicate i hw ++ (ho :: (x :: rest)))
    rw [show i + 1 + 2 = 1 + (i + 2) from by omega, TM.run_add, hstep,
      ih (k + 1) (hw :: L), repc,
      show k + 1 + i + 1 = k + (i + 1) + 1 from by omega]

/-- **数 `g'` 块**：`m+2` 步后状态 `rQ W (j+m+1) 0`。 -/
theorem rGstep (W0 j m : ℕ) (L : List ΓH) (x : ΓH) (rest : List ΓH) :
    patchSymFrom.run (m + 2)
        ⟨PS.rG W0 j, L, hw, List.replicate m hw ++ (ho :: (x :: rest))⟩
      = ⟨PS.rQ W0 (j + m + 1) 0, ho :: (List.replicate (m + 1) hw ++ L), x, rest⟩ := by
  induction m generalizing j L with
  | zero =>
    show patchSymFrom.run 2 ⟨PS.rG W0 j, L, hw, ho :: (x :: rest)⟩
      = ⟨PS.rQ W0 (j + 0 + 1) 0, ho :: (List.replicate (0 + 1) hw ++ L), x, rest⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
      runOneR patchSymFrom (PS.rG W0 j) (PS.rG W0 (j + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dRG_hw W0 j) L ho (x :: rest),
      runOneR patchSymFrom (PS.rG W0 (j + 1)) (PS.rQ W0 (j + 1 + 0) 0) ho ho (by intro h; cases h)
        (by intro h; cases h) (dRG_ho W0 (j + 1)) (hw :: L) x rest]
    rfl
  | succ i ih =>
    have hstep : patchSymFrom.run 1
        ⟨PS.rG W0 j, L, hw, List.replicate (i + 1) hw ++ (ho :: (x :: rest))⟩
        = ⟨PS.rG W0 (j + 1), hw :: L, hw, List.replicate i hw ++ (ho :: (x :: rest))⟩ := by
      rw [List.replicate_succ]
      exact runOneR patchSymFrom (PS.rG W0 j) (PS.rG W0 (j + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dRG_hw W0 j) L hw (List.replicate i hw ++ (ho :: (x :: rest)))
    rw [show i + 1 + 2 = 1 + (i + 2) from by omega, TM.run_add, hstep,
      ih (j + 1) (hw :: L), repc,
      show j + 1 + i + 1 = j + (i + 1) + 1 from by omega]

/-- **数 `q'` 块**：`m+2` 步后状态 `rD0 W g' (j+m+1)`。 -/
theorem rQstep (W0 g'0 j m : ℕ) (L : List ΓH) (x : ΓH) (rest : List ΓH) :
    patchSymFrom.run (m + 2)
        ⟨PS.rQ W0 g'0 j, L, hw, List.replicate m hw ++ (ho :: (x :: rest))⟩
      = ⟨PS.rD0 W0 g'0 (j + m + 1), ho :: (List.replicate (m + 1) hw ++ L), x, rest⟩ := by
  induction m generalizing j L with
  | zero =>
    show patchSymFrom.run 2 ⟨PS.rQ W0 g'0 j, L, hw, ho :: (x :: rest)⟩
      = ⟨PS.rD0 W0 g'0 (j + 0 + 1), ho :: (List.replicate (0 + 1) hw ++ L), x, rest⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
      runOneR patchSymFrom (PS.rQ W0 g'0 j) (PS.rQ W0 g'0 (j + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dRQ_hw W0 g'0 j) L ho (x :: rest),
      runOneR patchSymFrom (PS.rQ W0 g'0 (j + 1)) (PS.rD0 W0 g'0 (j + 1)) ho ho
        (by intro h; cases h) (by intro h; cases h) (dRQ_ho W0 g'0 (j + 1)) (hw :: L) x rest]
    rfl
  | succ i ih =>
    have hstep : patchSymFrom.run 1
        ⟨PS.rQ W0 g'0 j, L, hw, List.replicate (i + 1) hw ++ (ho :: (x :: rest))⟩
        = ⟨PS.rQ W0 g'0 (j + 1), hw :: L, hw, List.replicate i hw ++ (ho :: (x :: rest))⟩ := by
      rw [List.replicate_succ]
      exact runOneR patchSymFrom (PS.rQ W0 g'0 j) (PS.rQ W0 g'0 (j + 1)) hw hw
        (by intro h; cases h) (by intro h; cases h) (dRQ_hw W0 g'0 j) L hw
        (List.replicate i hw ++ (ho :: (x :: rest)))
    rw [show i + 1 + 2 = 1 + (i + 2) from by omega, TM.run_add, hstep,
      ih (j + 1) (hw :: L), repc,
      show j + 1 + i + 1 = j + (i + 1) + 1 from by omega]

/-- **空块**（`g' = 0` 或 `q' = 0`）：读头落在分隔 `ho` 上，1 步跨过去。 -/
theorem rGzero (W0 j : ℕ) (L : List ΓH) (x : ΓH) (rest : List ΓH) :
    patchSymFrom.run 1 ⟨PS.rG W0 j, L, ho, x :: rest⟩
      = ⟨PS.rQ W0 j 0, ho :: L, x, rest⟩ :=
  runOneR patchSymFrom (PS.rG W0 j) (PS.rQ W0 j 0) ho ho (by intro h; cases h)
    (by intro h; cases h) (dRG_ho W0 j) L x rest

theorem rQzero (W0 g'0 j : ℕ) (L : List ΓH) (x : ΓH) (rest : List ΓH) :
    patchSymFrom.run 1 ⟨PS.rQ W0 g'0 j, L, ho, x :: rest⟩
      = ⟨PS.rD0 W0 g'0 j, ho :: L, x, rest⟩ :=
  runOneR patchSymFrom (PS.rQ W0 g'0 j) (PS.rD0 W0 g'0 j) ho ho (by intro h; cases h)
    (by intro h; cases h) (dRQ_ho W0 g'0 j) L x rest

/-! ### 4.1 方向块两步（`back` + 已解出的 `d`） -/

theorem rD_left (W g' q' : ℕ) (L : List ΓH) (rest : List ΓH) :
    patchSymFrom.run 2 ⟨PS.rD0 W g' q', L, ho, hw :: (hz :: rest)⟩
      = ⟨PS.back W g' Dir.left, hw :: (ho :: L), hz, rest⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
    runOneR patchSymFrom (PS.rD0 W g' q') (PS.rD1 W g' q' ho) ho ho (by intro h; cases h)
      (by intro h; cases h) (dRD0 W g' q' ho) L hw (hz :: rest),
    runOneR patchSymFrom (PS.rD1 W g' q' ho) (PS.back W g' Dir.left) hw hw (by intro h; cases h)
      (by intro h; cases h)
      (show patchSymFrom.δ (PS.rD1 W g' q' ho) hw = (PS.back W g' Dir.left, hw, Dir.right) from
        by unfold patchSymFrom pδ; simp [(show ¬ (ho : ΓH) = hw from by decide)])
      (ho :: L) hz rest]

theorem rD_right (W g' q' : ℕ) (L : List ΓH) (rest : List ΓH) :
    patchSymFrom.run 2 ⟨PS.rD0 W g' q', L, hw, ho :: (hz :: rest)⟩
      = ⟨PS.back W g' Dir.right, ho :: (hw :: L), hz, rest⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
    runOneR patchSymFrom (PS.rD0 W g' q') (PS.rD1 W g' q' hw) hw hw (by intro h; cases h)
      (by intro h; cases h) (dRD0 W g' q' hw) L ho (hz :: rest),
    runOneR patchSymFrom (PS.rD1 W g' q' hw) (PS.back W g' Dir.right) ho ho (by intro h; cases h)
      (by intro h; cases h)
      (show patchSymFrom.δ (PS.rD1 W g' q' hw) ho = (PS.back W g' Dir.right, ho, Dir.right) from
        by unfold patchSymFrom pδ; simp [(show ¬ (hw : ΓH) = ho from by decide)])
      (hw :: L) hz rest]

theorem rD_stay (W g' q' : ℕ) (L : List ΓH) (rest : List ΓH) :
    patchSymFrom.run 2 ⟨PS.rD0 W g' q', L, ho, ho :: (hz :: rest)⟩
      = ⟨PS.back W g' Dir.stay, ho :: (ho :: L), hz, rest⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
    runOneR patchSymFrom (PS.rD0 W g' q') (PS.rD1 W g' q' ho) ho ho (by intro h; cases h)
      (by intro h; cases h) (dRD0 W g' q' ho) L ho (hz :: rest),
    runOneR patchSymFrom (PS.rD1 W g' q' ho) (PS.back W g' Dir.stay) ho ho (by intro h; cases h)
      (by intro h; cases h)
      (show patchSymFrom.δ (PS.rD1 W g' q' ho) ho = (PS.back W g' Dir.stay, ho, Dir.right) from
        by unfold patchSymFrom pδ; simp [(show ¬ (ho : ΓH) = hw from by decide)])
      (ho :: L) hz rest]


/-! ### 4.2 参数区的规范形（首符号当读头，各块首符号提出） -/

theorem pRegion_left_form (W g' q' : ℕ) (hW : 1 ≤ W) (hg : 1 ≤ g') (hq : 1 ≤ q')
    (rest : List ΓH) :
    pRegion W g' q' Dir.left ++ hz :: rest
      = hw :: (List.replicate (W - 1) hw
          ++ (ho :: (hw :: (List.replicate (g' - 1) hw
            ++ (ho :: (hw :: (List.replicate (q' - 1) hw
              ++ (ho :: (ho :: (hw :: (hz :: rest))))))))))) := by
  simp only [pRegion, dblk, List.cons_append, List.nil_append, List.singleton_append]
  rw [show W = (W - 1) + 1 from by omega, List.replicate_succ,
    show g' = (g' - 1) + 1 from by omega, List.replicate_succ,
    show q' = (q' - 1) + 1 from by omega, List.replicate_succ]
  simp [List.append_assoc]

theorem pRegion_right_form (W g' q' : ℕ) (hW : 1 ≤ W) (hg : 1 ≤ g') (hq : 1 ≤ q')
    (rest : List ΓH) :
    pRegion W g' q' Dir.right ++ hz :: rest
      = hw :: (List.replicate (W - 1) hw
          ++ (ho :: (hw :: (List.replicate (g' - 1) hw
            ++ (ho :: (hw :: (List.replicate (q' - 1) hw
              ++ (ho :: (hw :: (ho :: (hz :: rest))))))))))) := by
  simp only [pRegion, dblk, List.cons_append, List.nil_append, List.singleton_append]
  rw [show W = (W - 1) + 1 from by omega, List.replicate_succ,
    show g' = (g' - 1) + 1 from by omega, List.replicate_succ,
    show q' = (q' - 1) + 1 from by omega, List.replicate_succ]
  simp [List.append_assoc]

theorem pRegion_stay_form (W g' q' : ℕ) (hW : 1 ≤ W) (hg : 1 ≤ g') (hq : 1 ≤ q')
    (rest : List ΓH) :
    pRegion W g' q' Dir.stay ++ hz :: rest
      = hw :: (List.replicate (W - 1) hw
          ++ (ho :: (hw :: (List.replicate (g' - 1) hw
            ++ (ho :: (hw :: (List.replicate (q' - 1) hw
              ++ (ho :: (ho :: (ho :: (hz :: rest))))))))))) := by
  simp only [pRegion, dblk, List.cons_append, List.nil_append, List.singleton_append]
  rw [show W = (W - 1) + 1 from by omega, List.replicate_succ,
    show g' = (g' - 1) + 1 from by omega, List.replicate_succ,
    show q' = (q' - 1) + 1 from by omega, List.replicate_succ]
  simp [List.append_assoc]

/-! ### 4.3 整段读（`W+g'+q'+5` 步，区原样、左带 = 区逆序） -/

/-- **入口**（读头在参数区首 `hw`；物理带 = `pRegion W g' q' d ++ hz :: rest`，
桥见 `pRegion_*_form`）。这是三向共用的入口带（方向只差最后一块）。 -/
def regionRight (W g' q' : ℕ) (d : Dir) (rest : List ΓH) : List ΓH :=
  List.replicate (W - 1) hw
    ++ (ho :: (hw :: (List.replicate (g' - 1) hw
      ++ (ho :: (hw :: (List.replicate (q' - 1) hw
        ++ (ho :: (match d with
                   | Dir.left => ho :: (hw :: (hz :: rest))
                   | Dir.right => hw :: (ho :: (hz :: rest))
                   | Dir.stay => ho :: (ho :: (hz :: rest))))))))))

theorem readRegion_left (W g' q' : ℕ) (hW : 1 ≤ W) (hg : 1 ≤ g') (hq : 1 ≤ q')
    (L rest : List ΓH) :
    patchSymFrom.run (W + g' + q' + 5)
        ⟨PS.rW 0, L, hw, regionRight W g' q' Dir.left rest⟩
      = ⟨PS.back W g' Dir.left,
          (pRegion W g' q' Dir.left).reverse ++ L, hz, rest⟩ := by
  have h1 : patchSymFrom.run (W + 1)
      ⟨PS.rW 0, L, hw,
        List.replicate (W - 1) hw
          ++ (ho :: (hw :: (List.replicate (g' - 1) hw
            ++ (ho :: (hw :: (List.replicate (q' - 1) hw
              ++ (ho :: (ho :: (hw :: (hz :: rest))))))))))⟩
      = ⟨PS.rG W 0, ho :: (List.replicate W hw ++ L), hw,
          List.replicate (g' - 1) hw
            ++ (ho :: (hw :: (List.replicate (q' - 1) hw
              ++ (ho :: (ho :: (hw :: (hz :: rest)))))))⟩ := by
    have h := rWstep 0 (W - 1) L hw
      (List.replicate (g' - 1) hw
        ++ (ho :: (hw :: (List.replicate (q' - 1) hw ++ (ho :: (ho :: (hw :: (hz :: rest))))))))
    rw [show W - 1 + 2 = W + 1 from by omega, show W - 1 + 1 = W from by omega,
      show 0 + (W - 1) + 1 = W from by omega] at h
    exact h
  have h2 : patchSymFrom.run (g' + 1)
      ⟨PS.rG W 0, ho :: (List.replicate W hw ++ L), hw,
        List.replicate (g' - 1) hw
          ++ (ho :: (hw :: (List.replicate (q' - 1) hw
            ++ (ho :: (ho :: (hw :: (hz :: rest)))))))⟩
      = ⟨PS.rQ W g' 0,
          ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))), hw,
          List.replicate (q' - 1) hw ++ (ho :: (ho :: (hw :: (hz :: rest))))⟩ := by
    have h := rGstep W 0 (g' - 1) (ho :: (List.replicate W hw ++ L)) hw
      (List.replicate (q' - 1) hw ++ (ho :: (ho :: (hw :: (hz :: rest)))))
    rw [show g' - 1 + 2 = g' + 1 from by omega, show g' - 1 + 1 = g' from by omega,
      show 0 + (g' - 1) + 1 = g' from by omega] at h
    exact h
  have h3 : patchSymFrom.run (q' + 1)
      ⟨PS.rQ W g' 0,
          ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))), hw,
          List.replicate (q' - 1) hw ++ (ho :: (ho :: (hw :: (hz :: rest))))⟩
      = ⟨PS.rD0 W g' q',
          ho :: (List.replicate q' hw
            ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))))), ho,
          hw :: (hz :: rest)⟩ := by
    have h := rQstep W g' 0 (q' - 1)
      (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))) ho (hw :: (hz :: rest))
    rw [show q' - 1 + 2 = q' + 1 from by omega, show q' - 1 + 1 = q' from by omega,
      show 0 + (q' - 1) + 1 = q' from by omega] at h
    exact h
  have h4 := rD_left W g' q'
    (ho :: (List.replicate q' hw
      ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))))) rest
  rw [show W + g' + q' + 5 = (W + 1) + ((g' + 1) + ((q' + 1) + 2)) from by omega,
    TM.run_add, TM.run_add, TM.run_add]
  simp only [regionRight, h1, h2, h3, h4]
  simp [pRegion, dblk, rev_repH, List.append_assoc, List.cons_append]


theorem readRegion_right (W g' q' : ℕ) (hW : 1 ≤ W) (hg : 1 ≤ g') (hq : 1 ≤ q')
    (L rest : List ΓH) :
    patchSymFrom.run (W + g' + q' + 5)
        ⟨PS.rW 0, L, hw, regionRight W g' q' Dir.right rest⟩
      = ⟨PS.back W g' Dir.right,
          (pRegion W g' q' Dir.right).reverse ++ L, hz, rest⟩ := by
  have h1 : patchSymFrom.run (W + 1)
      ⟨PS.rW 0, L, hw,
        List.replicate (W - 1) hw
          ++ (ho :: (hw :: (List.replicate (g' - 1) hw
            ++ (ho :: (hw :: (List.replicate (q' - 1) hw
              ++ (ho :: (hw :: (ho :: (hz :: rest))))))))))⟩
      = ⟨PS.rG W 0, ho :: (List.replicate W hw ++ L), hw,
          List.replicate (g' - 1) hw
            ++ (ho :: (hw :: (List.replicate (q' - 1) hw
              ++ (ho :: (hw :: (ho :: (hz :: rest)))))))⟩ := by
    have h := rWstep 0 (W - 1) L hw
      (List.replicate (g' - 1) hw
        ++ (ho :: (hw :: (List.replicate (q' - 1) hw ++ (ho :: (hw :: (ho :: (hz :: rest))))))))
    rw [show W - 1 + 2 = W + 1 from by omega, show W - 1 + 1 = W from by omega,
      show 0 + (W - 1) + 1 = W from by omega] at h
    exact h
  have h2 : patchSymFrom.run (g' + 1)
      ⟨PS.rG W 0, ho :: (List.replicate W hw ++ L), hw,
        List.replicate (g' - 1) hw
          ++ (ho :: (hw :: (List.replicate (q' - 1) hw
            ++ (ho :: (hw :: (ho :: (hz :: rest)))))))⟩
      = ⟨PS.rQ W g' 0,
          ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))), hw,
          List.replicate (q' - 1) hw ++ (ho :: (hw :: (ho :: (hz :: rest))))⟩ := by
    have h := rGstep W 0 (g' - 1) (ho :: (List.replicate W hw ++ L)) hw
      (List.replicate (q' - 1) hw ++ (ho :: (hw :: (ho :: (hz :: rest)))))
    rw [show g' - 1 + 2 = g' + 1 from by omega, show g' - 1 + 1 = g' from by omega,
      show 0 + (g' - 1) + 1 = g' from by omega] at h
    exact h
  have h3 : patchSymFrom.run (q' + 1)
      ⟨PS.rQ W g' 0,
          ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))), hw,
          List.replicate (q' - 1) hw ++ (ho :: (hw :: (ho :: (hz :: rest))))⟩
      = ⟨PS.rD0 W g' q',
          ho :: (List.replicate q' hw
            ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))))), hw,
          ho :: (hz :: rest)⟩ := by
    have h := rQstep W g' 0 (q' - 1)
      (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))) hw (ho :: (hz :: rest))
    rw [show q' - 1 + 2 = q' + 1 from by omega, show q' - 1 + 1 = q' from by omega,
      show 0 + (q' - 1) + 1 = q' from by omega] at h
    exact h
  have h4 := rD_right W g' q'
    (ho :: (List.replicate q' hw
      ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))))) rest
  rw [show W + g' + q' + 5 = (W + 1) + ((g' + 1) + ((q' + 1) + 2)) from by omega,
    TM.run_add, TM.run_add, TM.run_add]
  simp only [regionRight, h1, h2, h3, h4]
  simp [pRegion, dblk, rev_repH, List.append_assoc, List.cons_append]



theorem readRegion_stay (W g' q' : ℕ) (hW : 1 ≤ W) (hg : 1 ≤ g') (hq : 1 ≤ q')
    (L rest : List ΓH) :
    patchSymFrom.run (W + g' + q' + 5)
        ⟨PS.rW 0, L, hw, regionRight W g' q' Dir.stay rest⟩
      = ⟨PS.back W g' Dir.stay,
          (pRegion W g' q' Dir.stay).reverse ++ L, hz, rest⟩ := by
  have h1 : patchSymFrom.run (W + 1)
      ⟨PS.rW 0, L, hw,
        List.replicate (W - 1) hw
          ++ (ho :: (hw :: (List.replicate (g' - 1) hw
            ++ (ho :: (hw :: (List.replicate (q' - 1) hw
              ++ (ho :: (ho :: (ho :: (hz :: rest))))))))))⟩
      = ⟨PS.rG W 0, ho :: (List.replicate W hw ++ L), hw,
          List.replicate (g' - 1) hw
            ++ (ho :: (hw :: (List.replicate (q' - 1) hw
              ++ (ho :: (ho :: (ho :: (hz :: rest)))))))⟩ := by
    have h := rWstep 0 (W - 1) L hw
      (List.replicate (g' - 1) hw
        ++ (ho :: (hw :: (List.replicate (q' - 1) hw ++ (ho :: (ho :: (ho :: (hz :: rest))))))))
    rw [show W - 1 + 2 = W + 1 from by omega, show W - 1 + 1 = W from by omega,
      show 0 + (W - 1) + 1 = W from by omega] at h
    exact h
  have h2 : patchSymFrom.run (g' + 1)
      ⟨PS.rG W 0, ho :: (List.replicate W hw ++ L), hw,
        List.replicate (g' - 1) hw
          ++ (ho :: (hw :: (List.replicate (q' - 1) hw
            ++ (ho :: (ho :: (ho :: (hz :: rest)))))))⟩
      = ⟨PS.rQ W g' 0,
          ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))), hw,
          List.replicate (q' - 1) hw ++ (ho :: (ho :: (ho :: (hz :: rest))))⟩ := by
    have h := rGstep W 0 (g' - 1) (ho :: (List.replicate W hw ++ L)) hw
      (List.replicate (q' - 1) hw ++ (ho :: (ho :: (ho :: (hz :: rest)))))
    rw [show g' - 1 + 2 = g' + 1 from by omega, show g' - 1 + 1 = g' from by omega,
      show 0 + (g' - 1) + 1 = g' from by omega] at h
    exact h
  have h3 : patchSymFrom.run (q' + 1)
      ⟨PS.rQ W g' 0,
          ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))), hw,
          List.replicate (q' - 1) hw ++ (ho :: (ho :: (ho :: (hz :: rest))))⟩
      = ⟨PS.rD0 W g' q',
          ho :: (List.replicate q' hw
            ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))))), ho,
          ho :: (hz :: rest)⟩ := by
    have h := rQstep W g' 0 (q' - 1)
      (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))) ho (ho :: (hz :: rest))
    rw [show q' - 1 + 2 = q' + 1 from by omega, show q' - 1 + 1 = q' from by omega,
      show 0 + (q' - 1) + 1 = q' from by omega] at h
    exact h
  have h4 := rD_stay W g' q'
    (ho :: (List.replicate q' hw
      ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))))) rest
  rw [show W + g' + q' + 5 = (W + 1) + ((g' + 1) + ((q' + 1) + 2)) from by omega,
    TM.run_add, TM.run_add, TM.run_add]
  simp only [regionRight, h1, h2, h3, h4]
  simp [pRegion, dblk, rev_repH, List.append_assoc, List.cons_append]



/-! ## 5. 核心相位（`scan` / `wr` / 方向步 / `home`）—— 与 `applyTM` 的三个主规格逐字同形 -/

/-!
这一段与 `ApplyTM.applyTM_right/stay/left` 的证明**同构**：状态多带了 `(W,g',d)` 三个
计数器（都是从参数区读进来的值），每条引用的引理、长度算式、出口代数一模一样。
所以「参数区常驻」不改变 `applyTM` 三个出口的形状 —— 只是出口带尾巴上还挂着参数区。
-/

theorem core_right (W g' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    patchSymFrom.run (2 * (cellsOf W vsL).length + 2 * W + 5)
      ⟨(PS.scan W g' Dir.right), L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨PS.halt, L1, hs, cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  have hne : ∀ c : ℕ, 1 ≤ c → (PS.wr W g' Dir.right) c ≠ patchSymFrom.accept := by
    intro c _ h; cases h
  have hsw : ∀ k : ℕ, wsym W g' k ≠ hs := by
    intro k
    by_cases h : k ≤ W - (g' + 2)
    · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
    · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm
  -- (1) 扫到头标，写占位
  have h1 : patchSymFrom.run ((cellsOf W vsL).length + 2)
      ⟨(PS.scan W g' Dir.right), L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨(PS.wr W g' Dir.right) (W - 1), hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hform : cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
        = cellsOf W vsL ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [headcell]
    rw [hform,
      walkHit patchSymFrom hhd (PS.scan W g' Dir.right) ((PS.wr W g' Dir.right) (W - 1)) (aph Dir.right) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => dScanOther W g' Dir.right g hg) (dScanHit W g' Dir.right)
        (cellsOf W vsL) (hhd_notMem_cellsOf W vsL) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    rfl
  -- (2) 覆写格体
  have h2 : patchSymFrom.run (W - 1)
      ⟨(PS.wr W g' Dir.right) (W - 1), hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨(PS.wr W g' Dir.right) 0, written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length = (W - 1) - 1 := by
      simp; omega
    have htap : List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest
        = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
          ++ hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [cell, List.append_assoc]
    rw [htap,
      writePat patchSymFrom (wsym W g') (PS.wr W g' Dir.right) hne hne
        (fun c g hc => dWrPos W g' Dir.right c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  -- (3) 方向步
  have h3 : patchSymFrom.run 1
      ⟨(PS.wr W g' Dir.right) 0, written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨PS.home, hhd :: (written (wsym W g') (W - 1)
            ++ (hz :: ((cellsOf W vsL).reverse ++ (hs :: L1)))), ho,
          List.replicate u ho ++ List.replicate (W - (u + 2)) hz ++ cellsOf W vsR ++ hm :: rest⟩ := by
    rw [stepOf patchSymFrom ((PS.wr W g' Dir.right) 0) PS.home hz hhd Dir.right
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
  have h4 := walkHomeL patchSymFrom hs PS.home PS.halt
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dHomeOther g hg) (dHomeWall hs rfl)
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
    TM.run_add (M := patchSymFrom) ((cellsOf W vsL).length + 2)
      ((W - 1) + (1 + ((hhd :: (written (wsym W g') (W - 1)
        ++ (hz :: (cellsOf W vsL).reverse))).length + 2))),
    h1,
    TM.run_add (M := patchSymFrom) (W - 1)
      (1 + ((hhd :: (written (wsym W g') (W - 1)
        ++ (hz :: (cellsOf W vsL).reverse))).length + 2)),
    h2,
    TM.run_add (M := patchSymFrom) 1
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


theorem core_stay (W g' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    patchSymFrom.run (2 * (cellsOf W vsL).length + 2 * W + 4)
      ⟨(PS.scan W g' Dir.stay), L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨PS.halt, L1, hs, cellsOf W vsL ++ headcell W g' ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  have hne : ∀ c : ℕ, 1 ≤ c → (PS.wr W g' Dir.stay) c ≠ patchSymFrom.accept := by
    intro c _ h; cases h
  have hsw : ∀ k : ℕ, wsym W g' k ≠ hs := by
    intro k
    by_cases h : k ≤ W - (g' + 2)
    · rw [wsym_hz h]; exact fun h' => hs_ne_hz h'.symm
    · rw [wsym_ho h]; exact fun h' => hs_ne_ho h'.symm
  have h1 : patchSymFrom.run ((cellsOf W vsL).length + 2)
      ⟨(PS.scan W g' Dir.stay), L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨(PS.wr W g' Dir.stay) (W - 1), hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hform : cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
        = cellsOf W vsL ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [headcell]
    rw [hform,
      walkHit patchSymFrom hhd (PS.scan W g' Dir.stay) ((PS.wr W g' Dir.stay) (W - 1)) (aph Dir.stay) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => dScanOther W g' Dir.stay g hg) (dScanHit W g' Dir.stay)
        (cellsOf W vsL) (hhd_notMem_cellsOf W vsL) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    rfl
  have h2 : patchSymFrom.run (W - 1)
      ⟨(PS.wr W g' Dir.stay) (W - 1), hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨(PS.wr W g' Dir.stay) 0, written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hlen : (List.replicate v ho ++ List.replicate (W - (v + 2)) hz).length = (W - 1) - 1 := by
      simp; omega
    have htap : List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest
        = (List.replicate v ho ++ List.replicate (W - (v + 2)) hz)
          ++ hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [cell, List.append_assoc]
    rw [htap,
      writePat patchSymFrom (wsym W g') (PS.wr W g' Dir.stay) hne hne
        (fun c g hc => dWrPos W g' Dir.stay c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  have h3 : patchSymFrom.run 1
      ⟨(PS.wr W g' Dir.stay) 0, written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨PS.home, written (wsym W g') (W - 1) ++ (hhd :: ((cellsOf W vsL).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    rw [stepOf patchSymFrom ((PS.wr W g' Dir.stay) 0) PS.home hz hz Dir.stay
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
  have h4 := walkHomeL patchSymFrom hs PS.home PS.halt
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dHomeOther g hg) (dHomeWall hs rfl)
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
    TM.run_add (M := patchSymFrom) ((cellsOf W vsL).length + 2)
      ((W - 1) + (1 + ((written (wsym W g') (W - 1)
        ++ (hhd :: (cellsOf W vsL).reverse)).length + 2))),
    h1,
    TM.run_add (M := patchSymFrom) (W - 1)
      (1 + ((written (wsym W g') (W - 1) ++ (hhd :: (cellsOf W vsL).reverse)).length + 2)),
    h2,
    TM.run_add (M := patchSymFrom) 1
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

theorem core_left (W g' v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hw : w + 2 ≤ W) (hne0 : vsL' ≠ []) :
    patchSymFrom.run (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4)
      ⟨(PS.scan W g' Dir.left), L1, hs, cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
      = ⟨PS.halt, L1, hs, cellsOf W vsL' ++ headcell W w ++ cell W g' ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩ := by
  have hne : ∀ c : ℕ, 1 ≤ c → (PS.wr W g' Dir.left) c ≠ patchSymFrom.accept := by
    intro c _ h; cases h
  have hneS : ∀ c : ℕ, 1 ≤ c → (PS.seekL W g' Dir.left) c ≠ patchSymFrom.accept := by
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
  have h1 : patchSymFrom.run ((cellsOf W (vsL' ++ [w])).length + 2)
      ⟨(PS.scan W g' Dir.left), L1, hs, cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩
      = ⟨(PS.wr W g' Dir.left) (W - 1), hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1)), ho,
          List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
            ++ cellsOf W vsR ++ hm :: rest⟩ := by
    have hform : cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest
        = cellsOf W (vsL' ++ [w]) ++ hhd :: (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest) := by
      simp [headcell]
    rw [hform,
      walkHit patchSymFrom hhd (PS.scan W g' Dir.left) ((PS.wr W g' Dir.left) (W - 1)) (aph Dir.left) Dir.right
        (by intro h; cases h) (by intro h; cases h)
        (fun g hg => dScanOther W g' Dir.left g hg) (dScanHit W g' Dir.left)
        (cellsOf W (vsL' ++ [w])) (hhd_notMem_cellsOf W _) hs hs_ne_hhd L1
        (cbody W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest)]
    simp only [cbody_cons, List.cons_append]
    rw [mvRight]
    rfl
  -- (2) 覆写格体
  have h2 : patchSymFrom.run (W - 1)
      ⟨(PS.wr W g' Dir.left) (W - 1), hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1)), ho,
        List.replicate v ho ++ List.replicate (W - (v + 2)) hz ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨(PS.wr W g' Dir.left) 0, written (wsym W g') (W - 1)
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
      writePat patchSymFrom (wsym W g') (PS.wr W g' Dir.left) hne hne
        (fun c g hc => dWrPos W g' Dir.left c (by omega) g) (W - 1) (by omega)
        (List.replicate v ho ++ List.replicate (W - (v + 2)) hz) hlen
        (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))) ho hz
        (cbody W u ++ cellsOf W vsR ++ hm :: rest)]
  -- (3) 方向步：转 .seekL (2W)，不动
  have h3 : patchSymFrom.run 1
      ⟨(PS.wr W g' Dir.left) 0, written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨(PS.seekL W g' Dir.left) (2 * W), written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
          cbody W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
    rw [stepOf patchSymFrom ((PS.wr W g' Dir.left) 0) ((PS.seekL W g' Dir.left) (2 * W)) hz hz Dir.stay
        (by intro h; cases h) (by intro h; cases h) (dWrZeroLeft W g' hz)
        (written (wsym W g') (W - 1) ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))))
        (cbody W u ++ cellsOf W vsR ++ hm :: rest),
      mvStay]
  -- (4) 左行 2W 步，落到上一格占位
  have h4 : patchSymFrom.run (2 * W)
      ⟨(PS.seekL W g' Dir.left) (2 * W), written (wsym W g') (W - 1)
          ++ (hz :: ((cellsOf W (vsL' ++ [w])).reverse ++ (hs :: L1))), hz,
        cbody W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨(PS.seekL W g' Dir.left) 0, (cellsOf W vsL').reverse ++ (hs :: L1), hz,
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
      writeL patchSymFrom (PS.seekL W g' Dir.left) hneS hneS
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
  have h5 : patchSymFrom.run 1
      ⟨(PS.seekL W g' Dir.left) 0, (cellsOf W vsL').reverse ++ (hs :: L1), hz,
        cbody W w ++ [hz] ++ cbody W g' ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest))⟩
      = ⟨PS.home, r ++ (hs :: L1), x0,
          hhd :: (cbody W w ++ [hz] ++ cbody W g'
            ++ (hz :: (cbody W u ++ cellsOf W vsR ++ hm :: rest)))⟩ := by
    have hL : (cellsOf W vsL').reverse ++ (hs :: L1) = x0 :: (r ++ (hs :: L1)) := by
      rw [hx0]; rfl
    rw [hL, stepOf patchSymFrom ((PS.seekL W g' Dir.left) 0) PS.home hz hhd Dir.left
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
  have h6 := walkHomeL patchSymFrom hs PS.home PS.halt
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dHomeOther g hg) (dHomeWall hs rfl)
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
    TM.run_add (M := patchSymFrom) ((cellsOf W (vsL' ++ [w])).length + 2)
      ((W - 1) + (1 + (2 * W + (1 + (r.length + 2))))),
    h1,
    TM.run_add (M := patchSymFrom) (W - 1) (1 + (2 * W + (1 + (r.length + 2)))),
    h2,
    TM.run_add (M := patchSymFrom) 1 (2 * W + (1 + (r.length + 2))),
    h3,
    TM.run_add (M := patchSymFrom) (2 * W) (1 + (r.length + 2)),
    h4,
    TM.run_add (M := patchSymFrom) 1 (r.length + 2),
    h5,
    h6]
  apply congrArg (fun R : List ΓH => (⟨PS.halt, L1, hs, R⟩ : Cfg PS ΓH))
  have step1 : ∀ (Y : List ΓH), r.reverse ++ (x0 :: Y) = (x0 :: r).reverse ++ Y := by
    intro Y
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [step1, ← hx0, List.reverse_reverse]
  simp [headcell, cell, cbody, List.replicate_succ, List.append_assoc]



/-! ## 6. 主规格：`patchSymFrom` 三向（`posIn` → 读参数区 → 写格体 → 摆头） -/

/-! ### 6.1 格区里没有 `hm` / `hs` -/

theorem hm_notMem_cbody (W v : ℕ) : hm ∉ cbody W v := by
  simp only [cbody]
  intro h
  rcases List.mem_append.mp h with h1 | h1
  · exact (by decide : (hm : ΓH) ≠ ho) (List.mem_replicate.mp h1).2
  · exact (by decide : (hm : ΓH) ≠ hz) (List.mem_replicate.mp h1).2

theorem hm_notMem_cell (W v : ℕ) : hm ∉ cell W v := by
  simp only [cell]
  intro h
  rcases List.mem_cons.mp h with h1 | h1
  · exact (by decide : (hm : ΓH) ≠ hz) h1
  · exact hm_notMem_cbody W v h1

theorem hm_notMem_headcell (W v : ℕ) : hm ∉ headcell W v := by
  simp only [headcell]
  intro h
  rcases List.mem_cons.mp h with h1 | h1
  · exact (by decide : (hm : ΓH) ≠ hhd) h1
  · exact hm_notMem_cbody W v h1

theorem hm_notMem_cellsOf (W : ℕ) : ∀ vs : List ℕ, hm ∉ cellsOf W vs
  | [] => by simp [cellsOf]
  | v :: vs => by
    simp only [cellsOf, List.flatMap_cons]
    intro h
    rcases List.mem_append.mp h with h1 | h1
    · exact hm_notMem_cell W v h1
    · exact hm_notMem_cellsOf W vs h1

theorem hs_notMem_headcell (W v : ℕ) : hs ∉ headcell W v := by
  simp only [headcell]
  intro h
  rcases List.mem_cons.mp h with h1 | h1
  · exact hs_ne_hhd h1
  · exact hs_notMem_cbody W v h1

theorem mem_cells_split (c : ΓH) (W v u : ℕ) (vsL vsR : List ℕ)
    (h : c ∈ cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR) :
    c ∈ cellsOf W vsL ∨ c ∈ headcell W v ∨ c ∈ cell W u ∨ c ∈ cellsOf W vsR := by
  rcases List.mem_append.mp h with h1 | h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · rcases List.mem_append.mp h2 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr h1))

theorem hs_notMem_cells (W v u : ℕ) (vsL vsR : List ℕ) :
    hs ∉ cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR := by
  intro h
  rcases mem_cells_split hs W v u vsL vsR h with h1 | h1 | h1 | h1
  · exact hs_notMem_cellsOf W vsL h1
  · exact hs_notMem_headcell W v h1
  · exact hs_notMem_cell W u h1
  · exact hs_notMem_cellsOf W vsR h1

theorem hm_notMem_cells (W v u : ℕ) (vsL vsR : List ℕ) :
    hm ∉ cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR := by
  intro h
  rcases mem_cells_split hm W v u vsL vsR h with h1 | h1 | h1 | h1
  · exact hm_notMem_cellsOf W vsL h1
  · exact hm_notMem_headcell W v h1
  · exact hm_notMem_cell W u h1
  · exact hm_notMem_cellsOf W vsR h1

/-- 参数区（只 ho/hw）+ `hm :: A` 里没有 `hs`。 -/
theorem hs_notMem_regionRev (W g' q' : ℕ) (d : Dir) (A : List ΓH) (hA : hs ∉ A) :
    hs ∉ (pRegion W g' q' d).reverse ++ (hm :: A) := by
  intro h
  rcases List.mem_append.mp h with h1 | h1
  · exact hs_notMem_pRegion W g' q' d (List.mem_reverse.mp h1)
  · rcases List.mem_cons.mp h1 with h2 | h2
    · exact hs_ne_hm h2
    · exact hA h2

/-! ### 6.2 三向主定理 -/

/-- **`d = right`**：写格体、头标摆到右邻格、回 `hs`；参数区原样留在 `hm` 之后。 -/
theorem patchSymFrom_right (W g' q' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    patchSymFrom.run
        (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
      ⟨PS.pre, L1, hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      = ⟨PS.halt, L1, hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ := by
  set A : List ΓH := cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR with hA
  have hmem : hm ∉ A := hm_notMem_cells W v u vsL vsR
  have hhs : hs ∉ A := hs_notMem_cells W v u vsL vsR
  have h1 := walkHit patchSymFrom hm PS.pre (PS.rW 0) hm Dir.right
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dPre_other g hg) dPre_hit A hmem hs hs_ne_hm L1
    (hw :: regionRight W g' q' Dir.right rest)
  rw [mvRight] at h1
  have h2 := readRegion_right W g' q' (show 1 ≤ W by omega) hg1 hq1
    (hm :: (A.reverse ++ (hs :: L1))) rest
  have h3 := walkHomeL patchSymFrom hs (PS.back W g' Dir.right) (PS.scan W g' Dir.right)
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dBack_other W g' Dir.right g hg) (dBack_hs W g' Dir.right)
    ((pRegion W g' q' Dir.right).reverse ++ (hm :: A.reverse))
    (hs_notMem_regionRev W g' q' Dir.right A.reverse (fun h => hhs (List.mem_reverse.mp h)))
    hz (fun h => hs_ne_hz h.symm) L1 rest
  have h4 := core_right W g' v u vsL vsR L1 (hw :: regionRight W g' q' Dir.right rest) hW hWg hv
  rw [show 2 * A.length + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10
      = (A.length + 2) + ((W + g' + q' + 5)
          + ((((pRegion W g' q' Dir.right).reverse ++ (hm :: A.reverse)).length + 2)
            + (2 * (cellsOf W vsL).length + 2 * W + 5))) from by
      simp [pRegion_length, List.length_append, List.length_cons]
      omega,
    TM.run_add, TM.run_add, TM.run_add, h1, h2,
    show (pRegion W g' q' Dir.right).reverse ++ (hm :: (A.reverse ++ (hs :: L1)))
        = ((pRegion W g' q' Dir.right).reverse ++ (hm :: A.reverse)) ++ (hs :: L1) from by
      simp [List.append_assoc, List.cons_append],
    h3,
    show ((pRegion W g' q' Dir.right).reverse ++ (hm :: A.reverse)).reverse ++ (hz :: rest)
        = A ++ hm :: hw :: regionRight W g' q' Dir.right rest from by
      simp only [pRegion, dblk, regionRight]
      rw [show W = (W - 1) + 1 from by omega, List.replicate_succ,
        show g' = (g' - 1) + 1 from by omega, List.replicate_succ,
        show q' = (q' - 1) + 1 from by omega, List.replicate_succ]
      simp [List.reverse_append, List.reverse_reverse, rev_repH, List.append_assoc,
        List.cons_append],
    h4]

/-- **`d = stay`**：写格体、占位改成头标（位置不动）、回 `hs`；参数区原样留在 `hm` 之后。 -/
theorem patchSymFrom_stay (W g' q' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    patchSymFrom.run
        (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 9)
      ⟨PS.pre, L1, hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩
      = ⟨PS.halt, L1, hs,
        cellsOf W vsL ++ headcell W g' ++ cell W u ++ cellsOf W vsR
          ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ := by
  set A : List ΓH := cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR with hA
  have hmem : hm ∉ A := hm_notMem_cells W v u vsL vsR
  have hhs : hs ∉ A := hs_notMem_cells W v u vsL vsR
  have h1 := walkHit patchSymFrom hm PS.pre (PS.rW 0) hm Dir.right
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dPre_other g hg) dPre_hit A hmem hs hs_ne_hm L1
    (hw :: regionRight W g' q' Dir.stay rest)
  rw [mvRight] at h1
  have h2 := readRegion_stay W g' q' (show 1 ≤ W by omega) hg1 hq1
    (hm :: (A.reverse ++ (hs :: L1))) rest
  have h3 := walkHomeL patchSymFrom hs (PS.back W g' Dir.stay) (PS.scan W g' Dir.stay)
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dBack_other W g' Dir.stay g hg) (dBack_hs W g' Dir.stay)
    ((pRegion W g' q' Dir.stay).reverse ++ (hm :: A.reverse))
    (hs_notMem_regionRev W g' q' Dir.stay A.reverse (fun h => hhs (List.mem_reverse.mp h)))
    hz (fun h => hs_ne_hz h.symm) L1 rest
  have h4 := core_stay W g' v u vsL vsR L1 (hw :: regionRight W g' q' Dir.stay rest) hW hWg hv
  rw [show 2 * A.length + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 9
      = (A.length + 2) + ((W + g' + q' + 5)
          + ((((pRegion W g' q' Dir.stay).reverse ++ (hm :: A.reverse)).length + 2)
            + (2 * (cellsOf W vsL).length + 2 * W + 4))) from by
      simp [pRegion_length, List.length_append, List.length_cons]
      omega,
    TM.run_add, TM.run_add, TM.run_add, h1, h2,
    show (pRegion W g' q' Dir.stay).reverse ++ (hm :: (A.reverse ++ (hs :: L1)))
        = ((pRegion W g' q' Dir.stay).reverse ++ (hm :: A.reverse)) ++ (hs :: L1) from by
      simp [List.append_assoc, List.cons_append],
    h3,
    show ((pRegion W g' q' Dir.stay).reverse ++ (hm :: A.reverse)).reverse ++ (hz :: rest)
        = A ++ hm :: hw :: regionRight W g' q' Dir.stay rest from by
      simp only [pRegion, dblk, regionRight]
      rw [show W = (W - 1) + 1 from by omega, List.replicate_succ,
        show g' = (g' - 1) + 1 from by omega, List.replicate_succ,
        show q' = (q' - 1) + 1 from by omega, List.replicate_succ]
      simp [List.reverse_append, List.reverse_reverse, rev_repH, List.append_assoc,
        List.cons_append],
    h4]


/-- **`d = left`**：写格体、头标摆到左邻格（左移 `2W` 格）、回 `hs`；参数区原样留在 `hm` 之后。 -/
theorem patchSymFrom_left (W g' q' v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W) (hne0 : vsL' ≠ [])
    (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    patchSymFrom.run
        (2 * (cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 9)
      ⟨PS.pre, L1, hs,
        cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩
      = ⟨PS.halt, L1, hs,
        cellsOf W vsL' ++ headcell W w ++ cell W g' ++ cell W u ++ cellsOf W vsR
          ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ := by
  set A : List ΓH := cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR with hA
  have hmem : hm ∉ A := hm_notMem_cells W v u (vsL' ++ [w]) vsR
  have hhs : hs ∉ A := hs_notMem_cells W v u (vsL' ++ [w]) vsR
  have h1 := walkHit patchSymFrom hm PS.pre (PS.rW 0) hm Dir.right
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dPre_other g hg) dPre_hit A hmem hs hs_ne_hm L1
    (hw :: regionRight W g' q' Dir.left rest)
  rw [mvRight] at h1
  have h2 := readRegion_left W g' q' (show 1 ≤ W by omega) hg1 hq1
    (hm :: (A.reverse ++ (hs :: L1))) rest
  have h3 := walkHomeL patchSymFrom hs (PS.back W g' Dir.left) (PS.scan W g' Dir.left)
    (by intro h; cases h) (by intro h; cases h)
    (fun g hg => dBack_other W g' Dir.left g hg) (dBack_hs W g' Dir.left)
    ((pRegion W g' q' Dir.left).reverse ++ (hm :: A.reverse))
    (hs_notMem_regionRev W g' q' Dir.left A.reverse (fun h => hhs (List.mem_reverse.mp h)))
    hz (fun h => hs_ne_hz h.symm) L1 rest
  have h4 := core_left W g' v u w vsL' vsR L1 (hw :: regionRight W g' q' Dir.left rest) hW hWg hv hvw hne0
  rw [show 2 * A.length + 2 * (W + g' + q' + 5) + 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 9
      = (A.length + 2) + ((W + g' + q' + 5)
          + ((((pRegion W g' q' Dir.left).reverse ++ (hm :: A.reverse)).length + 2)
            + (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4))) from by
      simp [pRegion_length, List.length_append, List.length_cons]
      omega,
    TM.run_add, TM.run_add, TM.run_add, h1, h2,
    show (pRegion W g' q' Dir.left).reverse ++ (hm :: (A.reverse ++ (hs :: L1)))
        = ((pRegion W g' q' Dir.left).reverse ++ (hm :: A.reverse)) ++ (hs :: L1) from by
      simp [List.append_assoc, List.cons_append],
    h3,
    show ((pRegion W g' q' Dir.left).reverse ++ (hm :: A.reverse)).reverse ++ (hz :: rest)
        = A ++ hm :: hw :: regionRight W g' q' Dir.left rest from by
      simp only [pRegion, dblk, regionRight]
      rw [show W = (W - 1) + 1 from by omega, List.replicate_succ,
        show g' = (g' - 1) + 1 from by omega, List.replicate_succ,
        show q' = (q' - 1) + 1 from by omega, List.replicate_succ]
      simp [List.reverse_append, List.reverse_reverse, rev_repH, List.append_assoc,
        List.cons_append],
    h4]

end UniformStep
end PvsNP

#print axioms PvsNP.UniformStep.patchSymFrom_right
#print axioms PvsNP.UniformStep.patchSymFrom_stay
#print axioms PvsNP.UniformStep.patchSymFrom_left
#print axioms PvsNP.UniformStep.readRegion_left
#print axioms PvsNP.UniformStep.core_right
