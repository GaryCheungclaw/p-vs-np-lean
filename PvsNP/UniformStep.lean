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
    patchSymFrom.δ (PS.wr W g' Dir.right 0) g = (PS.home, hhd, Dir.right) := by
  simp [patchSymFrom, pδ]

theorem dWrZeroStay (W g' : ℕ) (g : ΓH) :
    patchSymFrom.δ (PS.wr W g' Dir.stay 0) g = (PS.home, g, Dir.stay) := by
  simp [patchSymFrom, pδ]

theorem dWrZeroLeft (W g' : ℕ) (g : ΓH) :
    patchSymFrom.δ (PS.wr W g' Dir.left 0) g = (PS.seekL W g' Dir.left (2 * W), g, Dir.stay) := by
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
          hw :: (ho :: (ho :: (List.replicate q' hw
            ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))))))), hz, rest⟩ := by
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

end UniformStep
end PvsNP

#print axioms PvsNP.UniformStep.patchSymFrom
#print axioms PvsNP.UniformStep.wsymFrom_run_zero
#print axioms PvsNP.UniformStep.wsymFrom_run_zero_written
