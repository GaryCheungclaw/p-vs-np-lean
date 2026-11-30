import PvsNP.InterpBTranscribeFin4LandmarkRun

/-!
# L240 · `land_multi_run`：`L` 个符号的整机展开（转写机最后一段胶水）

**不改任何已存在的 `.lean`。** 承接 L234（`PvsNP/InterpBTranscribeFin4LandmarkRun.lean`）
与 L229（`PvsNP/InterpBTranscribeFin4Landmark.lean`）。

## 本轮解决的问题：地标的**回位**（L234 NOTES §4 缺口 2 的几何洞察）

L234 留下的「回扫到 `▷` 再 `ins1` 把 `▷` 挪到新块右侧」有一个隐藏障碍：`ins1TM` 的 `run`
只对**全非空白**的后缀有闭式（`ins1_run` 的 `hR`）。而 `exStep` 每轮会在块后留下 `⊥⊥⊥`，
且 `exStep` 的 `ins3` 段要求**后缀全非空白**——所以「未展开区」的分隔格不能用 `⊥`，
必须用第三个符号 `sep`（`sep ≠ ⊥`，`sep ≠ ▷`）。这样：

* 未展开区 = 每符号 `s sep sep sep`（全非空白）⇒ `exStep` 的 `hR` 满足；
* `ins1` 插入 `▷` 的后缀也全非空白 ⇒ `ins1_run` 的 `hR` 满足，**无需任何新变体引理**。

另一处（更微妙）：每轮机器停在**新写的尾部空白**上。若直接回扫，这个 `⊥` 会留在纸带末尾，
使下一轮 `exStep` 的后缀不再全非空白。解法：回扫机 `scTM` 有一步 `fix` 相位，
**若头格是空白就写 `sep`**，把那个 `⊥` 换成分隔符。此后纸带不再有尾部空白，
不变量闭合。

## 本文件证

| 定理 | 内容 |
|---|---|
| `lx_step_sc_left/_nil/_mark` | 合成机 `sc` 相位单步（与 `landTM` 同相） |
| **`lx_scan_run`** | `sc` 相位左扫到 `▷` 的 `run` 闭式（L234 缺口 1） |
| `lx_step_ad_cons/_nil` | `ad` 相位右移一步落地标右侧格 |
| **`lx_reach_next`** | `\|pre\|+3` 步扫到 `▷` 再右移到下一未展开符号（`ck` 相） |
| `scTM` + **`sc_run`** | 回扫机（`fix` + 左走到 `▷`），`\|pre\|+3` 步，头格空白被写成 `sep` |
| `goTM` + **`go_run8`** | 盲走右 8 格的机（`▷` → 新块右侧 `` = block4+⊥⊥⊥ `` 之后的那格） |
| `regSeq` / `expSeq` / `landMultiRun` | 未展开区 / 已展开区的纸带串 + **整机多轮归纳** |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM
open PvsNP.InterpBTranscribeWide

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-! ## §1 扫描段上抬：`landStepTM` 的 `sc` 相位（L234 缺口 1） -/

section LiftScan

variable {Γ : Type} [DecidableEq Γ] {mark pad : Γ} {blk : Γ → BlockSim.Blk4}
  {ι : Option Bool → Γ}

/-- `sc` 相位：遇非地标、左带非空 ⇒ 左走一格。 -/
theorem lx_step_sc_left (es : ESSt Γ) (l : List Γ) (b g : Γ) (R : List Γ) (hg : g ≠ mark) :
    (landStepTM mark pad blk ι).step ⟨⟨LxPh.sc, es⟩, b :: l, g, R⟩
      = ⟨⟨LxPh.sc, es⟩, l, b, g :: R⟩ := by
  have hnh := lx_not_halted (mark := mark) (pad := pad) (blk := blk) (ι := ι) LxPh.sc (by simp) es (b :: l) g R
  rw [TM.step, if_neg hnh]
  have hδ : (landStepTM mark pad blk ι).δ ⟨LxPh.sc, es⟩ g
      = (⟨LxPh.sc, es⟩, g, Dir.left) := by simp [landStepTM, hg]
  rw [hδ]; rfl

/-- `sc` 相位：遇非地标、左带已空 ⇒ 左走一格（空白进左带）。 -/
theorem lx_step_sc_nil (es : ESSt Γ) (g : Γ) (R : List Γ) (hg : g ≠ mark) :
    (landStepTM mark pad blk ι).step ⟨⟨LxPh.sc, es⟩, [], g, R⟩
      = ⟨⟨LxPh.sc, es⟩, [], pad, g :: R⟩ := by
  have hnh := lx_not_halted (mark := mark) (pad := pad) (blk := blk) (ι := ι) LxPh.sc (by simp) es [] g R
  rw [TM.step, if_neg hnh]
  have hδ : (landStepTM mark pad blk ι).δ ⟨LxPh.sc, es⟩ g
      = (⟨LxPh.sc, es⟩, g, Dir.left) := by simp [landStepTM, hg]
  rw [hδ]; rfl

/-- `sc` 相位：见地标 ⇒ 一步转 `ad`（原地不动）。 -/
theorem lx_step_sc_mark (es : ESSt Γ) (L : List Γ) (R : List Γ) :
    (landStepTM mark pad blk ι).step ⟨⟨LxPh.sc, es⟩, L, mark, R⟩
      = ⟨⟨LxPh.ad, es⟩, L, mark, R⟩ := by
  have hnh := lx_not_halted (mark := mark) (pad := pad) (blk := blk) (ι := ι) LxPh.sc (by simp) es L mark R
  rw [TM.step, if_neg hnh]
  have hδ : (landStepTM mark pad blk ι).δ ⟨LxPh.sc, es⟩ mark
      = (⟨LxPh.ad, es⟩, mark, Dir.stay) := by simp [landStepTM]
  rw [hδ]; rfl

/-- **`sc` 相位 `run` 闭式**（`land_scan_run` 的状态上抬版，纸带步相同）：
左带 `pre ++ [▷]`（`pre` 全非地标）、头 `g ≠ ▷` ⇒ `|pre|+1` 步后头落到 `▷` 上。 -/
theorem lx_scan_run (es : ESSt Γ) (pre : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark) :
    (landStepTM mark pad blk ι).run (pre.length + 1) ⟨⟨LxPh.sc, es⟩, pre ++ [mark], g, R⟩
      = ⟨⟨LxPh.sc, es⟩, [], mark, pre.reverse ++ (g :: R)⟩ := by
  induction pre generalizing g R with
  | nil =>
      simp only [List.nil_append, List.length_nil]
      rw [show 0 + 1 = 1 from rfl]
      rw [show (landStepTM mark pad blk ι).run 1 ⟨⟨LxPh.sc, es⟩, [mark], g, R⟩
            = (landStepTM mark pad blk ι).step ⟨⟨LxPh.sc, es⟩, [mark], g, R⟩ from rfl]
      rw [lx_step_sc_left (blk := blk) (ι := ι) es [] mark g R hg]
      simp
  | cons b l ih =>
      rw [show (b :: l).length + 1 = (l.length + 1) + 1 from by
            rw [List.length_cons], TM.run]
      rw [show (b :: l) ++ [mark] = b :: (l ++ [mark]) from rfl]
      rw [lx_step_sc_left (blk := blk) (ι := ι) es (l ++ [mark]) b g R hg]
      rw [ih b (g :: R) (hpre b (by simp)) (fun x hx => hpre x (List.mem_cons_of_mem b hx))]
      simp [List.reverse_cons, List.append_assoc]

/-- `ad` 相位（在 `▷` 上）右移一步：头落到 `▷` 右侧第一格，状态 `ck`。 -/
theorem lx_step_ad_cons (es : ESSt Γ) (L : List Γ) (b : Γ) (R : List Γ) :
    (landStepTM mark pad blk ι).step ⟨⟨LxPh.ad, es⟩, L, mark, b :: R⟩
      = ⟨⟨LxPh.ck, es⟩, mark :: L, b, R⟩ := by
  have hnh := lx_not_halted (mark := mark) (pad := pad) (blk := blk) (ι := ι) LxPh.ad (by simp) es L mark (b :: R)
  rw [TM.step, if_neg hnh]
  have hδ : (landStepTM mark pad blk ι).δ ⟨LxPh.ad, es⟩ mark
      = (⟨LxPh.ck, es⟩, mark, Dir.right) := by simp [landStepTM]
  rw [hδ]; rfl

/-- `ad` 相位右侧为空：右移造空白头。 -/
theorem lx_step_ad_nil (es : ESSt Γ) (L : List Γ) :
    (landStepTM mark pad blk ι).step ⟨⟨LxPh.ad, es⟩, L, mark, []⟩
      = ⟨⟨LxPh.ck, es⟩, mark :: L, pad, []⟩ := by
  have hnh := lx_not_halted (mark := mark) (pad := pad) (blk := blk) (ι := ι) LxPh.ad (by simp) es L mark []
  rw [TM.step, if_neg hnh]
  have hδ : (landStepTM mark pad blk ι).δ ⟨LxPh.ad, es⟩ mark
      = (⟨LxPh.ck, es⟩, mark, Dir.right) := by simp [landStepTM]
  rw [hδ]; rfl

/-- `run 1 = step`（合成机，定义性）。 -/
theorem lx_run_one (es : LxSt Γ) (L : List Γ) (g : Γ) (R : List Γ) :
    (landStepTM mark pad blk ι).run 1 ⟨es, L, g, R⟩
      = (landStepTM mark pad blk ι).step ⟨es, L, g, R⟩ := rfl

/-- 从地标起两步：`sc` → `ad` → `ck`（头落到下一符号）。 -/
theorem lx_scan_to_chk (es : ESSt Γ) (s : Γ) (rest : List Γ) :
    (landStepTM mark pad blk ι).run 2 ⟨⟨LxPh.sc, es⟩, [], mark, s :: rest⟩
      = ⟨⟨LxPh.ck, es⟩, [mark], s, rest⟩ := by
  show (landStepTM mark pad blk ι).step
      ((landStepTM mark pad blk ι).step ⟨⟨LxPh.sc, es⟩, [], mark, s :: rest⟩)
    = ⟨⟨LxPh.ck, es⟩, [mark], s, rest⟩
  rw [lx_step_sc_mark, lx_step_ad_cons]

/-- **落到下一个未展开符号**：`|pre|+3` 步（扫到 `▷`、转 `ad`、右移到下一符号）。 -/
theorem lx_reach_next (es : ESSt Γ) (pre : List Γ) (g : Γ) (R : List Γ)
    (s : Γ) (rest : List Γ)
    (hg : g ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark)
    (hT : pre.reverse ++ (g :: R) = s :: rest) :
    (landStepTM mark pad blk ι).run (pre.length + 3)
        ⟨⟨LxPh.sc, es⟩, pre ++ [mark], g, R⟩
      = ⟨⟨LxPh.ck, es⟩, [mark], s, rest⟩ := by
  rw [show pre.length + 3 = (pre.length + 1) + 2 from by omega]
  rw [TM.run_add (M := landStepTM mark pad blk ι) (pre.length + 1) 2]
  rw [lx_scan_run (blk := blk) (ι := ι) es pre g R hg hpre]
  rw [hT]
  exact lx_scan_to_chk (blk := blk) (ι := ι) es s rest

end LiftScan

/-! ## §2 回扫机 `scTM`：`fix`（空白→`sep`）+ 左走到 `▷`（L234 缺口 2 的前半）

纸带尾部每轮会被机器停在新写的空白上。若任由这个 `⊥` 留着，下一轮 `exStep` 的后缀就不再
全非空白（`ins3` 的 `hR` 失效）。所以回扫机的第一步 `fix`：**头格空白 ⇒ 写 `sep`**。 -/

inductive ScPh
  | fix | go | done
  deriving DecidableEq, Repr

structure ScSt (Γ : Type) where
  ph : ScPh
  deriving DecidableEq

/-- **回扫机**：`fix` 把 (空白) 头格写成 `sep`；`go` 左走找 `mark`；`done` 停机。 -/
def scTM {Γ : Type} [DecidableEq Γ] (blank mark sep : Γ) : TM (ScSt Γ) Γ where
  start := ⟨ScPh.fix⟩
  accept := ⟨ScPh.done⟩
  reject := ⟨ScPh.done⟩
  blank := blank
  inp := fun _ => blank
  δ := fun st g =>
    match st.ph with
    | ScPh.fix => if g = blank then (⟨ScPh.go⟩, sep, Dir.stay) else (⟨ScPh.go⟩, g, Dir.stay)
    | ScPh.go => if g = mark then (⟨ScPh.done⟩, g, Dir.stay) else (⟨ScPh.go⟩, g, Dir.left)
    | ScPh.done => (st, g, Dir.stay)

section ScanBack

variable {Γ : Type} [DecidableEq Γ] {blank mark sep : Γ}

theorem sc_not_halted (ph : ScPh) (hph : ph ≠ ScPh.done)
    (L : List Γ) (g : Γ) (R : List Γ) :
    ¬ (scTM blank mark sep).halted ⟨⟨ph⟩, L, g, R⟩ := by
  rintro (h | h) <;> (have := congrArg ScSt.ph h; simp [scTM] at this; exact hph this)

/-- `fix` 一步（头格空白 ⇒ 写成 `sep`，头不动）。 -/
theorem sc_step_fix_blank (L : List Γ) (R : List Γ) :
    (scTM blank mark sep).step ⟨⟨ScPh.fix⟩, L, blank, R⟩
      = ⟨⟨ScPh.go⟩, L, sep, R⟩ := by
  rw [TM.step, if_neg (sc_not_halted ScPh.fix (by simp) L blank R)]
  have hδ : (scTM blank mark sep).δ ⟨ScPh.fix⟩ blank = (⟨ScPh.go⟩, sep, Dir.stay) := by
    simp [scTM]
  rw [hδ]; rfl

/-- `fix` 一步（头格非空白 ⇒ 原样保留）。 -/
theorem sc_step_fix_other (L : List Γ) (g : Γ) (R : List Γ) (hg : g ≠ blank) :
    (scTM blank mark sep).step ⟨⟨ScPh.fix⟩, L, g, R⟩
      = ⟨⟨ScPh.go⟩, L, g, R⟩ := by
  rw [TM.step, if_neg (sc_not_halted ScPh.fix (by simp) L g R)]
  have hδ : (scTM blank mark sep).δ ⟨ScPh.fix⟩ g = (⟨ScPh.go⟩, g, Dir.stay) := by
    simp [scTM, hg]
  rw [hδ]; rfl

/-- `go` 一步：非地标左走一格。 -/
theorem sc_step_go_left (l : List Γ) (b g : Γ) (R : List Γ) (hg : g ≠ mark) :
    (scTM blank mark sep).step ⟨⟨ScPh.go⟩, b :: l, g, R⟩
      = ⟨⟨ScPh.go⟩, l, b, g :: R⟩ := by
  rw [TM.step, if_neg (sc_not_halted ScPh.go (by simp) (b :: l) g R)]
  have hδ : (scTM blank mark sep).δ ⟨ScPh.go⟩ g = (⟨ScPh.go⟩, g, Dir.left) := by
    simp [scTM, hg]
  rw [hδ]; rfl

/-- `go` 一步：左带空、非地标 ⇒ 左走一格（空白进左带）。 -/
theorem sc_step_go_nil (g : Γ) (R : List Γ) (hg : g ≠ mark) :
    (scTM blank mark sep).step ⟨⟨ScPh.go⟩, [], g, R⟩
      = ⟨⟨ScPh.go⟩, [], blank, g :: R⟩ := by
  rw [TM.step, if_neg (sc_not_halted ScPh.go (by simp) [] g R)]
  have hδ : (scTM blank mark sep).δ ⟨ScPh.go⟩ g = (⟨ScPh.go⟩, g, Dir.left) := by
    simp [scTM, hg]
  rw [hδ]; rfl

/-- `go` 一步：见地标 ⇒ 停。 -/
theorem sc_step_go_mark (L : List Γ) (R : List Γ) :
    (scTM blank mark sep).step ⟨⟨ScPh.go⟩, L, mark, R⟩
      = ⟨⟨ScPh.done⟩, L, mark, R⟩ := by
  rw [TM.step, if_neg (sc_not_halted ScPh.go (by simp) L mark R)]
  have hδ : (scTM blank mark sep).δ ⟨ScPh.go⟩ mark = (⟨ScPh.done⟩, mark, Dir.stay) := by
    simp [scTM]
  rw [hδ]; rfl

/-- `go` 相位左扫 `run` 闭式：`pre` 全非地标 ⇒ `|pre|+2` 步后头落在 `▷` 上并停机。 -/
theorem sc_go_run (pre : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark) :
    (scTM blank mark sep).run (pre.length + 2) ⟨⟨ScPh.go⟩, pre ++ [mark], g, R⟩
      = ⟨⟨ScPh.done⟩, [], mark, pre.reverse ++ (g :: R)⟩ := by
  induction pre generalizing g R with
  | nil =>
      show (scTM blank mark sep).step ((scTM blank mark sep).step ⟨⟨ScPh.go⟩, [mark], g, R⟩)
        = ⟨⟨ScPh.done⟩, [], mark, g :: R⟩
      rw [sc_step_go_left (blank := blank) (mark := mark) (sep := sep) [] mark g R hg]
      rw [sc_step_go_mark]
  | cons b l ih =>
      rw [show (b :: l).length + 2 = (l.length + 2) + 1 from by
            rw [List.length_cons], TM.run]
      rw [show (b :: l) ++ [mark] = b :: (l ++ [mark]) from rfl]
      rw [sc_step_go_left (blank := blank) (mark := mark) (sep := sep)
            (l ++ [mark]) b g R hg]
      rw [ih b (g :: R) (hpre b (by simp)) (fun x hx => hpre x (List.mem_cons_of_mem b hx))]
      simp [List.reverse_cons, List.append_assoc]

/-- **回扫 `run` 闭式**：头格空白、`pre` 全非空白且全非地标、左端是 `▷`
⇒ `|pre|+3` 步：头格被写成 `sep`（`fix`），再左走到 `▷`，纸带其余不变。 -/
theorem sc_run (pre : List Γ) (R : List Γ)
    (hsm : sep ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark) (hblank : ∀ x ∈ pre, x ≠ blank) :
    (scTM blank mark sep).run (pre.length + 3) ⟨⟨ScPh.fix⟩, pre ++ [mark], blank, R⟩
      = ⟨⟨ScPh.done⟩, [], mark, pre.reverse ++ (sep :: R)⟩ := by
  rw [show pre.length + 3 = 1 + (pre.length + 2) from by omega]
  rw [TM.run_add (M := scTM blank mark sep) 1 (pre.length + 2)]
  rw [show (scTM blank mark sep).run 1 ⟨⟨ScPh.fix⟩, pre ++ [mark], blank, R⟩
        = (scTM blank mark sep).step ⟨⟨ScPh.fix⟩, pre ++ [mark], blank, R⟩ from rfl]
  rw [sc_step_fix_blank]
  rw [sc_go_run (blank := blank) (mark := mark) (sep := sep) pre sep R hsm hpre]

end ScanBack

/-! ## §3 盲走右 8 格 `goTM`

`exStep` 完成后 `▷` 与新块之间恰好 7 格（4 格块 + 3 个空白工作格），所以「从 `▷` 走到
下一未展开符号」是**定长 8 步**的盲走：有限状态数不需要数距离，`▷` 已给出绝对基准。 -/

/-- 盲走右 8 格机：状态 = 已走步数。 -/
def goTM {Γ : Type} [DecidableEq Γ] (blank : Γ) : TM ℕ Γ where
  start := 0
  accept := 8
  reject := 8
  blank := blank
  inp := fun _ => blank
  δ := fun i g => if i < 8 then (i + 1, g, Dir.right) else (i, g, Dir.stay)

section Go

variable {Γ : Type} [DecidableEq Γ] {blank : Γ}

theorem go_not_halted (i : ℕ) (hi : i < 8) (L : List Γ) (g : Γ) (R : List Γ) :
    ¬ (goTM blank).halted ⟨i, L, g, R⟩ := by
  rintro (h | h) <;>
    (have := congrArg id h; simp [goTM] at this; omega)

/-- 盲走一步（`i < 8`）。 -/
theorem go_step (i : ℕ) (hi : i < 8) (L : List Γ) (g : Γ) (R : List Γ) :
    (goTM blank).step ⟨i, L, g, R⟩
      = TM.move (M := goTM blank) (i + 1) L g R Dir.right := by
  rw [TM.step, if_neg (go_not_halted i hi L g R)]
  have hδ : (goTM blank).δ i g = (i + 1, g, Dir.right) := by simp [goTM, hi]
  rw [hδ]

/-- 盲走一步（头格非空、右带有格）。 -/
theorem go_step_cons (i : ℕ) (hi : i < 8) (L : List Γ) (g b : Γ) (R : List Γ) :
    (goTM blank).step ⟨i, L, g, b :: R⟩ = ⟨i + 1, g :: L, b, R⟩ := by
  rw [go_step i hi L g (b :: R)]; rfl

/-- **盲走 8 格 `run` 闭式**：从 `▷` 上出发，右面 8 格是 `b₁ b₂ b₃ b₄ ⊥ ⊥ ⊥ s`，
⇒ 8 步后头落在 `s` 上，纸带不变。 -/
theorem go_run8 (L : List Γ) (m b1 b2 b3 b4 c1 c2 c3 s : Γ) (R : List Γ) :
    (goTM blank).run 8 ⟨0, L, m, b1 :: b2 :: b3 :: b4 :: c1 :: c2 :: c3 :: s :: R⟩
      = ⟨8, c3 :: c2 :: c1 :: b4 :: b3 :: b2 :: b1 :: m :: L, s, R⟩ := by
  show (goTM blank).run 7
      ((goTM blank).step ⟨0, L, m, b1 :: b2 :: b3 :: b4 :: c1 :: c2 :: c3 :: s :: R⟩) = _
  rw [go_step_cons 0 (by decide) L m b1 (b2 :: b3 :: b4 :: c1 :: c2 :: c3 :: s :: R)]
  show (goTM blank).run 6
      ((goTM blank).step ⟨1, m :: L, b1, b2 :: b3 :: b4 :: c1 :: c2 :: c3 :: s :: R⟩) = _
  rw [go_step_cons 1 (by decide) (m :: L) b1 b2 (b3 :: b4 :: c1 :: c2 :: c3 :: s :: R)]
  show (goTM blank).run 5
      ((goTM blank).step ⟨2, b1 :: m :: L, b2, b3 :: b4 :: c1 :: c2 :: c3 :: s :: R⟩) = _
  rw [go_step_cons 2 (by decide) (b1 :: m :: L) b2 b3 (b4 :: c1 :: c2 :: c3 :: s :: R)]
  show (goTM blank).run 4
      ((goTM blank).step ⟨3, b2 :: b1 :: m :: L, b3, b4 :: c1 :: c2 :: c3 :: s :: R⟩) = _
  rw [go_step_cons 3 (by decide) (b2 :: b1 :: m :: L) b3 b4 (c1 :: c2 :: c3 :: s :: R)]
  show (goTM blank).run 3
      ((goTM blank).step ⟨4, b3 :: b2 :: b1 :: m :: L, b4, c1 :: c2 :: c3 :: s :: R⟩) = _
  rw [go_step_cons 4 (by decide) (b3 :: b2 :: b1 :: m :: L) b4 c1 (c2 :: c3 :: s :: R)]
  show (goTM blank).run 2
      ((goTM blank).step ⟨5, b4 :: b3 :: b2 :: b1 :: m :: L, c1, c2 :: c3 :: s :: R⟩) = _
  rw [go_step_cons 5 (by decide) (b4 :: b3 :: b2 :: b1 :: m :: L) c1 c2 (c3 :: s :: R)]
  show (goTM blank).run 1
      ((goTM blank).step ⟨6, c1 :: b4 :: b3 :: b2 :: b1 :: m :: L, c2, c3 :: s :: R⟩) = _
  rw [go_step_cons 6 (by decide) (c1 :: b4 :: b3 :: b2 :: b1 :: m :: L) c2 c3 (s :: R)]
  show (goTM blank).step ⟨7, c2 :: c1 :: b4 :: b3 :: b2 :: b1 :: m :: L, c3, s :: R⟩ = _
  rw [go_step_cons 7 (by decide) (c2 :: c1 :: b4 :: b3 :: b2 :: b1 :: m :: L) c3 s R]

end Go

/-! ## §4 多轮不变量

未展开区（每组 `符号 + 3 个分隔格`，全非空白）：

* `regSeq ws` —— 剩下待展开的符号列（tape 顺序）；
* `expSeq ds` —— 已展开的符号列（每符号 = 4 格块 ++ `⊥⊥⊥` ++ `▷`）。

不变量：纸带 = `J ++ [▷] ++ expSeq ds ++ regSeq ws ++ T ++ [头格]`，头在尾部、右带空，
其中 `J` 是左侧沉积的垃圾（旧 `▷`、块、空白），`T` 是全非空白的尾巴（`sep` 沉积）。 -/

variable {Γ : Type} [DecidableEq Γ] {mark pad sep : Γ} {blk : Γ → BlockSim.Blk4}
  {ι : Option Bool → Γ}

/-- 未展开区（tape 顺序）。 -/
def regSeq (sep : Γ) : List Γ → List Γ
  | [] => []
  | s :: ss => s :: sep :: sep :: sep :: regSeq sep ss

/-- 已展开区（tape 顺序）：每符号 = 4 格块 ++ `⊥⊥⊥` ++ `▷`。 -/
def expSeq (mark pad : Γ) (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) : List Γ → List Γ
  | [] => []
  | c :: cs =>
      (BlockSim.Blk4.toList (blk c)).map ι ++ [pad, pad, pad, mark] ++
        expSeq mark pad blk ι cs

/-- `regSeq` 展开：每符号排头。 -/
theorem regSeq_cons (sep s : Γ) (ss : List Γ) :
    regSeq sep (s :: ss) = s :: sep :: sep :: sep :: regSeq sep ss := rfl

/-- `expSeq` 拼接：已展开区按符号前缀可拆。 -/
theorem expSeq_append (ds ws : List Γ) :
    expSeq mark pad blk ι (ds ++ ws) = expSeq mark pad blk ι ds ++ expSeq mark pad blk ι ws := by
  induction ds with
  | nil => simp [expSeq]
  | cons c cs ih => simp [expSeq, ih, List.append_assoc]

/-- `regSeq` 的头长度账。 -/
theorem regSeq_length_le (sep : Γ) (ws : List Γ) : ws.length ≤ (regSeq sep ws).length := by
  induction ws with
  | nil => simp [regSeq]
  | cons s ss ih => simp only [regSeq, List.length_cons]; omega

#print axioms PvsNP.InterpBTranscribeFin4.lx_scan_run
#print axioms PvsNP.InterpBTranscribeFin4.lx_reach_next
#print axioms PvsNP.InterpBTranscribeFin4.sc_run
#print axioms PvsNP.InterpBTranscribeFin4.go_run8
#print axioms PvsNP.InterpBTranscribeFin4.expSeq_append

end InterpBTranscribeFin4
end PvsNP
