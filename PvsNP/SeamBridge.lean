/-
# D50 · 接缝闭环：`sh` 的假设消掉（E 出口 ▸ D 总装，无条件）

## 0. 形差先说清（本文件 §1 逐字钉死）

`CrossSeam.seamIn`（E 侧整趟出口，搬进 `ΓH`）与 D 侧入口 `roundIn a n L'` 差**三处**：

1. **读头**：E 侧是 `hz`（`embSym z`），D 侧是 `hw` —— 1 格改写；
2. **块**：E 侧 `hz^{mb+3}`，D 侧要 `hx :: hw^n ++ [hz]`（`crossSeam_ne` 已证最有利嵌入下也不等）；
   这一块**同长改写**由 `SeamShift.seamSh` 完成（`mb+3` 格原地，`n = mb+1`）；
3. **尾巴（真差）**：E 侧在块后面还接着整段数据（`hw^{W-mb-2} ++ hx :: enc…`），
   而 `roundIn a n L'` 的右带**恰好在 `[hz]` 收尾**。单带机不能删格（`List` 就是全带，
   `TM.move` 只会把格子挪到左带或长出空白），所以「精确等于 `roundIn`」**不是一台 TM 能做的**。
   这也正是 `bridgeThenEval_run` 里 `hsh` 一直是假设的原因（`CrossSeam` §4、`NOTES_E17_SEAMSH.md` §3 同判）。

## 1. 本文件的补法（不硬拼，走 D 侧已有的「尾巴入口」）

D 侧已经有尾巴容忍的入口 `EvalTail.roundInT a n L' T`（= 右带 `hw^a ++ hx :: hw^n ++ [hz] ++ T`），
且 `BlankContract.polyEvalFull_run` 对 **整段空白尾巴 `T = hz^k`** 是一路到 accept 的（`hIter` 已消）。
所以缺的最后一台机不是「删除」，而是**抹白**：

* `bkR`：读 `a` 写 `hz`、右移（抹白相）；`chR` / `chL`：原样右扫 / 左走（定位相）。
* 抹白 `b` 格、再左走 `b` 格回位 —— 因为 **`ΓH` 的空白就是 `hz`**，「抹过头」写进去的也是 `hz`，
  只要 `b ≥ 尾巴长度 + 1`，整段尾巴必成 `hz^b`，多抹的部分无害（`polyEvalFull_run` 对任意 `k` 成立）。

于是接缝三棒（步数全显式）：

| 段 | 机器 | 步数 |
|---|---|---|
| ① 定宽改写块 | `seamSh` | `(W-mb-3) + 2·mb + 9` |
| ② 抹白尾巴 | `chR ▸ bkR ▸ chL ▸ chL` | `2b + 2·mb + 8` |
| ③ D 侧迭代 + 收尾 | `runFK ▸ streamEnd` | `accFK (mb+1) cs 1 + (mb+1) + 3` |

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`；未改任何已存在 `.lean`。
-/

import PvsNP.SeamShift
import PvsNP.BlankContract
import PvsNP.FerryCoef

namespace PvsNP
namespace SeamBridge

open PvsNP.HeadTM3 (hz hw hx cfH)
open PvsNP.Lookup (s z w t y o x)
open PvsNP.Lookup.CfgCodec (encCellW encCellsW encHeadW)
open PvsNP.BridgeFull (tSeg)
open PvsNP.CrossSeam (embList embSym embList_append embList_replicate embSym_w embSym_z
  embSym_s eExitLeft eExitRight seamIn dEntryRight)
open PvsNP.SeamShift (seamSh seamSh_run)

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000

abbrev ΓH : Type := PvsNP.HeadTM3.ΓH
abbrev ΓL : Type := PvsNP.Lookup.ΓL

/-! ## 1. 形差：E 侧右带逐字分解 -/

/-- `eExitRight` 里「第二段 `w` 块之后」的全部内容（块外尾巴的 `ΓL` 原型）。 -/
def eRest (W _mb mn kb kn a : ℕ) (A : List (ℕ × Bool)) (_J R6s : List ΓL)
    (y₀ : ΓL) : List ΓL :=
  [s] ++ encCellW W mn ++ (encCellsW W A ++ (encCellW W a ++ (encHeadW W kb ++
    (encCellW W kn ++ (tSeg kn ++ (y₀ :: R6s))))))

/-- `eExitRight` 的三段分解：`w^{a} ++ (z^{mb+3} ++ (w^{a} ++ eRest))`。 -/
theorem eExitRight_eq (W mb mn kb kn a : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ : ΓL) :
    eExitRight W mb mn kb kn a A J R6s y₀
      = List.replicate (W - mb - 2) w ++ (List.replicate (mb + 3) z
          ++ (List.replicate (W - mb - 2) w ++ eRest W mb mn kb kn a A J R6s y₀)) := by
  simp [eExitRight, eRest, List.append_assoc]

/-- **`emb_eExitRight`**：嵌入后 E 侧右带 = `hw^{a} ++ (hz^{mb+3} ++ (hw^{a} ++ 尾巴))`。 -/
theorem emb_eExitRight (W mb mn kb kn a : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ : ΓL) :
    embList (eExitRight W mb mn kb kn a A J R6s y₀)
      = List.replicate (W - mb - 2) hw ++ (List.replicate (mb + 3) hz
          ++ (List.replicate (W - mb - 2) hw ++ embList (eRest W mb mn kb kn a A J R6s y₀))) := by
  rw [eExitRight_eq]
  simp only [embList, List.map_append, List.map_replicate, embSym_w, embSym_z]

/-- `hz^a` 的首格（`a ≥ 1` 时）：`replicate a hw = hw :: replicate (a-1) hw`。 -/
theorem replicate_hw_succ {a : ℕ} (ha : 1 ≤ a) :
    List.replicate a hw = hw :: List.replicate (a - 1) hw := by
  conv_lhs => rw [show a = (a - 1) + 1 from (Nat.sub_add_cancel ha).symm]
  rw [List.replicate_succ]

/-- **`seamIn_right`**：`seamIn` 的右带 = `hw^a ++ (hz^{mb+3} ++ (hw :: 尾巴))`（`a ≥ 1`）。 -/
theorem seamIn_right (W mb mn kb kn : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) (ha : 1 ≤ W - mb - 2) :
    (seamIn W mb mn kb kn (W - mb - 2) A J R6s y₀ s₀ L).right
      = List.replicate (W - mb - 2) hw ++ (List.replicate (mb + 3) hz
          ++ (hw :: (List.replicate (W - mb - 2 - 1) hw
              ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)))) := by
  show embList (eExitRight W mb mn kb kn (W - mb - 2) A J R6s y₀) = _
  rw [emb_eExitRight, replicate_hw_succ ha]
  simp [List.append_assoc]

/-! ## 2. 三台走带机（抹白相） -/

/-- 原样右扫（写回 `a`，右移）。 -/
def chR : TM ℕ ΓH where
  start := 0
  accept := 7
  reject := 7
  blank := hz
  inp := fun _ => hz
  δ := fun _ a => (0, a, Dir.right)

/-- 抹白右扫（写 `hz`，右移）。 -/
def bkR : TM ℕ ΓH where
  start := 0
  accept := 7
  reject := 7
  blank := hz
  inp := fun _ => hz
  δ := fun _ _ => (0, hz, Dir.right)

/-- 原样左走（写回 `a`，左移）。 -/
def chL : TM ℕ ΓH where
  start := 0
  accept := 7
  reject := 7
  blank := hz
  inp := fun _ => hz
  δ := fun _ a => (0, a, Dir.left)

theorem chR_noHalt (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ chR.halted (⟨0, l, a, r⟩ : Cfg ℕ ΓH) := by simp [TM.halted, chR]

theorem bkR_noHalt (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ bkR.halted (⟨0, l, a, r⟩ : Cfg ℕ ΓH) := by simp [TM.halted, bkR]

theorem chL_noHalt (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ chL.halted (⟨0, l, a, r⟩ : Cfg ℕ ΓH) := by simp [TM.halted, chL]

theorem chR_step (l : List ΓH) (a b : ΓH) (r : List ΓH) :
    chR.step (⟨0, l, a, b :: r⟩ : Cfg ℕ ΓH) = ⟨0, a :: l, b, r⟩ := by
  have h : ¬ chR.halted (⟨0, l, a, b :: r⟩ : Cfg ℕ ΓH) := chR_noHalt l a (b :: r)
  rw [TM.step, if_neg h]; rfl

theorem bkR_step_nil (l : List ΓH) (a : ΓH) :
    bkR.step (⟨0, l, a, []⟩ : Cfg ℕ ΓH) = ⟨0, hz :: l, hz, []⟩ := by
  have h : ¬ bkR.halted (⟨0, l, a, []⟩ : Cfg ℕ ΓH) := bkR_noHalt l a []
  rw [TM.step, if_neg h]; rfl

theorem bkR_step_cons (l : List ΓH) (a b : ΓH) (r : List ΓH) :
    bkR.step (⟨0, l, a, b :: r⟩ : Cfg ℕ ΓH) = ⟨0, hz :: l, b, r⟩ := by
  have h : ¬ bkR.halted (⟨0, l, a, b :: r⟩ : Cfg ℕ ΓH) := bkR_noHalt l a (b :: r)
  rw [TM.step, if_neg h]; rfl

theorem chL_step (l : List ΓH) (b a : ΓH) (r : List ΓH) :
    chL.step (⟨0, b :: l, a, r⟩ : Cfg ℕ ΓH) = ⟨0, l, b, a :: r⟩ := by
  have h : ¬ chL.halted (⟨0, b :: l, a, r⟩ : Cfg ℕ ΓH) := chL_noHalt (b :: l) a r
  rw [TM.step, if_neg h]; rfl

/-- **`chR_run`**：右扫 `p`，走 `p.length + 1` 步落在 `p` 之后那格 `b`。 -/
theorem chR_run : ∀ (p : List ΓH) (L : List ΓH) (a b : ΓH) (rest : List ΓH),
    chR.run (p.length + 1) (⟨0, L, a, p ++ (b :: rest)⟩ : Cfg ℕ ΓH)
      = ⟨0, p.reverse ++ (a :: L), b, rest⟩
  | [], L, a, b, rest => by
    show chR.step (⟨0, L, a, b :: rest⟩ : Cfg ℕ ΓH) = _
    rw [chR_step]; simp
  | x :: xs, L, a, b, rest => by
    simp only [List.cons_append]
    have hstep : chR.step (⟨0, L, a, x :: (xs ++ (b :: rest))⟩ : Cfg ℕ ΓH)
        = ⟨0, a :: L, x, xs ++ (b :: rest)⟩ := by rw [chR_step]
    have key : chR.run ((xs.length + 1) + 1) (⟨0, L, a, x :: (xs ++ (b :: rest))⟩ : Cfg ℕ ΓH)
        = chR.run (xs.length + 1)
            (chR.step (⟨0, L, a, x :: (xs ++ (b :: rest))⟩ : Cfg ℕ ΓH)) := rfl
    rw [show ((x :: xs).length + 1) = (xs.length + 1) + 1 from rfl, key, hstep,
      chR_run xs (a :: L) x b rest]
    simp [List.reverse_cons, List.append_assoc]

/-- **`bkR_run`**：右带比 `b` 短时，抹白 `b` 格后右带整段空、读头 `hz`。 -/
theorem bkR_run : ∀ (b : ℕ), 0 < b → ∀ (L : List ΓH) (a : ΓH) (rest : List ΓH),
    rest.length < b →
    bkR.run b (⟨0, L, a, rest⟩ : Cfg ℕ ΓH)
      = ⟨0, List.replicate b hz ++ L, hz, []⟩
  | 0, h0, _, _, _, _ => by omega
  | 1, _, L, a, rest, hlen => by
    have hr : rest = [] := by
      cases rest with
      | nil => rfl
      | cons x xs => simp at hlen
    subst hr
    show bkR.step (⟨0, L, a, []⟩ : Cfg ℕ ΓH) = _
    rw [bkR_step_nil]; simp
  | (k + 2), _, L, a, rest, hlen => by
    have key : bkR.run (k + 2) (⟨0, L, a, rest⟩ : Cfg ℕ ΓH)
        = bkR.run (k + 1) (bkR.step (⟨0, L, a, rest⟩ : Cfg ℕ ΓH)) := rfl
    rw [key]
    cases rest with
    | nil =>
        rw [bkR_step_nil, bkR_run (k + 1) (by omega) (hz :: L) hz [] (by simp),
          PvsNP.FerryCoef.rep_append_cons]
    | cons x xs =>
        have hx : xs.length < k + 1 := by have := hlen; simp at this; omega
        rw [bkR_step_cons, bkR_run (k + 1) (by omega) (hz :: L) x xs hx,
          PvsNP.FerryCoef.rep_append_cons]

/-- **`chL_run_hz`**：读头 `hz`、左带前 `b` 格是 `hz` 时，左走 `b` 步，右带接上 `hz^b`。 -/
theorem chL_run_hz : ∀ (b : ℕ) (L : List ΓH) (rest : List ΓH),
    chL.run b (⟨0, List.replicate b hz ++ L, hz, rest⟩ : Cfg ℕ ΓH)
      = ⟨0, L, hz, List.replicate b hz ++ rest⟩
  | 0, L, rest => rfl
  | (k + 1), L, rest => by
    have key : chL.run (k + 1) (⟨0, List.replicate (k + 1) hz ++ L, hz, rest⟩ : Cfg ℕ ΓH)
        = chL.run k (chL.step (⟨0, List.replicate (k + 1) hz ++ L, hz, rest⟩ : Cfg ℕ ΓH)) := rfl
    rw [key, show List.replicate (k + 1) hz ++ L = hz :: (List.replicate k hz ++ L) from by
        rw [List.replicate_succ, List.cons_append],
      chL_step, chL_run_hz k L (hz :: rest)]
    rw [PvsNP.FerryCoef.rep_append_cons]

/-- **`chL_run_gen`**：从左带 `q ++ (a :: L)` 起左走 `q.length + 1` 步，读头回到 `a`。 -/
theorem chL_run_gen : ∀ (q : List ΓH) (L : List ΓH) (a h : ΓH) (rest : List ΓH),
    chL.run (q.length + 1) (⟨0, q ++ (a :: L), h, rest⟩ : Cfg ℕ ΓH)
      = ⟨0, L, a, q.reverse ++ (h :: rest)⟩
  | [], L, a, h, rest => by
    show chL.step (⟨0, a :: L, h, rest⟩ : Cfg ℕ ΓH) = _
    rw [chL_step]; simp
  | x :: xs, L, a, h, rest => by
    simp only [List.cons_append]
    have hstep : chL.step (⟨0, x :: (xs ++ (a :: L)), h, rest⟩ : Cfg ℕ ΓH)
        = ⟨0, xs ++ (a :: L), x, h :: rest⟩ := by rw [chL_step]
    have key : chL.run ((xs.length + 1) + 1) (⟨0, x :: (xs ++ (a :: L)), h, rest⟩ : Cfg ℕ ΓH)
        = chL.run (xs.length + 1)
            (chL.step (⟨0, x :: (xs ++ (a :: L)), h, rest⟩ : Cfg ℕ ΓH)) := rfl
    rw [show ((x :: xs).length + 1) = (xs.length + 1) + 1 from rfl, key, hstep,
      chL_run_gen xs L a x (h :: rest)]
    simp [List.reverse_cons, List.append_assoc]

/-! ## 3. ① 接缝机 `sh`：`seamSh` 喂 `seamIn`（`sh_run`，逐字 + 步数） -/

/-- **`sh_run`**：`seamSh` 从 `seamIn`（E 侧整趟出口）出发，`(a-1) + 2·mb + 9` 步后
块 `hz^{mb+3}` 已改写成 `hx :: hw^{mb+1} ++ [hz]`，读头停块首 `hw`，左侧 `hw^{a-1} ++ hz ::` 归位。 -/
theorem sh_run (W mb mn kb kn : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) (ha : 1 ≤ W - mb - 2) :
    seamSh.run (W - mb - 2 - 1 + 2 * mb + 9)
        (seamIn W mb mn kb kn (W - mb - 2) A J R6s y₀ s₀ L)
      = ⟨0, List.replicate (W - mb - 2 - 1) hw
            ++ (hz :: (embList (eExitLeft mb s₀ L)).reverse), hw,
          hx :: (List.replicate (mb + 1) hw
            ++ (hz :: (hw :: (List.replicate (W - mb - 2 - 1) hw
                ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)))))⟩ := by
  have hre : (W - mb - 2 - 1) + 1 = W - mb - 2 := Nat.sub_add_cancel ha
  have hright : embList (eExitRight W mb mn kb kn (W - mb - 2) A J R6s y₀)
      = List.replicate (W - mb - 2) hw ++ (List.replicate (mb + 3) hz
          ++ (hw :: (List.replicate (W - mb - 2 - 1) hw
              ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)))) :=
    seamIn_right W mb mn kb kn A J R6s y₀ s₀ L ha
  show seamSh.run (W - mb - 2 - 1 + 2 * mb + 9)
      ⟨0, (embList (eExitLeft mb s₀ L)).reverse, embSym z,
        embList (eExitRight W mb mn kb kn (W - mb - 2) A J R6s y₀)⟩ = _
  rw [hright, embSym_z, ← hre, List.replicate_succ]
  exact seamSh_run (W - mb - 2 - 1) mb _ _

/-! ## 4. ② 抹白相：块后整段尾巴 → `hz^b` -/

/-- **`blankPhase_run`**：从 `⟨0, L, hw, p ++ (t₀ :: T)⟩`（`p = hx :: hw^{mb+1} ++ [hz]`、
`b > T.length`）出发，右扫 `mb+4` ▸ 抹白 `b` ▸ 左走 `b` ▸ 左走 `mb+4`，
共 `2b + 2·mb + 8` 步，落在 `roundInT 1 (mb+1) L (hz^{b+1})`（尾巴整段空白）。 -/
theorem blankPhase_run (mb b : ℕ) (L : List ΓH) (t₀ : ΓH) (T : List ΓH)
    (hb : T.length < b) :
    chL.run (((hx :: (List.replicate (mb + 1) hw ++ [hz])).reverse).length + 1)
        (chL.run b
          (bkR.run b
            (chR.run ((hx :: (List.replicate (mb + 1) hw ++ [hz])).length + 1)
              (⟨0, L, hw, (hx :: (List.replicate (mb + 1) hw ++ [hz])) ++ (t₀ :: T)⟩
                : Cfg ℕ ΓH))))
      = PvsNP.EvalTail.roundInT 1 (mb + 1) L (List.replicate (b + 1) hz) := by
  rw [chR_run (hx :: (List.replicate (mb + 1) hw ++ [hz])) L hw t₀ T]
  rw [bkR_run b (by omega) (List.reverse (hx :: (List.replicate (mb + 1) hw ++ [hz]))
        ++ (hw :: L)) t₀ T hb]
  rw [chL_run_hz b (List.reverse (hx :: (List.replicate (mb + 1) hw ++ [hz])) ++ (hw :: L)) [],
    List.append_nil]
  rw [chL_run_gen (List.reverse (hx :: (List.replicate (mb + 1) hw ++ [hz]))) L hw hz
        (List.replicate b hz), List.reverse_reverse]
  show (⟨0, L, hw, (hx :: (List.replicate (mb + 1) hw ++ [hz]))
        ++ (hz :: List.replicate b hz)⟩ : Cfg ℕ ΓH)
      = PvsNP.EvalTail.roundInT 1 (mb + 1) L (List.replicate (b + 1) hz)
  rw [show (hx :: (List.replicate (mb + 1) hw ++ [hz])) ++ (hz :: List.replicate b hz)
      = hx :: (List.replicate (mb + 1) hw ++ (hz :: List.replicate (b + 1) hz)) from by
    simp [List.append_assoc, List.replicate_succ]]
  rfl

/-! ## 5. 接缝闭环：`seamIn` ▸ `seamSh` ▸ 抹白 ▸ D 总装，一路到 accept -/

/-- 接缝三棒的第一棒之后、抹白之前的入口（= `sh_run` 的出口）。 -/
def blankIn (W mb mn kb kn : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) : Cfg ℕ ΓH :=
  seamSh.run (W - mb - 2 - 1 + 2 * mb + 9)
    (seamIn W mb mn kb kn (W - mb - 2) A J R6s y₀ s₀ L)

/-- 抹白相整段（`2b + 2·mb + 8` 步）。 -/
def blankPhase (mb b : ℕ) (c : Cfg ℕ ΓH) : Cfg ℕ ΓH :=
  chL.run (((hx :: (List.replicate (mb + 1) hw ++ [hz])).reverse).length + 1)
    (chL.run b (bkR.run b (chR.run ((hx :: (List.replicate (mb + 1) hw ++ [hz])).length + 1) c)))

/-- **`blankIn_eq`**：`blankIn` 逐字 = 抹白相的入口形（`L' = hw^{a-1} ++ hz :: L0`、尾巴 `hw :: r`）。 -/
theorem blankIn_eq (W mb mn kb kn : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) (ha : 1 ≤ W - mb - 2) :
    blankIn W mb mn kb kn A J R6s y₀ s₀ L
      = ⟨0, List.replicate (W - mb - 2 - 1) hw
            ++ (hz :: (embList (eExitLeft mb s₀ L)).reverse), hw,
          (hx :: (List.replicate (mb + 1) hw ++ [hz]))
            ++ (hw :: (List.replicate (W - mb - 2 - 1) hw
                ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)))⟩ := by
  rw [blankIn, sh_run W mb mn kb kn A J R6s y₀ s₀ L ha]
  show (⟨0, List.replicate (W - mb - 2 - 1) hw ++ (hz :: (embList (eExitLeft mb s₀ L)).reverse),
      hw, hx :: (List.replicate (mb + 1) hw
        ++ (hz :: (hw :: (List.replicate (W - mb - 2 - 1) hw
            ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)))))⟩ : Cfg ℕ ΓH) = _
  simp [List.append_assoc]

/-- **`seamBridge_run`**：`seamSh` ▸ 抹白 = `roundInT 1 (mb+1) L' (hz^{b+1})`
（`L' = hw^{a-1} ++ hz :: L0`，`b > |尾巴|`）。 -/
theorem seamBridge_run (W mb mn kb kn : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) (b : ℕ) (ha : 1 ≤ W - mb - 2)
    (hb : (List.replicate (W - mb - 2 - 1) hw
        ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)).length < b) :
    blankPhase mb b (blankIn W mb mn kb kn A J R6s y₀ s₀ L)
      = PvsNP.EvalTail.roundInT 1 (mb + 1)
          (List.replicate (W - mb - 2 - 1) hw ++ (hz :: (embList (eExitLeft mb s₀ L)).reverse))
          (List.replicate (b + 1) hz) := by
  rw [blankPhase, blankIn_eq W mb mn kb kn A J R6s y₀ s₀ L ha]
  exact blankPhase_run mb b _ hw _ hb

/-- **`bridgeThenEval_run'`**（`hsh` 消掉的版本，无条件）：从 `seamIn`（E 侧整趟出口）出发，
`seamSh` ▸ 抹白 ▸ D 侧 `runFK` ▸ `streamEnd`，**自动 accept**（状态 `9` + 停机）。
总步数 = `((W-mb-3) + 2·mb + 9) + (2b + 2·mb + 8) + (accFK (mb+1) cs 1 + (mb+1) + 3)`。
唯一的自由参数是抹白宽度 `b`（只需 `b > 尾巴长度`，机器不是「猜」长度：`b` 是外部给的计数器）。 -/
theorem bridgeThenEval_run' (W mb mn kb kn : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) (cs : List ℕ) (b : ℕ) (ha : 1 ≤ W - mb - 2)
    (hb : (List.replicate (W - mb - 2 - 1) hw
        ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)).length < b) :
    (PvsNP.StreamEnd.streamEnd.run
        (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
        (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
          (blankPhase mb b (blankIn W mb mn kb kn A J R6s y₀ s₀ L)))).state = 9
      ∧ PvsNP.StreamEnd.streamEnd.halted
          (PvsNP.StreamEnd.streamEnd.run
            (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
            (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
              (blankPhase mb b (blankIn W mb mn kb kn A J R6s y₀ s₀ L)))) := by
  rw [seamBridge_run W mb mn kb kn A J R6s y₀ s₀ L b ha hb]
  exact PvsNP.BlankContract.polyEvalFull_accept (mb + 1) cs 1
    (List.replicate (W - mb - 2 - 1) hw ++ (hz :: (embList (eExitLeft mb s₀ L)).reverse)) (b + 1)

/-! ## 6. `decide` 小例 -/

/-- 抹白：右带 `[hw, hz]`、抹 3 格（比尾巴长）→ 整段 `hz^3`。 -/
theorem chL_decide :
    chL.run 3 (⟨0, List.replicate 3 hz, hz, []⟩ : Cfg ℕ ΓH)
      = ⟨0, [], hz, List.replicate 3 hz⟩ := by decide

/-- 抹白相小例：`mb = 0`、`b = 4`、尾巴 `hw :: []`（长 1 < 4）。 -/
theorem blankPhase_decide :
    blankPhase 0 4 (⟨0, [], hw, [hx, hw, hz, hw]⟩ : Cfg ℕ ΓH)
      = PvsNP.EvalTail.roundInT 1 (0 + 1) [] (List.replicate 5 hz) := by
  rw [blankPhase]
  exact blankPhase_run 0 4 [] hw [] (by simp)

#print axioms replicate_hw_succ
#print axioms seamIn_right
#print axioms sh_run
#print axioms blankPhase_run
#print axioms seamBridge_run
#print axioms bridgeThenEval_run'

end SeamBridge
end PvsNP
