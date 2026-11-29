/-
# E16 · 跨线接缝：E 侧整趟出口 ↔ D 侧 Horner 入口

两条线各自的成品：

* **E 侧**（`PvsNP.Whole2.whole2_run_aligned`）：`readHdr ▸ relayR ▸ relayL ▸ sixWrite` 整趟，
  入口右文 `(encCellW W q).tail ++ s :: o :: hdrRightP W v h (p :: qc :: t2)`，
  出口是一台 `ΓL = Fin 7` 上的格局，状态 `Sum.inr⁵ (2 : Fin 4)`，读头 `z`，
  右带 `w^{W-mb-2} ++ z^{mb+3} ++ (w^{W-mb-2} ++ s :: encCellW W mn ++ …)`。
* **D 侧**（`PvsNP.ReencodeD23.polyEvalArbitrary_run`）：`ΓH = Fin 10` 上，入口
  `roundIn a n L = cfH 0 L (hw^a ++ hx :: hw^n ++ [hz])`，从任何 `L` 出发自动 accept。

本文件**只做接缝**（不改两边任何 `.lean`）：

1. `eExit_shape` / `dEntry_shape` —— 两边形状并排钉死（前者由 `whole2_run_aligned` 直接给出，
   后者是 `rfl`）；
2. `crossSeam_gap` —— **逐字比**：符号嵌入后，两带在偏移 `a = W-mb-2` 处
   E 侧是 `hz`、D 侧是 `hx`，故**不相等**（`crossSeam_ne`）；
3. `bridgeThenEval_run` —— 条件式闭环：只要有一台 `sh` 把 E 出口搬到 `roundIn a n L'`，
   接上 D 侧总装就自动 accept，总步数 = `shSteps + arbSteps n cs a`，出口带子显式；
4. `decide` 小例（最小参数）。

判据：零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`。
-/

import PvsNP.Whole2Shim
import PvsNP.ReencodeD23

namespace PvsNP
namespace CrossSeam

open PvsNP.Lookup (z o s x w y t)
open PvsNP.Lookup.CfgCodec (encCellW encHeadW encCellsW)
open PvsNP.BridgeFull (tSeg)
open PvsNP.HeadTM3 (hz hw hx cfH)
open PvsNP.HornerPoly (roundIn)
open PvsNP.Whole2 (whole2 whole2Steps whole2_run_aligned)
open PvsNP.CoeffPerRound (runFK accFK hzPrefixFK)
open PvsNP.ReencodeD23 (arbSteps)
open PvsNP.StreamEnd (streamEnd)
open PvsNP.TM (run_add)

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4000

/-- 本线两个字母表的别名（避免 Lean 自动绑定隐式变量）。 -/
abbrev ΓL : Type := PvsNP.Lookup.ΓL
abbrev ΓH : Type := PvsNP.HeadTM3.ΓH

/-! ## 1. 符号嵌入 `ΓL (Fin 7) ↪ ΓH (Fin 10)` -/

/-- 嵌入：`z↦hz, o↦1, s↦hx, x↦4, w↦hw, y↦5, t↦6`。
把 E 侧的「空格/分隔/一元」分别对上 `ΓH` 的空白族；`s ↦ hx` 是**最有利**的取法
（把 E 的分隔符 `s` 直接当 D 的 `hx` 标记），定理 `crossSeam_ne` 说明即使最有利也不够。 -/
def embSym : ΓL → ΓH := ![hz, 1, hx, 4, hw, 5, 6]

theorem embSym_inj : Function.Injective embSym := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [embSym, hz, hx, hw]

/-- 逐符搬运一条带。 -/
def embList (l : List ΓL) : List ΓH := l.map embSym

theorem embList_append (l₁ l₂ : List ΓL) :
    embList (l₁ ++ l₂) = embList l₁ ++ embList l₂ := by
  simp [embList]

theorem embList_replicate (k : ℕ) (c : ΓL) :
    embList (List.replicate k c) = List.replicate k (embSym c) := by
  simp [embList]

theorem embSym_w : embSym w = hw := rfl
theorem embSym_z : embSym z = hz := rfl
theorem embSym_s : embSym s = hx := rfl

/-! ## 2. 两边形状并排 -/

/-- E 侧整趟出口左带（`whole2_run_aligned` 的 `List.replicate (mb+1) o ++ (s :: L)`）。 -/
def eExitLeft (mb : ℕ) (s₀ : ΓL) (L : List ΓL) : List ΓL :=
  List.replicate (mb + 1) o ++ (s₀ :: L)

/-- E 侧整趟出口右带（`whole2_run_aligned` 的右文，逐字抄）。 -/
def eExitRight (W mb mn kb kn a : ℕ) (A : List (ℕ × Bool))
    (J R6s : List ΓL) (y₀ : ΓL) : List ΓL :=
  List.replicate (W - mb - 2) w ++ List.replicate (mb + 3) z ++
    (List.replicate (W - mb - 2) w ++ ([s] ++ encCellW W mn ++ (encCellsW W A ++
      encCellW W a ++ encHeadW W kb ++ encCellW W kn ++ tSeg kn ++ (y₀ :: R6s))))

/-- **`eExit_shape`**：E 侧整趟的出口，用 `eExitLeft`/`eExitRight` 写出来
（= `whole2_run_aligned`，只是把出口右文记了名字；`exact` 靠定义相等）。 -/
theorem eExit_shape (W mb mn kb kn nA a q v : ℕ) (h : Bool)
    (p qc : ℕ × Bool) (t2 : List (ℕ × Bool)) (L : List ΓL)
    (hq : q + 2 ≤ W) (hW : 1 ≤ W) (hW2 : 2 ≤ W) (hmb : mb + 2 ≤ W)
    (hmb3 : mb + 3 ≤ W) (hmn : mn + 2 ≤ W) (hkb : kb + 2 ≤ W) (hkn : kn + 2 ≤ W)
    (ha : a + 2 ≤ W) (A : List (ℕ × Bool)) (hA : ∀ x ∈ A, x.1 + 2 ≤ W)
    (hAn : A.length = nA) (J : List ΓL) (y₀ : ΓL) (R6s : List ΓL)
    (hJ : J.length + kb = W + kn) (hv : v + 2 ≤ W) (hp : p.1 + 2 ≤ W)
    (hrest : encCellsW W (qc :: t2) = encCellsW W A ++ (encCellW W a ++ (encHeadW W kb ++
        (tSeg kb ++ (J ++ (y₀ :: R6s)))))) :
    (whole2 W mb mn kb kn nA a).run (whole2Steps W mb nA kn)
        ⟨Sum.inl (0 : Fin 3), s :: L, o,
          (encCellW W q).tail ++ s :: o :: Whole2.hdrRightP W v h (p :: qc :: t2)⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (2 : Fin 4))))),
          eExitLeft mb s L, z, eExitRight W mb mn kb kn a A J R6s y₀⟩ :=
  whole2_run_aligned W mb mn kb kn nA a q v h p qc t2 L hq hW hW2 hmb hmb3 hmn hkb hkn
    ha A hA hAn J y₀ R6s hJ hv hp hrest

/-- D 侧入口右带（`roundIn a n L` 的右文）。 -/
def dEntryRight (a n : ℕ) : List ΓH :=
  List.replicate a hw ++ (hx :: (List.replicate n hw ++ [hz]))

/-- **`dEntry_shape`**：`roundIn a n L = cfH 0 L (dEntryRight a n)`（`rfl`）。 -/
theorem dEntry_shape (a n : ℕ) (L : List ΓH) :
    roundIn a n L = cfH 0 L (dEntryRight a n) := rfl

/-! ## 3. 逐字比：差在偏移 `W-mb-2` 上的标记 -/

/-- E 侧出口右带（嵌入后）在偏移 `W-mb-2` 处是 `hz`。 -/
theorem gap_e_side (W mb : ℕ) (hmb : mb + 2 ≤ W) (rest : List ΓL) :
    (embList (List.replicate (W - mb - 2) w ++ (List.replicate (mb + 3) z ++ rest)))[W - mb - 2]? = some hz := by
  rw [embList_append, embList_append, embList_replicate, embList_replicate,
    embSym_w, embSym_z]
  simp [List.getElem?_replicate]

/-- D 侧入口右带在偏移 `W-mb-2` 处是 `hx`。 -/
theorem gap_d_side (W mb : ℕ) (n : ℕ) :
    (dEntryRight (W - mb - 2) n)[W - mb - 2]? = some hx := by
  simp [dEntryRight, List.getElem?_replicate]

/-- **`crossSeam_gap`**：两带在偏移 `a = W-mb-2` 上，E 侧 `hz`、D 侧 `hx`。
差的就是**这一个标记**（`s ↦ hx` 的最有利嵌入下仍然差）。 -/
theorem crossSeam_gap (W mb : ℕ) (hmb : mb + 2 ≤ W) (rest : List ΓL) (n : ℕ) :
    (embList (List.replicate (W - mb - 2) w ++ (List.replicate (mb + 3) z ++ rest)))[W - mb - 2]? = some hz
      ∧ (dEntryRight (W - mb - 2) n)[W - mb - 2]? = some hx :=
  ⟨gap_e_side W mb hmb rest, gap_d_side W mb n⟩

/-- **`crossSeam_ne`**：最有利嵌入下两带**不相等**（`hz ≠ hx` 证死）。
差异的最小描述：把 E 侧的 `z^{mb+3}` 块原地改写成 `hx :: hw^{mb+1} ++ [hz]`
（**同长 `mb+3`**，所以是一台定长原地改写机，不动长度、不挪格）。 -/
theorem crossSeam_ne (W mb : ℕ) (hmb : mb + 2 ≤ W) (rest : List ΓL) (n : ℕ) :
    embList (List.replicate (W - mb - 2) w ++ (List.replicate (mb + 3) z ++ rest))
      ≠ dEntryRight (W - mb - 2) n := by
  intro hcon
  have h1 := (crossSeam_gap W mb hmb rest n).1
  have h2 := (crossSeam_gap W mb hmb rest n).2
  rw [hcon] at h1
  rw [h2] at h1
  simp [hz, hx] at h1

/-! ## 4. 条件式闭环：E 出口 ▸ (sh) ▸ `roundIn` ▸ D 总装 -/

/-- 接缝入口（E 侧整趟出口搬进 `ΓH`、状态归 `0`）：左带按「最近格优先」反转。
（`embSym z = hz`，而 D 侧要 `hw` 在读头 —— 这也是补法的一部分。） -/
def seamIn (W mb mn kb kn a : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) : Cfg ℕ ΓH :=
  ⟨0, (embList (eExitLeft mb s₀ L)).reverse, embSym z,
    embList (eExitRight W mb mn kb kn a A J R6s y₀)⟩

/-- **`bridgeThenEval_run`**：若存在一台机 `sh`（状态型 `ℕ`，与 D 侧同），把**任意**
起点 `c` 在 `shSteps` 步内带到 `roundIn a n L'`，则接上 D 侧总装后

* 出口带子 = `cfH 9 (hz :: hw^n ++ hx :: hw^{accFK} ++ (hzPrefixFK ++ L'))`；
* **自动 accept**（`streamEnd.halted`）；
* 名义总步数 = `shSteps + arbSteps n cs a`（`shSteps` 由 `sh` 提供，其余两项 D 侧显式）。

补法要做的全部事情就在 `hsh` 这一条里：把 `seamIn …`（E 出口）变成 `roundIn a n L'`。 -/
theorem bridgeThenEval_run (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH)
    (sh : TM ℕ ΓH) (shSteps : ℕ) (c : Cfg ℕ ΓH)
    (hsh : sh.run shSteps c = roundIn a n L') :
    streamEnd.run (accFK n cs a + n + 3) (runFK n cs a (sh.run shSteps c))
        = cfH 9 (hz :: (List.replicate n hw
            ++ (hx :: (List.replicate (accFK n cs a) hw
                ++ (hzPrefixFK n cs a ++ L'))))) []
      ∧ streamEnd.halted
          (streamEnd.run (accFK n cs a + n + 3) (runFK n cs a (sh.run shSteps c)))
      ∧ arbSteps n cs a + shSteps = shSteps + arbSteps n cs a := by
  rw [hsh]
  refine ⟨?_, ?_, Nat.add_comm _ _⟩
  · exact PvsNP.ReencodeD23.runFK_streamEnd n cs a L'
  · exact PvsNP.ReencodeD23.polyEvalArbitrary_run n cs a L'

/-- 上面定理在 `c = seamIn …` 上的具体版（E 侧整趟出口就是起点）。 -/
theorem bridgeThenEval_run_seam (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH)
    (W mb mn kb kn : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL) (y₀ s₀ : ΓL)
    (L : List ΓL) (sh : TM ℕ ΓH) (shSteps : ℕ)
    (hsh : sh.run shSteps (seamIn W mb mn kb kn a A J R6s y₀ s₀ L) = roundIn a n L') :
    streamEnd.halted
        (streamEnd.run (accFK n cs a + n + 3)
          (runFK n cs a (sh.run shSteps (seamIn W mb mn kb kn a A J R6s y₀ s₀ L)))) := by
  have h := bridgeThenEval_run n cs a L' sh shSteps _ hsh
  exact h.2.1

/-! ## 5. `decide` 小例（最小参数） -/

/-- 最小参数：`W = 4, mb = 2`（于是偏移 `W-mb-2 = 0`）、`rest = []`、`n = 1`。
嵌入后 E 侧带子 `hz^5`，D 侧带子 `hx :: hw :: [hz]` —— 头一格就不同。 -/
example : embList (List.replicate (4 - 2 - 2) w ++ (List.replicate (2 + 3) z ++ []))
    = List.replicate 5 hz := by decide

example : (embList (List.replicate (4 - 2 - 2) w ++ (List.replicate (2 + 3) z ++ [])))[0]?
    = some hz := by decide

example : (dEntryRight 0 1)[0]? = some hx := by decide

/-- `W = 5, mb = 2`（偏移 `1`）：E 侧一格 `hw` 后接 `hz`，D 侧一格 `hw` 后接 `hx`。 -/
example : (embList (List.replicate (5 - 2 - 2) w ++ (List.replicate (2 + 3) z ++ [])))[1]?
    = some hz := by decide

example : (dEntryRight 1 3)[1]? = some hx := by decide

#print axioms embSym_inj
#print axioms eExit_shape
#print axioms crossSeam_gap
#print axioms crossSeam_ne
#print axioms bridgeThenEval_run
#print axioms bridgeThenEval_run_seam

end CrossSeam
end PvsNP
