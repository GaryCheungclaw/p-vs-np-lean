import PvsNP.MulVarPolyFinal3

/-!
# L221 · 拼接接缝的「精确/不等式」核（改判：不需要 `iF = nB` 精确，只要 `nB ≤ iF`）

本文件不改任何已存在 `.lean`。结论（见 `NOTES_L221.md`）：

`pad_count_det` 只说明「`iF = nB` 逐格」是一条**充分**路径；但真正的拼接并不需要精确相等，
只要把前段左补白 `P` 抬到 `P n := nF n + nB n`，`blockSim_run_aux` 的不变式
`iF + nF ≥ P` 就免费给出 `nB ≤ iF`，再用 `align_left`（差 `iF - nB` 个 `hz` 由后段
**自由参数** `P'` 吸收）即可同带。右端同理：后段 `cc` 自由，取 `cc = 1 + jF` 吸收前段
末尾 `(sf)^{4·jF}`。故此文件把三条接缝收成真定理：

| 定理 | 内容 |
|---|---|
| `leftover_ge_nB` | `iF + nF ≥ nF + nB ⇒ nB ≤ iF`（抬补白后免费拿到的界） |
| `left_seam` | 左带：`hz :: ((hz^k ++ L ++ hz^{iF-nB}) ++ hz^{nB}) = hz^{k+1} ++ L ++ hz^{iF}` |
| `encList4_hz_rep` | `encList4 encBlk (hz^i) = (sf)^{4i}` |
| `encList4_pad_local` | `encList4 encBlk (X ++ hz^i) = encList4 encBlk X ++ (sf)^{4i}` |
| `right_seam` | 右带：`encList4 encBlk (X ++ [hz]) ++ (sf)^{4j} = encList4 encBlk (X ++ hz^{1+j})` |

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace MulVarPadExact

open PvsNP.BlockSim (encList4 encLeft4)
open PvsNP.BlankNorm.Enc10 (encBlk encBlk_hz)
open PvsNP.HeadTM3 (hz ΓH)
open PvsNP.MulVarPolyFinal3

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 算术接缝：抬补白 ⇒ 剩余补白 ≥ 后段步数 -/

/-- **剩余左补白 ≥ 后段步数**：`blockSim_run_aux` 给 `iF + nF ≥ P`；取 `P = nF + nB`
即得 `nB ≤ iF`。这条界就是「不需要精确等号」的全部算术。 -/
theorem leftover_ge_nB (iF nF nB : ℕ) (h : iF + nF ≥ nF + nB) : nB ≤ iF := by omega

/-! ## 2. 空白符号的整带编码 -/

/-- 空白重复的整带编码：`4i` 个 `some false`。 -/
theorem encList4_hz_rep (i : ℕ) :
    encList4 encBlk (List.replicate i hz) = List.replicate (4 * i) (some false) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [List.replicate_succ, encList4, encBlk_hz, ih]
    rw [show 4 * (i + 1) = 4 * i + 4 by ring]
    rw [show (some false :: some false :: some false :: some false ::
          List.replicate (4 * i) (some false))
        = List.replicate 4 (some false) ++ List.replicate (4 * i) (some false) from rfl]
    rw [← List.replicate_add]
    rw [show 4 + 4 * i = 4 * i + 4 by omega]

/-- **补白分配律（整带）**：`encList4 encBlk (X ++ hz^i) = encList4 encBlk X ++ (sf)^{4i}`。 -/
theorem encList4_pad_local (X : List ΓH) (i : ℕ) :
    encList4 encBlk (X ++ List.replicate i hz)
      = encList4 encBlk X ++ List.replicate (4 * i) (some false) := by
  induction X with
  | nil => simpa only [List.nil_append, encList4] using encList4_hz_rep i
  | cons g gs ih =>
    simp only [List.cons_append, encList4, ih]

/-! ## 3. 左接缝（复用 `align_left`） -/

/-- **左带接缝**：`nB ≤ iF` 时，把后段左带写成 `hz^k ++ L ++ hz^{iF-nB}` 再陪补 `nB` 格，
与前段出口 `hz^{k+1} ++ L ++ hz^{iF}` 逐字相等。这是 `align_left` 的直接实例。 -/
theorem left_seam (L : List ΓH) (k iF nB : ℕ) (h : nB ≤ iF) :
    hz :: ((List.replicate k hz ++ L ++ List.replicate (iF - nB) hz)
        ++ List.replicate nB hz)
      = List.replicate (k + 1) hz ++ L ++ List.replicate iF hz :=
  MulVarPolyFinal3.align_left L k iF nB h

/-! ## 4. 右接缝（前段末尾 `(sf)^{4j}` 由后段 `cc = 1 + j` 吸收） -/

/-- **右带接缝**：前段右带 `encList4 (X ++ [hz]) ++ (sf)^{4j}`（末尾 `j` 格剩余补白）
= 后段右带取 `cc = 1 + j` 的 `encList4 (X ++ hz^{1+j})`。后段 `cc` 是自由参数，
故右侧**不需要** `jF = 0` 或任何精确条件。 -/
theorem right_seam (X : List ΓH) (j : ℕ) :
    encList4 encBlk (X ++ [hz]) ++ List.replicate (4 * j) (some false)
      = encList4 encBlk (X ++ List.replicate (1 + j) hz) := by
  rw [show ([hz] : List ΓH) = List.replicate 1 hz from rfl]
  rw [encList4_pad_local X 1, encList4_pad_local X (1 + j)]
  rw [show 4 * (1 + j) = 4 + 4 * j by ring]
  rw [List.append_assoc, ← List.replicate_add]

end MulVarPadExact
end PvsNP

#print axioms PvsNP.MulVarPadExact.leftover_ge_nB
#print axioms PvsNP.MulVarPadExact.encList4_hz_rep
#print axioms PvsNP.MulVarPadExact.encList4_pad_local
#print axioms PvsNP.MulVarPadExact.left_seam
#print axioms PvsNP.MulVarPadExact.right_seam
