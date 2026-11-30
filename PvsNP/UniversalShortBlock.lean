import PvsNP.UniversalFinS10
import PvsNP.UniversalShiftAsym
import PvsNP.UniversalShiftSameFrame
import PvsNP.UniversalStep6Full

/-!
# L146 · 短块情形判定：块长 `< 5w` 到底可不可达？

## §0 判词

**不可达（对布局派生的块）⇒ 右推 `mkB` 的机器不需要造，这一整条省掉。**

理由（全部可机检，见 §1–§3）：

1. **入口块恒 ≥ `5w`**：`layOf6` 的入口段是 `ent6b w e ++ replicate (d - 5w) (f6 none)`，
   第二项的截断减法**只会加长不会缩短** ⇒ 块长 `= 5w + (d - 5w) ≥ 5w`（**任意 `d`、无需 `5w ≤ d`**）。
2. **移位保长**：`asymShift` / `shiftRightSameFrame` 的落点块都是 `bs ++ [z0]`，与输入块 `b :: bs` 同长。
3. **重编码归一到 `5w`**：`symRecode_ent6b` 的落点块就是 `ent6b w _`（长 `5w`）。

于是整条流水线上块长恒 `≥ 5w`：`rebuild_run`（`= 5w`）+ `rebuild_run_pad`（`≥ 5w`）**覆盖全部可达情形**，
短块（`< 5w`）分支**为空集** ⇒ 不需要右推机器。

## §4 诚实边界（不是「命题空真」）

「短块不可达」是**关于布局的定理**，不是空话：一般块**可以**很短（`z0 :: []` 长 1，`short_block_witness`），
而移位**修不了**它（保长，`asymShift_keeps_short`）。所以省掉右推机器靠的是 §1 那条长度不变量，
而不是「随便说说」——接线时只需引用 `entryBlock_ge_5w` 即可把 `rebuild_run_pad` 的 `hge` 消掉。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivShortBlock

open PvsNP.TM
open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS10
open PvsNP.UnivShiftAsym

/-! ## §1 布局入口块：长度恒 `≥ 5w` -/

/-- `layOf6` 拆成「入口块 ++ 其余」（便于把块长单独拿出来算）。 -/
theorem layOf6_decomp (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    layOf6 w d e L R
      = (ent6b w e ++ List.replicate (d - 5 * w) (f6 none))
        ++ (mkA :: (ent6b w e
            ++ (mkA :: ((R.map f6) ++ (mkB :: ((L.map f6) ++ [mkB])))))) := by
  unfold layOf6
  rw [List.append_assoc]

/-- 入口块长度 = `|ent6b| + (d - 5w)`（截断减法）。 -/
theorem entryBlock_len (w d : ℕ) (e : Ent) :
    (ent6b w e ++ List.replicate (d - 5 * w) (f6 none)).length
      = (ent6b w e).length + (d - 5 * w) := by
  rw [List.length_append, List.length_replicate]

/-- **截断减法那只脚**：`d - 5w` 再小也不会让块比 `ent6b` 本身短。 -/
theorem entryBlock_ge_ent6b (w d : ℕ) (e : Ent) :
    (ent6b w e).length
      ≤ (ent6b w e ++ List.replicate (d - 5 * w) (f6 none)).length := by
  rw [entryBlock_len]
  exact Nat.le_add_right _ _

/-- **★ 布局入口块恒 `≥ 5w`**（任意 `d`；`d < 5w` 时截断减法只是不加垫）。 -/
theorem entryBlock_ge_5w (w d : ℕ) (e : Ent) (hif : EntFits w e) (hw : 1 ≤ w) :
    5 * w ≤ (ent6b w e ++ List.replicate (d - 5 * w) (f6 none)).length := by
  rw [entryBlock_len]
  have hE : (ent6b w e).length = 5 * w := PvsNP.UnivStep6Full.ent6b_length w e hif hw
  omega

/-! ## §2 移位保长：`asymShift` / `shiftRightSameFrame` 的落点块与输入块同长 -/

/-- `l ≠ []` 时 `headD :: tailD` 还原成 `l`。 -/
theorem headD_cons_tailD {l : List Sym6} (h : l ≠ []) :
    l.headD z0 :: l.tailD [] = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- 移位落点块 = `bs ++ [z0]`（真还原，不只是同长）。 -/
theorem shift_block_eq (bs : List Sym6) :
    (bs ++ [z0]).headD z0 :: (bs ++ [z0]).tailD [] = bs ++ [z0] :=
  headD_cons_tailD (by simp)

/-- **移位保长**（`asymShift` 与 `shiftRightSameFrame` 共用同一落点形状）。 -/
theorem shift_block_len (_b : Sym6) (bs : List Sym6) :
    (((bs ++ [z0]).headD z0 :: (bs ++ [z0]).tailD [])).length = (_b :: bs).length := by
  rw [shift_block_eq, List.length_append, List.length_singleton, List.length_cons]

/-- **短块移位后仍短**：移位救不了短块（保长）。 -/
theorem asymShift_keeps_short (w : ℕ) (b : Sym6) (bs : List Sym6)
    (hn : (b :: bs).length < 5 * w) :
    (((bs ++ [z0]).headD z0 :: (bs ++ [z0]).tailD [])).length < 5 * w := by
  rw [shift_block_len]
  exact hn

/-- **长块移位后仍长**：`≥ 5w` 沿移位传播（`rebuild_run_pad` 的 `hge` 由此消）。 -/
theorem shift_preserves_ge (w : ℕ) (b : Sym6) (bs : List Sym6)
    (hn : 5 * w ≤ (b :: bs).length) :
    5 * w ≤ (((bs ++ [z0]).headD z0 :: (bs ++ [z0]).tailD [])).length := by
  rw [shift_block_len]
  exact hn

/-! ## §3 §1 + §2 的合成判词：短块不可达 ⇒ 右推机器不需要 -/

/-- **★ 主判词（直接给 `rebuild_run_pad` 用）**：入口块走一次移位后块长仍 `≥ 5w`。
即「移位落点上出现 `< 5w` 的块」在布局派生配置上**不可能** ⇒ 短块分支为空集。 -/
theorem shifted_entry_ge_5w (w d : ℕ) (e : Ent) (hif : EntFits w e) (hw : 1 ≤ w)
    (hd : Sym6) (cells : List Sym6)
    (hblk : (hd :: cells).length
      = (ent6b w e ++ List.replicate (d - 5 * w) (f6 none)).length) :
    5 * w ≤ (((cells ++ [z0]).headD z0 :: (cells ++ [z0]).tailD [])).length := by
  have h0 := entryBlock_ge_5w w d e hif hw
  rw [← hblk] at h0
  exact shift_preserves_ge w hd cells h0

/-- 同一判词的反面读法：移位落点块**绝不**短于 `5w`。 -/
theorem shifted_entry_never_short (w d : ℕ) (e : Ent) (hif : EntFits w e) (hw : 1 ≤ w)
    (hd : Sym6) (cells : List Sym6)
    (hblk : (hd :: cells).length
      = (ent6b w e ++ List.replicate (d - 5 * w) (f6 none)).length) :
    ¬ ((((cells ++ [z0]).headD z0 :: (cells ++ [z0]).tailD [])).length < 5 * w) := by
  have := shifted_entry_ge_5w w d e hif hw hd cells hblk
  omega

/-! ## §4 诚实边界：一般块**可以**短（所以 §1 的不变量是真负载） -/

/-- 反例：`z0 :: []` 长 `1 < 5·1`。一般块可以很短 —— 结论依赖布局，不是命题空真。 -/
theorem short_block_witness : ∃ (b : Sym6) (bs : List Sym6), (b :: bs).length < (5 * 1 : ℕ) :=
  ⟨z0, [], by simp⟩

/-- 也在 `asymShift` 的输入形上具体化：块长 1 的输入移位后块长仍 1。 -/
theorem asymShift_len1_example :
    (((([] : List Sym6) ++ [z0]).headD z0 :: (([] : List Sym6) ++ [z0]).tailD [])).length
      = 1 := by
  rw [shift_block_len z0]
  rfl

end UnivShortBlock
end PvsNP

#print axioms PvsNP.UnivShortBlock.entryBlock_ge_5w
#print axioms PvsNP.UnivShortBlock.shifted_entry_ge_5w
#print axioms PvsNP.UnivShortBlock.shifted_entry_never_short
#print axioms PvsNP.UnivShortBlock.asymShift_keeps_short
#print axioms PvsNP.UnivShortBlock.shift_preserves_ge
#print axioms PvsNP.UnivShortBlock.short_block_witness
