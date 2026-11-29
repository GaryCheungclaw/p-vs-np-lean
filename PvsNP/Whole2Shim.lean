/-
# E15 · 布局垫片：把 `2W` 的 `-1` 补成 `0`

E14 结论：`hdrRight` 头段长 `W-1`，所以 `drop (2W)` 落在**第二格的 tail 头部**（`-1 (mod W)`），
`hrest` 于是要求数据侧 `z` = 桥侧 `o` —— 必假（`hrest_false_q0`）。

本文件按「加一格垫片」的路线修布局：

```
padHead W v h    := (if h then (encHeadW W v).tail else (encCellW W v).tail) ++ [o]   -- 长 W
hdrRightP W v h t := padHead W v h ++ encCellsW W t                                    -- 长 W + W|t|
```

即：head 格之后补一个符号 `o`（物理上就是多一格垫片）。于是

* `relayR` 的 `2W+1` 窗口正好 = `padHead`（W）+ 第一数据格（W）+ 第二格首符（`o`，本来也是 `o`）
  —— 窗口与格子边界**对齐**（`pad_align`、`hdrRightP_drop_twoW`）；
* `drop (2W) (hdrRightP …) = encCellsW W (q :: t2)`，是**整格**，头符号 `o`（`hdrRightP_drop_headD`）；
* `hrest` 不再是「`z` vs `o`」的死条件，而退化成**纯格子表等式**
  （`hrest_padded_iff`）：数据侧格子表 = 桥入口格子表 `A ++ [a] ++ 尾`。
  这是数据（`A`/`a`/`J`/`y`/`R6s` 来自输入）的条件，不再是布局矛盾。

判据：零 sorry、零 admit；公理只 `propext` / `Quot.sound` / `Classical.choice`。
没改任何已存在的 `.lean`。
-/
import PvsNP.Whole2Align

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 20000
set_option linter.unusedVariables false

namespace PvsNP
namespace Whole2

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.BridgeFull (encCellW_tail_cons encHeadW_tail_cons brInRight tSeg)
open PvsNP.SixWrite (reemitStr reemitStr_length)

/-! ## 1. 垫片布局 -/

/-- 垫片：head 格 tail（长 `W-1`）+ 一个补位符号 `o` ⇒ 长 `W`。 -/
def padHead (W v : ℕ) (h : Bool) : List ΓL :=
  (if h then (encHeadW W v).tail else (encCellW W v).tail) ++ [o]

/-- 垫片后的 `readHdr` 出口右文：整格开头。 -/
def hdrRightP (W v : ℕ) (h : Bool) (t : List (ℕ × Bool)) : List ΓL :=
  padHead W v h ++ encCellsW W t

theorem padHead_length (W v : ℕ) (h : Bool) (hv : v + 2 ≤ W) :
    (padHead W v h).length = W := by
  have hH : (if h then (encHeadW W v).tail else (encCellW W v).tail).length = W - 1 :=
    hdrLeft_tail_length W v h hv
  simp only [padHead, List.length_append, List.length_singleton, hH]
  omega

/-- **对齐算术**：垫片 `W` + 一个数据格 `W` = `2W`，`relayR` 再写的那一格正好是
下一格的首符（`o`，本来就该是 `o`）。即 `padHead.length + W + 1 = 2W + 1`。 -/
theorem pad_align (W v : ℕ) (h : Bool) (hv : v + 2 ≤ W) :
    (padHead W v h).length + W + 1 = 2 * W + 1 := by
  rw [padHead_length W v h hv]; omega

theorem hdrRightP_length (W v : ℕ) (h : Bool) (t : List (ℕ × Bool)) (hv : v + 2 ≤ W)
    (htW : ∀ p ∈ t, p.1 + 2 ≤ W) :
    (hdrRightP W v h t).length = W + W * t.length := by
  simp only [hdrRightP, List.length_append, padHead_length W v h hv,
    encCellsW_length W t htW]

/-! ## 2. `2W` 落到整格边界 -/

/-- **`2W` 对齐（垫片版）**：`drop (2W)` = 从第二格起**整格**表 `encCellsW W (q :: t2)`。 -/
theorem hdrRightP_drop_twoW (W v : ℕ) (h : Bool) (p q : ℕ × Bool) (t2 : List (ℕ × Bool))
    (hv : v + 2 ≤ W) (hp : p.1 + 2 ≤ W) (hW : 2 ≤ W) :
    (hdrRightP W v h (p :: q :: t2)).drop (2 * W) = encCellsW W (q :: t2) := by
  have hP : (padHead W v h).length = W := padHead_length W v h hv
  have hc : (if p.2 then encHeadW W p.1 else encCellW W p.1).length = W :=
    cellW_len W p.1 p.2 hp
  have hdec : hdrRightP W v h (p :: q :: t2)
      = padHead W v h ++ ((if p.2 then encHeadW W p.1 else encCellW W p.1)
          ++ ((if q.2 then encHeadW W q.1 else encCellW W q.1) ++ encCellsW W t2)) := by
    simp only [hdrRightP, encCellsW_two W p q t2]
  rw [hdec, List.drop_append,
    List.drop_eq_nil_of_le (show (padHead W v h).length ≤ 2 * W by omega), List.nil_append,
    show 2 * W - (padHead W v h).length = W from by omega,
    List.drop_append,
    show W - (if p.2 then encHeadW W p.1 else encCellW W p.1).length = 0 from by rw [hc]; omega,
    List.drop_eq_nil_of_le (by omega), List.nil_append]
  obtain ⟨qv, qb⟩ := q
  cases qb <;> rfl

/-- `2W` 之后数据侧头符号恒为 `o`（垫片版**不再有** `z` 的障碍）。 -/
theorem hdrRightP_drop_headD (W v : ℕ) (h : Bool) (p q : ℕ × Bool) (t2 : List (ℕ × Bool))
    (hv : v + 2 ≤ W) (hp : p.1 + 2 ≤ W) (hW : 2 ≤ W) :
    ((hdrRightP W v h (p :: q :: t2)).drop (2 * W)).headD s = o := by
  rw [hdrRightP_drop_twoW W v h p q t2 hv hp hW]
  obtain ⟨qv, qb⟩ := q
  cases qb <;> rfl

/-- **`hsplit`（垫片版）**：切点 `2W` 落在整格边界，`b = o`、`b::R = encCellsW W (q::t2)`。 -/
theorem hdrRightP_split_twoW (W v : ℕ) (h : Bool) (p q : ℕ × Bool) (t2 : List (ℕ × Bool))
    (hv : v + 2 ≤ W) (hp : p.1 + 2 ≤ W) (hW : 2 ≤ W) :
    ∃ (Lg : List ΓL) (R : List ΓL),
      hdrRightP W v h (p :: q :: t2) = Lg ++ o :: R ∧ Lg.length = 2 * W ∧
      o :: R = encCellsW W (q :: t2) := by
  refine ⟨padHead W v h ++ (if p.2 then encHeadW W p.1 else encCellW W p.1),
    (if q.2 then (encHeadW W q.1).tail else (encCellW W q.1).tail) ++ encCellsW W t2, ?_, ?_, ?_⟩
  · rw [hdrRightP, encCellsW_two W p q t2, cellW_cons W q.1 q.2, List.cons_append,
      ← List.append_assoc]
  · rw [List.length_append, padHead_length W v h hv, cellW_len W p.1 p.2 hp]; omega
  · obtain ⟨qv, qb⟩ := q
    cases qb <;> rfl

/-! ## 3. `hrest` 在垫片口径下 = 纯格子表等式（**不是**死条件） -/

/-- **`hrest`（垫片版）的等价形式**：`reemitStr` 两侧可直接约掉，剩下的只是
「数据格子表 = 桥入口格子表」。跟 E14 的 `z` vs `o` 无关。 -/
theorem hrest_padded_iff (W mb kb a : ℕ) (A : List (ℕ × Bool)) (J : List ΓL) (y : ΓL)
    (R6s : List ΓL) (qc : ℕ × Bool) (t2 : List (ℕ × Bool)) :
    reemitStr W mb ++ encCellsW W (qc :: t2) = brInRight W mb kb a A J y R6s
      ↔ encCellsW W (qc :: t2)
          = encCellsW W A ++ (encCellW W a ++ (encHeadW W kb ++
              (tSeg kb ++ (J ++ (y :: R6s))))) := by
  rw [brInRight_eq]
  constructor
  · intro hcon
    exact List.append_cancel_left hcon
  · intro hcon
    rw [hcon]

/-- **`hrest` 可证版**：只要头前的格子表就是桥入口那一串（数据条件），`hrest` 是 `rfl` 级。 -/
theorem hrest_padded_of_cells (W mb kb a : ℕ) (A : List (ℕ × Bool)) (J : List ΓL)
    (y : ΓL) (R6s : List ΓL) :
    reemitStr W mb ++ (encCellsW W A ++ (encCellW W a ++ (encHeadW W kb ++
        (tSeg kb ++ (J ++ (y :: R6s)))))) = brInRight W mb kb a A J y R6s :=
  (brInRight_eq W mb kb a A J y R6s).symm

/-! ## 4. `W = 4` 对账（`decide`） -/

/-- 垫片后：`o z w o | o o o z | o z w w`（12 个符号）。 -/
example : hdrRightP 4 1 false [(2, false), (0, false)]
    = [o, z, w, o, o, o, o, z, o, z, w, w] := by
  decide

/-- `drop 8` = **整格** `o z w w`（头是 `o`，E14 的 `z` 不见了）。 -/
example : (hdrRightP 4 1 false [(2, false), (0, false)]).drop 8 = [o, z, w, w] := by
  decide

/-- 跟 `hdrRightP_drop_twoW` 一致：`drop 8 = encCellsW 4 [(0,false)]`。 -/
example : (hdrRightP 4 1 false [(2, false), (0, false)]).drop 8
    = encCellsW 4 [(0, false)] := by
  decide

/-- E14 的死条件在垫片下**不再是矛盾**：数据侧头 = 桥侧头 = `o`。 -/
example : ((hdrRightP 4 1 false [(2, false), (0, false)]).drop 8).headD s = o := by
  decide

end Whole2
end PvsNP
