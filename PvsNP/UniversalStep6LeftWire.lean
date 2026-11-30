/-
# L142 · `step6` 左支接线：复用右支 `wire` 范式（同框块左移 `asymShift`）

新文件，**不改任何已存在 `.lean`**。零 sorry / 零假定理。

## 本轮做了什么

`step6` 的 `dir = left` 支与右支（L135，`dir = right`，用 `shiftRightSameFrame` 同框块右移）
**镜像**：它要的是**同框块左移**的移位段。

按 L112 §3 / L135 §4 的结论：

* `asymShift`（L97） = 同框块**左移**（`mkA` 左锚 / `mkB` 右锚）——**正是左支要的那台**；
* `asymShiftR` = `asymShift` 的真镜像（物理框翻面，`mkB` 左 / `mkA` 右），**不是同框左移**，排除；
* `shiftRightSameFrame`（L113） = 同框块右移，已被右支占用。

所以左支复用右支的 `wire` 范式，只把移位机换成 `asymShift`：

* `wire M w := (M.seq (symRecode w)).seq wAnchor`（`PvsNP.UniversalStep6RightWire`）
* `lw6 w := wire asymShift w`

`wire_run`（L135）对**任意** `TM (Fin 10) Sym6`（只要 `blank = z0`）成立，
`asymShift.blank = z0`（`rfl`）⇒ **接线一行不改**（正如 L135 §4 预告）。
本文件只换落点引理：把 `shiftRightSameFrame_run` 换成 `asymShift_run`。

## 交付

* `asymShift_blank` / `asymShift_accept`：左移段空白 `= z0`、接受态 `= ⟨8⟩`。
* `lw6`：左支复合机 `(Fin 10 ⊕ (ℕ×ℕ)) ⊕ Fin 2`，语法顺序「左移 → 重编码 → 回锚」。
* `lw6_shift_landing`：左移段精确落点（`2|bs|+4` 步、接受态 `⟨8⟩`、同框块左移）。
* **`lw6_run`（主定理）**：左移精确落点 + 重编码 `m` + 回锚 1 + 交接 2，
  落点 = 接受态 `Sum.inr 1` + 头格换 `mkA` + 重编码后 `left/right` 原样。
* `lw6_steps`：`(2L+4)+1+m+1+1 = 2L+m+7`。
* L137 那个「位置对、内容错」的洞在左支的形态（§5，机检 `bs = []` 实例）。

## 缺口（与右支同性质、但**更轻**：不用走位）

左移落点的头**已经在块首格**（`(bs ++ [z0]).headD z0`）——**不像右支那样还差一段走位**。
但块内容仍是**左移后的块** `bs ++ [z0]`，不是重编码入口块 `ent6b w e`：

* `bs = []` 时落点 = `mkA | z0 | mkB …`，头格 = `z0 ≠ phi true`（`lw6_landing_nil_shape` + `z0_ne_phi_true`）
  ⇒ 落点**永不等于**重编码入口（入口头格是 `phi true`）；
* `bs ≠ []` 时头格 = `bs[0]`，右尾 = `(bs ++ [z0]).tailD [] ++ mkB :: rest`——仍是移位后的块，
  一般 ≠ 入口块 `ent6b w e`（内容差，不是位置差）。

结论：左支缺的**不是走位**（位置已对），是**内容重建**一段（把 `bs ++ [z0] ↦ ent6b w e`）。
本文件把它写成 `hrec` 的起点形状**显式接收**，不自造重建段、也不假称它成立。
-/

import PvsNP.UniversalStep6RightWire
import PvsNP.UniversalShiftAsym

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivStep6LeftWire

open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivShiftAsym
open PvsNP.UnivSymRecode
open PvsNP.UnivStep6RightWire
open PvsNP.TM

/-! ## §1 左移段（`asymShift`）的空白 / 接受态 -/

/-- 左移段的空白 = `z0`（`asymShift.blank := z0`，定义即 `rfl`）。 -/
theorem asymShift_blank : (asymShift).blank = z0 := rfl

/-- 左移段的接受态 = `⟨8⟩`。 -/
theorem asymShift_accept : (asymShift).accept = ⟨8, by omega⟩ := rfl

/-! ## §2 左支复合机 -/

/-- **`step6` 左支的复合机**：移位段取 `asymShift`（同框块左移），重编码/回锚同右支。 -/
def lw6 (w : ℕ) : TM ((Fin 10 ⊕ (ℕ × ℕ)) ⊕ Fin 2) Sym6 :=
  wire asymShift w

/-! ## §3 左移段精确落点（复用 `asymShift_run`） -/

/-- 左移段的**精确** `k` 步落点：`2|bs|+4` 步、接受态 `⟨8⟩`、同框块左移，
头落在移位后块首格 `(bs ++ [z0]).headD z0`。 -/
theorem lw6_shift_landing (b : Sym6) (bs rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA) :
    (asymShift).run (2 * bs.length + 4)
        ⟨⟨0, by omega⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩
      = ⟨⟨8, by omega⟩, mkA :: p0,
          (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩ :=
  asymShift_run b bs rest p0 hbB hbA hbsB hbsA

/-! ## §4 `step6` 左支主定理：左移精确落点 + 重编码 + 回锚 -/

/-- **★ 左支接线主定理**。移位段按 `asymShift` 的**精确**落点算（`2|bs|+4` 步、接受态），
此后重编码跑 `m` 步（起点形状显式接收）、回锚 1 步。
总步数 `(2|bs|+4)+1+m+1+1`，落点 = **接受态 + `mkA` 补回头格 + 重编码后的 `left/right` 原样**。 -/
theorem lw6_run (w : ℕ) (b : Sym6) (bs rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA)
    (hbsB : ∀ x ∈ bs, x ≠ mkB) (hbsA : ∀ x ∈ bs, x ≠ mkA)
    (hnh1 : ∀ j, j < 2 * bs.length + 4 → ¬ (asymShift).halted
      ((asymShift).run j ⟨⟨0, by omega⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩))
    {m : ℕ} {c2 : Cfg (ℕ × ℕ) Sym6}
    (hrec : (symRecode w).run m ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩ = c2)
    (hnh2 : ∀ i, i < m → ¬ (symRecode w).halted ((symRecode w).run i
      ⟨(symRecode w).start,
        mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩))
    (hacc2 : c2.state = (symRecode w).accept) :
    (lw6 w).run ((2 * bs.length + 4) + 1 + m + 1 + 1)
        ⟨Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)),
          mkA :: p0, b, bs ++ (mkB :: rest)⟩
      = ⟨Sum.inr (1 : Fin 2), c2.left, mkA, c2.right⟩ :=
  wire_run asymShift w asymShift_blank
    (lw6_shift_landing b bs rest p0 hbB hbA hbsB hbsA) hnh1
    (by rw [asymShift_accept]) hrec hnh2 hacc2

/-- **步数账**：`(2L+4) + 1 + m + 1 + 1 = 2L + m + 7`（与右支同）。 -/
theorem lw6_steps (L m : ℕ) : (2 * L + 4) + 1 + m + 1 + 1 = 2 * L + m + 7 := by omega

/-! ## §5 L137 那个洞在左支的形态：位置对、内容错（更轻——不用走位） -/

/-- `bs = []` 时左移落点：`mkA | z0 | mkB :: rest`（单格块 `[b]` 左移后只剩垫格 `z0`）。 -/
theorem lw6_landing_nil_shape (b : Sym6) (rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA) :
    (asymShift).run 4 ⟨⟨0, by omega⟩, mkA :: p0, b, ([] : List Sym6) ++ (mkB :: rest)⟩
      = ⟨⟨8, by omega⟩, mkA :: p0, z0, mkB :: rest⟩ := by
  have h := lw6_shift_landing b [] rest p0 hbB hbA (by simp) (by simp)
  simpa using h

/-- `z0 ≠ phi true`（`z0 = ⟨0⟩`，`phi true = ⟨2⟩`；重编码入口头格是 `phi true`）。 -/
theorem z0_ne_phi_true : (z0 : Sym6) ≠ phi true := by decide

/-- **左支的洞（机检实例）**：`bs = []` 时左移落点的**头格 `z0` ≠ 重编码入口头格 `phi true`**
⇒ 落点**永不等于**重编码入口（尽管头已经在块首格，位置已对）。 -/
theorem lw6_landing_head_ne_entry_nil (b : Sym6) (rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA) :
    ((asymShift).run 4 ⟨⟨0, by omega⟩, mkA :: p0, b, ([] : List Sym6) ++ (mkB :: rest)⟩).head
      ≠ phi true := by
  rw [lw6_landing_nil_shape b rest p0 hbB hbA]
  exact z0_ne_phi_true

end UnivStep6LeftWire
end PvsNP

#print axioms PvsNP.UnivStep6LeftWire.asymShift_blank
#print axioms PvsNP.UnivStep6LeftWire.lw6_shift_landing
#print axioms PvsNP.UnivStep6LeftWire.lw6_run
#print axioms PvsNP.UnivStep6LeftWire.lw6_steps
#print axioms PvsNP.UnivStep6LeftWire.lw6_landing_head_ne_entry_nil
