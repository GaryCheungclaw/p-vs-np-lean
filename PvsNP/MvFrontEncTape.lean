import PvsNP.InterpBTranscribeFin4Step
import PvsNP.MvFrontEnc

/-!
# L237 · 编码器的写带机本体（第 1 段）：单符号 4 格展开机

**只新增本文件，不改任何已存在 `.lean`。** 详见 `NOTES_L237.md`。

L226（`52b4e7d`）已给出**「读一格、写四格、后缀右移 3 格」的合并机** `exStepTM`
（`ex` 相位 4 步写 + 1 步切换 + `ins` 相位 `|R|+1+3` 步插入）。L233（`298d1d6`）把编码器
的**目标带**钉死成 `encIn`（`bz∘padCfg∘cInF` 的精确三元组，`encLeft4`/`encList4` 形态），
并如实说明「写带机本体仍未做」。

本卡把 `exStepTM` **真正落到编码器的字母表上**（`Option Bool`、空白 `none`），并给出：

1. `quad`：单符号 → 4 格块（`o ↦ ⟨o,o,o,o⟩`），`expandOneTM`：具体的单符号展开机；
2. `expandOne_run`：**精确 `run` 等式**，出口左带 = `(g::R).reverse ++ ⊥⊥⊥ ++ encLeft4 quad [c] ++ L`
   ——**正是 `bz`/`encIn` 的左带形态**（`encLeft4`、块内倒序、nearest-first）；
3. `expandOne_allCells`：整带 = `L.reverse ++ [c,c,c,c] ++ ⊥⊥⊥ ++ (g::R) ++ [⊥]`（与 `encIn_right` 同形）；
4. `expandOne_cost`：`|R|+9 ≤ transcribeCost |R|`，`transcribeCost n = 9·(n+1)`（每符号摊销）；
5. `expandOne_blank`：`expandOneTM.blank = none`（`Station.blank_none` 字段所需）；
6. `not_halted_state` + `expandOne_start_notHalted`：停机安全性的基础件（`Station.safe` 的第一半）。

**诚实口径（见 NOTES §3）**：`exStepTM` **不能直接链成 L 符号的机**——它的出口把头停在
**最右空白**、且 3 空白间隙落在未处理后缀**左侧**，故「下一符号紧跟 3 空白」的前置条件永不成立
（单趟左→右不可行）。真正的 L 符号机须走「左带当栈 + 反向搬回」两趟（L233 §3.1）。本卡把
**每符号的真实单步**机检钉死，剩下的只是两趟胶水。
-/

namespace PvsNP
namespace MvFrontEncTape

open PvsNP.TM
open PvsNP.BlockSim (Blk4 encList4 encLeft4)
open PvsNP.InterpBTranscribeWide (ESt EPh)
open PvsNP.InterpBTranscribeFin4 (exStepTM ESSt ShSt ShPh StPh
  exStep_run exStep_allCells exStep_not_halted)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-! ## 1. 单符号展开机（字母表 `Option Bool`、空白 `none`） -/

/-- 单符号 → 4 格块：`o ↦ ⟨o,o,o,o⟩`（把一格摊成 4 格；用于 `bz`/`encLeft4` 的块形态）。 -/
def quad (o : Option Bool) : Blk4 := ⟨o, o, o, o⟩

/-- **单符号展开机**：`exStepTM` 落在编码器字母表上（`blank = none`、`ι = id`、`blk = quad`）。 -/
def expandOneTM : TM (ESSt (Option Bool)) (Option Bool) :=
  exStepTM quad id none

/-- `Station.blank_none` 所需：本机空白是 `none`。 -/
theorem expandOne_blank : expandOneTM.blank = none := rfl

/-- 本机停机态（accept/reject）的相位都是 `StPh.done`。 -/
theorem expandOne_accept_ph :
    expandOneTM.accept = ⟨⟨none, EPh.done⟩, ⟨none, none, none, ShPh.done⟩, StPh.done⟩ := rfl

/-! ## 2. 单符号精确 `run` 等式（出口即 `encLeft4` 形态） -/

/-- **单符号展开的精确 `run` 等式**：`4 + 1 + (|R|+1+3)` 步后，
左带 = `(g::R).reverse ++ ⊥⊥⊥ ++ encLeft4 quad [c] ++ L`，头落在最右空白、右带空。

注意左带里 `encLeft4 quad [c] = [c,c,c,c]`（块内倒序、nearest-first），与 `bz`/`encIn_left`
的形态一致。`g::R` 是未处理后缀，被整体右移 3 格。 -/
theorem expandOne_run (a0 : Option Bool) (L : List (Option Bool)) (c : Option Bool)
    (g : Option Bool) (R : List (Option Bool)) (hg : g ≠ none)
    (hR : ∀ x ∈ R, x ≠ none) :
    expandOneTM.run (4 + 1 + (R.length + 1 + 3))
        ⟨⟨⟨a0, EPh.rd⟩, ⟨none, none, none, ShPh.run⟩, StPh.ex⟩, L, c,
          none :: none :: none :: (g :: R)⟩
      = ⟨⟨⟨c, EPh.done⟩, ⟨none, none, none, ShPh.run⟩, StPh.ins⟩,
          (g :: R).reverse ++ [none, none, none] ++ encLeft4 quad [c] ++ L, none, []⟩ := by
  have h := exStep_run (blk := quad) (ι := id) (blank := none)
    a0 L c none none none g R hg hR
  simpa [expandOneTM, quad, encLeft4, List.reverse_append, List.append_assoc] using h

/-- **整带闭式**：`L.reverse ++ [c,c,c,c] ++ ⊥⊥⊥ ++ (g::R) ++ [⊥]`（与 `encIn_right` 同形）。 -/
theorem expandOne_allCells (a0 : Option Bool) (L : List (Option Bool)) (c : Option Bool)
    (g : Option Bool) (R : List (Option Bool)) (hg : g ≠ none)
    (hR : ∀ x ∈ R, x ≠ none) :
    PvsNP.InterpBTranscribe.allCells
        (expandOneTM.run (4 + 1 + (R.length + 1 + 3))
          ⟨⟨⟨a0, EPh.rd⟩, ⟨none, none, none, ShPh.run⟩, StPh.ex⟩, L, c,
            none :: none :: none :: (g :: R)⟩)
      = L.reverse ++ (Blk4.toList (quad c)) ++ [none, none, none] ++ (g :: R) ++ [none] := by
  have h := exStep_allCells (blk := quad) (ι := id) (blank := none)
    a0 L c none none none g R hg hR
  simpa [expandOneTM, quad, encLeft4, List.map_id, List.append_assoc] using h

/-! ## 3. 步数账：每符号摊销 `9·(|R|+1)` -/

/-- 展开机的步数界（每符号 `|R|+9`，`R` 为未处理后缀）：`transcribeCost n = 9·(n+1)`。 -/
def transcribeCost (n : ℕ) : ℕ := 9 * (n + 1)

/-- **单符号步数落在 `transcribeCost` 内**：`4+1+(|R|+1+3) = |R|+9 ≤ 9·(|R|+1)`。 -/
theorem expandOne_cost (R : List (Option Bool)) :
    4 + 1 + (R.length + 1 + 3) ≤ transcribeCost R.length := by
  unfold transcribeCost; omega

/-- `transcribeCost` 的多项式界（`C = 9`、指数 1）：直接留给 `EncFamily.cost_poly` 用。 -/
theorem transcribeCost_poly (n : ℕ) : transcribeCost n ≤ 9 * (n + 1) ^ 1 := by
  unfold transcribeCost; simp

/-! ## 4. 停机安全性的基础件（`Station.safe` 的下半） -/

/-- 未停机 ⇒ 状态既非 `accept` 也非 `reject`（`halted` 的定义展开）。 -/
theorem not_halted_state {Q Γ : Type} {M : TM Q Γ} {c : Cfg Q Γ}
    (h : ¬ M.halted c) : c.state ≠ M.accept ∧ c.state ≠ M.reject := by
  constructor
  · intro he; exact h (Or.inl he)
  · intro he; exact h (Or.inr he)

/-- 展开机在 `ex` 相位（非停机相位）任一状态都**未停机**。 -/
theorem expandOne_ex_notHalted (a0 c : Option Bool) (e : ESt (Option Bool))
    (s : ShSt (Option Bool)) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) (hph : StPh.ex ≠ StPh.done) :
    ¬ expandOneTM.halted ⟨⟨e, s, StPh.ex⟩, L, g, R⟩ :=
  exStep_not_halted (blk := quad) (ι := id) (blank := none) e s StPh.ex hph L g R

/-- **入口未停机**（`Station.safe` 在 `j = 0` 的那一步）。 -/
theorem expandOne_start_notHalted (a0 : Option Bool) (L : List (Option Bool))
    (c : Option Bool) (R : List (Option Bool)) :
    ¬ expandOneTM.halted
        ⟨⟨⟨a0, EPh.rd⟩, ⟨none, none, none, ShPh.run⟩, StPh.ex⟩, L, c, R⟩ :=
  expandOne_ex_notHalted a0 c ⟨a0, EPh.rd⟩ ⟨none, none, none, ShPh.run⟩ L c R (by decide)

/-! ## 5. 桥到 `encIn`：出口左带就是 `bz` 的左带 -/

/-- `expandOneTM` 出口的左带即 `bz quad` 对「单个块 + 后缀」的左带形态
（`encLeft4` 一致）——这一步是把单符号机接上 `encIn`（L233 §1.5）的接口点。 -/
theorem expandOne_run_left_shape (a0 : Option Bool) (L : List (Option Bool))
    (c g : Option Bool) (R : List (Option Bool)) (hg : g ≠ none)
    (hR : ∀ x ∈ R, x ≠ none) :
    (expandOneTM.run (4 + 1 + (R.length + 1 + 3))
        ⟨⟨⟨a0, EPh.rd⟩, ⟨none, none, none, ShPh.run⟩, StPh.ex⟩, L, c,
          none :: none :: none :: (g :: R)⟩).left
      = (g :: R).reverse ++ [none, none, none] ++ encLeft4 quad [c] ++ L := by
  rw [expandOne_run a0 L c g R hg hR]

end MvFrontEncTape
end PvsNP

#print axioms PvsNP.MvFrontEncTape.expandOne_run
#print axioms PvsNP.MvFrontEncTape.expandOne_allCells
#print axioms PvsNP.MvFrontEncTape.expandOne_cost
#print axioms PvsNP.MvFrontEncTape.expandOne_start_notHalted
