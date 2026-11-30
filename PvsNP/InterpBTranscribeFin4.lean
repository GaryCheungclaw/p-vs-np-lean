import PvsNP.InterpBTranscribeWide
import PvsNP.InterpBTranscribe

/-!
# L223 · `Fin 4` 格类型上的转写机（扫描 / 回扫 / 搬运相）

**不改任何已存在的 `.lean`。** 详见 `NOTES_L223.md`。

L220（`c58f8bd`）判定走方案①：`BlockSim` 的格类型泛化到 `G := Fin 4`（`altCount = 4`），
边界标记改用 `padCfgLR`（格数不变 ⇒ 11 步账不变）。本文件是**转写机那一片**：

| 段 | 内容 |
|---|---|
| §1 | `Γ := Fin 4` 上实例化 `wideTM`（L212 的 `WPh` 分相机），扫描/回扫 `run` 闭式 |
| §2 | `exOne` 在 `Fin 4` 上的 4 格写回（单符号原子步） |
| §3 | **搬运相** `ins3TM`：把任意后缀整体右移 3 格（= 在头前插入 3 个空白），单步语义 + `run` 闭式 |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM
open PvsNP.InterpBTranscribeWide

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-! ## §1 `Fin 4` 上的宽状态转写机

L212 的 `WPh` / `WState` / `wideTM` / `wide_scan_run` / `wide_rewind_run` 已经是 `Γ` 泛型的，
本节只在 `Γ := Fin 4` 上做实例化（L220：`altCount = 4` 时格类型就是 `Fin 4`）。 -/

/-- L220 判定：格类型 `G := Fin 4`。 -/
abbrev F4 := Fin 4

variable {Q : Type} [DecidableEq Q] {base : TM Q F4} {qacc qrej : Q}

/-- `Fin 4` 上的宽状态转写机（L212 `wideTM` 的实例）。 -/
abbrev f4TM (base : TM Q F4) (qacc qrej : Q) : TM (WState Q F4) F4 := wideTM base qacc qrej

/-- 扫描相（实例）：`|R|+1` 步把右带整段扛到左栈、头落空白，状态不变。 -/
theorem f4_scan_run (q : Q) (a0 : F4) (L : List F4) (g : F4) (R : List F4)
    (hw : ∀ x ∈ g :: R, x ≠ base.blank) :
    (f4TM base qacc qrej).run (R.length + 1) ⟨⟨q, a0, WPh.scan⟩, L, g, R⟩
      = ⟨⟨q, a0, WPh.scan⟩, (g :: R).reverse ++ L, base.blank, []⟩ :=
  wide_scan_run (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0) L g R hw

/-- 回扫相（实例）：从 `⟨rw, L, g, r⟩` 走 `|L|+2` 步到位置 0 的空白（转 `exp`）。 -/
theorem f4_rewind_run (q : Q) (a0 : F4) (L : List F4) (g : F4) (r : List F4)
    (hL : ∀ x ∈ L, x ≠ base.blank) (hg : g ≠ base.blank) :
    (f4TM base qacc qrej).run (L.length + 2) ⟨⟨q, a0, WPh.rw⟩, L, g, r⟩
      = ⟨⟨q, a0, WPh.exp⟩, [], base.blank, L.reverse ++ g :: r⟩ :=
  wide_rewind_run (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0) L g r hL hg

/-- 回扫起点（实例）：`⟨rw0, R, blank, []⟩` 走 `|R|+2` 步到 `⟨exp, [], blank, R.reverse ++ [blank]⟩`。 -/
theorem f4_rewind_run₀ (q : Q) (a0 : F4) (R : List F4) (hR : ∀ x ∈ R, x ≠ base.blank) :
    (f4TM base qacc qrej).run (R.length + 2) ⟨⟨q, a0, WPh.rw0⟩, R, base.blank, []⟩
      = ⟨⟨q, a0, WPh.exp⟩, [], base.blank, R.reverse ++ [base.blank]⟩ :=
  wide_rewind_run₀ (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0) R hR

/-- 扫描 + 回扫接起来（实例）：从扫描相头格出发
`(|R|+1) + 1 + (|R|+1+2)` 步走完整段，头回到位置 0 的空白、相位 `exp`。 -/
theorem f4_scan_rewind_run (q : Q) (a0 : F4) (g : F4) (R : List F4)
    (hw : ∀ x ∈ g :: R, x ≠ base.blank) :
    (f4TM base qacc qrej).run ((R.length + 1) + 1 + ((R.length + 1) + 2))
        ⟨⟨q, a0, WPh.scan⟩, [], g, R⟩
      = ⟨⟨q, a0, WPh.exp⟩, [], base.blank, (g :: R) ++ [base.blank]⟩ := by
  rw [show (R.length + 1) + 1 + ((R.length + 1) + 2)
        = (R.length + 1) + (1 + ((R.length + 1) + 2)) from by omega, TM.run_add]
  rw [f4_scan_run (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0) [] g R hw]
  rw [List.append_nil, TM.run_add]
  rw [wide_run_one]
  rw [wide_step_scan_blank (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0)
        (g :: R).reverse []]
  rw [show (R.length + 1) + 2 = (g :: R).reverse.length + 2 from by
    rw [List.length_reverse, List.length_cons]]
  rw [f4_rewind_run₀ (base := base) (qacc := qacc) (qrej := qrej) (q := q) (a0 := a0)
        (g :: R).reverse (by
          intro x hx
          exact hw x (by
            rw [List.mem_reverse] at hx
            exact hx))]
  rw [List.reverse_reverse]

/-! ## §2 `Fin 4` 上的展开原子步（L212 §5 `exOne` 的实例）

`exOne blk ι blank` 读当前格、写 4 格；在 `Fin 4` 上取 `blk : F4 → Blk4`、`ι : Option Bool → F4`
（L220 的存在性由 `exists_injective_fin_four` 保证；本段只需 `ι` 任意）。 -/

/-- 展开原子步（实例）：4 步写 `(blk c).c0 … .c3`。 -/
theorem f4_ex_one_run (blk : F4 → BlockSim.Blk4) (ι : Option Bool → F4) (a0 : F4)
    (L : List F4) (c b1 b2 b3 : F4) (R : List F4) :
    (exOne blk ι a0).run 4 ⟨⟨a0, EPh.rd⟩, L, c, b1 :: b2 :: b3 :: R⟩
      = ⟨⟨c, EPh.done⟩, ι (blk c).c2 :: ι (blk c).c1 :: ι (blk c).c0 :: L,
          ι (blk c).c3, R⟩ :=
  ex_one_run (blk := blk) (ι := ι) (blank := a0) a0 L c b1 b2 b3 R

/-- 展开原子步的纸带效果（实例）：`⟨c, b1, b2, b3⟩` 换成 `(blk c).toList` 的 `ι`-像。 -/
theorem f4_ex_one_allCells (blk : F4 → BlockSim.Blk4) (ι : Option Bool → F4) (a0 : F4)
    (L : List F4) (c b1 b2 b3 : F4) (R : List F4) :
    PvsNP.InterpBTranscribe.allCells
        ((exOne blk ι a0).run 4 ⟨⟨a0, EPh.rd⟩, L, c, b1 :: b2 :: b3 :: R⟩)
      = L.reverse ++ (BlockSim.Blk4.toList (blk c)).map ι ++ R :=
  ex_one_allCells (blk := blk) (ι := ι) (blank := a0) a0 L c b1 b2 b3 R

/-! ## §3 搬运相 `ins3TM`：后缀整体右移 3 格

L212 NOTES §5 的卡点：1→4 展开要**把每个符号右侧的后缀右移 3 格**。本段给出该搬运相，
等价说法是**在头前插入 3 个空白**（后缀随之右移 3 格），用「状态里带 3 格延迟线」实现：

* 状态 = `⟨a, b, c, ph⟩`，`(a, b, c)` 是三格延迟线（`a` 是即将写出的符号）。
* `run` 相位：若 `(a, b, c, g)` 全空白则转 `done`（原地不动）；否则**写出 `a`、右移、
  延迟线左移一格吞掉当前格 `g`**：`(a,b,c) ← (b,c,g)`。
* 空白格用「右带 `[]`」表示（`TM.move` 的约定：越界即空白）。

于是从 `⟨⟨⊥,⊥,⊥,run⟩, L, g, R⟩`（`g :: R` 全非空白）走 `|R|+1+3` 步，
纸带变成 `L.reverse ++ ⊥⊥⊥ ++ (g :: R) ++ [⊥]`：**插入 3 个空白**，后缀 `g :: R` 原序右移 3 格。
步数 `≤ 3·|S| + 3`（`|S| = |R|+1`），且不需回扫（头停在插入段末尾的空白上）。 -/

inductive ShPh
  | run | done
  deriving DecidableEq, Repr

/-- 搬运相状态：`(a, b, c)` 三格延迟线 + 相位。 -/
structure ShSt (Γ : Type) where
  a : Γ
  b : Γ
  c : Γ
  ph : ShPh
  deriving DecidableEq

/-- **搬运相机**：`run` 相位循环「写 `a`、右移、延迟线吞下当前格」，四格全空白时转 `done`。 -/
def ins3TM {Γ : Type} [DecidableEq Γ] (blank : Γ) : TM (ShSt Γ) Γ where
  start := ⟨blank, blank, blank, ShPh.run⟩
  accept := ⟨blank, blank, blank, ShPh.done⟩
  reject := ⟨blank, blank, blank, ShPh.done⟩
  blank := blank
  inp := fun _ => blank
  δ := fun st g =>
    match st.ph with
    | ShPh.run =>
        if st.a = blank ∧ st.b = blank ∧ st.c = blank ∧ g = blank then
          (⟨st.a, st.b, st.c, ShPh.done⟩, g, Dir.stay)
        else (⟨st.b, st.c, g, ShPh.run⟩, st.a, Dir.right)
    | ShPh.done => (st, g, Dir.stay)

section Ins3

variable {Γ : Type} [DecidableEq Γ] {blank : Γ}

/-- 非 `done` 相位不停机。 -/
theorem ins3_not_halted (a b c : Γ) (ph : ShPh) (hph : ph ≠ ShPh.done)
    (L : List Γ) (g : Γ) (R : List Γ) :
    ¬ (ins3TM blank).halted ⟨⟨a, b, c, ph⟩, L, g, R⟩ := by
  rintro (h | h)
  · have h' : ph = ShPh.done := by
      have := congrArg ShSt.ph h; simpa [ins3TM] using this
    exact hph h'
  · have h' : ph = ShPh.done := by
      have := congrArg ShSt.ph h; simpa [ins3TM] using this
    exact hph h'

/-- 单步（当前格非空白）：写 `a`、右移、延迟线吞下 `g`。 -/
theorem ins3_step_cons (a b c : Γ) (L : List Γ) (g g₁ : Γ) (r : List Γ) (hg : g ≠ blank) :
    (ins3TM blank).step ⟨⟨a, b, c, ShPh.run⟩, L, g, g₁ :: r⟩
      = ⟨⟨b, c, g, ShPh.run⟩, a :: L, g₁, r⟩ := by
  have hnh := ins3_not_halted (blank := blank) a b c ShPh.run (by simp) L g (g₁ :: r)
  rw [TM.step, if_neg hnh]
  have hδ : (ins3TM blank).δ ⟨a, b, c, ShPh.run⟩ g
      = (⟨b, c, g, ShPh.run⟩, a, Dir.right) := by
    simp [ins3TM, hg]
  rw [hδ]
  rfl

/-- 单步（当前格非空白、右带已空 ⇒ 右移后头落空白）。 -/
theorem ins3_step_nil (a b c : Γ) (L : List Γ) (g : Γ) (hg : g ≠ blank) :
    (ins3TM blank).step ⟨⟨a, b, c, ShPh.run⟩, L, g, []⟩
      = ⟨⟨b, c, g, ShPh.run⟩, a :: L, blank, []⟩ := by
  have hnh := ins3_not_halted (blank := blank) a b c ShPh.run (by simp) L g []
  rw [TM.step, if_neg hnh]
  have hδ : (ins3TM blank).δ ⟨a, b, c, ShPh.run⟩ g
      = (⟨b, c, g, ShPh.run⟩, a, Dir.right) := by
    simp [ins3TM, hg]
  rw [hδ]
  rfl

/-- 单步（当前格空白、延迟线未全空）：照常写出 `a`、右移。 -/
theorem ins3_step_blank (a b c : Γ) (L : List Γ)
    (hnb : ¬ (a = blank ∧ b = blank ∧ c = blank)) :
    (ins3TM blank).step ⟨⟨a, b, c, ShPh.run⟩, L, blank, []⟩
      = ⟨⟨b, c, blank, ShPh.run⟩, a :: L, blank, []⟩ := by
  have hnh := ins3_not_halted (blank := blank) a b c ShPh.run (by simp) L blank []
  rw [TM.step, if_neg hnh]
  have hδ : (ins3TM blank).δ ⟨a, b, c, ShPh.run⟩ blank
      = (⟨b, c, blank, ShPh.run⟩, a, Dir.right) := by
    simp [ins3TM]
    tauto
  rw [hδ]
  rfl

/-- **收尾三格**：`c ≠ ⊥` 时，从空白格起 3 步把延迟线 `(a, b, c)` 原序写出。 -/
theorem ins3_flush3 (a b c : Γ) (L : List Γ) (hc : c ≠ blank) :
    (ins3TM blank).run 3 ⟨⟨a, b, c, ShPh.run⟩, L, blank, []⟩
      = ⟨⟨blank, blank, blank, ShPh.run⟩, c :: b :: a :: L, blank, []⟩ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run]
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
  rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
  rw [ins3_step_blank a b c L (by rintro ⟨-, -, h⟩; exact hc h)]
  rw [ins3_step_blank b c blank (a :: L) (by rintro ⟨-, h, -⟩; exact hc h)]
  rw [ins3_step_blank c blank blank (b :: a :: L) (by rintro ⟨h, -, -⟩; exact hc h)]
  rfl

/-- **搬运相 `run` 闭式**：`|R|+1+3` 步把 `(a,b,c)` 与右带 `g :: R` 整体写出并右移 3 格，
头停在插入段之后的空白上，延迟线清空。 -/
theorem ins3_run (a b c : Γ) (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hR : ∀ x ∈ R, x ≠ blank) :
    (ins3TM blank).run (R.length + 1 + 3) ⟨⟨a, b, c, ShPh.run⟩, L, g, R⟩
      = ⟨⟨blank, blank, blank, ShPh.run⟩,
          ([a, b, c] ++ (g :: R)).reverse ++ L, blank, []⟩ := by
  induction R generalizing a b c L g with
  | nil =>
      rw [show ([] : List Γ).length + 1 + 3 = 3 + 1 from rfl, TM.run]
      rw [ins3_step_nil a b c L g hg]
      rw [ins3_flush3 b c g (a :: L) hg]
      simp
  | cons g₁ R' ih =>
      rw [show (g₁ :: R').length + 1 + 3 = (R'.length + 1 + 3) + 1 from rfl, TM.run]
      rw [ins3_step_cons a b c L g g₁ R' hg]
      rw [ih (a := b) (b := c) (c := g) (L := a :: L) (g := g₁)
            (hR g₁ (by simp)) (fun x hx => hR x (List.mem_cons_of_mem g₁ hx))]
      simp [List.reverse_cons, List.append_assoc]

/-- **纸带效果**：延迟线 `(a,b,c)` 与后缀 `g :: R` 原序写出（即插到原位），头落其后空白。 -/
theorem ins3_allCells (a b c : Γ) (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hR : ∀ x ∈ R, x ≠ blank) :
    PvsNP.InterpBTranscribe.allCells
        ((ins3TM blank).run (R.length + 1 + 3) ⟨⟨a, b, c, ShPh.run⟩, L, g, R⟩)
      = L.reverse ++ [a, b, c] ++ (g :: R) ++ [blank] := by
  rw [ins3_run (blank := blank) a b c L g R hg hR]
  simp [PvsNP.InterpBTranscribe.allCells]

/-- **搬运相的语义**（`a = b = c = ⊥` ⇒ 插入 3 个空白）：后缀 `g :: R` 原序右移 3 格。 -/
theorem ins3_allCells₀ (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hR : ∀ x ∈ R, x ≠ blank) :
    PvsNP.InterpBTranscribe.allCells
        ((ins3TM blank).run (R.length + 1 + 3) ⟨⟨blank, blank, blank, ShPh.run⟩, L, g, R⟩)
      = L.reverse ++ [blank, blank, blank] ++ (g :: R) ++ [blank] :=
  ins3_allCells (blank := blank) blank blank blank L g R hg hR

/-- **步数账**：`|R|+1+3 ≤ 3·(|R|+1) + 3`（每条符号摊销 3 步以内）。 -/
theorem ins3_cost (R : List Γ) : R.length + 1 + 3 ≤ 3 * (R.length + 1) + 3 := by
  omega

end Ins3

#print axioms PvsNP.InterpBTranscribeFin4.ins3_run
#print axioms PvsNP.InterpBTranscribeFin4.ins3_allCells₀
#print axioms PvsNP.InterpBTranscribeFin4.f4_ex_one_allCells
#print axioms PvsNP.InterpBTranscribeFin4.f4_scan_rewind_run

end InterpBTranscribeFin4
end PvsNP
