import PvsNP.InterpBTranscribeFin4Multi

/-!
# L252 · 第 k 轮「回位」不需要 8k 右走：**最近地标锚定**（`sc_run` 的尾段泛化）

**不改任何已存在 `.lean`。** 只泛化 `sc_run`：地标左侧留一段**不透明旧区** `B`，
回扫机遇到**最近的** `mark` 就停（`sc_step_go_mark`），不会走到最左那个 `▷`。

入口形状：`⟨fix, pre ++ (mark :: B), blank, R⟩`（`pre` 全非地标，`B` 任意）；
出口形状：`⟨done, B, mark, pre.reverse ++ (sep :: R)⟩`（`B` 原样不动）。
步数见 `sc_run_gen` / `sc_run_lastmark` 陈述。

另证 `sum8_closed`：`k = 0..L-1` 的 `8k` 之和的闭式（本方案**省掉**的那部分）。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-! ## §1 左扫带不透明尾段：`sc_go_run` 的泛化 -/

variable {Γ : Type} [DecidableEq Γ] {blank mark pad sep : Γ}

/-- `go` 相位左扫：`pre` 全非地标，其左紧随 `mark`，再左是任意 `B`。
走完 `pre` 后停在 `mark` 上（停机），`B` 原样留在左带。 -/
theorem sc_go_run_gen (pre B : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark) :
    (scTM blank mark sep).run (pre.length + 2) ⟨⟨ScPh.go⟩, pre ++ (mark :: B), g, R⟩
      = ⟨⟨ScPh.done⟩, B, mark, pre.reverse ++ (g :: R)⟩ := by
  induction pre generalizing g R with
  | nil =>
      show (scTM blank mark sep).step
          ((scTM blank mark sep).step ⟨⟨ScPh.go⟩, mark :: B, g, R⟩)
        = ⟨⟨ScPh.done⟩, B, mark, g :: R⟩
      rw [sc_step_go_left (blank := blank) (mark := mark) (sep := sep) B mark g R hg]
      rw [sc_step_go_mark]
  | cons b l ih =>
      rw [show (b :: l).length + 2 = (l.length + 2) + 1 from by
            rw [List.length_cons]]
      rw [TM.run]
      rw [show (b :: l) ++ (mark :: B) = b :: (l ++ (mark :: B)) from rfl]
      rw [sc_step_go_left (blank := blank) (mark := mark) (sep := sep)
            (l ++ (mark :: B)) b g R hg]
      rw [ih (g := b) (R := g :: R)
            (hpre b (by simp)) (fun x hx => hpre x (List.mem_cons_of_mem b hx))]
      simp [List.reverse_cons, List.append_assoc]

/-- **回扫 `run` 闭式（带不透明尾段）**：`fix` 一步（头格空白 ⇒ `sep`），
再左扫 `pre` 停在最近的地标上。`pre` 只要求全非地标（**不要求全非空白**）。 -/
theorem sc_run_gen (pre B : List Γ) (R : List Γ)
    (hsm : sep ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark) :
    (scTM blank mark sep).run (pre.length + 3)
        ⟨⟨ScPh.fix⟩, pre ++ (mark :: B), blank, R⟩
      = ⟨⟨ScPh.done⟩, B, mark, pre.reverse ++ (sep :: R)⟩ := by
  rw [show pre.length + 3 = 1 + (pre.length + 2) from by omega]
  rw [TM.run_add (M := scTM blank mark sep) 1 (pre.length + 2)]
  rw [show (scTM blank mark sep).run 1 ⟨⟨ScPh.fix⟩, pre ++ (mark :: B), blank, R⟩
        = (scTM blank mark sep).step ⟨⟨ScPh.fix⟩, pre ++ (mark :: B), blank, R⟩ from rfl]
  rw [sc_step_fix_blank]
  rw [sc_go_run_gen (blank := blank) (mark := mark) (sep := sep) pre B sep R hsm hpre]

/-! ## §2 纸带层：第 `k` 轮的回位只扫「未展开区 + 尾巴」

纸带 `B.reverse ++ [mark] ++ regSeq sep ws ++ T ++ [pad]`（`pad` 是**最右**头格）。
机器从最右端左扫，先过 `T`、再过 `regSeq sep ws`，停在 `mark`；`B`（= 更早的块与旧地标）
**一格都不用碰**。 -/

/-- 局部成员账：`regSeq` 的格子要么是 `ws` 的符号，要么是 `sep`。 -/
theorem mem_regSeq8 {x : Γ} {ws : List Γ} (hx : x ∈ regSeq sep ws) :
    x ∈ ws ∨ x = sep := by
  induction ws with
  | nil => simp [regSeq] at hx
  | cons s ss ih =>
      simp only [regSeq, List.mem_cons] at hx
      rcases hx with h | h | h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr h
      · exact Or.inr h
      · rcases h with h | h
        · exact Or.inr h
        · rcases ih h with h' | h'
          · exact Or.inl (List.mem_cons_of_mem s h')
          · exact Or.inr h'

/-- **第 `k` 轮回位闭式**：左扫长度 `= |regSeq sep ws| + |T|`，与已展开的块数 `k` **无关**。 -/
theorem sc_run_lastmark (ws T B : List Γ)
    (hws : ∀ x ∈ ws, x ≠ mark) (hsm : sep ≠ mark) (hT : ∀ x ∈ T, x ≠ mark) :
    PvsNP.InterpBTranscribe.allCells
        ((scTM pad mark sep).run ((T.reverse ++ (regSeq sep ws).reverse).length + 3)
          ⟨⟨ScPh.fix⟩, T.reverse ++ (regSeq sep ws).reverse ++ [mark] ++ B, pad, []⟩)
      = B.reverse ++ [mark] ++ regSeq sep ws ++ T ++ [sep] := by
  have hpre : ∀ x ∈ T.reverse ++ (regSeq sep ws).reverse, x ≠ mark := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hT x (List.mem_reverse.mp hx)
    · rcases mem_regSeq8 (sep := sep) (List.mem_reverse.mp hx) with h | h
      · exact hws x h
      · subst h; exact hsm
  rw [show T.reverse ++ (regSeq sep ws).reverse ++ [mark] ++ B
        = (T.reverse ++ (regSeq sep ws).reverse) ++ (mark :: B) from by
      simp [List.append_assoc]]
  rw [sc_run_gen (blank := pad) (mark := mark) (sep := sep) (R := [])
        (B := B) (T.reverse ++ (regSeq sep ws).reverse) hsm hpre]
  simp [PvsNP.InterpBTranscribe.allCells, List.reverse_append, List.reverse_reverse,
    List.append_assoc]

/-! ## §3 `8k` 之和的闭式：L248「多出 `4L²−4L`」的来源，本方案**省掉**的量 -/

/-- `k = 0..L-1` 的 `8k` 之和。 -/
def sum8 : ℕ → ℕ
  | 0 => 0
  | (n + 1) => sum8 n + 8 * n

/-- `Σ_{k<L} 8k + 4L = 4L²`（加形式，避开 `ℕ` 截断减法）。 -/
theorem sum8_closed (L : ℕ) : sum8 L + 4 * L = 4 * (L * L) := by
  induction L with
  | zero => rfl
  | succ n ih =>
      show sum8 n + 8 * n + 4 * (n + 1) = 4 * ((n + 1) * (n + 1))
      nlinarith [ih]

/-- 推论：`Σ_{k<L} 8k = 4L² − 4L`（L248 记的那笔账）。 -/
theorem sum8_closed_sub (L : ℕ) : sum8 L = 4 * (L * L) - 4 * L := by
  have := sum8_closed L; omega

#print axioms PvsNP.InterpBTranscribeFin4.sc_go_run_gen
#print axioms PvsNP.InterpBTranscribeFin4.sc_run_gen
#print axioms PvsNP.InterpBTranscribeFin4.sc_run_lastmark
#print axioms PvsNP.InterpBTranscribeFin4.sum8_closed
#print axioms PvsNP.InterpBTranscribeFin4.sum8_closed_sub

end InterpBTranscribeFin4
end PvsNP
