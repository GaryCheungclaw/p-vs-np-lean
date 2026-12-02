import PvsNP.TableV3
import PvsNP.SeqTM

/-!
# L6v · 跳项机 `skipEntryTM`（右移固定格数）

交接卡：`CARD_L6v_跳项机.md`。表项匹配失败后要跳到下一项：从项首（`sep`）起
**右移 `5*(k+1)` 格**，中途撞空白 / `endT`（`markH`）就 reject。带子一个字不改。

## 状态布局（与卡面的出入，说明在此）

卡面写 `Q = Fin (2*(k+1)+2)`，同页又说「`0` 起点、`1..N` 已跳格数、`N+1` accept、
`N+2` reject」，`N = 5*(k+1)`。两句话互相矛盾：`N+2 = 5*(k+1)+2 > 2*(k+1)+2`。
计数格数必须一格一状态（状态里不许放 `List`，也不许在带上做记号），故按卡面的
状态铺法取 `Q = Fin (5*(k+1)+3)`（与 L6g `cmpBlkTM` 卡面出入同样处理）。

* `0`：起点 = 已跳 `0` 格；
* `s`（`1 ≤ s ≤ N`）：已跳 `s` 格（`s = N` 时下一步转 accept）；
* `N+1`：**accept**；`N+2`：**reject**（撞空白 / `endT`，读头停在该格）。

因此 accept 在**恰好 `N+1` 步**到达（`N` 步右移 + 1 步进 accept），
reject 在**恰好 `i+1` 步**到达（`i` = 第一个坏格的位置，读头停在第 `i` 格）。

判据：零 `sorry` / 零 `admit` / 零新 axiom / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace SkipEntryTM

open PvsNP.TapeL5g

/-! ## 1. 状态、字母表、机器 -/

/-- 带字母表：`none` = 带外空白。 -/
abbrev Γ : Type := Option LSym

/-- 一项的宽度：`5*(k+1)` 格。 -/
def skipN (k : ℕ) : ℕ := 5 * (k + 1)

/-- 自然数索引收进 `Fin (N+3)`（`N+2` 以上被 `min` 截断；界内等于自身）。 -/
def sqSt (k s : ℕ) : Fin (skipN k + 3) :=
  ⟨min s (skipN k + 2), Nat.lt_succ_of_le (Nat.min_le_right s (skipN k + 2))⟩

theorem sqSt_val {k s : ℕ} (h : s ≤ skipN k + 2) : (sqSt k s).val = s := by
  simp only [sqSt, Fin.val_mk]
  exact Nat.min_eq_left h

/-- 「好格」：不是空白、也不是表尾 `endT`。 -/
def Good (g : Γ) : Prop := g ≠ none ∧ g ≠ some LSym.markH

/-- 按状态值分派的转移：`N+1` = accept、`N+2` = reject 是 `stay` 自环；
`s = N` 进 accept；`s < N` 读一格，好格右移进 `s+1`，坏格进 reject。 -/
def sδ (k : ℕ) (s : ℕ) (g : Γ) : Fin (skipN k + 3) × Γ × Dir :=
  if s = skipN k + 2 then (sqSt k (skipN k + 2), g, Dir.stay)
  else if s = skipN k + 1 then (sqSt k (skipN k + 1), g, Dir.stay)
  else if s = skipN k then (sqSt k (skipN k + 1), g, Dir.stay)
  else if g = none ∨ g = some LSym.markH then (sqSt k (skipN k + 2), g, Dir.stay)
  else (sqSt k (s + 1), g, Dir.right)

/-- **跳项机**：从项首格起右移 `5*(k+1)` 格，带子不改，只动读头。 -/
def skipEntryTM (k : ℕ) : TM (Fin (skipN k + 3)) Γ where
  start := sqSt k 0
  accept := sqSt k (skipN k + 1)
  reject := sqSt k (skipN k + 2)
  blank := none
  inp := fun b => some (LSym.data (if b then 1 else 0))
  δ := fun q g => sδ k q.val g

/-- 带（自左向右）：读头左边的格子反序、读头、读头右边的格子。 -/
def tape {k : ℕ} (c : Cfg (Fin (skipN k + 3)) Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 通用配置构造。 -/
def cfgAt (k s : ℕ) (l : List Γ) (a : Γ) (r : List Γ) : Cfg (Fin (skipN k + 3)) Γ :=
  ⟨sqSt k s, l, a, r⟩

/-! ## 2. 单步展开 -/

theorem not_halted {k s : ℕ} (hs : s ≤ skipN k) (l : List Γ) (g : Γ) (r : List Γ) :
    ¬ (skipEntryTM k).halted ⟨sqSt k s, l, g, r⟩ := by
  intro h
  rcases h with h | h
  · have h' : sqSt k s = sqSt k (skipN k + 1) := h
    have hv := congrArg Fin.val h'
    rw [sqSt_val (by omega), sqSt_val (by omega)] at hv
    omega
  · have h' : sqSt k s = sqSt k (skipN k + 2) := h
    have hv := congrArg Fin.val h'
    rw [sqSt_val (by omega), sqSt_val (by omega)] at hv
    omega

@[simp] theorem run_zero (k : ℕ) (c : Cfg (Fin (skipN k + 3)) Γ) :
    (skipEntryTM k).run 0 c = c := rfl

theorem run_succ (k t : ℕ) (c : Cfg (Fin (skipN k + 3)) Γ) :
    (skipEntryTM k).run (t + 1) c = (skipEntryTM k).run t ((skipEntryTM k).step c) := rfl

/-- 好格：右移一格，符号原样留在带上。 -/
theorem step_go {k s : ℕ} (hs : s < skipN k) (l : List Γ) (g : Γ) (r : List Γ)
    (hg1 : g ≠ none) (hg2 : g ≠ some LSym.markH) :
    (skipEntryTM k).step ⟨sqSt k s, l, g, r⟩
      = ⟨sqSt k (s + 1), g :: l, r.headD none, r.tail⟩ := by
  have h1 : s ≠ skipN k + 2 := by omega
  have h2 : s ≠ skipN k + 1 := by omega
  have h3 : s ≠ skipN k := by omega
  have hnot : ¬ (g = none ∨ g = some LSym.markH) := by
    rintro (h | h)
    · exact hg1 h
    · exact hg2 h
  rw [SeqTM.step_def, ite_eq_right (not_halted hs.le l g r)]
  show (skipEntryTM k).move (sδ k (sqSt k s).val g).1 l (sδ k (sqSt k s).val g).2.1 r
      (sδ k (sqSt k s).val g).2.2 = _
  rw [sqSt_val (by omega)]
  simp [sδ, h1, h2, h3, hnot]
  cases r <;> rfl

/-- 已跳满 `N` 格：`stay` 一步进 accept。 -/
theorem step_acc (k : ℕ) (l : List Γ) (g : Γ) (r : List Γ) :
    (skipEntryTM k).step ⟨sqSt k (skipN k), l, g, r⟩
      = ⟨sqSt k (skipN k + 1), l, g, r⟩ := by
  have h1 : skipN k ≠ skipN k + 2 := by omega
  have h2 : skipN k ≠ skipN k + 1 := by omega
  have hv : (sqSt k (skipN k)).val = skipN k := sqSt_val (by omega)
  rw [SeqTM.step_def, ite_eq_right (not_halted (le_refl (skipN k)) l g r)]
  show (skipEntryTM k).move (sδ k (sqSt k (skipN k)).val g).1 l
      (sδ k (sqSt k (skipN k)).val g).2.1 r
      (sδ k (sqSt k (skipN k)).val g).2.2 = _
  rw [hv]
  simp [sδ]

/-- 坏格（空白 / `endT`）：reject，读头不动。 -/
theorem step_rej {k s : ℕ} (hs : s < skipN k) (l : List Γ) (g : Γ) (r : List Γ)
    (hg : g = none ∨ g = some LSym.markH) :
    (skipEntryTM k).step ⟨sqSt k s, l, g, r⟩
      = ⟨sqSt k (skipN k + 2), l, g, r⟩ := by
  have h1 : s ≠ skipN k + 2 := by omega
  have h2 : s ≠ skipN k + 1 := by omega
  have h3 : s ≠ skipN k := by omega
  rw [SeqTM.step_def, ite_eq_right (not_halted hs.le l g r)]
  show (skipEntryTM k).move (sδ k (sqSt k s).val g).1 l (sδ k (sqSt k s).val g).2.1 r
      (sδ k (sqSt k s).val g).2.2 = _
  rw [sqSt_val (by omega)]
  simp [sδ, h1, h2, h3, hg]

/-! ## 3. 共同前缀消去 -/

/-- 从「已跳 `s` 格」出发，连吃 `a :: B` 这批好格（`B` 后至少还有一格 `b`）：
走 `|B|+1` 步后恰好已跳 `s+|B|+1` 格，带面逐字不变。 -/
theorem skip_cells (k : ℕ) :
    ∀ (s : ℕ) (a : Γ) (B : List Γ) (l : List Γ) (b : Γ) (rest : List Γ),
      s + (B.length + 1) ≤ skipN k →
      (∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some LSym.markH) →
      (skipEntryTM k).run (B.length + 1) (cfgAt k s l a (B ++ b :: rest))
        = cfgAt k (s + B.length + 1) (B.reverse ++ a :: l) b rest := by
  intro s a B
  induction B generalizing s a with
  | nil =>
    intro l b rest hlen hgood
    have hs : s < skipN k := by simpa using hlen
    have ha := hgood a (by simp)
    show (skipEntryTM k).run (0 + 1) (cfgAt k s l a ([] ++ b :: rest))
      = cfgAt k (s + 0 + 1) ([] ++ a :: l) b rest
    simp only [cfgAt, List.nil_append]
    rw [run_succ, step_go hs l a (b :: rest) ha.1 ha.2]
    rfl
  | cons c B' ih =>
    intro l b rest hlen hgood
    have hs : s < skipN k := by simp only [List.length_cons] at hlen; omega
    have hlen' : (s + 1) + (B'.length + 1) ≤ skipN k := by
      simp only [List.length_cons] at hlen ⊢; omega
    have hgood' : ∀ x ∈ (c :: B'), x ≠ none ∧ x ≠ some LSym.markH :=
      fun x hx => hgood x (by simp [hx])
    have ha := hgood a (by simp)
    show (skipEntryTM k).run ((c :: B').length + 1)
        (cfgAt k s l a ((c :: B') ++ b :: rest))
      = cfgAt k (s + (c :: B').length + 1) ((c :: B').reverse ++ a :: l) b rest
    simp only [cfgAt, List.cons_append]
    rw [run_succ, step_go hs l a (c :: (B' ++ b :: rest)) ha.1 ha.2]
    have hidx : s + (c :: B').length + 1 = (s + 1) + B'.length + 1 := by
      simp only [List.length_cons]; omega
    rw [hidx]
    simpa [cfgAt, List.reverse_cons, List.append_assoc] using ih (s + 1) c (a :: l) b rest hlen' hgood'

/-! ## 4. 主定理 -/

/-- **精确跳项**：右侧至少 `N+1` 格好格时，恰 `N+1` 步 accept，读头恰在起点右 `N` 格。 -/
theorem skipEntry_run (k : ℕ) (l : List Γ) (a : Γ) (B : List Γ) (b : Γ) (rest : List Γ)
    (hlen : (a :: B).length = skipN k)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some LSym.markH) :
    (skipEntryTM k).run (skipN k + 1) (cfgAt k 0 l a (B ++ b :: rest))
      = cfgAt k (skipN k + 1) ((a :: B).reverse ++ l) b rest := by
  have hN : B.length + 1 = skipN k := by
    simp only [List.length_cons] at hlen; omega
  have hlen' : 0 + (B.length + 1) ≤ skipN k := by omega
  rw [show skipN k + 1 = (B.length + 1) + 1 from by omega]
  rw [(skipEntryTM k).run_add (B.length + 1) 1]
  rw [skip_cells k 0 a B l b rest hlen' hgood]
  simp only [Nat.zero_add]
  rw [hN]
  rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ]
  simp only [cfgAt]
  rw [step_acc, run_zero]
  simp [List.reverse_cons, List.append_assoc]

/-- 接受状态正确。 -/
theorem skipEntry_accept (k : ℕ) (l : List Γ) (a : Γ) (B : List Γ) (b : Γ) (rest : List Γ)
    (hlen : (a :: B).length = skipN k)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some LSym.markH) :
    ((skipEntryTM k).run (skipN k + 1) (cfgAt k 0 l a (B ++ b :: rest))).state
      = (skipEntryTM k).accept := by
  rw [skipEntry_run k l a B b rest hlen hgood]
  rfl

/-- **带子逐格不变**（接受路线）。 -/
theorem skipEntry_tape_eq (k : ℕ) (l : List Γ) (a : Γ) (B : List Γ) (b : Γ) (rest : List Γ)
    (hlen : (a :: B).length = skipN k)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some LSym.markH) :
    tape ((skipEntryTM k).run (skipN k + 1) (cfgAt k 0 l a (B ++ b :: rest)))
      = tape (cfgAt k 0 l a (B ++ b :: rest)) := by
  rw [skipEntry_run k l a B b rest hlen hgood]
  simp only [tape, cfgAt]
  simp [List.reverse_cons, List.reverse_reverse, List.append_assoc]

/-- **提前撞终止符 ⇒ reject**：`i+1` 步、读头停在第 `i` 格、带面不变。 -/
theorem skipEntry_reject (k : ℕ) (l : List Γ) (a : Γ) (B : List Γ) (c : Γ) (T : List Γ)
    (hlen : (a :: B).length < skipN k)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some LSym.markH)
    (hbad : c = none ∨ c = some LSym.markH) :
    (skipEntryTM k).run ((a :: B).length + 1) (cfgAt k 0 l a (B ++ c :: T))
      = cfgAt k (skipN k + 2) ((a :: B).reverse ++ l) c T := by
  have hlen' : 0 + (B.length + 1) ≤ skipN k := by
    simp only [List.length_cons, Nat.zero_add] at hlen ⊢; omega
  have hs : B.length + 1 < skipN k := by
    simp only [List.length_cons] at hlen; omega
  rw [show (a :: B).length + 1 = (B.length + 1) + 1 from by
    simp only [List.length_cons]]
  rw [(skipEntryTM k).run_add (B.length + 1) 1]
  rw [skip_cells k 0 a B l c T hlen' hgood]
  simp only [Nat.zero_add]
  rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ]
  simp only [cfgAt]
  rw [step_rej hs (B.reverse ++ a :: l) c T hbad, run_zero]
  simp [List.reverse_cons, List.append_assoc]

/-- **带子逐格不变**（拒绝路线）。 -/
theorem skipEntry_tape_eq_reject (k : ℕ) (l : List Γ) (a : Γ) (B : List Γ) (c : Γ)
    (T : List Γ) (hlen : (a :: B).length < skipN k)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some LSym.markH)
    (hbad : c = none ∨ c = some LSym.markH) :
    tape ((skipEntryTM k).run ((a :: B).length + 1) (cfgAt k 0 l a (B ++ c :: T)))
      = tape (cfgAt k 0 l a (B ++ c :: T)) := by
  rw [skipEntry_reject k l a B c T hlen hgood hbad]
  simp only [tape, cfgAt]
  simp [List.reverse_cons, List.reverse_reverse, List.append_assoc]

/-! ## 5. `WF`（可作 `seqTM` 的第二台） -/

theorem skipEntry_wf (k : ℕ) : SeqTM.WF (skipEntryTM k) := by
  intro q g hq
  rcases hq with hq | hq
  · have hv : (sqSt k (skipN k + 1)).val = skipN k + 1 := sqSt_val (by omega)
    subst hq
    show sδ k (sqSt k (skipN k + 1)).val g = (sqSt k (skipN k + 1), g, Dir.stay)
    rw [hv]
    simp [sδ]
  · have hv : (sqSt k (skipN k + 2)).val = skipN k + 2 := sqSt_val (by omega)
    subst hq
    show sδ k (sqSt k (skipN k + 2)).val g = (sqSt k (skipN k + 2), g, Dir.stay)
    rw [hv]
    simp [sδ]

/-! ## 6. `k = 1` 小测（每格 2 格宽，共 10 格） -/

/-- `k = 1`：`N = 10`，11 格全是 `sep` ⇒ 恰 11 步 accept。 -/
example : ((skipEntryTM 1).run 11
    (cfgAt 1 0 [] (some LSym.markS) (List.replicate 10 (some LSym.markS)))).state
    = (skipEntryTM 1).accept := by decide

/-- `k = 1`：第 2 格就是 `endT` ⇒ 恰 3 步 reject，读头停在第 2 格。 -/
example : ((skipEntryTM 1).run 3
    (cfgAt 1 0 [] (some LSym.markS) [some LSym.markS, some LSym.markH])).state
    = (skipEntryTM 1).reject := by decide

/-- `k = 1`：第 2 格就是空白 ⇒ 恰 2 步 reject。 -/
example : ((skipEntryTM 1).run 2
    (cfgAt 1 0 [] (some LSym.markS) [none])).state
    = (skipEntryTM 1).reject := by decide

end SkipEntryTM
end PvsNP

#print axioms PvsNP.SkipEntryTM.skipEntry_run
#print axioms PvsNP.SkipEntryTM.skipEntry_accept
#print axioms PvsNP.SkipEntryTM.skipEntry_tape_eq
#print axioms PvsNP.SkipEntryTM.skipEntry_reject
#print axioms PvsNP.SkipEntryTM.skipEntry_tape_eq_reject
#print axioms PvsNP.SkipEntryTM.skipEntry_wf
