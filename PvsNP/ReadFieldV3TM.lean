import PvsNP.TapeV3
import PvsNP.ReadStateV3TM
import PvsNP.HornerLemmas
import PvsNP.SeqTM

/-!
# L7u · 表项字段读取机 `readFieldV3TM`（跳 `j` 格再读 `k` 位）

项的真实形态（`TableOnTape.entTape`）：一项 = 5 格连排 `cell k q ++ cell k a ++ cell k q' ++
cell k a' ++ cell k d`，每格 `cell k n = blk k n ++ [sep]`，宽 `k+1`，**低位在前**。
于是**项首格的第一枚符号是一个位符号 `b _`（不是 `hd`）**；`hd` 在项外。

本机 = ① 右移 `N = j*(k+1) + k` 格（`j` 格整格 + 第 `j` 格内 `k` 位），落在第 `j` 格的
`sep` 上；② 左走 Horner 读回该格值（复用 `ReadStateV3TM.run_cellrev_one`）。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false
set_option linter.dupNamespace false

open PvsNP.TapeV3 PvsNP.ReadStateV3TM PvsNP.SeqTM

namespace PvsNP
namespace SkipN

open PvsNP.TapeV3

/-! ## 1. 状态、字母表、机器 -/

/-- 带字母表：`none` = 带外空白。 -/
abbrev Γ : Type := Option V3Sym


/-- 自然数索引收进 `Fin (N+3)`（`N+2` 以上被 `min` 截断；界内等于自身）。 -/
def sqSt (N s : ℕ) : Fin (N + 3) :=
  ⟨min s (N + 2), Nat.lt_succ_of_le (Nat.min_le_right s (N + 2))⟩

theorem sqSt_val {N s : ℕ} (h : s ≤ N + 2) : (sqSt N s).val = s := by
  simp only [sqSt, Fin.val_mk]
  exact Nat.min_eq_left h

/-- 「好格」：不是空白、也不是表尾 `endT`。 -/
def Good (g : Γ) : Prop := g ≠ none ∧ g ≠ some V3Sym.endSt

/-- 按状态值分派的转移：`N+1` = accept、`N+2` = reject 是 `stay` 自环；
`s = N` 进 accept；`s < N` 读一格，好格右移进 `s+1`，坏格进 reject。 -/
def sδ (N : ℕ) (s : ℕ) (g : Γ) : Fin (N + 3) × Γ × Dir :=
  if s = N + 2 then (sqSt N (N + 2), g, Dir.stay)
  else if s = N + 1 then (sqSt N (N + 1), g, Dir.stay)
  else if s = N then (sqSt N (N + 1), g, Dir.stay)
  else if g = none ∨ g = some V3Sym.endSt then (sqSt N (N + 2), g, Dir.stay)
  else (sqSt N (s + 1), g, Dir.right)

/-- **跳项机**：从项首格起右移 `N` 格，带子不改，只动读头。 -/
def skipTM (N : ℕ) : TM (Fin (N + 3)) Γ where
  start := sqSt N 0
  accept := sqSt N (N + 1)
  reject := sqSt N (N + 2)
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := fun q g => sδ N q.val g

/-- 带（自左向右）：读头左边的格子反序、读头、读头右边的格子。 -/
def tape {N : ℕ} (c : Cfg (Fin (N + 3)) Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 通用配置构造。 -/
def cfgAt (N s : ℕ) (l : List Γ) (a : Γ) (r : List Γ) : Cfg (Fin (N + 3)) Γ :=
  ⟨sqSt N s, l, a, r⟩

/-! ## 2. 单步展开 -/

theorem not_halted {N s : ℕ} (hs : s ≤ N) (l : List Γ) (g : Γ) (r : List Γ) :
    ¬ (skipTM N).halted ⟨sqSt N s, l, g, r⟩ := by
  intro h
  rcases h with h | h
  · have h' : sqSt N s = sqSt N (N + 1) := h
    have hv := congrArg Fin.val h'
    rw [sqSt_val (by omega), sqSt_val (by omega)] at hv
    omega
  · have h' : sqSt N s = sqSt N (N + 2) := h
    have hv := congrArg Fin.val h'
    rw [sqSt_val (by omega), sqSt_val (by omega)] at hv
    omega

@[simp] theorem run_zero (N : ℕ) (c : Cfg (Fin (N + 3)) Γ) :
    (skipTM N).run 0 c = c := rfl

theorem run_succ (N t : ℕ) (c : Cfg (Fin (N + 3)) Γ) :
    (skipTM N).run (t + 1) c = (skipTM N).run t ((skipTM N).step c) := rfl

/-- 好格：右移一格，符号原样留在带上。 -/
theorem step_go {N s : ℕ} (hs : s < N) (l : List Γ) (g : Γ) (r : List Γ)
    (hg1 : g ≠ none) (hg2 : g ≠ some V3Sym.endSt) :
    (skipTM N).step ⟨sqSt N s, l, g, r⟩
      = ⟨sqSt N (s + 1), g :: l, r.headD none, r.tail⟩ := by
  have h1 : s ≠ N + 2 := by omega
  have h2 : s ≠ N + 1 := by omega
  have h3 : s ≠ N := by omega
  have hnot : ¬ (g = none ∨ g = some V3Sym.endSt) := by
    rintro (h | h)
    · exact hg1 h
    · exact hg2 h
  rw [SeqTM.step_def, ite_eq_right (not_halted hs.le l g r)]
  show (skipTM N).move (sδ N (sqSt N s).val g).1 l (sδ N (sqSt N s).val g).2.1 r
      (sδ N (sqSt N s).val g).2.2 = _
  rw [sqSt_val (by omega)]
  simp [sδ, h1, h2, h3, hnot]
  cases r <;> rfl

/-- 已跳满 `N` 格：`stay` 一步进 accept。 -/
theorem step_acc (N : ℕ) (l : List Γ) (g : Γ) (r : List Γ) :
    (skipTM N).step ⟨sqSt N (N), l, g, r⟩
      = ⟨sqSt N (N + 1), l, g, r⟩ := by
  have h1 : N ≠ N + 2 := by omega
  have h2 : N ≠ N + 1 := by omega
  have hv : (sqSt N (N)).val = N := sqSt_val (by omega)
  rw [SeqTM.step_def, ite_eq_right (not_halted (le_refl (N)) l g r)]
  show (skipTM N).move (sδ N (sqSt N (N)).val g).1 l
      (sδ N (sqSt N (N)).val g).2.1 r
      (sδ N (sqSt N (N)).val g).2.2 = _
  rw [hv]
  simp [sδ]

/-- 坏格（空白 / `endT`）：reject，读头不动。 -/
theorem step_rej {N s : ℕ} (hs : s < N) (l : List Γ) (g : Γ) (r : List Γ)
    (hg : g = none ∨ g = some V3Sym.endSt) :
    (skipTM N).step ⟨sqSt N s, l, g, r⟩
      = ⟨sqSt N (N + 2), l, g, r⟩ := by
  have h1 : s ≠ N + 2 := by omega
  have h2 : s ≠ N + 1 := by omega
  have h3 : s ≠ N := by omega
  rw [SeqTM.step_def, ite_eq_right (not_halted hs.le l g r)]
  show (skipTM N).move (sδ N (sqSt N s).val g).1 l (sδ N (sqSt N s).val g).2.1 r
      (sδ N (sqSt N s).val g).2.2 = _
  rw [sqSt_val (by omega)]
  simp [sδ, h1, h2, h3, hg]

/-! ## 3. 共同前缀消去 -/

/-- 从「已跳 `s` 格」出发，连吃 `a :: B` 这批好格（`B` 后至少还有一格 `b`）：
走 `|B|+1` 步后恰好已跳 `s+|B|+1` 格，带面逐字不变。 -/
theorem skip_cells (N : ℕ) :
    ∀ (s : ℕ) (a : Γ) (B : List Γ) (l : List Γ) (b : Γ) (rest : List Γ),
      s + (B.length + 1) ≤ N →
      (∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some V3Sym.endSt) →
      (skipTM N).run (B.length + 1) (cfgAt N s l a (B ++ b :: rest))
        = cfgAt N (s + B.length + 1) (B.reverse ++ a :: l) b rest := by
  intro s a B
  induction B generalizing s a with
  | nil =>
    intro l b rest hlen hgood
    have hs : s < N := by simpa using hlen
    have ha := hgood a (by simp)
    show (skipTM N).run (0 + 1) (cfgAt N s l a ([] ++ b :: rest))
      = cfgAt N (s + 0 + 1) ([] ++ a :: l) b rest
    simp only [cfgAt, List.nil_append]
    rw [run_succ, step_go hs l a (b :: rest) ha.1 ha.2]
    rfl
  | cons c B' ih =>
    intro l b rest hlen hgood
    have hs : s < N := by simp only [List.length_cons] at hlen; omega
    have hlen' : (s + 1) + (B'.length + 1) ≤ N := by
      simp only [List.length_cons] at hlen ⊢; omega
    have hgood' : ∀ x ∈ (c :: B'), x ≠ none ∧ x ≠ some V3Sym.endSt :=
      fun x hx => hgood x (by simp [hx])
    have ha := hgood a (by simp)
    show (skipTM N).run ((c :: B').length + 1)
        (cfgAt N s l a ((c :: B') ++ b :: rest))
      = cfgAt N (s + (c :: B').length + 1) ((c :: B').reverse ++ a :: l) b rest
    simp only [cfgAt, List.cons_append]
    rw [run_succ, step_go hs l a (c :: (B' ++ b :: rest)) ha.1 ha.2]
    have hidx : s + (c :: B').length + 1 = (s + 1) + B'.length + 1 := by
      simp only [List.length_cons]; omega
    rw [hidx]
    simpa [cfgAt, List.reverse_cons, List.append_assoc] using ih (s + 1) c (a :: l) b rest hlen' hgood'

/-! ## 4. 主定理 -/

/-- **精确跳项**：右侧至少 `N+1` 格好格时，恰 `N+1` 步 accept，读头恰在起点右 `N` 格。 -/
theorem skipN_run (N : ℕ) (l : List Γ) (a : Γ) (B : List Γ) (b : Γ) (rest : List Γ)
    (hlen : (a :: B).length = N)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some V3Sym.endSt) :
    (skipTM N).run (N + 1) (cfgAt N 0 l a (B ++ b :: rest))
      = cfgAt N (N + 1) ((a :: B).reverse ++ l) b rest := by
  have hN : B.length + 1 = N := by
    simp only [List.length_cons] at hlen; omega
  have hlen' : 0 + (B.length + 1) ≤ N := by omega
  rw [show N + 1 = (B.length + 1) + 1 from by omega]
  rw [(skipTM N).run_add (B.length + 1) 1]
  rw [skip_cells N 0 a B l b rest hlen' hgood]
  simp only [Nat.zero_add]
  rw [hN]
  rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ]
  simp only [cfgAt]
  rw [step_acc, run_zero]
  simp [List.reverse_cons, List.append_assoc]

/-- 接受状态正确。 -/
theorem skipN_accept (N : ℕ) (l : List Γ) (a : Γ) (B : List Γ) (b : Γ) (rest : List Γ)
    (hlen : (a :: B).length = N)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some V3Sym.endSt) :
    ((skipTM N).run (N + 1) (cfgAt N 0 l a (B ++ b :: rest))).state
      = (skipTM N).accept := by
  rw [skipN_run N l a B b rest hlen hgood]
  rfl

/-- **带子逐格不变**（接受路线）。 -/
theorem skipN_tape_eq (N : ℕ) (l : List Γ) (a : Γ) (B : List Γ) (b : Γ) (rest : List Γ)
    (hlen : (a :: B).length = N)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some V3Sym.endSt) :
    tape ((skipTM N).run (N + 1) (cfgAt N 0 l a (B ++ b :: rest)))
      = tape (cfgAt N 0 l a (B ++ b :: rest)) := by
  rw [skipN_run N l a B b rest hlen hgood]
  simp only [tape, cfgAt]
  simp [List.reverse_cons, List.reverse_reverse, List.append_assoc]

/-- **提前撞终止符 ⇒ reject**：`i+1` 步、读头停在第 `i` 格、带面不变。 -/
theorem skipN_reject (N : ℕ) (l : List Γ) (a : Γ) (B : List Γ) (c : Γ) (T : List Γ)
    (hlen : (a :: B).length < N)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some V3Sym.endSt)
    (hbad : c = none ∨ c = some V3Sym.endSt) :
    (skipTM N).run ((a :: B).length + 1) (cfgAt N 0 l a (B ++ c :: T))
      = cfgAt N (N + 2) ((a :: B).reverse ++ l) c T := by
  have hlen' : 0 + (B.length + 1) ≤ N := by
    simp only [List.length_cons, Nat.zero_add] at hlen ⊢; omega
  have hs : B.length + 1 < N := by
    simp only [List.length_cons] at hlen; omega
  rw [show (a :: B).length + 1 = (B.length + 1) + 1 from by
    simp only [List.length_cons]]
  rw [(skipTM N).run_add (B.length + 1) 1]
  rw [skip_cells N 0 a B l c T hlen' hgood]
  simp only [Nat.zero_add]
  rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ]
  simp only [cfgAt]
  rw [step_rej hs (B.reverse ++ a :: l) c T hbad, run_zero]
  simp [List.reverse_cons, List.append_assoc]

/-- **带子逐格不变**（拒绝路线）。 -/
theorem skipN_tape_eq_reject (N : ℕ) (l : List Γ) (a : Γ) (B : List Γ) (c : Γ)
    (T : List Γ) (hlen : (a :: B).length < N)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some V3Sym.endSt)
    (hbad : c = none ∨ c = some V3Sym.endSt) :
    tape ((skipTM N).run ((a :: B).length + 1) (cfgAt N 0 l a (B ++ c :: T)))
      = tape (cfgAt N 0 l a (B ++ c :: T)) := by
  rw [skipN_reject N l a B c T hlen hgood hbad]
  simp only [tape, cfgAt]
  simp [List.reverse_cons, List.reverse_reverse, List.append_assoc]

/-! ## 5. `WF`（可作 `seqTM` 的第二台） -/

theorem skipN_wf (N : ℕ) : SeqTM.WF (skipTM N) := by
  intro q g hq
  rcases hq with hq | hq
  · have hv : (sqSt N (N + 1)).val = N + 1 := sqSt_val (by omega)
    subst hq
    show sδ N (sqSt N (N + 1)).val g = (sqSt N (N + 1), g, Dir.stay)
    rw [hv]
    simp [sδ]
  · have hv : (sqSt N (N + 2)).val = N + 2 := sqSt_val (by omega)
    subst hq
    show sδ N (sqSt N (N + 2)).val g = (sqSt N (N + 2), g, Dir.stay)
    rw [hv]
    simp [sδ]

end SkipN

namespace ReadFieldV3TM

/-! ## 3. 读段为什么不能直接复用 `readStateV3TM`（实测结论）

`readStateV3TM` 的读态在 `sep` 上的转移是 **清零左移**（`δ_sep`：`⟨q⟩, sep ↦ ⟨0⟩, left`），
它只有在左侧撞到 `endCfg` 时才 accept。而项内第 `j` 格左边紧邻的是**第 `j-1` 格的 `sep`**，
不是 `endCfg`；于是复用它会继续左读上一格，既停不下来，「k 步精确值」也不成立。

结论：**读段必须自带「已读位数」计数器**（卡前提里假设的 `ReadBlockTM` 读法成立，但
`ReadStateV3TM` 是「整段读到 endCfg」的形态，不能当单格读块用）。推荐状态编码：
`(cnt, acc) ↦ cnt * 2^k + acc`（`cnt ≤ k`，`acc < 2^k`），`cnt = k` 时 accept 且状态即值。
本卡的跳段（下面 `SkipN`）已完整证明，可直接当第一相位。

-/

end ReadFieldV3TM
end PvsNP

#print axioms PvsNP.SkipN.skipN_run
#print axioms PvsNP.SkipN.skipN_accept
#print axioms PvsNP.SkipN.skipN_tape_eq
#print axioms PvsNP.SkipN.skipN_reject
#print axioms PvsNP.SkipN.skipN_wf
