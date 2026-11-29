import PvsNP.TEntryD20
import PvsNP.EvalPolyTM

/-!
# D21 · 第 5 项总装：`polyEval_full_run`（输入系数表 + n → 自动 accept）

D20 交了两段：`cycleKTM_runT`（`K+2` 拍，`roundInT` 入口）+ `streamEnd_accepts_after_cycleT`
（跑完自动 accept）。本文件补最后两件：

* `scan_list_single`：`scan_list` 的**单空白**变体（右带 `l ++ [hz]`，`R = []`）——
  出口 `cfH 9 (hz :: (l.reverse ++ L)) []`，步数仍是 `l.length + 2`；
  推论 `streamEnd_accepts_roundIn`：`roundIn`（单空白）出口**直接**判 accept，
  不必再多跑一拍凑双空白。
* `polyEval_full_run`：总装定理。入口 `roundIn a n L`（起始 acc 块 + `n` 块，
  即系数表 `[c,…,c,a]` 的最里两项），`K+1` 拍闭环 + `streamEnd` 扫尾 →
  出口右带 `hw^{accK (K+1) a}` + 读头停空白；`accK_eq_polyEval` 把这块
  译成 `polyEval (c^K ++ [a]) n`（= 多项式结果）。

零 sorry、零 admit；未改任何已有 `.lean`。
-/

namespace PvsNP
namespace TEntryD21

open PvsNP.HeadTM3
open PvsNP.StreamEnd (streamEnd cfH_state d0_hz d1 run_one step_right step_stay step_stream)

set_option maxHeartbeats 2000000

/-! ## 1. 单空白变体（`scan_list` 的 `R = []` 版） -/

/-- **`scan_list_single`**：扫过 `l`（`{hw, hx}` 流）后只见到**一格**空白即 accept。
右带 `l ++ [hz]`、右带之外全空（`cfH` 的空右带 = 读空白）。`l.length + 2` 步。 -/
theorem scan_list_single (l : List ΓH) (hl : ∀ g ∈ l, g = hw ∨ g = hx) (L : List ΓH) :
    streamEnd.run (l.length + 2) (cfH 0 L (l ++ [hz]))
      = cfH 9 (hz :: (l.reverse ++ L)) [] := by
  induction l generalizing L with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (m := 1) (n := 1)]
    rw [run_one, run_one]
    rw [step_right 0 1 hz hz (by decide) (by decide) d0_hz L []]
    rw [show cfH 1 (hz :: L) ([] : List ΓH) = cfH 1 (hz :: L) [hz] from rfl,
      step_stay 1 9 hz hz (by decide) (by decide) (d1 hz) (hz :: L) []]
    rfl
  | cons g l ih =>
    have hg : g = hw ∨ g = hx := hl g List.mem_cons_self
    have hl' : ∀ x ∈ l, x = hw ∨ x = hx := fun x hx =>
      hl x (List.mem_cons_of_mem g hx)
    rw [List.length_cons, List.cons_append, List.reverse_cons]
    rw [show l.length + 1 + 2 = 1 + (l.length + 2) from by omega,
      TM.run_add (m := 1) (n := l.length + 2), run_one,
      step_stream g hg L (l ++ [hz])]
    rw [ih hl' (g :: L)]
    simp only [List.append_assoc, List.singleton_append]

/-- **`streamEnd_run_single`**：`roundIn` 形状（单空白）的显式出口。 -/
theorem streamEnd_run_single (a n : ℕ) (L : List ΓH) :
    streamEnd.run (a + n + 3)
        (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate n hw ++ [hz]))))
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate a hw ++ L)))) [] := by
  have hl : ∀ g ∈ (List.replicate a hw ++ (hx :: List.replicate n hw)),
      g = hw ∨ g = hx := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.eq_of_mem_replicate h)
  have h := scan_list_single (List.replicate a hw ++ (hx :: List.replicate n hw)) hl L
  rw [show (List.replicate a hw ++ (hx :: List.replicate n hw)).length + 2
      = a + n + 3 from by
    simp only [List.length_append, List.length_cons, List.length_replicate]; omega] at h
  rw [show List.replicate a hw ++ (hx :: (List.replicate n hw ++ [hz]))
      = (List.replicate a hw ++ (hx :: List.replicate n hw)) ++ [hz] from by
    simp [List.append_assoc]]
  rw [h]
  congr 1
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc, List.cons_append, List.nil_append]

/-- **`streamEnd_accepts_roundIn`**：`roundIn`（单空白）出口 `a + n + 3` 步后直接 accept
（少跑一拍，不用凑双空白）。 -/
theorem streamEnd_accepts_roundIn (a n : ℕ) (L : List ΓH) :
    streamEnd.halted
      (streamEnd.run (a + n + 3) (PvsNP.HornerPoly.roundIn a n L)) := by
  rw [PvsNP.HornerPoly.roundIn, streamEnd_run_single]
  exact Or.inl (cfH_state 9 _ _)

/-! ## 2. `accK` 就是多项式值（系数表 `[c,…,c,a]`） -/

/-- 系数表末项 `x ↦ x*n+c` 的平移引理（Horner 语义）。 -/
theorem polyEval_rep_shift (c n : ℕ) : ∀ (k a : ℕ),
    PvsNP.EvalPolyTM.polyEval (List.replicate k c ++ [a * n + c]) n
      = PvsNP.EvalPolyTM.polyEval (List.replicate k c ++ [a]) n * n + c := by
  intro k
  induction k with
  | zero =>
    intro a
    simp [PvsNP.EvalPolyTM.polyEval]
  | succ k ih =>
    intro a
    simp only [List.replicate_succ, List.cons_append, PvsNP.EvalPolyTM.polyEval_cons, ih]

/-- **`accK_eq_polyEval`**：`K` 拍之后的 acc 就是系数表 `[c,…,c,a]`（`K` 个 `c`）的多项式值。 -/
theorem accK_eq_polyEval (n c K a : ℕ) :
    PvsNP.HornerIter.accK n c K a
      = PvsNP.EvalPolyTM.polyEval (List.replicate K c ++ [a]) n := by
  induction K generalizing a with
  | zero =>
    simp [PvsNP.HornerIter.accK, PvsNP.EvalPolyTM.polyEval]
  | succ K ih =>
    show PvsNP.HornerIter.accK n c K (a * n + c) = _
    rw [ih (a * n + c), List.replicate_succ, List.cons_append,
      PvsNP.EvalPolyTM.polyEval_cons, polyEval_rep_shift c n K a]

/-! ## 3. 总装：`roundIn a n L` → `K+1` 拍闭环 → `streamEnd` 自动 accept -/

/-- 总步数：`K+1` 拍闭环的名义步数 + `streamEnd` 扫尾 `accK+n+3`。 -/
def polySteps (n c K a : ℕ) : ℕ :=
  PvsNP.Unflat.cycleKSteps n c (K + 1) a
    + (PvsNP.HornerIter.accK n c (K + 1) a + n + 3)

/-- 总步数就是两段显式和（定义即规格）。 -/
theorem polySteps_eq (n c K a : ℕ) :
    polySteps n c K a
      = PvsNP.Unflat.cycleKSteps n c (K + 1) a
        + (PvsNP.HornerIter.accK n c (K + 1) a + n + 3) := rfl

/-- **`polyEval_full_run_out`**（总装定理，出口带子逐字）：
入口 `roundIn a n L` → `cycleKTM` 跑 `K+1` 拍 → `streamEnd` 扫尾 `accK + n + 3` 步。
出口：右带 = `hw^A`（`A = accK (K+1) a`）+ 读头停空白；
左带 = `hz :: hw^n ++ hx :: hw^A ++ hzPrefixK ++ L`（所有扫过的格与空白前缀逐字保留）。 -/
theorem polyEval_full_run_out (n c K a : ℕ) (L : List ΓH) :
    streamEnd.run (PvsNP.HornerIter.accK n c (K + 1) a + n + 3)
        (PvsNP.Unflat.cycleKTM n c (K + 1) a (PvsNP.HornerPoly.roundIn a n L))
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate (PvsNP.HornerIter.accK n c (K + 1) a) hw
              ++ (PvsNP.HornerIter.hzPrefixK n c (K + 1) a ++ L))))) [hz] := by
  rw [PvsNP.IterGateT.cycleKT_run]
  exact PvsNP.StreamEnd.streamEnd_run (PvsNP.HornerIter.accK n c (K + 1) a) n
    (PvsNP.HornerIter.hzPrefixK n c (K + 1) a ++ L) []

/-- **`polyEval_full_run`**（总装定理，交卷版）：从入口系数表 + `n` 一路跑到**自动 accept**。 -/
theorem polyEval_full_run (n c K a : ℕ) (L : List ΓH) :
    streamEnd.halted
      (streamEnd.run (PvsNP.HornerIter.accK n c (K + 1) a + n + 3)
        (PvsNP.Unflat.cycleKTM n c (K + 1) a (PvsNP.HornerPoly.roundIn a n L))) := by
  rw [PvsNP.IterGateT.cycleKT_run]
  exact PvsNP.StreamEnd.streamEnd_accepts_roundInT
    (PvsNP.HornerIter.accK n c (K + 1) a) n
    (PvsNP.HornerIter.hzPrefixK n c (K + 1) a ++ L)

/-- **`polyEval_full_run_poly`**：出口带子里的 `hw^A` 就是多项式值 `polyEval (c^K ++ [a]) n`。 -/
theorem polyEval_full_run_poly (n c K a : ℕ) (L : List ΓH) :
    streamEnd.run (PvsNP.EvalPolyTM.polyEval (List.replicate (K + 1) c ++ [a]) n + n + 3)
        (PvsNP.Unflat.cycleKTM n c (K + 1) a (PvsNP.HornerPoly.roundIn a n L))
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate (PvsNP.EvalPolyTM.polyEval
                (List.replicate (K + 1) c ++ [a]) n) hw
              ++ (PvsNP.HornerIter.hzPrefixK n c (K + 1) a ++ L))))) [hz] := by
  rw [← accK_eq_polyEval]
  exact polyEval_full_run_out n c K a L

/-- **`polyEval_full_run_T`**（D20 T 入口版总装）：`roundInT` 入口、`K+2` 拍，
前提 `1 ≤ n`、`1 ≤ a`（`accK_pos` 自持），跑完 `streamEnd` 再扫 `accK+n+3` 步自动 accept。 -/
theorem polyEval_full_run_T (n c K a : ℕ) (L : List ΓH) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    streamEnd.halted
      (streamEnd.run (PvsNP.HornerIter.accK n c (K + 2) a + n + 3)
        (PvsNP.Unflat.cycleKTM n c (K + 2) a (PvsNP.LiteralD16.roundInT a n L))) := by
  rw [PvsNP.TEntryD20.cycleKTM_runT n c K a L hn ha]
  exact PvsNP.StreamEnd.streamEnd_accepts_roundInT _ _ _

/-! ## 4. 小例（真跑） -/

example : (streamEnd.run 2 (cfH 0 [] [hz])).state = 9 := by decide
example : streamEnd.run 4 (cfH 0 [] ([hw, hx] ++ [hz])) = cfH 9 [hz, hx, hw] [] := by decide
example : streamEnd.halted (streamEnd.run 4 (cfH 0 [] ([hw, hw] ++ [hz]))) := by decide

#print axioms scan_list_single
#print axioms streamEnd_accepts_roundIn
#print axioms accK_eq_polyEval
#print axioms polyEval_full_run
#print axioms polyEval_full_run_T

end TEntryD21
end PvsNP
