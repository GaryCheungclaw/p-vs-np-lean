import PvsNP.PadCount
import PvsNP.BlankContract

/-!
# E26 · 把 E25 的计数层接到 `iterStep` / `runFK` / `streamEnd`

E25 给了三件工具：`run_pad_count`（单台 TM 整跑程精确）、`pad_comp`（复合计数相加，
本文件的折叠等价于它的一行展开）、`pad_inj` / 尾巴长度对齐。本文件把

* 「`iterStep` 一拍 = `mulU → roundMove → addU → 模板重发` 四段」的计数拼出来
  （`iterStep_pad_count`，`Eiter a n c X` 显式四段相加）；
* 沿 `runFK` 折叠（`runFK_pad_count`，`cntFK n cs a X` 递归相加）；
* 再与 `streamEnd` 拼成整趟（`full_pad_count`）；
* 与 `polyEvalFull_run` 的 `pad (hz^j) evalOut` 用**右带长度**对齐，得
  **`seamThenEval_count_run`**：`j = k − cntFull`，`cntFull` 显式。

`mulU` 那一相的**闭式**（`cnt mulU (mulSteps a n) (roundIn a n L) = a*n`）见
`NOTES_E26_CNTMULU.md`：小参数 `a,b ≤ 3` 已逐点实测确认（值恰为 `a*b`），但解析
证明要逐相归纳读头位置（E24 §4.1 判定的体力活），本轮**未落**；本文件定理不依赖它，
`E` 以 `cnt` 形式出现，闭式代入即得数值。

零 sorry / 零 admit；未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace PadCountMulU

open Classical
open PvsNP.HeadTM3
open PvsNP.PadCount

set_option synthInstance.maxSize 4000

variable {Q Γ : Type} [DecidableEq Q]

/-! ## 1. `cnt` 对整跑程可加 -/

/-- 四段尾部长度减法链：`k - a - b - c - d = k - (((a+b)+c)+d)`。 -/
theorem sub_chain4 (k a b c d : ℕ) : k - a - b - c - d = k - (((a + b) + c) + d) := by
  omega

/-- 跑程拼接：`cnt` 相加（后半段数在中间配置上）。 -/
theorem cnt_run_add (M : TM Q Γ) (n₁ n₂ : ℕ) (c : Cfg Q Γ) :
    cnt M (n₁ + n₂) c = cnt M n₁ c + cnt M n₂ (M.run n₁ c) := by
  induction n₁ generalizing c with
  | zero =>
    have hr : M.run 0 c = c := rfl
    rw [Nat.zero_add, hr]
    simp [cnt]
  | succ k ih =>
    have hrun : M.run (k + 1) c = M.run k (M.step c) := rfl
    rw [Nat.succ_add, cnt_succ, cnt_succ, ih (M.step c), hrun, Nat.add_right_comm]

/-! ## 2. 一拍 `iterStep` 的计数（四段相加） -/

/-- 一拍的四段计数：`mulU` + `roundMove` + `addU` + 模板重发，各在自己入口上数。 -/
noncomputable def Eiter (a n c : ℕ) (X : Cfg ℕ ΓH) : ℕ :=
  cnt MulU.mulU (MulU.mulSteps a n) X
  + cnt (RoundMove.roundMove c) (RoundMove.roundMoveSteps (a * n) c)
      (MulU.mulU.run (MulU.mulSteps a n) X)
  + cnt AddU.addU (AddU.addSteps (a * n) c)
      ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c)
        (MulU.mulU.run (MulU.mulSteps a n) X))
  + cnt (TmplReemit.tmplReemit n) (RoundMove.roundMoveSteps (a * n + c) n)
      (AddU.addU.run (AddU.addSteps (a * n) c)
        ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c)
          (MulU.mulU.run (MulU.mulSteps a n) X)))

/-- `run_pad_count` 的 `blank = hz` 特化（本文件的垫片一律是 `hz`）。 -/
theorem run_pad_count_hz (M : TM ℕ ΓH) (hb : M.blank = hz) (m : ℕ) (c : Cfg ℕ ΓH) (j : ℕ) :
    M.run m (TailForms.pad (List.replicate j hz) c)
      = TailForms.pad (List.replicate (j - cnt M m c) hz) (M.run m c) := by
  rw [← hb]
  exact run_pad_count M m c j

/-- **一拍精确计数**：`iterStep` 掉格量 = `Eiter a n c X`（与尾巴长度无关）。
逐段用 `run_pad_count`，尾部长度减法累加（= `pad_comp` 的一行展开）。 -/
theorem iterStep_pad_count (a n c : ℕ) (X : Cfg ℕ ΓH) (k : ℕ) :
    HornerIter.iterStep a n c (TailForms.pad (List.replicate k hz) X)
      = TailForms.pad (List.replicate (k - Eiter a n c X) hz)
          (HornerIter.iterStep a n c X) := by
  unfold HornerIter.iterStep Eiter
  rw [run_pad_count_hz MulU.mulU rfl (MulU.mulSteps a n) X k]
  rw [run_pad_count_hz (RoundMove.roundMove c) rfl (RoundMove.roundMoveSteps (a * n) c)
        (MulU.mulU.run (MulU.mulSteps a n) X)
        (k - cnt MulU.mulU (MulU.mulSteps a n) X)]
  rw [run_pad_count_hz AddU.addU rfl (AddU.addSteps (a * n) c)
        ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c)
          (MulU.mulU.run (MulU.mulSteps a n) X))
        (k - cnt MulU.mulU (MulU.mulSteps a n) X
          - cnt (RoundMove.roundMove c) (RoundMove.roundMoveSteps (a * n) c)
              (MulU.mulU.run (MulU.mulSteps a n) X))]
  rw [run_pad_count_hz (TmplReemit.tmplReemit n) rfl (RoundMove.roundMoveSteps (a * n + c) n)
        (AddU.addU.run (AddU.addSteps (a * n) c)
          ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c)
            (MulU.mulU.run (MulU.mulSteps a n) X)))
        (k - cnt MulU.mulU (MulU.mulSteps a n) X
          - cnt (RoundMove.roundMove c) (RoundMove.roundMoveSteps (a * n) c)
              (MulU.mulU.run (MulU.mulSteps a n) X)
          - cnt AddU.addU (AddU.addSteps (a * n) c)
              ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c)
                (MulU.mulU.run (MulU.mulSteps a n) X)))]
  rw [sub_chain4]

/-! ## 3. 沿 `runFK` 折叠 -/

/-- `runFK` 的累计计数（逐拍递归相加）。 -/
noncomputable def cntFK (n : ℕ) : List ℕ → ℕ → Cfg ℕ ΓH → ℕ
  | [], _, _ => 0
  | c :: cs, a, X => Eiter a n c X + cntFK n cs (a * n + c) (HornerIter.iterStep a n c X)

/-- **`K` 拍精确计数**：`runFK` 掉格量 = `cntFK n cs a X`（与尾巴长度无关）。 -/
theorem runFK_pad_count (n : ℕ) :
    ∀ (cs : List ℕ) (a : ℕ) (X : Cfg ℕ ΓH) (k : ℕ),
      CoeffPerRound.runFK n cs a (TailForms.pad (List.replicate k hz) X)
        = TailForms.pad (List.replicate (k - cntFK n cs a X) hz)
            (CoeffPerRound.runFK n cs a X)
  | [], a, X, k => by
    show TailForms.pad (List.replicate k hz) X
      = TailForms.pad (List.replicate (k - 0) hz) X
    rw [Nat.sub_zero]
  | c :: cs, a, X, k => by
    have hstep := iterStep_pad_count a n c X k
    have hrec := runFK_pad_count n cs (a * n + c) (HornerIter.iterStep a n c X)
      (k - Eiter a n c X)
    show CoeffPerRound.runFK n cs (a * n + c)
        (HornerIter.iterStep a n c (TailForms.pad (List.replicate k hz) X))
      = TailForms.pad (List.replicate (k - (Eiter a n c X
          + cntFK n cs (a * n + c) (HornerIter.iterStep a n c X))) hz)
          (CoeffPerRound.runFK n cs (a * n + c) (HornerIter.iterStep a n c X))
    rw [hstep, hrec, Nat.sub_sub]

/-! ## 4. 收尾相 + 整趟对齐：`j = k - E` -/

/-- 整趟（`runFK` + `streamEnd`）的计数。 -/
noncomputable def cntFull (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) : ℕ :=
  cntFK n cs a (EvalTail.roundInT a n L' [])
  + cnt StreamEnd.streamEnd (CoeffPerRound.accFK n cs a + n + 3)
      (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' []))

/-- 无尾（`k = 0`）整趟 = `evalOut`（`polyEvalFull_run` 的 `k = 0` 特例）。 -/
theorem full_nil_evalOut (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) :
    StreamEnd.streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
        (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' []))
      = BlankContract.evalOut n cs a L' := by
  obtain ⟨j, hj, h⟩ := BlankContract.polyEvalFull_run n cs a L' 0
  have hj0 : j = 0 := Nat.le_zero.mp hj
  rw [hj0] at h
  simpa [TailForms.pad, List.replicate_zero] using h.1

/-- **整趟精确计数**：入口 `roundInT … (hz^k)` 跑完 = `pad (hz^{k - cntFull}) evalOut`。 -/
theorem full_pad_count (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) (k : ℕ) :
    StreamEnd.streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
        (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' (List.replicate k hz)))
      = TailForms.pad (List.replicate (k - cntFull n cs a L') hz)
          (BlankContract.evalOut n cs a L') := by
  rw [BlankContract.roundInT_blank_pad a n L' k]
  rw [runFK_pad_count n cs a (EvalTail.roundInT a n L' []) k]
  rw [run_pad_count_hz StreamEnd.streamEnd rfl (CoeffPerRound.accFK n cs a + n + 3)
    (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' []))
    (k - cntFK n cs a (EvalTail.roundInT a n L' []))]
  rw [full_nil_evalOut, Nat.sub_sub]
  rfl

/-- **`seamThenEval_count_run`**：整趟跑完，出口尾巴长度 **恰为 `k - E`**，
`E = cntFull n cs a L'`（各段 `cnt` 之和，显式）。与 `polyEvalFull_run`
（只给 `∃ j ≤ k`）对同一趟跑程，故两处 `j` 必相等。 -/
theorem seamThenEval_count_run (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) (k : ℕ) :
    ∃ j ≤ k,
      StreamEnd.streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
          (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' (List.replicate k hz)))
        = TailForms.pad (List.replicate j hz) (BlankContract.evalOut n cs a L')
      ∧ j = k - cntFull n cs a L' := by
  obtain ⟨j, hj, hrun, -, -⟩ := BlankContract.polyEvalFull_run n cs a L' k
  refine ⟨j, hj, hrun, ?_⟩
  have h2 := full_pad_count n cs a L' k
  have hright : List.replicate j hz
      = List.replicate (k - cntFull n cs a L') hz := by
    have hc := congrArg (fun c : Cfg ℕ ΓH => c.right) (hrun.symm.trans h2)
    simpa [TailForms.pad, BlankContract.evalOut_def] using hc
  have hlen := congrArg List.length hright
  simp only [List.length_replicate] at hlen
  omega

/-- 推论：`E = k` ⇒ 尾巴一根不剩（`j = 0`）。 -/
theorem seamThenEval_count_run_exhaust (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) (k : ℕ)
    (hE : cntFull n cs a L' = k) :
    ∃ j ≤ k, j = 0 ∧
      StreamEnd.streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
          (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' (List.replicate k hz)))
        = TailForms.pad (List.replicate j hz) (BlankContract.evalOut n cs a L') := by
  obtain ⟨j, hj, hrun, hje⟩ := seamThenEval_count_run n cs a L' k
  exact ⟨j, hj, by rw [hje, hE, Nat.sub_self], hrun⟩

/-! ## 5. 接口自检 -/

#check @cnt_run_add
#check @iterStep_pad_count
#check @runFK_pad_count
#check @full_pad_count
#check @seamThenEval_count_run
#print axioms iterStep_pad_count
#print axioms runFK_pad_count
#print axioms seamThenEval_count_run

end PadCountMulU
end PvsNP
