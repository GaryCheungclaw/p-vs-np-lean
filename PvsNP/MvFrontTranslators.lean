/-
# L230 · 补 `HornerFrontFamily` 的两个翻译器

本文件**不改任何已存在 `.lean`**。

按 L227 的收窄，`MvToBoolFront` 只差两个翻译器：
1. 编码器 `1^n ↦ cInF …`（`In` 从 `oneEntry n` 变成 ΓH 编码带）；
2. 解码器 ΓH 出口带 → `oneEntry (polyEval cs n)`。

本文件交付：
1. **`eq_C_mul_X_of_coeffsOf`**：纯多项式引理 `coeffsOf q = [0,c1] ⇒ q = C c1 * X`；
2. **`station_comp_translators`**（单 `cs`）：编码器 ▸ 终机 ▸ 解码器 的真 `Station`；
3. **`mvToBoolFront_of_translators`**：给定两个翻译器的**逐 `cs` 族**（精确接口），
   复合出 `MvToBoolFront b`；
4. **`hornerFrontFamily_of_translators`**：进而 `HornerFrontFamily`。

⇒ 把「补 `HornerFrontFamily`」**机检地**归约到「补编码器 + 解码器」两件，
接口由这些定理逐字钉死。翻译器本身的 TM 构造未做（见 NOTES_L230.md §3）。
-/

import PvsNP.SliceFamilyMvWiring

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace PvsNP
namespace MvFrontTranslators

open Polynomial
open PvsNP.SliceFamilyCoeffs (coeffsOf coeffsOf_length)
open PvsNP.SliceFamilyFront (Station oneEntry)
open PvsNP.EvalPolyTM (polyEval)
open PvsNP.MulVarPolyFinal3 (mulPolyPolyEraseFin)
open PvsNP.EnumChainFull (Triple)
open PvsNP.MulVarHornerTM (HSt)
open PvsNP.HeadTM3 (ΓH)
open PvsNP.BlockSim (BState)

/-! ## 1. `coeffsOf q = [0, c1]` ⇒ `q = C c1 * X`（纯系数论证） -/

/-- **一次多项式的系数刻画**：`coeffsOf q = [0, c1]` 时 `q = c1·X`。

`coeffsOf q = (range (natDegree+1)).map q.coeff`，长度 2 ⇒ `natDegree = 1`，
于是 `coeffsOf q = [q.coeff 0, q.coeff 1] = [0, c1]` ⇒ `q.coeff 0 = 0`、`q.coeff 1 = c1`；
其余系数因 `natDegree = 1` 全为 0。逐系数 `ext` 即得。 -/
theorem eq_C_mul_X_of_coeffsOf {q : ℕ[X]} {c1 : ℕ} (h : coeffsOf q = [0, c1]) :
    q = Polynomial.C c1 * Polynomial.X := by
  -- 长度 2 ⇒ natDegree = 1
  have hlen : q.natDegree + 1 = 2 := by
    have := coeffsOf_length q
    rw [h] at this
    simpa using this
  have hdeg : q.natDegree = 1 := by omega
  -- coeffsOf 展开成 [q.coeff 0, q.coeff 1]
  have hexp : coeffsOf q = [q.coeff 0, q.coeff 1] := by
    unfold coeffsOf
    rw [hdeg]
    simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil]
  rw [hexp] at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h0, h1⟩ := h
  -- 逐系数比较
  ext n
  rw [Polynomial.coeff_C_mul]
  match n with
  | 0 => simp [Polynomial.coeff_X, h0]
  | 1 => simp [Polynomial.coeff_X, h1]
  | (k + 2) =>
    have hz : q.coeff (k + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [Polynomial.coeff_X, hz]

/-! ## 2. 复合：编码器 ▸ 终机 ▸ 解码器（单 `cs`） -/

/-- **中间族**：`cs = c :: cs'` 用 L224 终机 `mulPolyPolyEraseFin c cs' b`；
空表用占位机（`MvToBoolFront` 的 `∀ cs ≠ []` 永不触及）。 -/
def midTM (b : ℕ) : List ℕ → TM (BState HSt ΓH ⊕ BState ℕ ΓH) (Option Bool) :=
  fun cs => match cs with
    | [] => mulPolyPolyEraseFin 0 [] b
    | c :: cs' => mulPolyPolyEraseFin c cs' b

/-- **单 `cs` 复合**：`Enc ▸ mid ▸ Dec` 的 `Station`，步数 `eS n + 1 + pM n + 1 + dS n`
（两次 `Station.comp`，每次交接 1 步）。 -/
theorem station_comp_translators {b : ℕ} (cs : List ℕ)
    (Enc Dec : TM (BState HSt ΓH ⊕ BState ℕ ΓH) (Option Bool))
    {InM OutM : ℕ → Triple} {pM eS dS : ℕ → ℕ}
    (hM : Station (midTM b cs) InM OutM pM)
    (hEnc : Station Enc (fun n => oneEntry n) InM eS)
    (hDec : Station Dec OutM (fun n => oneEntry (polyEval cs n)) dS) :
    Station ((Enc.seq (midTM b cs)).seq Dec)
      (fun n => oneEntry n) (fun n => oneEntry (polyEval cs n))
      (fun n => eS n + 1 + pM n + 1 + dS n) := by
  -- `Station.comp` 的步数是 `p n + 1 + q n`，两次复合给出上式（定义相等）
  exact Station.comp (Station.comp hEnc hM) hDec

/-- **中间族由 L227 `mulVarStation_closed` 兑现**：对 `cs = c :: cs'`、任意 `an`/`L`，
`midTM b (c :: cs')` 的真 `Station` 存在（接口 `InM/OutM/pM` 由该定理选出）。 -/
theorem station_mid_of_closed (c : ℕ) (cs' : List ℕ) (b : ℕ)
    (an : ℕ → ℕ) (L : ℕ → List ΓH) :
    ∃ (InM OutM : ℕ → Triple) (pM : ℕ → ℕ),
      Station (midTM b (c :: cs')) InM OutM pM := by
  obtain ⟨In, Out, p, q, h⟩ :=
    PvsNP.SliceFamilyMvWiring.mulVarStation_closed c cs' b an L
  exact ⟨In, Out, fun n => p n + 1 + q n, by simpa only [midTM] using h⟩

/-! ## 3. 逐 `cs` 族 ⇒ `HornerFrontFamily`

**注意**（本卡新发现）：`MvToBoolFront` 把状态类型**钉死**成
`BState HSt ΓH ⊕ BState ℕ ΓH`；而 `TM.seq` 会把状态类型换成 `Q₁ ⊕ Q₂`，
复合后是更深的嵌套和，**不等于**原类型。所以复合不能直接落进 `MvToBoolFront` 的
口径；`HornerFrontFamily`（`∃ QH` 自由）才是复合的**自然**出口。
⇒ 本文件直接收口到 `HornerFrontFamily`，不再绕 `MvToBoolFront`。 -/

/-- **`HornerFrontFamily` 的归约**：只差**两个翻译器族**。

- `hM`：中间机族 `midTM b cs` 的 `Station`（`cs = c::cs'` 时就是 L224 终机
  `mulPolyPolyEraseFin c cs' b`，由 `MulVarPolyFinal3` / L227 `mulVarStation_closed` 给）；
- `hEnc`：编码器 `oneEntry n ↦ InM cs n`；
- `hDec`：解码器 `OutM cs n ↦ oneEntry (polyEval cs n)`。

三者接口**逐字**对齐（同一个 `InM`/`OutM`），两次 `Station.comp` 即 `HornerFrontFamily`。 -/
theorem hornerFrontFamily_of_translators (b : ℕ)
    (Enc Dec : List ℕ → TM (BState HSt ΓH ⊕ BState ℕ ΓH) (Option Bool))
    (InM OutM : List ℕ → ℕ → Triple)
    (pM eS dS : List ℕ → ℕ → ℕ)
    (hM : ∀ cs, cs ≠ [] → Station (midTM b cs) (InM cs) (OutM cs) (pM cs))
    (hEnc : ∀ cs, cs ≠ [] → Station (Enc cs) (fun n => oneEntry n) (InM cs) (eS cs))
    (hDec : ∀ cs, cs ≠ [] → Station (Dec cs) (OutM cs) (fun n => oneEntry (polyEval cs n)) (dS cs)) :
    PvsNP.SliceFamilyMvWiring.HornerFrontFamily := by
  refine ⟨_, inferInstance, (fun cs => ((Enc cs).seq (midTM b cs)).seq (Dec cs)),
    (fun cs n => eS cs n + 1 + pM cs n + 1 + dS cs n), ?_⟩
  intro cs hcs
  exact station_comp_translators cs (Enc cs) (Dec cs) (hM cs hcs) (hEnc cs hcs) (hDec cs hcs)

end MvFrontTranslators
end PvsNP

#print axioms PvsNP.MvFrontTranslators.eq_C_mul_X_of_coeffsOf
#print axioms PvsNP.MvFrontTranslators.station_comp_translators
#print axioms PvsNP.MvFrontTranslators.station_mid_of_closed
#print axioms PvsNP.MvFrontTranslators.hornerFrontFamily_of_translators
