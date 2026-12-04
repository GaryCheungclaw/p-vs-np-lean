/-
# E23：`SingleWrapper` 假设在满射编码下不可满足（机器检验的障碍）

主控 E2 车线的猜想（未验证）：

* `PvsNP/PolyNTIMESingle.lean` 的 `NP_subset_PolyNTIME_of_singleWrapper` 只要求
  `hL : CoNPReal.NP L`，而 `PvsNP/NondetTMReal.lean` 的 `NP_semantic_universal`
  说 `CoNPReal.NP L` 对**每个** `L : Formula → Prop` 成立；
* 该定理的结论是 `PolyNTIME (EncodedLang enc L)`；
* 同文件有 `PolyNTIME_ne_top : PolyNTIME ≠ ⊤`。

本文件核实并**证成**这个推论，但修正了其中一处**类型错误**：

> 主控写「若 `enc` 满射，则对任意语言 `L` 都有 `EncodedLang enc L = L`」。

这句话是**不成立的**（甚至不是良型的）：`L : Language = Formula → Prop`，
而 `EncodedLang enc L : Lang = List Bool → Prop`，两边不同型。正确的陈述是
「`L ↦ EncodedLang enc L` 在满射编码下**满射到** `Lang`」，即对每个
`S : List Bool → Prop` 取 `L := fun f => S (enc f)` 便有
`EncodedLang enc L = S`（本文件 `encodedLang_comp_of_surjective`）。
由此仍然得到 `hW ⇒ PolyNTIME = ⊤`，与 `PolyNTIME_ne_top` 矛盾。

## 内容

* §1 `EncodedLang` 的逐点展开与「提升」恒等式；
* §2 一个**具体**的满射编码 `encSurj : Formula → List Bool`（不靠选择公理）；
* §3 主障碍：`SingleWrapperHypothesis enc → PolyNTIME = ⊤`，故满射时假设不成立；
* §4 防退化：非满射时该论证的**关键一步**失效；给出一个**单射但非满射**的
  具体编码 `encInj`，并证明 `EncodedLang encInj ⊤ ≠ ⊤`。

零 `sorry` / `admit` / 新增 `axiom`；公理足迹见 §5。
-/

import PvsNP.PolyNTIMESingle
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bits

set_option autoImplicit false

namespace PvsNP.PolyNTIMESingle

open PvsNP.NondetTMReal
open PvsNP.CoNPReal
open PvsNP.ProofSystemReal

/-! ## 1. `EncodedLang` 的逐点形状 -/

/-- `EncodedLang` 的逐点展开（定义即此，`Iff.rfl`）。 -/
theorem encodedLang_apply (enc : Formula → List Bool) (L : Language) (x : List Bool) :
    EncodedLang enc L x ↔ ∃ f : Formula, enc f = x ∧ L f :=
  Iff.rfl

/-- **满射编码把 `Lang` 上的「拉回」变成满射**：

对每个 `S : List Bool → Prop`，取公式语言 `L := fun f => S (enc f)`，则
`EncodedLang enc L = S`。

这是主控那句「`EncodedLang enc L = L`」的**正确版本**：不是 `= L`（不同型），
而是「`S ↦ EncodedLang enc (S ∘ enc)` 是 `Lang` 上的恒等」。 -/
theorem encodedLang_comp_of_surjective (enc : Formula → List Bool)
    (h : Function.Surjective enc) (S : Lang) :
    EncodedLang enc (fun f : Formula => S (enc f)) = S := by
  funext x
  apply propext
  constructor
  · rintro ⟨f, hf, hS⟩
    rwa [← hf]
  · intro hx
    obtain ⟨f, rfl⟩ := h x
    exact ⟨f, rfl, hx⟩

/-! ## 2. 一个具体的满射 `Formula → List Bool`

`Formula` 含 `var : Nat → Formula`，所以只要造一个满射 `Nat → List Bool` 再复合。

构造：`Nat.pair l v` 解包成 `(l, v)`，把 `v` 的低 `l` 位当作长度 `l` 的位串
（低位在前）。对任意 `x`，取 `n = Nat.pair x.length (bitsVal x)` 即可。
全部构造性是显式的，不用选择公理。 -/

/-- 从 `v` 的低位开始取 `l` 位。 -/
def bitsOfLen : Nat → Nat → List Bool
  | 0, _ => []
  | Nat.succ l, v => v.bodd :: bitsOfLen l v.div2

theorem bitsOfLen_succ (l v : Nat) :
    bitsOfLen (Nat.succ l) v = v.bodd :: bitsOfLen l v.div2 := rfl

/-- 位串的二进制值（低位在前）：`Nat.bit` 正好是「追加一位」。 -/
def bitsVal : List Bool → Nat
  | [] => 0
  | b :: bs => Nat.bit b (bitsVal bs)

/-- 关键往返：`bitsOfLen` 取出 `bitsVal` 的低 `length` 位，得回原串。 -/
theorem bitsOfLen_bitsVal : ∀ x : List Bool, bitsOfLen x.length (bitsVal x) = x
  | [] => rfl
  | b :: bs => by
      have ih := bitsOfLen_bitsVal bs
      have step : bitsOfLen (bs.length + 1) (Nat.bit b (bitsVal bs))
          = (Nat.bit b (bitsVal bs)).bodd ::
              bitsOfLen bs.length ((Nat.bit b (bitsVal bs)).div2) := by
        rw [show bs.length + 1 = Nat.succ bs.length from rfl, bitsOfLen_succ]
      simp only [bitsVal, List.length_cons]
      rw [step, Nat.bodd_bit, Nat.div2_bit, ih]

/-- `Nat → List Bool` 的满射：先 `Nat.unpair` 取（长度，值）。 -/
def decodeBits (n : Nat) : List Bool :=
  bitsOfLen (Nat.unpair n).1 (Nat.unpair n).2

theorem decodeBits_pair (l v : Nat) :
    decodeBits (Nat.pair l v) = bitsOfLen l v := by
  simp [decodeBits, Nat.unpair_pair]

/-- `decodeBits` 满射。 -/
theorem decodeBits_surjective : Function.Surjective decodeBits := by
  intro x
  exact ⟨Nat.pair x.length (bitsVal x), by
    rw [decodeBits_pair, bitsOfLen_bitsVal]⟩

/-- 具体满射编码：`var n` 送到 `decodeBits n`，其余构造子送到 `[]`。 -/
def encSurj : Formula → List Bool
  | .var n => decodeBits n
  | _ => []

/-- `encSurj` 是满射（`var` 已经覆盖整个 `Nat → List Bool` 的像）。 -/
theorem encSurj_surjective : Function.Surjective encSurj := by
  intro x
  refine ⟨Formula.var (Nat.pair x.length (bitsVal x)), ?_⟩
  show decodeBits (Nat.pair x.length (bitsVal x)) = x
  rw [decodeBits_pair, bitsOfLen_bitsVal]

/-! ## 3. 主障碍：满射编码下 `SingleWrapper` 假设不可满足 -/

/-- 主控要证的假设，原样命名。 -/
def SingleWrapperHypothesis (enc : Formula → List Bool) : Prop :=
  ∀ V : CoNPReal.Verifier, CoNPReal.PolyWitnessBound V →
    ∃ W : SingleWrapper V enc, Poly W.q ∧ Poly W.T

/-- **`hW` 蕴含「所有语言都在 `PolyNTIME` 里」**（即 `PolyNTIME = ⊤`）。

推理链：对任意 `S : Lang`，取 `L := fun f => S (enc f)`；
`NP_semantic_universal L` 给出 `NP L`；
`NP_subset_PolyNTIME_of_singleWrapper` 给出 `PolyNTIME (EncodedLang enc L)`；
满射性把 `EncodedLang enc L` 化成 `S`。 -/
theorem polyNTIME_eq_top_of_surjective (enc : Formula → List Bool)
    (h : Function.Surjective enc) (hW : SingleWrapperHypothesis enc) :
    PolyNTIME = ⊤ := by
  funext S
  apply propext
  constructor
  · intro _; trivial
  · intro _
    have hmem : PolyNTIME (EncodedLang enc (fun f : Formula => S (enc f))) :=
      NP_subset_PolyNTIME_of_singleWrapper enc hW (fun f : Formula => S (enc f))
        (NP_semantic_universal (fun f : Formula => S (enc f)))
    rwa [encodedLang_comp_of_surjective enc h S] at hmem

/-- **障碍主定理**：满射编码下，`hW` 与 `PolyNTIME_ne_top` 矛盾。 -/
theorem not_hW_of_surjective (enc : Formula → List Bool)
    (h : Function.Surjective enc) : ¬ SingleWrapperHypothesis enc := by
  intro hW
  exact PolyNTIME_ne_top (polyNTIME_eq_top_of_surjective enc h hW)

/-- 同一结论的「∀-形」陈述（与 `SingleWrapperHypothesis` 定义展开相同）。 -/
theorem not_forall_singleWrapper_of_surjective (enc : Formula → List Bool)
    (h : Function.Surjective enc) :
    ¬ (∀ V : CoNPReal.Verifier, CoNPReal.PolyWitnessBound V →
        ∃ W : SingleWrapper V enc, Poly W.q ∧ Poly W.T) :=
  not_hW_of_surjective enc h

/-- **具体满射实例的推论**：`encSurj` 上 `hW` 不成立。 -/
theorem not_hW_encSurj : ¬ SingleWrapperHypothesis encSurj :=
  not_hW_of_surjective encSurj encSurj_surjective

/-! ## 4. 防退化：非满射时论证**不成立**

障碍的关键一步是 `EncodedLang enc ⊤ = ⊤`。它等价于 `enc` 满射：
`EncodedLang enc (fun _ => True)` 恰是 `enc` 的像（值域）。
所以只要 `enc` 不是满射，这一步就失败，`hW` 不再推出 `PolyNTIME = ⊤`。

这里给出一个**单射但非满射**的具体编码 `encInj`（`f ↦ fcode f 个 false`），
并证明它的 `⊤`-像不是 `⊤`。 -/

/-- `EncodedLang enc ⊤` 就是 `enc` 的值域。 -/
theorem encodedLang_top_eq_range (enc : Formula → List Bool) :
    EncodedLang enc (fun _ => True) = fun x : List Bool => ∃ f : Formula, enc f = x := by
  funext x
  apply propext
  constructor
  · rintro ⟨f, hf, _⟩
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, hf, trivial⟩

/-- 非满射 ⇒ 关键一步失败。 -/
theorem encodedLang_top_ne_top_of_not_surjective (enc : Formula → List Bool)
    (h : ¬ Function.Surjective enc) :
    EncodedLang enc (fun _ => True) ≠ ⊤ := by
  intro heq
  apply h
  intro x
  have hx : EncodedLang enc (fun _ => True) x := by
    rw [heq]
    trivial
  rw [encodedLang_top_eq_range] at hx
  exact hx

/-- 公式的注入编码（模 5 分派构造子）。 -/
def fcode : Formula → Nat
  | .var n => 5 * n
  | .falsum => 1
  | .neg f => 5 * fcode f + 2
  | .conj f g => 5 * (Nat.pair (fcode f) (fcode g)) + 3
  | .disj f g => 5 * (Nat.pair (fcode f) (fcode g)) + 4

theorem fcode_injective : Function.Injective fcode := by
  intro a
  induction a with
  | var n =>
      intro b h
      cases b with
      | var m =>
          simp only [fcode] at h
          have hnm : n = m := by omega
          subst hnm
          rfl
      | falsum => simp only [fcode] at h; omega
      | neg g => simp only [fcode] at h; omega
      | conj g₁ g₂ => simp only [fcode] at h; omega
      | disj g₁ g₂ => simp only [fcode] at h; omega
  | falsum =>
      intro b h
      cases b with
      | var m => simp only [fcode] at h; omega
      | falsum => rfl
      | neg g => simp only [fcode] at h; omega
      | conj g₁ g₂ => simp only [fcode] at h; omega
      | disj g₁ g₂ => simp only [fcode] at h; omega
  | neg f ih =>
      intro b h
      cases b with
      | var m => simp only [fcode] at h; omega
      | falsum => simp only [fcode] at h; omega
      | neg g =>
          simp only [fcode] at h
          have hfg : fcode f = fcode g := by omega
          exact congrArg Formula.neg (ih hfg)
      | conj g₁ g₂ => simp only [fcode] at h; omega
      | disj g₁ g₂ => simp only [fcode] at h; omega
  | conj f g ihf ihg =>
      intro b h
      cases b with
      | var m => simp only [fcode] at h; omega
      | falsum => simp only [fcode] at h; omega
      | neg h' => simp only [fcode] at h; omega
      | conj f' g' =>
          simp only [fcode] at h
          have hp : Nat.pair (fcode f) (fcode g) = Nat.pair (fcode f') (fcode g') := by
            omega
          obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
          rw [ihf h1, ihg h2]
      | disj g₁ g₂ => simp only [fcode] at h; omega
  | disj f g ihf ihg =>
      intro b h
      cases b with
      | var m => simp only [fcode] at h; omega
      | falsum => simp only [fcode] at h; omega
      | neg h' => simp only [fcode] at h; omega
      | conj g₁ g₂ => simp only [fcode] at h; omega
      | disj f' g' =>
          simp only [fcode] at h
          have hp : Nat.pair (fcode f) (fcode g) = Nat.pair (fcode f') (fcode g') := by
            omega
          obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
          rw [ihf h1, ihg h2]

/-- 单射但**非满射**的具体编码：`f ↦ fcode f 个 false`。 -/
def encInj (f : Formula) : List Bool :=
  List.replicate (fcode f) false

theorem encInj_injective : Function.Injective encInj := by
  intro a b h
  apply fcode_injective
  have hlen := congrArg List.length h
  simpa [encInj] using hlen

theorem encInj_not_surjective : ¬ Function.Surjective encInj := by
  intro h
  obtain ⟨f, hf⟩ := h [true]
  have hmem : true ∈ encInj f := by
    rw [hf]
    simp
  simp [encInj] at hmem

/-- 具体见证：`[true]` 不在 `EncodedLang encInj ⊤` 里。 -/
theorem true_not_mem_encodedLang_top_encInj :
    ¬ EncodedLang encInj (fun _ => True) [true] := by
  rintro ⟨f, hf, _⟩
  have hmem : true ∈ encInj f := by
    rw [hf]
    simp
  simp [encInj] at hmem

/-- 非满射实例上，关键一步确实失效：`EncodedLang encInj ⊤ ≠ ⊤`。 -/
theorem encodedLang_top_encInj_ne_top :
    EncodedLang encInj (fun _ => True) ≠ ⊤ :=
  encodedLang_top_ne_top_of_not_surjective encInj encInj_not_surjective

/-! ## 5. 公理足迹 -/

#print axioms encodedLang_apply
#print axioms encodedLang_comp_of_surjective
#print axioms bitsOfLen_bitsVal
#print axioms decodeBits_surjective
#print axioms encSurj_surjective
#print axioms polyNTIME_eq_top_of_surjective
#print axioms not_hW_of_surjective
#print axioms not_forall_singleWrapper_of_surjective
#print axioms not_hW_encSurj
#print axioms encodedLang_top_eq_range
#print axioms encodedLang_top_ne_top_of_not_surjective
#print axioms fcode_injective
#print axioms encInj_injective
#print axioms encInj_not_surjective
#print axioms true_not_mem_encodedLang_top_encInj
#print axioms encodedLang_top_encInj_ne_top

end PvsNP.PolyNTIMESingle
