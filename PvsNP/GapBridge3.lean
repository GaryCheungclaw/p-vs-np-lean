import PvsNP.GapBridgeN
import PvsNP.Search5Run

/-!
# T3 · `bridge3`：命中之后把三段连抄进格区（一条定理）

`pullSeg`（一次抄一段，`GapBridge.ps_run`）和 `markN i`（抄写之间把下一个 `z` 标成 `t`，
`GapBridgeN.markN_run1/2`）拼成一台机器：

```
bridge3 = pullSeg ▸ markN 1 ▸ pullSeg ▸ markN 2 ▸ pullSeg
```

**为什么中间的 `markN` 是 1、2 而不是 0、1、2**：`ps_run` 的出口把源段左边界那个 `t`
还原成 `z`，于是第 2 次进入 `pullSeg` 时游标右边已经是
`w^(P₁-k₁-2) ++ A ++ z₁ ++ seg₁ ++ z₂ ++ seg₂ ++ …`——**第一个 `z`（`z₁`）不是该标的那个**，
它后面还跟着已经抄过的 `seg₁`。所以第 2 次要「跳过 1 组 `z`+`o`-串」再标（= `markN 1`），
第 3 次要跳过 2 组（= `markN 2`）。`markN 0`（「紧挨材料的那个 `z`」）在这条链里用不上，
但仍是 `markN (i)` 的 `i = 0` 实例（单段场景要用）。

## 逐字结论（`bridge3_run`）

```
入口 ⟨inl(inl(inl(inl 0))), L, x,
        w^P ++ A ++ t :: (o^(k₁+1) ++ z :: (o^(k₂+1) ++ z :: (o^(k₃+1) ++ z :: R)))⟩
出口 ⟨inr 8, s :: (o^(k₃+1) ++ (s :: (o^(k₂+1) ++ (s :: (o^(k₁+1) ++ L))))), x, …⟩
```

前提：`OZW A`、`NoZ A`、`k₁+3 ≤ P`、`k₂+3 ≤ P-(k₁+1)-1`、`k₃+3 ≤ P-(k₁+1)-1-(k₂+1)-1`。

判据：零 sorry、零新 axiom（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace GapBridge3

open PvsNP Lookup GapBridge GapBridgeN

set_option maxHeartbeats 8000000
set_option autoImplicit false
set_option linter.unusedVariables false

/-- 前两台：`pullSeg ▸ markN 1`。 -/
def m1 : TM (Fin 10 ⊕ ℕ) ΓL := pullSeg.seq (markN 1)

/-- 前三台：`(pullSeg ▸ markN 1) ▸ pullSeg`。 -/
def m2 : TM ((Fin 10 ⊕ ℕ) ⊕ Fin 10) ΓL := m1.seq pullSeg

/-- 前五台：`((pullSeg ▸ markN 1) ▸ pullSeg) ▸ markN 2`。 -/
def m3 : TM (((Fin 10 ⊕ ℕ) ⊕ Fin 10) ⊕ ℕ) ΓL := m2.seq (markN 2)

/-- 三段连抄机：`pullSeg ▸ markN 1 ▸ pullSeg ▸ markN 2 ▸ pullSeg`（左结合）。 -/
def bridge3 : TM ((((Fin 10 ⊕ ℕ) ⊕ Fin 10) ⊕ ℕ) ⊕ Fin 10) ΓL := m3.seq pullSeg

/-- 抄一段的步数（`ps_run` 的显式步数）。 -/
def tSeg (P k : ℕ) (A : List ΓL) : ℕ :=
  (k + 1) * (2 * P + 2 * A.length + 8) + (2 * P + 2 * A.length + 7)

/-- 标一个 `z` 的步数（`markN_run1` 的显式步数）。 -/
def tMark1 (P k₁ : ℕ) (A : List ΓL) : ℕ :=
  2 * ((List.replicate (P - (k₁ + 1) - 1) w ++ A).length + (k₁ + 2)) + 5

/-- 标一个 `z` 的步数（`markN_run2` 的显式步数）。 -/
def tMark2 (P k₁ k₂ : ℕ) (A : List ΓL) : ℕ :=
  2 * ((List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) w ++ A).length +
    (k₁ + 2) + (k₂ + 2)) + 5

/-! ## 1. 第 1 段：`pullSeg`（抄 `seg₁`）+ `markN 1`（标 `z₂`） -/

/-- `bridge3` 的前两段：抄 `seg₁`、把 `z₂` 标成 `t`，停在 `markN 1` 的接受态（`3`）。 -/
theorem bridge3_g1 (P k₁ k₂ k₃ : ℕ) (A L R : List ΓL) (hA : OZW A) (hzA : NoZ A)
    (h1 : k₁ + 3 ≤ P) :
    m1.run
        (tSeg P k₁ A + 1 + tMark1 P k₁ A)
        ⟨Sum.inl 0, L, x,
          List.replicate P w ++ A ++ t ::
            (List.replicate (k₁ + 1) o ++ z ::
              (List.replicate (k₂ + 1) o ++ z ::
                (List.replicate (k₃ + 1) o ++ z :: R)))⟩
      = ⟨Sum.inr 3, s :: (List.replicate (k₁ + 1) o ++ L), x,
          List.replicate (P - (k₁ + 1) - 1) w ++ A ++ z ::
            (List.replicate (k₁ + 1) o ++ t ::
              (List.replicate (k₂ + 1) o ++ z ::
                (List.replicate (k₃ + 1) o ++ z :: R)))⟩ ∧
      ∀ i < tSeg P k₁ A + 1 + tMark1 P k₁ A,
        (m1.run i
            ⟨Sum.inl 0, L, x,
              List.replicate P w ++ A ++ t ::
                (List.replicate (k₁ + 1) o ++ z ::
                  (List.replicate (k₂ + 1) o ++ z ::
                    (List.replicate (k₃ + 1) o ++ z :: R)))⟩).state
          ≠ Sum.inr (markN 1).accept ∧
        (m1.run i
            ⟨Sum.inl 0, L, x,
              List.replicate P w ++ A ++ t ::
                (List.replicate (k₁ + 1) o ++ z ::
                  (List.replicate (k₂ + 1) o ++ z ::
                    (List.replicate (k₃ + 1) o ++ z :: R)))⟩).state
          ≠ Sum.inr (markN 1).reject := by
  have hM : NoZ (List.replicate (P - (k₁ + 1) - 1) w ++ A) :=
    NoZ_append (NoZ_rep_w _) hzA
  have hxM : NoX (List.replicate (P - (k₁ + 1) - 1) w ++ A) :=
    NoX_of_OZW (OZW_append (OZW_rep_w _) hA)
  exact Search5Run.seq_round pullSeg (markN 1) rfl
    ⟨0, L, x, List.replicate P w ++ A ++ t ::
      (List.replicate (k₁ + 1) o ++ z ::
        (List.replicate (k₂ + 1) o ++ z :: (List.replicate (k₃ + 1) o ++ z :: R)))⟩
    (tSeg P k₁ A)
    ⟨8, s :: (List.replicate (k₁ + 1) o ++ L), x,
      List.replicate (P - (k₁ + 1) - 1) w ++ A ++ z ::
        (List.replicate (k₁ + 1) o ++ z ::
          (List.replicate (k₂ + 1) o ++ z :: (List.replicate (k₃ + 1) o ++ z :: R)))⟩
    (by
      rw [tSeg]
      exact ps_run P k₁ A L
        (List.replicate (k₂ + 1) o ++ z ::
          (List.replicate (k₃ + 1) o ++ z :: R)) hA h1)
    (by
      rw [tSeg]
      exact ps_safe P k₁ A L
        (List.replicate (k₂ + 1) o ++ z ::
          (List.replicate (k₃ + 1) o ++ z :: R)) hA h1)
    rfl
    (tMark1 P k₁ A)
    ⟨3, s :: (List.replicate (k₁ + 1) o ++ L), x,
      List.replicate (P - (k₁ + 1) - 1) w ++ A ++ z ::
        (List.replicate (k₁ + 1) o ++ t ::
          (List.replicate (k₂ + 1) o ++ z ::
            (List.replicate (k₃ + 1) o ++ z :: R)))⟩
    (by
      rw [tMark1]
      rw [show (markN 1).start = (0 : ℕ) from rfl]
      simpa [List.cons_append, List.append_assoc, List.replicate_succ, List.length_append,
          List.length_replicate]
        using markN_run1 (M := List.replicate (P - (k₁ + 1) - 1) w ++ A) hM hxM
          o (List.replicate k₁ o) (by decide) (NoZ_rep_o k₁) (by decide)
          (NoX_of_OZW (OZW_rep_o k₁)) (s :: (List.replicate (k₁ + 1) o ++ L)) o (by decide)
          (List.replicate k₂ o ++ z :: (List.replicate (k₃ + 1) o ++ z :: R)))
    (by
      rw [tMark1]
      rw [show (markN 1).start = (0 : ℕ) from rfl, show (markN 1).accept = (3 : ℕ) from rfl,
        show (markN 1).reject = (4 : ℕ) from rfl]
      simpa [List.cons_append, List.append_assoc, List.replicate_succ, List.length_append,
          List.length_replicate]
        using markN_safe1 (M := List.replicate (P - (k₁ + 1) - 1) w ++ A) hM hxM
          o (List.replicate k₁ o) (by decide) (NoZ_rep_o k₁) (by decide)
          (NoX_of_OZW (OZW_rep_o k₁)) (s :: (List.replicate (k₁ + 1) o ++ L)) o (by decide)
          (List.replicate k₂ o ++ z :: (List.replicate (k₃ + 1) o ++ z :: R)))


/-- `z :: o^n` 也是格区材料（`OZW`）。 -/
theorem OZW_z_rep_o (n : ℕ) : OZW (z :: List.replicate n o) := by
  have h := OZW_append OZW_single_z (OZW_rep_o n)
  simpa [List.singleton_append] using h


/-- 形状重整：`seg` 连同它的左边界 `z` 并进材料（`A` → `A ++ z :: seg`）。 -/
theorem reshape1 (W A : List ΓL) (zz : ΓL) (B T : List ΓL) :
    W ++ A ++ zz :: (B ++ T) = W ++ (A ++ zz :: B) ++ T := by
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  rfl

/-! ## 2. 第 2 段：`pullSeg`（抄 `seg₂`）——`seg₁` 连同它的左边界 `z₁` 都并进「材料」 -/

/-- `bridge3` 的前三段：抄 `seg₁`、标 `z₂`、抄 `seg₂`，停在 `pullSeg` 的接受态（`8`）。 -/
theorem bridge3_g2 (P k₁ k₂ k₃ : ℕ) (A L R : List ΓL) (hA : OZW A) (hzA : NoZ A)
    (h1 : k₁ + 3 ≤ P) (h2 : k₂ + 3 ≤ P - (k₁ + 1) - 1) :
    m2.run
        (tSeg P k₁ A + 1 + tMark1 P k₁ A + 1 +
          tSeg (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o))
        ⟨Sum.inl (Sum.inl 0), L, x,
          List.replicate P w ++ A ++ t ::
            (List.replicate (k₁ + 1) o ++ z ::
              (List.replicate (k₂ + 1) o ++ z ::
                (List.replicate (k₃ + 1) o ++ z :: R)))⟩
      = ⟨Sum.inr 8,
          s :: (List.replicate (k₂ + 1) o ++
            (s :: (List.replicate (k₁ + 1) o ++ L))), x,
          List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) w ++
            (A ++ z :: List.replicate (k₁ + 1) o) ++ z ::
            (List.replicate (k₂ + 1) o ++ z ::
              (List.replicate (k₃ + 1) o ++ z :: R))⟩ ∧
      ∀ i < tSeg P k₁ A + 1 + tMark1 P k₁ A + 1 +
          tSeg (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o),
        (m2.run i
            ⟨Sum.inl (Sum.inl 0), L, x,
              List.replicate P w ++ A ++ t ::
                (List.replicate (k₁ + 1) o ++ z ::
                  (List.replicate (k₂ + 1) o ++ z ::
                    (List.replicate (k₃ + 1) o ++ z :: R)))⟩).state
          ≠ Sum.inr pullSeg.accept ∧
        (m2.run i
            ⟨Sum.inl (Sum.inl 0), L, x,
              List.replicate P w ++ A ++ t ::
                (List.replicate (k₁ + 1) o ++ z ::
                  (List.replicate (k₂ + 1) o ++ z ::
                    (List.replicate (k₃ + 1) o ++ z :: R)))⟩).state
          ≠ Sum.inr pullSeg.reject := by
  have hA2 : OZW (A ++ z :: List.replicate (k₁ + 1) o) :=
    OZW_append hA (OZW_z_rep_o _)
  have hg1 := bridge3_g1 P k₁ k₂ k₃ A L R hA hzA h1
  exact Search5Run.seq_round m1 pullSeg rfl
    ⟨Sum.inl 0, L, x,
      List.replicate P w ++ A ++ t ::
        (List.replicate (k₁ + 1) o ++ z ::
          (List.replicate (k₂ + 1) o ++ z ::
            (List.replicate (k₃ + 1) o ++ z :: R)))⟩
    (tSeg P k₁ A + 1 + tMark1 P k₁ A)
    ⟨Sum.inr 3,
      s :: (List.replicate (k₁ + 1) o ++ L), x,
      List.replicate (P - (k₁ + 1) - 1) w ++ A ++ z ::
        (List.replicate (k₁ + 1) o ++ t ::
          (List.replicate (k₂ + 1) o ++ z ::
            (List.replicate (k₃ + 1) o ++ z :: R)))⟩
    hg1.1
    hg1.2
    rfl
    (tSeg (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o))
    ⟨8,
      s :: (List.replicate (k₂ + 1) o ++
        (s :: (List.replicate (k₁ + 1) o ++ L))), x,
      List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) w ++
        (A ++ z :: List.replicate (k₁ + 1) o) ++ z ::
        (List.replicate (k₂ + 1) o ++ z ::
          (List.replicate (k₃ + 1) o ++ z :: R))⟩
    (by
      rw [tSeg, show pullSeg.start = (0 : Fin 10) from rfl, reshape1]
      exact ps_run (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o)
        (s :: (List.replicate (k₁ + 1) o ++ L))
        (List.replicate (k₃ + 1) o ++ z :: R) hA2 h2)
    (by
      rw [tSeg, show pullSeg.start = (0 : Fin 10) from rfl,
        show pullSeg.accept = (8 : Fin 10) from rfl, show pullSeg.reject = (9 : Fin 10) from rfl,
        reshape1]
      exact ps_safe (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o)
        (s :: (List.replicate (k₁ + 1) o ++ L))
        (List.replicate (k₃ + 1) o ++ z :: R) hA2 h2)

/-! ## 3. 第 3 段：`markN 2`（标 `z₃`，要跳过 `z₁ ++ seg₁` 和 `z₂ ++ seg₂` 两组） -/

/-- `bridge3` 的前五台：三段的第三个标记已补好，停在 `markN 2` 的接受态（`4`）。 -/
theorem bridge3_g3 (P k₁ k₂ k₃ : ℕ) (A L R : List ΓL) (hA : OZW A) (hzA : NoZ A)
    (h1 : k₁ + 3 ≤ P) (h2 : k₂ + 3 ≤ P - (k₁ + 1) - 1)
    (h3 : k₃ + 3 ≤ P - (k₁ + 1) - 1 - (k₂ + 1) - 1) :
    m3.run
        (tSeg P k₁ A + 1 + tMark1 P k₁ A + 1 +
          tSeg (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o) + 1 +
          tMark2 P k₁ k₂ A)
        ⟨Sum.inl (Sum.inl (Sum.inl 0)), L, x,
          List.replicate P w ++ A ++ t ::
            (List.replicate (k₁ + 1) o ++ z ::
              (List.replicate (k₂ + 1) o ++ z ::
                (List.replicate (k₃ + 1) o ++ z :: R)))⟩
      = ⟨Sum.inr 4,
          s :: (List.replicate (k₂ + 1) o ++
            (s :: (List.replicate (k₁ + 1) o ++ L))), x,
          List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) w ++ A ++ z ::
            (List.replicate (k₁ + 1) o ++ z ::
              (List.replicate (k₂ + 1) o ++ t ::
                (List.replicate (k₃ + 1) o ++ z :: R)))⟩ ∧
      ∀ i < tSeg P k₁ A + 1 + tMark1 P k₁ A + 1 +
          tSeg (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o) + 1 +
          tMark2 P k₁ k₂ A,
        (m3.run i
            ⟨Sum.inl (Sum.inl (Sum.inl 0)), L, x,
              List.replicate P w ++ A ++ t ::
                (List.replicate (k₁ + 1) o ++ z ::
                  (List.replicate (k₂ + 1) o ++ z ::
                    (List.replicate (k₃ + 1) o ++ z :: R)))⟩).state
          ≠ Sum.inr (markN 2).accept ∧
        (m3.run i
            ⟨Sum.inl (Sum.inl (Sum.inl 0)), L, x,
              List.replicate P w ++ A ++ t ::
                (List.replicate (k₁ + 1) o ++ z ::
                  (List.replicate (k₂ + 1) o ++ z ::
                    (List.replicate (k₃ + 1) o ++ z :: R)))⟩).state
          ≠ Sum.inr (markN 2).reject := by
  have hM2 : NoZ (List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) w ++ A) :=
    NoZ_append (NoZ_rep_w _) hzA
  have hxM2 : NoX (List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) w ++ A) :=
    NoX_of_OZW (OZW_append (OZW_rep_w _) hA)
  have hg2 := bridge3_g2 P k₁ k₂ k₃ A L R hA hzA h1 h2
  exact Search5Run.seq_round m2 (markN 2) rfl
    ⟨Sum.inl (Sum.inl 0), L, x,
      List.replicate P w ++ A ++ t ::
        (List.replicate (k₁ + 1) o ++ z ::
          (List.replicate (k₂ + 1) o ++ z ::
            (List.replicate (k₃ + 1) o ++ z :: R)))⟩
    (tSeg P k₁ A + 1 + tMark1 P k₁ A + 1 +
      tSeg (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o))
    ⟨Sum.inr 8,
      s :: (List.replicate (k₂ + 1) o ++
        (s :: (List.replicate (k₁ + 1) o ++ L))), x,
      List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) w ++
        (A ++ z :: List.replicate (k₁ + 1) o) ++ z ::
        (List.replicate (k₂ + 1) o ++ z ::
          (List.replicate (k₃ + 1) o ++ z :: R))⟩
    hg2.1
    hg2.2
    rfl
    (tMark2 P k₁ k₂ A)
    ⟨4,
      s :: (List.replicate (k₂ + 1) o ++
        (s :: (List.replicate (k₁ + 1) o ++ L))), x,
      List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) w ++ A ++ z ::
        (List.replicate (k₁ + 1) o ++ z ::
          (List.replicate (k₂ + 1) o ++ t ::
            (List.replicate (k₃ + 1) o ++ z :: R)))⟩
    (by
      rw [tMark2, show (markN 2).start = (0 : ℕ) from rfl, ← reshape1]
      simpa [List.cons_append, List.append_assoc, List.replicate_succ, List.length_append,
          List.length_replicate]
        using markN_run2 (M := List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) w ++ A)
          hM2 hxM2 o (List.replicate k₁ o) (by decide) (NoZ_rep_o k₁) (by decide)
          (NoX_of_OZW (OZW_rep_o k₁)) o (List.replicate k₂ o) (by decide) (NoZ_rep_o k₂)
          (by decide) (NoX_of_OZW (OZW_rep_o k₂))
          (s :: (List.replicate (k₂ + 1) o ++ (s :: (List.replicate (k₁ + 1) o ++ L)))) o
          (by decide) (List.replicate k₃ o ++ z :: R))
    (by
      rw [tMark2, show (markN 2).start = (0 : ℕ) from rfl,
        show (markN 2).accept = (4 : ℕ) from rfl, show (markN 2).reject = (5 : ℕ) from rfl,
        ← reshape1]
      simpa [List.cons_append, List.append_assoc, List.replicate_succ, List.length_append,
          List.length_replicate]
        using markN_safe2 (M := List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) w ++ A)
          hM2 hxM2 o (List.replicate k₁ o) (by decide) (NoZ_rep_o k₁) (by decide)
          (NoX_of_OZW (OZW_rep_o k₁)) o (List.replicate k₂ o) (by decide) (NoZ_rep_o k₂)
          (by decide) (NoX_of_OZW (OZW_rep_o k₂))
          (s :: (List.replicate (k₂ + 1) o ++ (s :: (List.replicate (k₁ + 1) o ++ L)))) o
          (by decide) (List.replicate k₃ o ++ z :: R))


/-! ## 3.5 最后一段的入口变体（形状与 `markN_run2` 的出口逐字对齐，省掉大项上的结合律重写） -/

/-- `z` 领头也还是格区材料。 -/
theorem OZW_z_cons {B : List ΓL} (hB : OZW B) : OZW (z :: B) := by
  have h := OZW_append OZW_single_z hB
  simpa [List.singleton_append] using h

/-- `pullSeg` 在「已经躺了两段（`z :: B`、`z :: C`）」的带上抄下一段。 -/
theorem ps_run_after2 (P k : ℕ) (M B C Z : List ΓL) (L : List ΓL)
    (hA : OZW (M ++ z :: (B ++ z :: C))) (hP : k + 3 ≤ P) :
    pullSeg.run (tSeg P k (M ++ z :: (B ++ z :: C)))
        ⟨0, L, x,
          List.replicate P w ++ M ++ z ::
            (B ++ z :: (C ++ t :: (List.replicate (k + 1) o ++ z :: Z)))⟩
      = ⟨8, s :: (List.replicate (k + 1) o ++ L), x,
          List.replicate (P - (k + 1) - 1) w ++ (M ++ z :: (B ++ z :: C)) ++ z ::
            (List.replicate (k + 1) o ++ z :: Z)⟩ := by
  have key := ps_run P k (M ++ z :: (B ++ z :: C)) L Z hA hP
  simpa only [tSeg, List.append_assoc, List.cons_append, List.singleton_append] using key

/-- `ps_safe` 的同款变体（入口形状同上）。 -/
theorem ps_safe_after2 (P k : ℕ) (M B C Z : List ΓL) (L : List ΓL)
    (hA : OZW (M ++ z :: (B ++ z :: C))) (hP : k + 3 ≤ P) :
    ∀ i < tSeg P k (M ++ z :: (B ++ z :: C)),
      (pullSeg.run i ⟨0, L, x,
          List.replicate P w ++ M ++ z ::
            (B ++ z :: (C ++ t :: (List.replicate (k + 1) o ++ z :: Z)))⟩).state
        ≠ (8 : Fin 10) ∧
      (pullSeg.run i ⟨0, L, x,
          List.replicate P w ++ M ++ z ::
            (B ++ z :: (C ++ t :: (List.replicate (k + 1) o ++ z :: Z)))⟩).state
        ≠ (9 : Fin 10) := by
  have key := ps_safe P k (M ++ z :: (B ++ z :: C)) L Z hA hP
  simpa only [tSeg, List.append_assoc, List.cons_append, List.singleton_append] using key

/-! ## 4. 总定理：三段齐进格区 -/


/-- **`bridge3_run`**：命中之后（入口在游标 `x`、右边是 `w^P ++ A ++ t ++ seg₁ ++ z ++ seg₂ ++ z ++ seg₃ ++ z`），
一条定理跑完「抄 `seg₁` → 标 `z₂` → 抄 `seg₂` → 标 `z₃` → 抄 `seg₃`」，
出口格区自左向右是 `seg₃`、`seg₂`、`seg₁` 三摞槽位（每摞前面一个 `s`），头回到 `x`，状态 `8`（接受）。 -/
theorem bridge3_run_safe (P k₁ k₂ k₃ : ℕ) (A L R : List ΓL) (hA : OZW A) (hzA : NoZ A)
    (h1 : k₁ + 3 ≤ P) (h2 : k₂ + 3 ≤ P - (k₁ + 1) - 1)
    (h3 : k₃ + 3 ≤ P - (k₁ + 1) - 1 - (k₂ + 1) - 1) :
    bridge3.run
        (tSeg P k₁ A + 1 + tMark1 P k₁ A + 1 +
          tSeg (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o) + 1 +
          tMark2 P k₁ k₂ A + 1 +
          tSeg (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) k₃
            (A ++ z :: (List.replicate (k₁ + 1) o ++ z :: List.replicate (k₂ + 1) o)))
        ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 10)))), L, x,
          List.replicate P w ++ A ++ t ::
            (List.replicate (k₁ + 1) o ++ z ::
              (List.replicate (k₂ + 1) o ++ z ::
                (List.replicate (k₃ + 1) o ++ z :: R)))⟩
      = ⟨Sum.inr 8,
          s :: (List.replicate (k₃ + 1) o ++
            (s :: (List.replicate (k₂ + 1) o ++
              (s :: (List.replicate (k₁ + 1) o ++ L))))), x,
          List.replicate
              (P - (k₁ + 1) - 1 - (k₂ + 1) - 1 - (k₃ + 1) - 1) w ++
            (A ++ z :: (List.replicate (k₁ + 1) o ++ z :: List.replicate (k₂ + 1) o)) ++
            z :: (List.replicate (k₃ + 1) o ++ z :: R)⟩ ∧
      ∀ i < tSeg P k₁ A + 1 + tMark1 P k₁ A + 1 +
          tSeg (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o) + 1 +
          tMark2 P k₁ k₂ A + 1 +
          tSeg (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) k₃
            (A ++ z :: (List.replicate (k₁ + 1) o ++ z :: List.replicate (k₂ + 1) o)),
        (bridge3.run i
            ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 10)))), L, x,
              List.replicate P w ++ A ++ t ::
                (List.replicate (k₁ + 1) o ++ z ::
                  (List.replicate (k₂ + 1) o ++ z ::
                    (List.replicate (k₃ + 1) o ++ z :: R)))⟩).state
          ≠ Sum.inr pullSeg.accept ∧
        (bridge3.run i
            ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 10)))), L, x,
              List.replicate P w ++ A ++ t ::
                (List.replicate (k₁ + 1) o ++ z ::
                  (List.replicate (k₂ + 1) o ++ z ::
                    (List.replicate (k₃ + 1) o ++ z :: R)))⟩).state
          ≠ Sum.inr pullSeg.reject := by
  have hA3' : OZW (A ++ z :: (List.replicate (k₁ + 1) o ++ z :: List.replicate (k₂ + 1) o)) :=
    OZW_append hA (OZW_z_cons (OZW_append (OZW_rep_o _) (OZW_z_cons (OZW_rep_o _))))
  have hg3 := bridge3_g3 P k₁ k₂ k₃ A L R hA hzA h1 h2 h3
  exact (Search5Run.seq_round
    m3 pullSeg rfl
    ⟨Sum.inl (Sum.inl (Sum.inl 0)), L, x,
      List.replicate P w ++ A ++ t ::
        (List.replicate (k₁ + 1) o ++ z ::
          (List.replicate (k₂ + 1) o ++ z ::
            (List.replicate (k₃ + 1) o ++ z :: R)))⟩
    (tSeg P k₁ A + 1 + tMark1 P k₁ A + 1 +
      tSeg (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o) + 1 +
      tMark2 P k₁ k₂ A)
    ⟨Sum.inr 4,
      s :: (List.replicate (k₂ + 1) o ++
        (s :: (List.replicate (k₁ + 1) o ++ L))), x,
      List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) w ++ A ++ z ::
        (List.replicate (k₁ + 1) o ++ z ::
          (List.replicate (k₂ + 1) o ++ t ::
            (List.replicate (k₃ + 1) o ++ z :: R)))⟩
    hg3.1
    hg3.2
    rfl
    (tSeg (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) k₃
      (A ++ z :: (List.replicate (k₁ + 1) o ++ z :: List.replicate (k₂ + 1) o)))
    ⟨8,
      s :: (List.replicate (k₃ + 1) o ++
        (s :: (List.replicate (k₂ + 1) o ++
          (s :: (List.replicate (k₁ + 1) o ++ L))))), x,
      List.replicate (P - (k₁ + 1) - 1 - (k₂ + 1) - 1 - (k₃ + 1) - 1) w ++
        (A ++ z :: (List.replicate (k₁ + 1) o ++ z :: List.replicate (k₂ + 1) o)) ++
        z :: (List.replicate (k₃ + 1) o ++ z :: R)⟩
    (ps_run_after2 (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) k₃ A
      (List.replicate (k₁ + 1) o) (List.replicate (k₂ + 1) o) R
      (s :: (List.replicate (k₂ + 1) o ++ (s :: (List.replicate (k₁ + 1) o ++ L))))
      hA3' h3)
    (ps_safe_after2 (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) k₃ A
      (List.replicate (k₁ + 1) o) (List.replicate (k₂ + 1) o) R
      (s :: (List.replicate (k₂ + 1) o ++ (s :: (List.replicate (k₁ + 1) o ++ L))))
      hA3' h3))

/-- **`bridge3_run`**：只要命中的那一步（`bridge3_run_safe` 的第一半）。 -/
theorem bridge3_run (P k₁ k₂ k₃ : ℕ) (A L R : List ΓL) (hA : OZW A) (hzA : NoZ A)
    (h1 : k₁ + 3 ≤ P) (h2 : k₂ + 3 ≤ P - (k₁ + 1) - 1)
    (h3 : k₃ + 3 ≤ P - (k₁ + 1) - 1 - (k₂ + 1) - 1) :
    bridge3.run
        (tSeg P k₁ A + 1 + tMark1 P k₁ A + 1 +
          tSeg (P - (k₁ + 1) - 1) k₂ (A ++ z :: List.replicate (k₁ + 1) o) + 1 +
          tMark2 P k₁ k₂ A + 1 +
          tSeg (P - (k₁ + 1) - 1 - (k₂ + 1) - 1) k₃
            (A ++ z :: (List.replicate (k₁ + 1) o ++ z :: List.replicate (k₂ + 1) o)))
        ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 10)))), L, x,
          List.replicate P w ++ A ++ t ::
            (List.replicate (k₁ + 1) o ++ z ::
              (List.replicate (k₂ + 1) o ++ z ::
                (List.replicate (k₃ + 1) o ++ z :: R)))⟩
      = ⟨Sum.inr 8,
          s :: (List.replicate (k₃ + 1) o ++
            (s :: (List.replicate (k₂ + 1) o ++
              (s :: (List.replicate (k₁ + 1) o ++ L))))), x,
          List.replicate
              (P - (k₁ + 1) - 1 - (k₂ + 1) - 1 - (k₃ + 1) - 1) w ++
            (A ++ z :: (List.replicate (k₁ + 1) o ++ z :: List.replicate (k₂ + 1) o)) ++
            z :: (List.replicate (k₃ + 1) o ++ z :: R)⟩ :=
  (bridge3_run_safe P k₁ k₂ k₃ A L R hA hzA h1 h2 h3).1

end GapBridge3
end PvsNP
