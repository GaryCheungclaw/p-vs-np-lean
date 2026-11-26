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

set_option autoImplicit false
set_option linter.unusedVariables false

/-- 三段连抄机：`pullSeg ▸ markN 1 ▸ pullSeg ▸ markN 2 ▸ pullSeg`（左结合）。 -/
def bridge3 := (((pullSeg.seq (markN 1)).seq pullSeg).seq (markN 2)).seq pullSeg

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
    (pullSeg.seq (markN 1)).run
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
        ((pullSeg.seq (markN 1)).run i
            ⟨Sum.inl 0, L, x,
              List.replicate P w ++ A ++ t ::
                (List.replicate (k₁ + 1) o ++ z ::
                  (List.replicate (k₂ + 1) o ++ z ::
                    (List.replicate (k₃ + 1) o ++ z :: R)))⟩).state
          ≠ Sum.inr (markN 1).accept ∧
        ((pullSeg.seq (markN 1)).run i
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

end GapBridge3
end PvsNP
