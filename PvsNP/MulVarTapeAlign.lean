import PvsNP.SliceFamilyHof
import PvsNP.SliceFamilyMv
import PvsNP.MulVarStationWire
import PvsNP.UniversalSymRecode

/-!
# L184 · 两件接线小活（不改任何已存在 `.lean`）

## A. 接受带末尾空白数 ↔ `MvSpec` 的空间/形状字段

`SliceFamilyHof.MvSpec` 要求乘变数机 `mv` 的接受出口带在 `PaddedTape` 意义下等于规范带

`⟨[], Z, 1^a ++ [Z] ++ 1^{a·b} ++ [␣]⟩`

而实机（`SliceFamilyMv.mv_run`）的出口右带是 `1^a ++ [Z] ++ 1^{a·b} ++ ␣^k`，
`k` 随分支取 `2`（`a ≥ 1`）或 `b+1`（`a = 0`）——**末尾空白格数不固定，但恒 `≥ 1`**。
`PaddedTape` 只差「远端空白」，故 `k ≥ 1` 就够对齐：多出的 `k-1` 格直接被吃掉。

交付：
| 定理 | 内容 |
|---|---|
| `mvCanonTape` | `MvSpec` 形状字段要求的规范接受带 |
| `pad_absorb_blank` | `␣^k`（`k ≥ 1`）= `[␣] ++ ␣^{k-1}`，塞进规范带的远端 |
| `mv_accept_padded` | 出口带 `1^a Z 1^{ab} ␣^k` 在 `PaddedTape` 下 = 规范带 |
| `mvTM_run_accept` | `mvTM` 的 `mv_run` 换成 `some true/false` 写法（出口带同上形） |
| `mvTM_accept_padded` | `mvTM` 的接受带形已对齐 `MvSpec` 规范带（无假设、实机实例） |
| `mv_spec_of_padded` | **适配器**：机器只交「出口 = `1^a Z 1^{ab} ␣^k`（`k ≥ 1`）」即可拼出整条 `MvSpec` |

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulVarTapeAlign

open PvsNP.EnumChainFull (Triple PaddedTape)
open PvsNP.SliceFamilyHof (MvSpec)
open PvsNP.SliceFamilyH (oo zz bb)
open PvsNP.SliceFamilyMv (mvTM Kmv mvSteps mv_run)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 1. 规范接受带与「末尾空白吸收」 -/

/-- `MvSpec` 形状字段要求的规范接受带：`⟨[], Z, 1^a ++ [Z] ++ 1^{a·b} ++ [␣]⟩`。 -/
abbrev mvCanonTape (a b : ℕ) : Triple :=
  ⟨[], some false,
    List.replicate a (some true) ++ [some false] ++ List.replicate (a * b) (some true)
      ++ [none]⟩

/-- **末尾空白吸收**：`1^a Z 1^{ab} ␣^k`（`k ≥ 1`）与「规范带 ++ `␣^{k-1}`」逐字相等，
即接受带末尾多几格空白挡不住 `PaddedTape` 对齐。 -/
theorem pad_absorb_blank (a b k : ℕ) (hk : 1 ≤ k) :
    List.replicate a (some true) ++ [some false] ++ List.replicate (a * b) (some true)
        ++ List.replicate k none
      = (List.replicate a (some true) ++ [some false] ++ List.replicate (a * b) (some true)
          ++ [none]) ++ List.replicate (k - 1) none := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show k' + 1 - 1 = k' from rfl, List.replicate_succ]
  simp only [List.append_assoc, List.singleton_append]

/-- **接受带形对齐（抽象版）**：出口带 `1^a Z 1^{ab} ␣^k`（`k ≥ 1`）与规范带
`PaddedTape` 等价（左带同为 `[]`，读头同为 `Z`）。 -/
theorem mv_accept_padded (a b k : ℕ) (hk : 1 ≤ k) :
    PaddedTape (mvCanonTape a b)
      ⟨[], some false,
        List.replicate a (some true) ++ [some false] ++ List.replicate (a * b) (some true)
          ++ List.replicate k none⟩ := by
  refine ⟨rfl, 0, k - 1, by simp, ?_⟩
  exact pad_absorb_blank a b k hk

/-! ## 2. 实机 `mvTM` 的接受带形（无假设实例） -/

/-- `mv_run` 的 `some true / some false` 写法：`1^a Z 1^{ab} ␣^k`，其中
`k = (if a = 0 then b+1 else 2)`。 -/
theorem mvTM_run_accept (a b : ℕ) :
    mvTM.run (mvSteps a b)
      ⟨(0 : Fin Kmv), [], some false,
        List.replicate a (some true) ++ [some false] ++ List.replicate b (some true) ++ [none]⟩
    = ⟨(44 : Fin Kmv), [], some false,
        List.replicate a (some true) ++ [some false] ++ List.replicate (a * b) (some true)
          ++ List.replicate (if a = 0 then b + 1 else 2) none⟩ := by
  simpa [oo, zz, List.append_assoc] using mv_run a b

/-- **`mvTM` 的接受带形已对齐 `MvSpec` 规范带**（实机实例、无假设）。 -/
theorem mvTM_accept_padded (a b : ℕ) :
    PaddedTape (mvCanonTape a b)
      ⟨[], some false,
        List.replicate a (some true) ++ [some false] ++ List.replicate (a * b) (some true)
          ++ List.replicate (if a = 0 then b + 1 else 2) none⟩ :=
  mv_accept_padded a b _ (by split <;> omega)

/-! ## 3. `MvSpec` 适配器 -/

/-- **`mv_spec_of_padded`**：一台机器只要满足
「`κ(a+1)(b+1)²+8` 步内接受，出口带 = `1^a Z 1^{ab} ␣^k`，`k ≥ 1`」，
就直接拼出整条 `MvSpec` —— 形状字段由 `pad_absorb_blank` 吃掉多余末尾空白。 -/
theorem mv_spec_of_padded {kmv κ : ℕ} (mv : TM (Fin kmv) (Option Bool))
    (hblank : mv.blank = none)
    (hrun : ∀ a b : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      mv.run (κ * (a + 1) * (b + 1) ^ 2 + 8)
        ⟨mv.start, [], some false,
          List.replicate a (some true) ++ [some false] ++ List.replicate b (some true)
            ++ [none]⟩
        = ⟨mv.accept, [], some false,
          List.replicate a (some true) ++ [some false] ++ List.replicate (a * b) (some true)
            ++ List.replicate k none⟩) :
    MvSpec kmv κ := by
  refine ⟨mv, hblank, fun a b => ?_⟩
  obtain ⟨k, hk, hrunab⟩ := hrun a b
  exact ⟨[], some false, _, hrunab, mv_accept_padded a b k hk⟩

end MulVarTapeAlign
end PvsNP
