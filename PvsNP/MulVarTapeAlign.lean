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


/-! ## 4. （任务 B）`symRecode` 的逐相态计数：`run j` 的精确态 -/

open PvsNP.UnivFinS1 (Ent)
open PvsNP.UnivFinS2 (EntFits padU padU_length)
open PvsNP.UnivFinS10 (Sym6)
open PvsNP.UnivSymRecode (symRecode symIdx symIdx_le phi enc6 blankS
  stepR stepL stepRet stepW0 stepW1 stepRead stepFieldStart stepWriteDone stepRetDone
  walkR_run walkL_run walkL11_run writeOnes_run writeZeros_run writeField_run)

/-- `run 1 = step`（本文件自用）。 -/
theorem run_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

/-- `run (j+1) = step ∘ run j` 的态形式。 -/
theorem state_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (j : ℕ) (c : Cfg Q Γ) :
    (M.run (j + 1) c).state = (M.step (M.run j c)).state := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih => exact ih (M.step c)

/-- 第二坐标不是 `9` 的态绝不等于 `(0,9)`（`(0,9)` 是 `symRecode` 的停机态）。 -/
theorem pair_ne_nine (c t : ℕ) (ht : t ≠ 9) : ((c, t) : ℕ × ℕ) ≠ (0, 9) := by
  intro h
  exact ht (Prod.ext_iff.mp h).2

/-! ### 4.1 逐步态引理（`step` 级，只看态） -/

theorem stepR_state {w c : ℕ} (hc : c ≠ 0) (c₀ : Cfg (ℕ × ℕ) Sym6)
    (hst : c₀.state = ((c, 0) : ℕ × ℕ)) :
    ((symRecode w).step c₀).state = (c - 1, 0) := by
  obtain ⟨st, l, h, r⟩ := c₀
  simp only at hst
  subst hst
  rw [stepR c hc l h r]

theorem stepL_state {w c t : ℕ} (hc : c ≠ 0) (ht0 : t ≠ 0) (ht4 : t ≤ 4)
    (c₀ : Cfg (ℕ × ℕ) Sym6) (hst : c₀.state = ((c, t) : ℕ × ℕ)) :
    ((symRecode w).step c₀).state = (c - 1, t) := by
  obtain ⟨st, l, h, r⟩ := c₀
  simp only at hst
  subst hst
  rw [stepL c t hc ht0 ht4 l h r]

theorem stepRet_state {w c : ℕ} (hc : c ≠ 0) (c₀ : Cfg (ℕ × ℕ) Sym6)
    (hst : c₀.state = ((c, 11) : ℕ × ℕ)) :
    ((symRecode w).step c₀).state = (c - 1, 11) := by
  obtain ⟨st, l, h, r⟩ := c₀
  simp only at hst
  subst hst
  rw [stepRet c hc l h r]

theorem stepW1_state {w c t : ℕ} (hc : c ≠ 0) (ht21 : 21 ≤ t)
    (c₀ : Cfg (ℕ × ℕ) Sym6) (hst : c₀.state = ((c, t) : ℕ × ℕ)) :
    ((symRecode w).step c₀).state = (c - 1, t - 1) := by
  obtain ⟨st, l, h, r⟩ := c₀
  simp only at hst
  subst hst
  rw [stepW1 c t hc ht21 l h r]

theorem stepW0_state {w c : ℕ} (hc : c ≠ 0) (c₀ : Cfg (ℕ × ℕ) Sym6)
    (hst : c₀.state = ((c, 20) : ℕ × ℕ)) :
    ((symRecode w).step c₀).state = (c - 1, 20) := by
  obtain ⟨st, l, h, r⟩ := c₀
  simp only at hst
  subst hst
  rw [stepW0 c hc l h r]

/-! ### 4.2 逐相态计数（`run j` 级） -/

/-- **右走相**（`tag = 0`）：`run j` 的态是 `(n - j, 0)`，`j ≤ n`。 -/
theorem walkR_state {w : ℕ} (k : List Sym6) (x h : Sym6) (l rest : List Sym6) :
    ∀ j, j ≤ k.length + 1 →
      ((symRecode w).run j ⟨(k.length + 1, 0), l, h, k ++ (x :: rest)⟩).state
        = (k.length + 1 - j, 0) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [state_succ]
    rw [stepR_state (c := k.length + 1 - j) (by omega) _ (ih (by omega))]
    rw [show (k.length + 1 - j) - 1 = k.length + 1 - (j + 1) from by omega]

/-- **左走相**（`tag ∈ {2,3,4}`）：`run j` 的态是 `(n - j, t)`，`j ≤ n`。 -/
theorem walkL_state {w : ℕ} (k : List Sym6) (x h : Sym6) (pre' r : List Sym6)
    (t : ℕ) (ht0 : t ≠ 0) (ht4 : t ≤ 4) :
    ∀ j, j ≤ k.length + 1 →
      ((symRecode w).run j ⟨(k.length + 1, t), k ++ (x :: pre'), h, r⟩).state
        = (k.length + 1 - j, t) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [state_succ]
    rw [stepL_state (c := k.length + 1 - j) (t := t) (by omega) ht0 ht4 _ (ih (by omega))]
    rw [show (k.length + 1 - j) - 1 = k.length + 1 - (j + 1) from by omega]

/-- **回走相**（`tag = 11`）：`run j` 的态是 `(n - j, 11)`，`j ≤ n`。 -/
theorem walkL11_state {w : ℕ} (k : List Sym6) (x h : Sym6) (pre' r : List Sym6) :
    ∀ j, j ≤ k.length + 1 →
      ((symRecode w).run j ⟨(k.length + 1, 11), k ++ (x :: pre'), h, r⟩).state
        = (k.length + 1 - j, 11) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [state_succ]
    rw [stepRet_state (c := k.length + 1 - j) (by omega) _ (ih (by omega))]
    rw [show (k.length + 1 - j) - 1 = k.length + 1 - (j + 1) from by omega]

/-- **写 `phi true` 相**（`tag = 20+n-j` 递减）：态 `(C - j, 20 + n - j)`，`j ≤ n`。 -/
theorem writeOnes_state {w : ℕ} (k : List Sym6) (x : Sym6) (C : ℕ)
    (hC : k.length + 1 ≤ C) (l : List Sym6) (h : Sym6) (rest : List Sym6) :
    ∀ j, j ≤ k.length + 1 →
      ((symRecode w).run j ⟨(C, 20 + (k.length + 1)), l, h, k ++ (x :: rest)⟩).state
        = (C - j, 20 + (k.length + 1) - j) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [state_succ]
    rw [stepW1_state (c := C - j) (t := 20 + (k.length + 1) - j) (by omega) (by omega) _
      (ih (by omega))]
    rw [show (C - j) - 1 = C - (j + 1) from by omega,
        show (20 + (k.length + 1) - j) - 1 = 20 + (k.length + 1) - (j + 1) from by omega]

/-- **写 `phi false` 相**（`tag = 20` 不变）：态 `(C - j, 20)`，`j ≤ n`。 -/
theorem writeZeros_state {w : ℕ} (k : List Sym6) (x : Sym6) (C : ℕ)
    (hC : k.length + 1 ≤ C) (l : List Sym6) (h : Sym6) (rest : List Sym6) :
    ∀ j, j ≤ k.length + 1 →
      ((symRecode w).run j ⟨(C, 20), l, h, k ++ (x :: rest)⟩).state = (C - j, 20) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [state_succ]
    rw [stepW0_state (c := C - j) (by omega) _ (ih (by omega))]
    rw [show (C - j) - 1 = C - (j + 1) from by omega]

end MulVarTapeAlign
end PvsNP
