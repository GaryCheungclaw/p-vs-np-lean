import PvsNP.SliceFamilyAssembly2
import PvsNP.SliceFamilyFrontSpace2
import PvsNP.ChainFrontUnary

/-!
# L66 · 前端空间账 `hPsp` 的打包

`SliceFamilyAssembly2`（L64）的 `wholeChain_space_le_max` / `SliceFamilySpace` 的
`sliceMachineForAll_space` 都留了一个 `hPsp` 槽：前端机
`frontTM = (HTM c₀ c₁).seq CT` 跑完 `frontSteps` 步时的带子要装进 `|x|^e`。
本文件把这个槽**真填**（零 sorry / 零 admit），并给出显式的 `e`。

| 名字 | 内容 |
|---|---|
| `HTM_run_exact` | 站 `H` 的**精确出口格局**（`B^{n+1} Z 1^{c₀+c₁n} ␣`），`CT` 段起点 |
| `step_pad_gap` / `run_pad_space_le` | **远端空白的空间账**：带子多 `p+q` 格空白 ⇒ 跑 `j` 步后只多 `≤ p+q` |
| `PspB` / `PspC` / `PspC'` / `PspE` | 预算与**显式的 `e`** |
| `front2_space` | `HTM ▸ CT` 从 `oneEntry n` 起全程 `≤ PspB` |
| `frontTM_space` | **整前端** `unary ▸ (H ▸ CT)` 从 `init x` 起全程 `≤ PspB` |
| `hPsp` | 终点版：`≤ |x|^e + e`（`e = PspE c0 c1 csp ksp`） |
| `hPsp_pow` | `2 ≤ |x|` 时 `+e` 吸进指数：`≤ |x|^(e+1)` |
| `wholeChain_space_le_max_psp` | 逐字喂给 L64 的槽（`A := PspB`） |

⚠️ 两个诚实的边界（详见 `NOTES_L66_HPSP.md`）：

1. `CT` 的段实际从 **加宽带子** `B^{n+1} Z` 起步（`H` 的出口），不是 `oneEntry m`；
   `run_pad_space_le` 把它桥成 `+ (n+1)`。所以 `CT` 那半只需证**窄带子**版本。
2. L64 字面的 `hPsp` 形状是 `≤ |x|^e`（无 `+e`）。它在 `|x| ≤ 1` 时**可证伪**
   （`space ≥ 1 > 0 = |x|^e`，`e ≥ 1`），本文件给的是 `≤ |x|^e + e`（全 `x` 真）。
-/

namespace PvsNP
namespace SliceFamilyPsp

open PvsNP.EnumChainFull (Triple ofTap tap PaddedTape ChainFront entryTape)
open PvsNP.SliceFamilyFront (Station oneEntry frontTM frontSteps frontCard initTriple)
open PvsNP.SliceFamilyH (HTM HStation hHSteps hSteps KHh KHh_eq MQ MA markTM cleanTM hTM)
open PvsNP.SliceFamilyH (zz oo markStation hStation cleanTM_run polyEval_pair)
open PvsNP.SliceFamilyFrontSpace2
open PvsNP.ChainFrontUnary (unaryTM unarySteps unaryTM_run)
open PvsNP.EvalPolyTM (polyEval)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

local instance instDE_MQMA (c0 c1 : ℕ) : DecidableEq (MQ c1 ⊕ MA c0) :=
  inferInstance

local instance instDE_Hstate (c0 c1 : ℕ) :
    DecidableEq ((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10) := inferInstance

/-- **站 `H` 的精确出口带**：`hHSteps` 步后是 `B^{n+1} Z 1^{c₀+c₁n} ␣`（左带全空白）。

与 `HTM_run_end_space` 的差别：那边只留了 `space`，这里留**整个格局**
（喂 `CT` 段的起点 / 空间搬运用）。 -/
theorem HTM_run_exact (c0 c1 n : ℕ) :
    (HTM c0 c1).run (hHSteps c0 c1 n) (ofTap (HTM c0 c1).start (oneEntry n))
      = ⟨(HTM c0 c1).accept, List.replicate (n + 1) none, zz,
          List.replicate (c0 + c1 * n) oo ++ [none]⟩ := by
  have hMsafe : ∀ j < (n + 3) + 1 + hSteps c0 c1 n,
      ¬ (markTM.seq (hTM c0 c1)).halted
        ((markTM.seq (hTM c0 c1)).run j
          (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n))) :=
    fun j hj => SliceFamilyFrontSpace2.not_halted_comp markStation (hStation c0 c1) n j hj
  have hacc : ((markTM.seq (hTM c0 c1)).run ((n + 3) + 1 + hSteps c0 c1 n)
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n))).state
      = (markTM.seq (hTM c0 c1)).accept := by
    rw [markHM_run_exact]
    rfl
  have hseq := TM.seq_run_append_cfg_free (M := markTM.seq (hTM c0 c1)) (N := cleanTM) rfl
    (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)) ((n + 3) + 1 + hSteps c0 c1 n)
    (2 * n + 4 + (2 * (c0 + c1 * n) + 4)) hMsafe hacc
  rw [markHM_run_exact c0 c1 n] at hseq
  dsimp only at hseq
  have hb2 : (⟨(cleanTM).start, List.replicate n none ++ [zz], zz,
      List.replicate (c0 + c1 * n) oo ++ [zz]⟩ : Cfg (Fin 10) (Option Bool))
      = ⟨0, List.replicate n none ++ [zz], zz,
          List.replicate (c0 + c1 * n) oo ++ [zz]⟩ := rfl
  rw [hb2, cleanTM_run n (c0 + c1 * n)] at hseq
  have hinit : (⟨Sum.inl (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).state,
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).left,
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).head,
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).right⟩ :
        Cfg (((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10)) (Option Bool))
      = ofTap ((markTM.seq (hTM c0 c1)).seq cleanTM).start (oneEntry n) := rfl
  rw [show HTM c0 c1 = (markTM.seq (hTM c0 c1)).seq cleanTM from rfl,
    show hHSteps c0 c1 n
      = ((n + 3) + 1 + hSteps c0 c1 n) + 1
        + (2 * n + 4 + (2 * (c0 + c1 * n) + 4)) from rfl,
    ← hinit, hseq]
  rfl

/-! ## 2. 远端空白搬运：单步空间差

`run_padded`（`EnumChainFull`）说的是「带子只差远端空白」这个**形状**沿轨迹保持；
这里要的是**空间**版本：`t'` 比 `t` 在远端多 `p`/`q` 格空白时，跑 `j` 步后
`space(t') ≤ space(t) + p + q`。关键事实：多出来的空白只会被**消耗**（机器走到
远端空白时，`t` 那台要多占一格、`t'` 那台只是把已有的空白走掉），总量不增。 -/

/-- **单步**：远端多 `p`/`q` 格空白，走一步后新的空白量 `p' + q' ≤ p + q`。

六个方向 / 边界情形逐一算：`stay` 不变；`right` 走进 `q` 格空白时消耗一格；
`left` 同理（消耗 `p`）；`nil` 边界靠 `M.blank = none` 对齐。 -/
theorem step_pad_gap {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (hbl : M.blank = none)
    (s : Q) (l r : List (Option Bool)) (hd : Option Bool) (p q : ℕ) :
    ∃ p' q', (M.step (⟨s, l ++ List.replicate p none, hd,
          r ++ List.replicate q none⟩ : Cfg Q (Option Bool))).state
        = (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))).state ∧
      (M.step (⟨s, l ++ List.replicate p none, hd,
          r ++ List.replicate q none⟩ : Cfg Q (Option Bool))).left
        = (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))).left
            ++ List.replicate p' none ∧
      (M.step (⟨s, l ++ List.replicate p none, hd,
          r ++ List.replicate q none⟩ : Cfg Q (Option Bool))).head
        = (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))).head ∧
      (M.step (⟨s, l ++ List.replicate p none, hd,
          r ++ List.replicate q none⟩ : Cfg Q (Option Bool))).right
        = (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))).right
            ++ List.replicate q' none ∧
      p' + q' ≤ p + q := by
  by_cases h : M.halted (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))
  · have h' : M.halted (⟨s, l ++ List.replicate p none, hd,
        r ++ List.replicate q none⟩ : Cfg Q (Option Bool)) := h
    rw [TM.step_of_halted M h, TM.step_of_halted M h']
    exact ⟨p, q, rfl, rfl, rfl, rfl, le_rfl⟩
  · have h' : ¬ M.halted (⟨s, l ++ List.replicate p none, hd,
        r ++ List.replicate q none⟩ : Cfg Q (Option Bool)) := h
    rw [TM.step]
    rw [ite_eq_right h']
    rw [TM.step]
    rw [ite_eq_right h]
    dsimp only
    cases hdir : (M.δ s hd).2.2 with
    | stay =>
      exact ⟨p, q, rfl, rfl, rfl, rfl, le_rfl⟩
    | right =>
      cases r with
      | nil =>
        cases q with
        | zero =>
          exact ⟨p, 0, rfl, rfl, rfl, rfl, by omega⟩
        | succ q =>
          exact ⟨p, q, rfl, rfl, hbl.symm, rfl, by omega⟩
      | cons b r' =>
        exact ⟨p, q, rfl, rfl, rfl, rfl, le_rfl⟩
    | left =>
      cases l with
      | nil =>
        cases p with
        | zero =>
          exact ⟨0, q, rfl, rfl, rfl, rfl, by omega⟩
        | succ p =>
          exact ⟨p, q, rfl, rfl, hbl.symm, rfl, by omega⟩
      | cons b l' =>
        exact ⟨p, q, rfl, rfl, rfl, rfl, le_rfl⟩

/-- **跑 `j` 步**：`space(t') ≤ space(t) + p + q`（`t'` 在远端多 `p`/`q` 格空白）。 -/
theorem run_pad_space_le {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) (j : ℕ) :
    ∀ (s : Q) (l r : List (Option Bool)) (hd : Option Bool) (p q : ℕ),
      (M.run j (ofTap s ⟨l ++ List.replicate p none, hd, r ++ List.replicate q none⟩)).space
        ≤ (M.run j (ofTap s ⟨l, hd, r⟩)).space + p + q := by
  induction j with
  | zero =>
    intro s l r hd p q
    simp only [TM.run, ofTap, Cfg.space, List.length_append, List.length_replicate]
    omega
  | succ j ih =>
    intro s l r hd p q
    change (M.run j (M.step (⟨s, l ++ List.replicate p none, hd,
        r ++ List.replicate q none⟩ : Cfg Q (Option Bool)))).space
      ≤ (M.run j (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool)))).space + p + q
    obtain ⟨p', q', hst, hl', hhd', hr', hle⟩ := step_pad_gap M hbl s l r hd p q
    cases hb : (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))) with
    | mk s1 l1 hd1 r1 =>
      rw [hb] at hst hl' hhd' hr'
      have hstep : (M.step (⟨s, l ++ List.replicate p none, hd,
          r ++ List.replicate q none⟩ : Cfg Q (Option Bool)))
          = ⟨s1, l1 ++ List.replicate p' none, hd1, r1 ++ List.replicate q' none⟩ := by
        rw [Cfg.mk.injEq]
        exact ⟨hst, hl', hhd', hr'⟩
      rw [hstep]
      have hIH := ih s1 l1 r1 hd1 p' q'
      simp only [ofTap] at hIH ⊢
      omega

/-! ## 3. 前端空间预算：`PspB` 与显式的 `e` -/

/-- **前端全程空间预算**：`unary`（`n+2`）+ `H`（`n+c₀+c₁n+3`）+ `CT`（`csp·m + ksp + (n+1)`）。

`CT` 那一半的最后 `+(n+1)` 是 `H` 出口带比 `oneEntry m` 多出的左端空白
（`H` 的出口就是 `B^{n+1} Z 1^m Z`，见 `HTM_run_exact`），它只能靠
「`CT` 从加宽带子起步 ≤ 从窄带子起步 + 空白量」搭桥（§2）。 -/
def PspB (c0 c1 csp ksp n : ℕ) : ℕ :=
  (n + 2) + (n + c0 + c1 * n + 3) + (csp * (c0 + c1 * n) + ksp + (n + 1))

/-- 线性系数：`PspB ≤ PspC · n + PspC'` 里的 `C`。 -/
def PspC (c1 csp : ℕ) : ℕ := c1 + csp * c1 + 4

/-- 常数项：`PspB ≤ PspC · n + PspC'` 里的 `C'`。 -/
def PspC' (c0 csp ksp : ℕ) : ℕ := c0 + csp * c0 + ksp + 7

/-- **显式的 `e`**：`hPsp` 那句 `≤ |x|^e + e` 里的指数。 -/
def PspE (c0 c1 csp ksp : ℕ) : ℕ := PspC c1 csp + PspC' c0 csp ksp

theorem csp_distrib (c0 c1 csp n : ℕ) :
    csp * (c0 + c1 * n) = csp * c0 + csp * c1 * n := by ring

/-- `PspB` 是线性的：`≤ PspC · n + PspC'`。 -/
theorem PspB_le (c0 c1 csp ksp n : ℕ) :
    PspB c0 c1 csp ksp n ≤ PspC c1 csp * n + PspC' c0 csp ksp := by
  have h := csp_distrib c0 c1 csp n
  unfold PspB PspC PspC'
  have h2 : (c1 + csp * c1 + 4) * n = c1 * n + csp * c1 * n + 4 * n := by ring
  generalize c0 + (c1 * n) = A at *
  omega

/-! ## 4. 算术：线性 ≤ `n^e + e`（`e = C + C'`） -/

/-- `C · n ≤ n^C`（`n ≥ 2`）。 -/
theorem mul_le_pow_self (C : ℕ) : ∀ n : ℕ, 2 ≤ n → C * n ≤ n ^ C := by
  induction C with
  | zero =>
    intro n _
    simp
  | succ C ih =>
    intro n hn
    cases C with
    | zero =>
      simpa using hn
    | succ C' =>
      have h1 : (C' + 1) * n ≤ n ^ (C' + 1) := ih n hn
      have h2 : n ≤ n ^ (C' + 1) := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ (C' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (C' + 1 + 1) * n = (C' + 1) * n + n := by ring
      calc (C' + 1 + 1) * n = (C' + 1) * n + n := h3
        _ ≤ n ^ (C' + 1) + n ^ (C' + 1) := by omega
        _ = 2 * n ^ (C' + 1) := by ring
        _ ≤ n * n ^ (C' + 1) := by nlinarith
        _ = n ^ (C' + 1 + 1) := by rw [pow_succ]; ring

/-- **线性 ≤ 幂加常数**：`C · n + C' ≤ n^(C+C') + (C+C')`（`1 ≤ C`，小 `n` 由 `+C+C'` 兜住）。 -/
theorem linear_le_pow_add {C C' n : ℕ} (hC : 1 ≤ C) :
    C * n + C' ≤ n ^ (C + C') + (C + C') := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have hz : (0 : ℕ) ^ (C + C') = 0 := Nat.zero_pow (by omega)
      rw [hz, Nat.mul_zero]
      omega
    · rw [Nat.one_pow]
      omega
  · have h1 : C * n ≤ n ^ C := mul_le_pow_self C n hn
    have h2 : n ^ C ≤ n ^ (C + C') := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-! ## 5. 内层：`HTM ▸ CT` 从 `oneEntry n` 起的全程空间 -/

theorem front2_space {QCT : Type} [DecidableEq QCT] (c0 c1 csp ksp : ℕ)
    (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCTblank : CT.blank = none)
    (hCTsp : ∀ (m j : ℕ), j ≤ ctsteps m →
      ((CT.run j (ofTap CT.start (oneEntry m))).space) ≤ csp * m + ksp)
    (n : ℕ) :
    ∀ i ≤ hHSteps c0 c1 n + 1 + ctsteps (polyEval [c0, c1] n),
      (((HTM c0 c1).seq CT).run i
        (ofTap ((HTM c0 c1).seq CT).start (oneEntry n))).space
        ≤ PspB c0 c1 csp ksp n := by
  have hbl : (HTM c0 c1).blank = CT.blank := by
    rw [(HStation c0 c1).blank_none, hCTblank]
  refine seq_space_of_parts (HTM c0 c1) CT hbl (oneEntry n)
    (List.replicate (n + 1) none) zz (List.replicate (c0 + c1 * n) oo ++ [none])
    (HTM_run_exact c0 c1 n) ?_ ?_ ?_
  · intro j hj
    exact SliceFamilyFrontSpace2.not_halted_of_station (HStation c0 c1) n j hj
  · intro i hi
    have h := HTM_space c0 c1 n i hi
    have h2 := csp_distrib c0 c1 csp n
    unfold PspB
    omega
  · intro j hj
    have h1 : (CT.run j (ofTap CT.start (⟨[] ++ List.replicate (n + 1) none, zz,
        (List.replicate (c0 + c1 * n) oo ++ [none]) ++ List.replicate 0 none⟩ : Triple))).space
        ≤ (CT.run j (ofTap CT.start
          (⟨[], zz, List.replicate (c0 + c1 * n) oo ++ [none]⟩ : Triple))).space
          + (n + 1) + 0 :=
      run_pad_space_le CT hCTblank j CT.start []
        (List.replicate (c0 + c1 * n) oo ++ [none]) zz (n + 1) 0
    have h2 := hCTsp (polyEval [c0, c1] n) j hj
    rw [polyEval_pair] at h2
    have h2' : (CT.run j (ofTap CT.start
        (⟨[], zz, List.replicate (c0 + c1 * n) oo ++ [none]⟩ : Triple))).space
        ≤ csp * (c0 + c1 * n) + ksp := h2
    calc (CT.run j (⟨CT.start, List.replicate (n + 1) none, zz,
            List.replicate (c0 + c1 * n) oo ++ [none]⟩ : Cfg QCT (Option Bool))).space
        = (CT.run j (ofTap CT.start (⟨[] ++ List.replicate (n + 1) none, zz,
            (List.replicate (c0 + c1 * n) oo ++ [none]) ++ List.replicate 0 none⟩ : Triple))).space :=
          by simp [ofTap]
      _ ≤ (CT.run j (ofTap CT.start (⟨[], zz,
            List.replicate (c0 + c1 * n) oo ++ [none]⟩ : Triple))).space + (n + 1) := by
          simpa using h1
      _ ≤ (csp * (c0 + c1 * n) + ksp) + (n + 1) := by omega
      _ ≤ PspB c0 c1 csp ksp n := by
          unfold PspB
          omega

/-! ## 6. 整前端：`unary ▸ (H ▸ CT)` 从 `init x` 起的全程空间 -/

theorem frontTM_space {QCT : Type} [DecidableEq QCT] (c0 c1 csp ksp : ℕ)
    (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCTblank : CT.blank = none)
    (hCTsp : ∀ (m j : ℕ), j ≤ ctsteps m →
      ((CT.run j (ofTap CT.start (oneEntry m))).space) ≤ csp * m + ksp)
    (x : List Bool) :
    ∀ i ≤ frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x,
      ((frontTM (HTM c0 c1) CT).run i ((frontTM (HTM c0 c1) CT).init x)).space
        ≤ PspB c0 c1 csp ksp x.length := by
  have hIn : ofTap unaryTM.start (initTriple (frontTM (HTM c0 c1) CT) x) = unaryTM.init x := by
    rw [show frontTM (HTM c0 c1) CT = unaryTM.seq ((HTM c0 c1).seq CT) from rfl,
      PvsNP.SliceFamilyFront.initTriple_seq, ← PvsNP.SliceFamilyFront.init_ofTap]
  have hbl' : ((HTM c0 c1).seq CT).blank = none := (HStation c0 c1).blank_none
  have hmain : ∀ i ≤ unarySteps x + 1
      + (hHSteps c0 c1 x.length + 1 + ctsteps (polyEval [c0, c1] x.length)),
      ((unaryTM.seq ((HTM c0 c1).seq CT)).run i
        (ofTap (unaryTM.seq ((HTM c0 c1).seq CT)).start
          (initTriple (frontTM (HTM c0 c1) CT) x))).space
        ≤ PspB c0 c1 csp ksp x.length := by
    refine seq_space_of_parts unaryTM ((HTM c0 c1).seq CT) ?_
      (initTriple (frontTM (HTM c0 c1) CT) x) [] (some false)
      (List.replicate x.length (some true) ++ [none]) ?_ ?_ ?_ ?_
    · rw [hbl']
      rfl
    · rw [hIn]
      exact PvsNP.ChainFrontUnary.unaryTM_run x
    · intro j hj
      rw [hIn]
      have hs := PvsNP.SliceFamilyFront.unaryInitStation.safe x j hj
      rw [← PvsNP.SliceFamilyFront.init_ofTap unaryTM x] at hs
      intro hh
      rcases hh with hh | hh
      · exact hs.1 hh
      · exact hs.2 hh
    · intro i hi
      rw [hIn]
      have h := SliceFamilyFrontSpace2.unaryTM_space x i hi
      unfold PspB
      omega
    · intro j hj
      exact front2_space c0 c1 csp ksp CT hCTblank hCTsp x.length j hj
  intro i hi
  rw [PvsNP.SliceFamilyFront.init_ofTap (frontTM (HTM c0 c1) CT) x]
  exact hmain i hi

/-! ## 7. `hPsp` 槽（终点版）与幂形状 -/

/-- **`hPsp`**（L64 `wholeChain_space_le_max` 的槽）：前端跑完 `frontSteps` 步时
带子装进 `|x|^e + e`，`e = PspE c0 c1 csp ksp`（显式）。 -/
theorem hPsp {QCT : Type} [DecidableEq QCT] (c0 c1 csp ksp : ℕ)
    (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCTblank : CT.blank = none)
    (hCTsp : ∀ (m j : ℕ), j ≤ ctsteps m →
      ((CT.run j (ofTap CT.start (oneEntry m))).space) ≤ csp * m + ksp)
    (x : List Bool) :
    ((frontTM (HTM c0 c1) CT).run (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
      ((frontTM (HTM c0 c1) CT).init x)).space
      ≤ x.length ^ PspE c0 c1 csp ksp + PspE c0 c1 csp ksp := by
  have h := frontTM_space c0 c1 csp ksp CT hCTblank hCTsp x
    (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x) le_rfl
  have hB := PspB_le c0 c1 csp ksp x.length
  have hL := linear_le_pow_add (C := PspC c1 csp) (C' := PspC' c0 csp ksp)
    (n := x.length) (by unfold PspC; omega)
  unfold PspE
  omega

/-- **`hPsp`（裸幂形状）**：`|x| ≥ 2` 时 `+e` 吸进指数：`≤ |x|^(e+1)`。 -/
theorem hPsp_pow {QCT : Type} [DecidableEq QCT] (c0 c1 csp ksp : ℕ)
    (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCTblank : CT.blank = none)
    (hCTsp : ∀ (m j : ℕ), j ≤ ctsteps m →
      ((CT.run j (ofTap CT.start (oneEntry m))).space) ≤ csp * m + ksp)
    {x : List Bool} (hx : 2 ≤ x.length) :
    ((frontTM (HTM c0 c1) CT).run (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
      ((frontTM (HTM c0 c1) CT).init x)).space
      ≤ x.length ^ (PspE c0 c1 csp ksp + 1) := by
  have h3 := hPsp c0 c1 csp ksp CT hCTblank hCTsp x
  have he : PspE c0 c1 csp ksp ≤ x.length ^ PspE c0 c1 csp ksp := by
    have h2 := mul_le_pow_self (PspE c0 c1 csp ksp) x.length hx
    have h4 : PspE c0 c1 csp ksp ≤ PspE c0 c1 csp ksp * x.length := by
      have : 0 < PspE c0 c1 csp ksp + 1 := Nat.succ_pos _
      nlinarith
    omega
  calc ((frontTM (HTM c0 c1) CT).run (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
        ((frontTM (HTM c0 c1) CT).init x)).space
      ≤ x.length ^ PspE c0 c1 csp ksp + PspE c0 c1 csp ksp := h3
    _ ≤ x.length ^ PspE c0 c1 csp ksp + x.length ^ PspE c0 c1 csp ksp := by omega
    _ = 2 * x.length ^ PspE c0 c1 csp ksp := by ring
    _ ≤ x.length * x.length ^ PspE c0 c1 csp ksp := by nlinarith
    _ = x.length ^ (PspE c0 c1 csp ksp + 1) := by rw [pow_succ, Nat.mul_comm]

/-! ## 8. 装进 L64 的槽（逐字对 `wholeChain_space_le_max`） -/

/-- **整链空间账（本文件填 `hPsp`）**：`wholeChain_space_le_max`（L64）直接吃
`A := PspB c0 c1 csp ksp |x|`；`hPsp` 那一槽由 `frontTM_space` 自动封。
`hCsp`（链段）仍是参数（L59 的 handoff 版里它也自动填）。 -/
theorem wholeChain_space_le_max_psp {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (c0 c1 csp ksp : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hCTsp : ∀ (m j : ℕ), j ≤ ctsteps m →
      ((CT.run j (ofTap CT.start (oneEntry m))).space) ≤ csp * m + ksp)
    {x : List Bool} {s C : ℕ}
    (hCsp : ∀ j ≤ s, ((PvsNP.EnumChain.chainTM B l.length).run j
      ⟨(PvsNP.EnumChain.chainTM B l.length).start,
        ((frontTM (HTM c0 c1) CT).run (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
          ((frontTM (HTM c0 c1) CT).init x)).left,
        ((frontTM (HTM c0 c1) CT).run (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
          ((frontTM (HTM c0 c1) CT).init x)).head,
        ((frontTM (HTM c0 c1) CT).run (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
          ((frontTM (HTM c0 c1) CT).init x)).right⟩).space ≤ C) :
    ∀ t ≤ frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x + 1 + s,
      (((frontTM (HTM c0 c1) CT).seq (PvsNP.EnumChain.chainTM B l.length)).run t
        (((frontTM (HTM c0 c1) CT).seq (PvsNP.EnumChain.chainTM B l.length)).init x)).space
        ≤ max (PspB c0 c1 csp ksp x.length) C :=
  PvsNP.SliceFamilyAssembly2.wholeChain_space_le_max B l c0 c1 CT hCT
    (frontTM_space c0 c1 csp ksp CT hCT.blank_none hCTsp x
      (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x) le_rfl) hCsp

/-! ## 9. 公理审计 -/

#print axioms HTM_run_exact
#print axioms step_pad_gap
#print axioms run_pad_space_le
#print axioms PspB_le
#print axioms linear_le_pow_add
#print axioms front2_space
#print axioms frontTM_space
#print axioms hPsp
#print axioms hPsp_pow
#print axioms wholeChain_space_le_max_psp

end SliceFamilyPsp
end PvsNP
