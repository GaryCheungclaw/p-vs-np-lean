import PvsNP.EvalPolyTM
import PvsNP.CertEnum
import PvsNP.SliceGapCert

/-!
# S2-N72 · 证书枚举的两台一等 `TM`（求值 + 枚举），显式空间/步数界

本卡只做 `InlineCertSearch` 缺的三件里的 ① 和 ②（③ 内联应答不在本文件）：

* ① 算 `m = q.eval |x|` 并 materialize 成一元块；
* ② 枚举 `{0,1}^m`。

## 与既有件的关系（本文件不改任何既有文件）

| 件 | 本文件怎么用 |
|---|---|
| `PvsNP/EvalPolyTM.lean:27` | **已经做完了** ① 的机器本体：`EvalPolyChain.evalPolyTM` 是
  由 `serialTM`（相位串联）压成的一台 `TM (ℕ × ℕ) ΓH`，`evalPolyTM_run` 给出
  出口带形 `ho^{polyEval} ++ [hz]`，`evalPolyTM_space` 给出 `space ≤ 入口 + T`。
  本文件**只重述接口**并把它写成卡片要的形状（显式 `evalPolyTMSteps` + 闭式）。 |
| `PvsNP/CertEnum.lean` | ② 的机器本体：`bitCounterTM`（=`Count.countTM`）走遍 `2^m` 个候选，
  `bitCounter_run/_at/_enum_complete/_space` 已证。本文件把它抬成卡片要的
  `certEnumTM m : TM (Fin 5) (Option Bool)` 并合出「跑完停机 + 全程空间」一条。 |
| `PvsNP/SliceGapCert.lean` | ③ 的账：`certPeak q K n`、`certPeak_le_of_small`、`certPeak_le_pow`。
  本文件 §3 证明**枚举阶段的空间**装得进 `certPeak`。 |

## 诚实边界

* §1 的 `evalPolyTM` 是**既有绿件**，不是本文件新造的；本文件不加新机器，只加接口。
* §3 证的是**空间账**（阶段预算 ≤ `certPeak`），**不是**「机器每步都 ≤ 预算」——
  后者需要逐相的空间上界（仓库现有空间定理只到 `space ≤ 入口 + 步数` 这一档），
  这是明写的卡点，不是含糊其辞。

判据：零 sorry / 零 admit；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP
namespace CertEnumTM

open PvsNP.HeadTM3

/-! ## §1 多项式求值机（重述 `EvalPolyChain.evalPolyTM`）

卡片要 `evalPolyTM (q : Polynomial ℕ)`。仓库里的现成件接收**系数表**（`List ℕ`），
与多项式 `q` 通过 `EvalPolyChain.toPoly` 对接（`toPoly_eval : (toPoly cs).eval n = polyEval cs n`）。 -/

/-- 求值机（系数表版）：读一元 `n`，出口带形 `ho^{polyEval cs n} ++ [hz]`。 -/
abbrev evalPolyTM (coeffs : List ℕ) (n : ℕ) : TM (ℕ × ℕ) ΓH :=
  PvsNP.EvalPolyChain.evalPolyTM coeffs n

/-- 求值机的步数预算：`hornerSteps + decUSteps + 1 + 相数`
（= `evalPolySteps` + 相数；`evalPolySteps` 在 `EvalPolyTM.lean` 里是显式闭式）。 -/
def evalPolyTMSteps (coeffs : List ℕ) (n : ℕ) : ℕ :=
  PvsNP.EvalPolyChain.evalPolySteps coeffs n
    + (PvsNP.EvalPolyChain.phasesOf n coeffs.reverse).length

/-- 相位表的长度：`4·(系数个数) + 1`（每轮 4 相，末轮多一条 `phDec`）。 -/
theorem phasesOf_length (n : ℕ) : ∀ (cs : List ℕ), cs ≠ [] →
    (PvsNP.EvalPolyChain.phasesOf n cs).length = 4 * cs.length + 1
  | [], h => absurd rfl h
  | [c], _ => rfl
  | c :: c' :: rest, _ => by
      have ih := phasesOf_length n (c' :: rest) (by simp)
      unfold PvsNP.EvalPolyChain.phasesOf
      simp only [List.length_cons, ih]
      ring

/-- **§1 正确性**：非空系数表时，机器在 `evalPolyTMSteps` 步内停下，
出口带形是 `ho^{polyEval cs n} ++ [hz]`，相位号 = 相数。 -/
theorem evalPolyTM_correct (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (hne : coeffs ≠ []) :
    ∃ T ≤ evalPolyTMSteps coeffs n,
      (evalPolyTM coeffs n).run T (PvsNP.EvalPolyChain.emb 0 (PvsNP.HornerPoly.roundIn 0 n L))
        = PvsNP.EvalPolyChain.emb (PvsNP.EvalPolyChain.phasesOf n coeffs.reverse).length
            ⟨0, PvsNP.EvalPolyChain.exitLeft n coeffs.reverse 0 L,
             PvsNP.EvalPolyChain.hdH
               (List.replicate (PvsNP.EvalPolyTM.polyEval coeffs n) ho ++ [hz]),
             (List.replicate (PvsNP.EvalPolyTM.polyEval coeffs n) ho ++ [hz]).tail⟩ := by
  obtain ⟨T, hT, hrun⟩ := PvsNP.EvalPolyChain.evalPolyTM_run coeffs n L hne
  refine ⟨T, ?_, hrun⟩
  simp only [evalPolyTMSteps, PvsNP.EvalPolyChain.evalPolySteps]
  omega

/-- **§1 正确性（对多项式 `q` 的版本）**：出口块宽正是 `q.eval n`。 -/
theorem evalPolyTM_correct_q (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (hne : coeffs ≠ []) :
    ∃ T ≤ evalPolyTMSteps coeffs n,
      (evalPolyTM coeffs n).run T (PvsNP.EvalPolyChain.emb 0 (PvsNP.HornerPoly.roundIn 0 n L))
        = PvsNP.EvalPolyChain.emb (PvsNP.EvalPolyChain.phasesOf n coeffs.reverse).length
            ⟨0, PvsNP.EvalPolyChain.exitLeft n coeffs.reverse 0 L,
             PvsNP.EvalPolyChain.hdH
               (List.replicate ((PvsNP.EvalPolyChain.toPoly coeffs).eval n) ho ++ [hz]),
             (List.replicate ((PvsNP.EvalPolyChain.toPoly coeffs).eval n) ho ++ [hz]).tail⟩ := by
  obtain ⟨T, hT, hrun⟩ := evalPolyTM_correct coeffs n L hne
  refine ⟨T, hT, ?_⟩
  rw [hrun, PvsNP.EvalPolyChain.toPoly_eval]

/-- **§1 空间**：任意 `T` 步内 `space ≤ 入口 space + T`（`serialTM` 的单步涨一格）。 -/
theorem evalPolyTM_space_le (coeffs : List ℕ) (n : ℕ) (L : List ΓH) (T : ℕ) :
    ((evalPolyTM coeffs n).run T (PvsNP.EvalPolyChain.emb 0 (PvsNP.HornerPoly.roundIn 0 n L))).space
      ≤ (PvsNP.HornerPoly.roundIn 0 n L).space + T := by
  have h := PvsNP.EvalPolyChain.serialTM_space
    (PvsNP.EvalPolyChain.phasesOf n coeffs.reverse) T
    (PvsNP.EvalPolyChain.emb 0 (PvsNP.HornerPoly.roundIn 0 n L))
  rwa [PvsNP.EvalPolyChain.emb_space] at h

/-- **§1 空间（卡片形状）**：跑到 `evalPolyTMSteps` 步，`space ≤ 入口 + 步数预算`。 -/
theorem evalPolyTM_space (coeffs : List ℕ) (n : ℕ) (L : List ΓH) :
    ((evalPolyTM coeffs n).run (evalPolyTMSteps coeffs n)
        (PvsNP.EvalPolyChain.emb 0 (PvsNP.HornerPoly.roundIn 0 n L))).space
      ≤ (PvsNP.HornerPoly.roundIn 0 n L).space + evalPolyTMSteps coeffs n :=
  evalPolyTM_space_le coeffs n L _

/-- **§1 步数闭式（显式系数）**：
`hornerSteps + 2·(q.eval n) + 2 + 4·(系数个数) + 1`。 -/
theorem evalPolyTMSteps_eq (coeffs : List ℕ) (n : ℕ) (hne : coeffs ≠ []) :
    evalPolyTMSteps coeffs n
      = PvsNP.EvalPolyChain.hornerSteps n coeffs.reverse 0
        + 2 * PvsNP.EvalPolyTM.polyEval coeffs n + 2 + 4 * coeffs.length + 1 := by
  have hlen := phasesOf_length n coeffs.reverse (by simpa using hne)
  have hlen' : coeffs.reverse.length = coeffs.length := List.length_reverse
  simp only [evalPolyTMSteps, PvsNP.EvalPolyChain.evalPolySteps_eq, hlen, hlen']
  omega

/-! ## §2 证书枚举机（`{0,1}^m` 全枚举，跑完停机）

机器本体 = `Count.countTM`（`m` 位二进制计数器，低位在头下、向右进位）。 -/

/-- 枚举机：走遍 `{0,1}^m`，最后一个值之后溢出停机。 -/
abbrev certEnumTM (m : ℕ) : TM (Fin 5) (Option Bool) := PvsNP.bitCounterTM

/-- 入口格局：头在最低位、`m` 个 0。 -/
abbrev certEnumInit (m : ℕ) : Cfg (Fin 5) (Option Bool) := PvsNP.bitCounterInit m

/-- 溢出停机格局（`m+2` 格）。 -/
abbrev certEnumFinal (m : ℕ) : Cfg (Fin 5) (Option Bool) := PvsNP.bitCounterOverflowCfg m

/-- 枚举的步数预算：`2^m · (2m+6)`。 -/
def certEnumSteps (m : ℕ) : ℕ := 2 ^ m * (2 * m + 6)

/-- **§2 停机 + 空间（一条）**：`certEnumSteps m` 步内溢出停机，全程空间 `≤ m+2`。 -/
theorem certEnumTM_halts (m : ℕ) :
    ∃ K ≤ certEnumSteps m,
      (certEnumTM m).run K (certEnumInit m) = certEnumFinal m ∧
      ∀ t ≤ K, ((certEnumTM m).run t (certEnumInit m)).space ≤ m + 2 := by
  obtain ⟨K, hK, hrun⟩ := PvsNP.bitCounter_run m
  exact ⟨K, hK, hrun, fun t ht => PvsNP.bitCounter_space m K hrun ht⟩

/-- **§2 正确性（走遍所有串）**：每个长度 `m` 的位串 `s` 都在 `b2n s · (2m+6)` 步内被走到。 -/
theorem certEnumTM_correct (m : ℕ) (s : List Bool) (hs : s.length = m) :
    ∃ K ≤ PvsNP.Count.b2n s * (2 * m + 6),
      (certEnumTM m).run K (certEnumInit m) = PvsNP.Count.st1 (PvsNP.Count.pack s) :=
  PvsNP.bitCounter_enum_complete m s hs

/-- **§2 正确性（第 `k` 个值）**：`k < 2^m` 时第 `k` 个候选可达，步数 `≤ k(2m+6)`，
且该格局空间恰为 `m+1`（`m` 个写过的格 + 头下一格空白）。 -/
theorem certEnumTM_at (m k : ℕ) (hk : k < 2 ^ m) :
    ∃ (s : List Bool) (K : ℕ), PvsNP.Count.b2n s = k ∧ s.length = m ∧
      K ≤ k * (2 * m + 6) ∧
      (certEnumTM m).run K (certEnumInit m) = PvsNP.Count.st1 (PvsNP.Count.pack s) :=
  PvsNP.bitCounter_at m k hk

/-- 走到第 `k` 个候选时的空间：`≤ m + 2`（由 `m+2` 全程界直接读）。 -/
theorem certEnumTM_at_space (m k : ℕ) (hk : k < 2 ^ m) :
    ∃ (s : List Bool) (K : ℕ), s.length = m ∧ K ≤ k * (2 * m + 6) ∧
      (certEnumTM m).run K (certEnumInit m) = PvsNP.Count.st1 (PvsNP.Count.pack s) ∧
      ((certEnumTM m).run K (certEnumInit m)).space ≤ m + 2 := by
  obtain ⟨s, K, hb, hlen, hK, hrun⟩ := certEnumTM_at m k hk
  refine ⟨s, K, hlen, hK, hrun, ?_⟩
  rw [hrun]
  have hsp : (PvsNP.Count.st1 (PvsNP.Count.pack s)).space ≤ s.length + 2 := by
    cases s with
    | nil => simp [PvsNP.Count.st1, PvsNP.Count.pack, PvsNP.Cfg.space]
    | cons b t =>
        have hlen' : t.length + 1 = m := by simpa using hlen
        simp [PvsNP.Count.st1, PvsNP.Count.pack, PvsNP.Cfg.space]
        omega
  omega

/-! ## §3 拼起来的峰值：`enumPeak ≤ certPeak`

`certPeak q K n`（`SliceGapCert.lean:129`）的四个成分：

```
b := q.eval n, u := b^K + K, W := u + 1
certPeak = (b + 1) + (u + 1) + W + 8·(W + 1)²
```

本文件的两台机器在整个流程里**串行复用**空间，所以峰值 = `max (枚举阶段) (验证阶段)`：

* 枚举阶段：`m + 2 = b + 2`（§2 `certEnumTM_halts`）；
* 验证阶段：验证机带子 `u + 1` + 查询串暂存 `W = u + 1` + 内联应答工作区 `8·(W+1)²`。

`enumPeak` 就是这两段的 `max`，下面证明它装得进 `certPeak`。 -/

/-- 枚举流程的峰值预算（`b = q.eval n`，`u = b^K + K`）：两阶段串行复用，取 `max`。 -/
noncomputable def enumPeak (q : Polynomial ℕ) (K n : ℕ) : ℕ :=
  let b := q.eval n
  let u := b ^ K + K
  max (b + 2) (2 * u + 2 + 8 * (u + 2) ^ 2)

/-- 枚举阶段（计数器 `m+2` 格）装得进本峰值。 -/
theorem enumCounter_le_enumPeak (q : Polynomial ℕ) (K n : ℕ) :
    q.eval n + 2 ≤ enumPeak q K n := by
  simp only [enumPeak]
  exact le_max_left _ _

/-- 验证阶段（`u+1` 带子 + `W` 暂存 + `8(W+1)²` 工作区）装得进本峰值。 -/
theorem enumWork_le_enumPeak (q : Polynomial ℕ) (K n : ℕ) :
    2 * (q.eval n ^ K + K) + 2 + 8 * (q.eval n ^ K + K + 2) ^ 2 ≤ enumPeak q K n := by
  simp only [enumPeak]
  exact le_max_right _ _

/-- **§3 主定理**：峰值预算 ≤ `certPeak q K n`。 -/
theorem enumPeak_le_certPeak (q : Polynomial ℕ) (K n : ℕ) :
    enumPeak q K n ≤ PvsNP.certPeak q K n := by
  have hu2 : ((q.eval n ^ K + K) + 1) + 1 = q.eval n ^ K + K + 2 := by omega
  simp only [enumPeak, PvsNP.certPeak]
  rw [hu2]
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · have h0 : (0 : ℕ) ≤ 8 * (q.eval n ^ K + K + 2) ^ 2 := Nat.zero_le _
    omega
  · have h0 : (0 : ℕ) ≤ q.eval n + 1 := Nat.zero_le _
    omega

/-- **§3 接账**：`enumPeak ≤ n^D + D`（直接把 `certPeak_le_pow` 接上）。 -/
theorem enumPeak_le_pow (q : Polynomial ℕ) (K : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ, enumPeak q K n ≤ n ^ D + D := by
  obtain ⟨D, hD⟩ := PvsNP.certPeak_le_pow q K
  exact ⟨D, fun n => le_trans (enumPeak_le_certPeak q K n) (hD n)⟩

/-- **§3 代换版**：`b ≤ C0`、`u ≤ U0` 时峰值 ≤ 参数常数形状
（`SliceGapCert.certPeak_le_of_small` 的原样搬运）。 -/
theorem enumPeak_le_of_bounds {q : Polynomial ℕ} {K n C0 U0 : ℕ}
    (hb : q.eval n ≤ C0) (hu : q.eval n ^ K + K ≤ U0) :
    enumPeak q K n ≤ (C0 + 1) + (U0 + 1) + (U0 + 1) + 8 * (U0 + 2) ^ 2 :=
  le_trans (enumPeak_le_certPeak q K n) (PvsNP.certPeak_le_of_small hb hu)

/-- **§3 落地推论（枚举阶段）**：计数器需要的 `q.eval n + 2` 格 ≤ `certPeak q K n`。 -/
theorem enum_stage_space_le_certPeak (q : Polynomial ℕ) (K n : ℕ) :
    q.eval n + 2 ≤ PvsNP.certPeak q K n :=
  le_trans (enumCounter_le_enumPeak q K n) (enumPeak_le_certPeak q K n)

/-- **§3 落地推论（验证阶段）**：验证机 + 暂存 + 工作区 ≤ `certPeak q K n`。 -/
theorem enum_work_space_le_certPeak (q : Polynomial ℕ) (K n : ℕ) :
    2 * (q.eval n ^ K + K) + 2 + 8 * (q.eval n ^ K + K + 2) ^ 2 ≤ PvsNP.certPeak q K n :=
  le_trans (enumWork_le_enumPeak q K n) (enumPeak_le_certPeak q K n)

/-- **§3 落地推论（求值出口块）**：求值机 materialize 出的 `q.eval n + 1` 格 ≤ `certPeak`。 -/
theorem eval_out_block_le_certPeak (q : Polynomial ℕ) (K n : ℕ) :
    q.eval n + 1 ≤ PvsNP.certPeak q K n := by
  have hu2 : ((q.eval n ^ K + K) + 1) + 1 = q.eval n ^ K + K + 2 := by omega
  simp only [PvsNP.certPeak]
  rw [hu2]
  have h0 : (0 : ℕ) ≤ 8 * (q.eval n ^ K + K + 2) ^ 2 := Nat.zero_le _
  have h1 : (0 : ℕ) ≤ q.eval n ^ K + K + 1 := Nat.zero_le _
  omega

end CertEnumTM
end PvsNP

#print axioms PvsNP.CertEnumTM.phasesOf_length
#print axioms PvsNP.CertEnumTM.evalPolyTM_correct
#print axioms PvsNP.CertEnumTM.evalPolyTM_correct_q
#print axioms PvsNP.CertEnumTM.evalPolyTM_space_le
#print axioms PvsNP.CertEnumTM.evalPolyTM_space
#print axioms PvsNP.CertEnumTM.evalPolyTMSteps_eq
#print axioms PvsNP.CertEnumTM.certEnumTM_halts
#print axioms PvsNP.CertEnumTM.certEnumTM_correct
#print axioms PvsNP.CertEnumTM.certEnumTM_at
#print axioms PvsNP.CertEnumTM.certEnumTM_at_space
#print axioms PvsNP.CertEnumTM.enumCounter_le_enumPeak
#print axioms PvsNP.CertEnumTM.enumWork_le_enumPeak
#print axioms PvsNP.CertEnumTM.enumPeak_le_certPeak
#print axioms PvsNP.CertEnumTM.enumPeak_le_pow
#print axioms PvsNP.CertEnumTM.enumPeak_le_of_bounds
#print axioms PvsNP.CertEnumTM.enum_stage_space_le_certPeak
#print axioms PvsNP.CertEnumTM.enum_work_space_le_certPeak
#print axioms PvsNP.CertEnumTM.eval_out_block_le_certPeak
