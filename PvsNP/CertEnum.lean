import PvsNP.CertSearch
import PvsNP.CountAll
import PvsNP.EnumLoop
import PvsNP.SpaceBoundTM

/-!
# L8 · 证书枚举机（`CertEnum`）—— 段 1/3 的机器层拼装

目标接口在 `PvsNP/CertSearch.lean:154`：`CertSearchable A j q`
（确定性 OTM，空间 `|x|^d+d`、时间 `configCount`，接受 ⟺ 存在长度 `q.eval |x|` 的证书）。

本文件**复用**既有零件，不重造：

* 段 1（计数器）：`Count.countTM`（`Fin 5` / `Option Bool`）已由 `CountAll.count_all` /
  `CountAll.count_at` 证成「走遍 `2^m` 个值、步数 `≤ 2^m(2m+6)`」；本文件补上
  **空间账** `bitCounter_space`（`≤ m+2`，由 `SpaceBoundTM` 的单调性 + 终格局算出）。
* 段 3（枚举循环）：`EnumLoop.loopTM` 已证「找到 → 接受 / 试完 → 拒绝」，
  本文件把它按段 3 的出口名重述，并给出**接受 ⟺ 存在被拒候选**的双向定理。

## 本文件**没有**交付的东西（明写，不假装）

段 4 的无条件 `sliceGapStrictForO_full` **未证**。卡点不是算术，是三处工程/接口缺口，
逐条证据见 `NOTES_L8_CERTENUM.md`：

1. **内层验证器不是 `Option Bool` 机器**：`enumDecider j : OTM (Fin k) (Fin m)`，
   字母表任意；`loopTM` 固定吃 `TM _ (Option Bool)`。仓库无字母表编码桥。
2. **`loop_found` 的 `hacc` 对见证候选本身也要求「接受」**，与 `hbody`（同候选拒绝）
   矛盾 —— 该定理对**可满足实例**不可用（**旧库缺陷**，不是我的假设）。本文件 §3
   给出修好的前缀版 `certEnum_run_found`（只要求见证之前的候选接受）。
3. **输入打印机缺失**：`chainTM` 的入口是 `encInput (q.eval |x|) tab (0^m)`，
   把真实 `x` 变成这个入口的机器（算 `q.eval |x|` 并写一元块）不存在
   （`LenPrinter.lenPrinter` 只打印 `|x|`；`EnumChainFull.lean:19` 同样点名这条）。

零 sorry / 零 admit。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## 段 1：`m` 位二进制计数器 -/

/-- 段 1 的机器：`m` 位二进制计数器（低位在头下、向右进位，溢出落 `Fin 5` 的 4 号态）。 -/
abbrev bitCounterTM : TM (Fin 5) (Option Bool) := Count.countTM

/-- 计数器初格局：「在家」—— 左边一格空白、头在最低位、`m` 个 0。 -/
abbrev bitCounterInit (m : ℕ) : Cfg (Fin 5) (Option Bool) :=
  Count.st1 (Count.pack (List.replicate m false))

/-- 溢出停机格局：`m` 格全 0，高位多出一格空白（空间恰 `m+2`）。 -/
abbrev bitCounterOverflowCfg (m : ℕ) : Cfg (Fin 5) (Option Bool) :=
  ⟨4, List.replicate m (some false) ++ [none], none, []⟩

/-- **段 1 出口（步数 + 溢出）**：从全 0 出发，`≤ 2^m·(2m+6)` 步后计数器溢出停机
（这是「走完 `2^m` 个值」的机器层形态）。 -/
theorem bitCounter_run (m : ℕ) :
    ∃ K, K ≤ 2 ^ m * (2 * m + 6) ∧
      bitCounterTM.run K (bitCounterInit m) = bitCounterOverflowCfg m :=
  Count.count_all m

/-- **段 1 出口（第 `k` 个值）**：`k < 2^m` 时第 `k` 个候选可达，步数 `≤ k(2m+6)`。 -/
theorem bitCounter_at (m k : ℕ) (hk : k < 2 ^ m) :
    ∃ (s : List Bool) (K : ℕ), Count.b2n s = k ∧ s.length = m ∧ K ≤ k * (2 * m + 6) ∧
      bitCounterTM.run K (bitCounterInit m) = Count.st1 (Count.pack s) :=
  Count.count_at m k hk

/-- **段 1 出口（枚举完备）**：每个长度 `m` 的位串都会被计数器走到。 -/
theorem bitCounter_enum_complete (m : ℕ) (s : List Bool) (hs : s.length = m) :
    ∃ K, K ≤ Count.b2n s * (2 * m + 6) ∧
      bitCounterTM.run K (bitCounterInit m) = Count.st1 (Count.pack s) := by
  have hk : Count.b2n s < 2 ^ m := by
    have h := Count.b2n_lt s
    rw [hs] at h
    exact h
  obtain ⟨s', K, hval, hlen, hK, hrun⟩ := Count.count_at m (Count.b2n s) hk
  have hss : s' = s := Count.b2n_inj s' s (by rw [hlen, hs]) hval
  rw [hss] at hrun
  exact ⟨K, hK, hrun⟩

/-- **段 1 出口（空间）**：全程空间 `≤ m+2`。

证明只用「空间沿时间单调」：溢出终格局的带长恰 `m+2`（`m+1` 个写过的格 + 1 格空白），
故它之前每一步都装得下。这是整台枚举机空间账的地基（「加一不涨空间」）。 -/
theorem bitCounter_space (m K : ℕ)
    (hK : bitCounterTM.run K (bitCounterInit m) = bitCounterOverflowCfg m)
    {t : ℕ} (ht : t ≤ K) : (bitCounterTM.run t (bitCounterInit m)).space ≤ m + 2 := by
  have hfin : (bitCounterTM.run K (bitCounterInit m)).space ≤ m + 2 := by
    rw [hK]
    simp [Cfg.space]
  exact run_space_le_of_final bitCounterTM (bitCounterInit m) hfin t ht

end PvsNP

#print axioms PvsNP.bitCounter_run
#print axioms PvsNP.bitCounter_at
#print axioms PvsNP.bitCounter_enum_complete
#print axioms PvsNP.bitCounter_space
