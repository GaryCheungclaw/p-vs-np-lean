import PvsNP.ScanLoopFull
import PvsNP.ScanLoopCounted
import PvsNP.MatchScanOpen
import PvsNP.ScanLoopLegs

/-!
# L7ca · 扫描组通用 `k`：审计 + 统一闭式

交接卡：`CARD_L7ca_扫描组通用.md`。审计对象（6 件）：

| # | 文件 | 主定理（代表） | 审计结论 |
|---|---|---|---|
| 1 | `ScanTableV3` | `walk_take` / `run_one` / `run_prefix` / `scanTable_reject_full` | ✅ 已通用（`0 < m`，与 k 无关） |
| 2 | `ScanMatchV3` | `skip_run` / `round_hit` / `round_miss_q` / `round_miss_a` / `scanTable_round_last` | ✅ 已通用（`q,a < 2^k` 是真前提） |
| 3 | `MatchScanOpen` | `matchScan_accept_open` / `_reject_q_open` / `_reject_a_open` | ✅ 已通用（开世界，窗口外 `rest`/`acc` 自由） |
| 4 | `ScanLoopFull` | `scanLoop_round` / `scanLoop_miss_all` / `scanTable_iter` | ✅ 已通用（`k`、`m` 都自由，步数 `m*(N+1)`） |
| 5 | `ScanLoopCounted` | `scanLoopDone_counted` / `roundFull_miss_q_counted` / `_a_counted` | ✅ 已通用（计数上限 `m`，`k` 自由） |
| 6 | `ScanLoopLegs` | `rewindToSep_run` / `matchScan_not_reject_before_full` | ✅ 已通用（`rewindToSep_run` 签名根本不含 k） |

**结论：6/6 已通用，零重证。** 本文件只做两件事：
(1) 把散在各文件的步数账提成**统一闭式**（`k`、`m` 显式，`N = 5(k+1)` 只作中间量并另给展开式）；
(2) 落一条 `scan_loop_general`：`m` 轮全落空 ⇒ reject，步数 `m * (一轮)`，`k` 与 `m` 都自由。

**诚实边界（不粉饰）**：`ScanLoopFull` 文档已写明的缺口仍在——`roundTM` 落空出口与
`rewindTM` 入口朝向相反，**组合机 `roundFull` 与其总步数尚未落地**。因此这里的
`scan_loop_general` 是「游标表机走满 `m` 项」的通用版（无匹配 / 全部落空语义），
不是「比对+回卷整轮机器」的总步数。扫描组本身无 `n` 依赖，步数只含 `k`、`m`。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ScanGeneral

open PvsNP.TapeV3

abbrev Gam : Type := ScanMatchV3.Gam

/-! ## 1. 统一闭式步数账 -/

/-- 一项宽度（与 `ScanTableV3.N` / `ScanMatchV3.wN` 同值）。 -/
def N (k : ℕ) : ℕ := 5 * (k + 1)

theorem N_eq_scanTable (k : ℕ) : ScanTableV3.N k = N k := rfl

theorem N_eq_wN (k : ℕ) : ScanMatchV3.wN k = N k := rfl

/-- 游标一轮（走完一项 + 计数步）：`N + 1 = 5(k+1) + 1`。 -/
def oneRoundSteps (k : ℕ) : ℕ := 5 * (k + 1) + 1

/-- `m` 轮总步数：`m * (N+1) = m * (5(k+1)+1)`。 -/
def mRoundSteps (k m : ℕ) : ℕ := m * (5 * (k + 1) + 1)

/-- 命中一轮（跳项 + 比对走满）：`N + 1 + (2k+3) = 7k + 9`。 -/
def hitRoundSteps (k : ℕ) : ℕ := 7 * k + 9

/-- 第一块不符一轮：`N + 1 + (k+2) = 6k + 8`（回卷另计）。 -/
def missQRoundSteps (k : ℕ) : ℕ := 6 * k + 8

/-- 第二块不符一轮：`N + 1 + (2k+3) = 7k + 9`（回卷另计）。 -/
def missARoundSteps (k : ℕ) : ℕ := 7 * k + 9

theorem one_round_closed (k : ℕ) :
    ScanTableV3.N k + 1 = oneRoundSteps k := rfl

theorem m_round_closed (k m : ℕ) :
    m * (ScanTableV3.N k + 1) = mRoundSteps k m := rfl

theorem hit_round_closed (k : ℕ) :
    ScanMatchV3.wN k + 1 + (2 * k + 3) = hitRoundSteps k := by
  simp [hitRoundSteps, ScanMatchV3.wN, SkipEntryTM.skipN]
  ring

theorem missQ_round_closed (k : ℕ) :
    ScanMatchV3.wN k + 1 + (k + 2) = missQRoundSteps k := by
  simp [missQRoundSteps, ScanMatchV3.wN, SkipEntryTM.skipN]
  ring

theorem missA_round_closed (k : ℕ) :
    ScanMatchV3.wN k + 1 + (2 * k + 3) = missARoundSteps k := by
  simp [missARoundSteps, ScanMatchV3.wN, SkipEntryTM.skipN]
  ring

/-! ### 与 `ScanLoopFull` 已有步数账对齐 -/

theorem roundFullHitSteps_closed (k : ℕ) :
    ScanLoopFull.roundFullHitSteps k = hitRoundSteps k := by
  simp [ScanLoopFull.roundFullHitSteps, hitRoundSteps, ScanMatchV3.wN, SkipEntryTM.skipN]
  ring

theorem roundFullMissQSteps_closed (k : ℕ) :
    ScanLoopFull.roundFullMissQSteps k = missQRoundSteps k := by
  simp [ScanLoopFull.roundFullMissQSteps, missQRoundSteps, ScanMatchV3.wN, SkipEntryTM.skipN]
  ring

theorem roundFullMissASteps_closed (k : ℕ) :
    ScanLoopFull.roundFullMissASteps k = missARoundSteps k := by
  simp [ScanLoopFull.roundFullMissASteps, missARoundSteps, ScanMatchV3.wN, SkipEntryTM.skipN]
  ring

/-- `k = 1` 回退：一轮 `11` 步（`N = 10`），与 `miss_all_decide` 的 `2*11 = 22` 对齐。 -/
theorem oneRoundSteps_one : oneRoundSteps 1 = 11 := by norm_num [oneRoundSteps]

theorem mRoundSteps_one (m : ℕ) : mRoundSteps 1 m = 11 * m := by
  simp [mRoundSteps]
  ring

/-! ## 2. 通用一轮：`i → i+1`，步数写成 `k` 的闭式 -/

/-- **通用一轮**（`i < m-1`）：从项首走 `5(k+1)+1` 步，落在第 `i+1` 项首。
    `k`、`m`、`i` 全自由；不重证，直接注入 `ScanLoopFull.scanLoop_round`。 -/
theorem scan_round_general (k m : ℕ) (hm : 0 < m) (i : ℕ) (hi : i + 1 < m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * (5 * (k + 1)) ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (ScanTableV3.scanTableV3 k m).run ((i + 1) * oneRoundSteps k)
        (⟨ScanTableV3.scanQ k m 0, l, a, r⟩ : Cfg (ScanTableV3.Q k m) Gam)
      = ⟨ScanTableV3.scanQ k m (i + 1),
          ((a :: r).take ((i + 1) * (5 * (k + 1)))).reverse ++ l,
          ((a :: r).drop ((i + 1) * (5 * (k + 1)))).headD none,
          ((a :: r).drop ((i + 1) * (5 * (k + 1)))).tail⟩ :=
  ScanLoopFull.scanLoop_round k m hm i hi l a r hlen hgood

/-! ## 3. `scan_loop_general`：`m` 轮全落空 ⇒ reject，步数 `m * (一轮)` -/

/-- **通用收口**：`m` 轮走满（全部落空）⇒ `reject`，恰 `m * (5(k+1)+1)` 步；
    `k` 与 `m` 都自由，带面终点也显式给出。 -/
theorem scan_loop_general (k m : ℕ) (hm : 0 < m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * (5 * (k + 1)) ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (ScanTableV3.scanTableV3 k m).run (mRoundSteps k m)
        (⟨ScanTableV3.scanQ k m 0, l, a, r⟩ : Cfg (ScanTableV3.Q k m) Gam)
      = ⟨Sum.inr 0,
          ((a :: r).take (m * (5 * (k + 1)))).reverse ++ l,
          ((a :: r).drop (m * (5 * (k + 1)))).headD none,
          ((a :: r).drop (m * (5 * (k + 1)))).tail⟩ :=
  ScanLoopFull.scanLoop_miss_all k m hm l a r hlen hgood

/-- 只取状态：`m` 轮全落空 ⇒ `Sum.inr 0`（表机 reject）。 -/
theorem scan_loop_general_state (k m : ℕ) (hm : 0 < m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * (5 * (k + 1)) ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    ((ScanTableV3.scanTableV3 k m).run (mRoundSteps k m)
        (⟨ScanTableV3.scanQ k m 0, l, a, r⟩ : Cfg (ScanTableV3.Q k m) Gam)).state
      = Sum.inr 0 :=
  congrArg Cfg.state (scan_loop_general k m hm l a r hlen hgood)

/-! ## 4. 带计数版（`ScanLoopCounted` 注入，零重证） -/

/-- **计数收口**：`m` 轮后状态 `(reject, m)`——计数归满且 reject，
    步数同 `m * (5(k+1)+1)`，`k`、`m` 自由。 -/
theorem scan_loop_general_counted (k m : ℕ) (hm : 0 < m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * (5 * (k + 1)) ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (ScanLoopCounted.Counted.runC m (ScanTableV3.scanTableV3 k m).step (mRoundSteps k m)
        (ScanLoopCounted.Counted.inj m
          ⟨ScanTableV3.scanQ k m 0, l, a, r⟩ ⟨0, Nat.succ_pos m⟩)).state
      = (Sum.inr 0, ⟨m, Nat.lt_succ_self m⟩) :=
  ScanLoopCounted.Table.scanLoopDone_counted k m hm l a r hlen hgood

/-! ## 5. 小测：`k = 1, m = 2`（与 `miss_all_decide` 同形，22 步） -/

theorem scan_loop_general_k1_m2 (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : 2 * 10 ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    ((ScanTableV3.scanTableV3 1 2).run 22
        (⟨ScanTableV3.scanQ 1 2 0, l, a, r⟩ : Cfg (ScanTableV3.Q 1 2) Gam)).state
      = Sum.inr 0 := by
  have h := scan_loop_general_state 1 2 (by norm_num) l a r hlen hgood
  simpa [mRoundSteps] using h

end ScanGeneral
end PvsNP

/-! ## 公理体检 -/

#print axioms PvsNP.ScanGeneral.scan_round_general
#print axioms PvsNP.ScanGeneral.scan_loop_general
#print axioms PvsNP.ScanGeneral.scan_loop_general_state
#print axioms PvsNP.ScanGeneral.scan_loop_general_counted
#print axioms PvsNP.ScanGeneral.scan_loop_general_k1_m2
