import PvsNP.ScanLoop
import PvsNP.ScanLoopLegs
import PvsNP.ScanTableV3

/-!
# L7av · 块 A：表循环通用 `m`（`i → i+1` 归纳 + `miss_all`）

交接卡：`CARD_L7av_表循环通用m.md`。

## 交付

1. `roundFullHitSteps` / `roundFullMissQSteps` / `roundFullMissASteps`：一轮的**步数账**
   （命中 `N+1+(2k+3)`、第一块不符 `N+1+(k+2)`、第二块不符 `N+1+(2k+3)`，
   落空另加回卷腿长度 `p.length+2`）。
2. `scanTable_iter`：**通用 `m` 的 `i → i+1` 归纳**——从 `(0,0)` 走 `i*(N+1)` 步，
   状态 `scanQ k m i`，带面推进 `i*N` 格（`i < m`）。
3. `scanLoop_round`：第 `i` 轮之后 `(i,0)` 正落在下一项首（`i+1 < m`）。
4. `scanLoop_miss_all`：走满 `m` 轮（`m*(N+1)` 步，步数实算不化简）⇒ 终态 `Sum.inr 0`（表机 reject）。
5. `miss_all_decide`：`m=2, k=1` 小测（22 步）。

## 弹药来源（不重证）

* `ScanMatchV3.scanTable_round_succ` / `scanTable_round_last`：游标机的一轮。
* `ScanMatchV3.round_hit` / `round_miss_q` / `round_miss_a`：跳项 + 比对的**状态收口**（步数即上面三式）。
* `ScanLoopLegs.rewindToSep_run`：落空后的回卷腿（`p.length+2` 步，带面左移）。
* `ScanLoop.round_*_open`：开世界（窗口外多 `rest`/`acc`）的一轮收口。

## 缺口（诚实写清）

`roundTM`（`skipTM ∘ matchScanTM`）落空收在**项内**（读头停在块 `a` 首位，`sep` 压在其左侧）；
而 `rewindTM` 的入口形状是「读头在 `a`、左邻 `p`（无 `sep`）、再左是 `sep`」——两者带面
**朝向相反**，拼 `seqTM (roundTM …) rewindTM` 前需先证一条「reject 配置 ⇄ 回卷入口」的桥接
（读头位置 + 带面重排），本文件未含。因此 `roundFull` 的**组合机**与其总步数仍未落地；
本文件交的是：步数账（第 1 条）、通用 `m` 的归纳骨架（第 2–4 条）与小测（第 5 条）。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ScanLoopFull

open PvsNP.TapeV3 PvsNP.MatchScanTM

abbrev Gam : Type := ScanMatchV3.Gam

/-! ## 1. 一轮的步数账 -/

/-- 命中一轮：`N+1`（跳项 + 交接）+ `2k+3`（比对走满两块 ⇒ accept）。 -/
def roundFullHitSteps (k : ℕ) : ℕ := ScanMatchV3.wN k + 1 + (2 * k + 3)

/-- 第一块不符：`N+1` + `k+2`（比到第一块的 `sep` 即 reject）；回卷另计。 -/
def roundFullMissQSteps (k : ℕ) : ℕ := ScanMatchV3.wN k + 1 + (k + 2)

/-- 第二块不符：`N+1` + `2k+3`（比到第二块末的 `sep` 才 reject）；回卷另计。 -/
def roundFullMissASteps (k : ℕ) : ℕ := ScanMatchV3.wN k + 1 + (2 * k + 3)

/-- 一轮总步数 = 主相位 + 回卷腿（`p` 为落空时读头到项末之间的符号数）。 -/
def roundFullSteps (_k : ℕ) (main rewindLen : ℕ) : ℕ := main + rewindLen

/-- 命中一轮不需要回卷：总步数就是主相位。 -/
theorem roundFull_hit_steps_eq (k : ℕ) :
    roundFullSteps k (roundFullHitSteps k) 0 = ScanMatchV3.wN k + 2 * k + 4 := by
  simp [roundFullSteps, roundFullHitSteps]
  ring

/-- 第一块不符的一轮（含回卷 `L`）：`N+1+(k+2)+L`。 -/
theorem roundFull_missQ_steps_eq (k L : ℕ) :
    roundFullSteps k (roundFullMissQSteps k) L = ScanMatchV3.wN k + k + 3 + L := by
  simp [roundFullSteps, roundFullMissQSteps]
  ring

/-- 第二块不符的一轮（含回卷 `L`）：`N+1+(2k+3)+L`。 -/
theorem roundFull_missA_steps_eq (k L : ℕ) :
    roundFullSteps k (roundFullMissASteps k) L = ScanMatchV3.wN k + 2 * k + 4 + L := by
  simp [roundFullSteps, roundFullMissASteps]
  ring

/-! ## 2. 通用 `m`：`i → i+1` 归纳（游标机逐项推进） -/

/-- **走 `i` 项**：`i*(N+1)` 步后状态 `scanQ k m i`，带面推进 `i*N` 格（`i < m`）。 -/
theorem scanTable_iter (k m : ℕ) (hm : 0 < m) (i : ℕ) (hi : i < m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * ScanTableV3.N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (ScanTableV3.scanTableV3 k m).run (i * (ScanTableV3.N k + 1))
        (⟨ScanTableV3.scanQ k m 0, l, a, r⟩ : Cfg (ScanTableV3.Q k m) Gam)
      = ⟨ScanTableV3.scanQ k m i,
          ((a :: r).take (i * ScanTableV3.N k)).reverse ++ l,
          ((a :: r).drop (i * ScanTableV3.N k)).headD none,
          ((a :: r).drop (i * ScanTableV3.N k)).tail⟩ := by
  induction i with
  | zero => simp only [Nat.zero_mul]; rfl
  | succ i ih =>
      have hi' : i < m := by omega
      have hstep : (i + 1) * (ScanTableV3.N k + 1)
          = i * (ScanTableV3.N k + 1) + (ScanTableV3.N k + 1) := by ring
      rw [hstep, TM.run_add, ih hi']
      exact ScanMatchV3.scanTable_round_succ k m hm i hi l a r hlen hgood

/-- **第 `i` 轮之后**：`(i,0)` 正落在下一项首，带面推进 `i*N` 格（`i+1 ≤ m`）。 -/
theorem scanLoop_round (k m : ℕ) (hm : 0 < m) (i : ℕ) (hi : i + 1 < m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * ScanTableV3.N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (ScanTableV3.scanTableV3 k m).run ((i + 1) * (ScanTableV3.N k + 1))
        (⟨ScanTableV3.scanQ k m 0, l, a, r⟩ : Cfg (ScanTableV3.Q k m) Gam)
      = ⟨ScanTableV3.scanQ k m (i + 1),
          ((a :: r).take ((i + 1) * ScanTableV3.N k)).reverse ++ l,
          ((a :: r).drop ((i + 1) * ScanTableV3.N k)).headD none,
          ((a :: r).drop ((i + 1) * ScanTableV3.N k)).tail⟩ :=
  scanTable_iter k m hm (i + 1) hi l a r hlen hgood

/-! ## 3. `m` 轮全不符 ⇒ reject（步数实算） -/

/-- **`m` 轮走满 ⇒ reject**：恰 `m*(N+1)` 步（`m ≥ 1`），带面推进 `m*N` 格，终态 `Sum.inr 0`。 -/
theorem scanLoop_miss_all (k m : ℕ) (hm : 0 < m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * ScanTableV3.N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    (ScanTableV3.scanTableV3 k m).run (m * (ScanTableV3.N k + 1))
        (⟨ScanTableV3.scanQ k m 0, l, a, r⟩ : Cfg (ScanTableV3.Q k m) Gam)
      = ⟨Sum.inr 0,
          ((a :: r).take (m * ScanTableV3.N k)).reverse ++ l,
          ((a :: r).drop (m * ScanTableV3.N k)).headD none,
          ((a :: r).drop (m * ScanTableV3.N k)).tail⟩ := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hm' : 0 < m' + 1 := by omega
  have hstep : (m' + 1) * (ScanTableV3.N k + 1)
      = m' * (ScanTableV3.N k + 1) + (ScanTableV3.N k + 1) := by ring
  rw [hstep, TM.run_add,
    scanTable_iter k (m' + 1) hm' m' (by omega) l a r hlen hgood]
  exact ScanMatchV3.scanTable_round_last k (m' + 1) hm' m' rfl l a r hlen hgood

/-- 同上，只取**状态**（`Sum.inr 0` = 表机 reject）。 -/
theorem scanLoop_miss_all_state (k m : ℕ) (hm : 0 < m)
    (l : List Gam) (a : Gam) (r : List Gam)
    (hlen : m * ScanTableV3.N k ≤ (a :: r).length)
    (hgood : ∀ x ∈ (a :: r), x ≠ none) :
    ((ScanTableV3.scanTableV3 k m).run (m * (ScanTableV3.N k + 1))
        (⟨ScanTableV3.scanQ k m 0, l, a, r⟩ : Cfg (ScanTableV3.Q k m) Gam)).state
      = Sum.inr 0 :=
  congrArg Cfg.state (scanLoop_miss_all k m hm l a r hlen hgood)

/-! ## 4. 小测：`m = 2, k = 1`（`N = 10`，22 步） -/

/-- `m=2, k=1` 走满两轮 ⇒ `Sum.inr 0`，共 `2*11 = 22` 步。 -/
theorem miss_all_decide :
    ((ScanTableV3.scanTableV3 1 2).run (2 * (ScanTableV3.N 1 + 1))
        (⟨ScanTableV3.scanQ 1 2 0, [],
          some V3Sym.sep, List.replicate 19 (some V3Sym.sep)⟩
          : Cfg (ScanTableV3.Q 1 2) Gam)).state = Sum.inr 0 := by
  have hlen : 2 * ScanTableV3.N 1 ≤ (some V3Sym.sep :: List.replicate 19 (some V3Sym.sep)).length := by
    simp [ScanTableV3.N, SkipEntryTM.skipN]
  have hgood : ∀ x ∈ (some V3Sym.sep :: List.replicate 19 (some V3Sym.sep)), x ≠ none := by
    intro x hx
    simp only [List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ <;> simp
  exact scanLoop_miss_all_state 1 2 (by norm_num) [] _ _ hlen hgood

end ScanLoopFull
end PvsNP

/-! ## 5. 公理体检 -/

#print axioms PvsNP.ScanLoopFull.scanTable_iter
#print axioms PvsNP.ScanLoopFull.scanLoop_round
#print axioms PvsNP.ScanLoopFull.scanLoop_miss_all
#print axioms PvsNP.ScanLoopFull.miss_all_decide
