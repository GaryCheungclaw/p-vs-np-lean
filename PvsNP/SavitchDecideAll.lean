/-
# L13o · 组装：递归判定器 `decideAll` 对全 `k` 等价于 `reach`（抽象层）

本文件**只新建**，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。
只 import `PvsNP.SavitchBridgeStep` 与 `PvsNP.SavitchSpecGeneral`。

## 本卡做什么

基例（L13k，`k = 0` 无条件）+ 归纳步（L13m，`decideK_correct`）都在前面的卡里。
本卡把两者**拼成一个递归判定器** `decideAll`，并对全 `k` 证明它与卡面
`reach` 等价 —— 规格层的完整判定器到此收口。

* 验收 1：`decideAll_correct`：`decideAll G k u v = true ↔ reach G k u v`。
* 验收 2：更强的一致性 `decideAll_eq_reach`：两个判定器**作为函数逐字相等**
  （`decideAll G k = reach G k`）——这个证得动，所以不只保留 `⟺`。
* 数字：链 `0 → 1 → 2 → 3`（`n = 4`）上 `decideAll 0/1/2` 的实测值，`2 ≠ 1`、`3 ≠ 2`。

## 公理账

文末 `#print axioms` 只 `propext` / `Classical.choice` / `Quot.sound`
（`decide` 走 `of_decide_eq_true` 一类的定义性归约，不引公理）。
-/
import PvsNP.SavitchBridgeStep
import PvsNP.SavitchSpecGeneral

namespace PvsNP

variable {n : ℕ}

/-! ## §1 递归判定器：基例 `decide (Adj · ·)`，步 `decideK` -/

/-- **全层判定器**：`k = 0` 判一条边；`k + 1` 层用 `decideK` 套在
`k` 层的自身上（枚举中点 + 两次递归子调用）。这就是基例与归纳步的组装。 -/
def decideAll {n : ℕ} : (G : Fin n → List (Fin n)) → ℕ → Fin n → Fin n → Bool
  | G, 0, u, v => decide (Adj G u v)
  | G, k + 1, u, v => decideK (decideAll (n := n) G k) G u v

/-- `k = 0` 展开式（`rfl`）。 -/
theorem decideAll_zero_apply (G : Fin n → List (Fin n)) (u v : Fin n) :
    decideAll G 0 u v = decide (Adj G u v) := rfl

/-- `k + 1` 展开式（`rfl`）。 -/
theorem decideAll_succ_apply (G : Fin n → List (Fin n)) (k : ℕ) (u v : Fin n) :
    decideAll G (k + 1) u v = decideK (decideAll G k) G u v := rfl

/-! ## §2 验收 1：`decideAll` 对全 `k` 等价于 `reach`（对 `k` 归纳） -/

/-- **验收 1（主定理）**：`decideAll G k u v = true ↔ reach G k u v = true`。

对 `k` 归纳：基例两边都是 `decide (Adj G u v)`（定义性相等，等价即 `reach_zero` 的口径）；
归纳步把 `decideAll G (k+1)` 展开成 `decideK (decideAll G k)`，
再用 `decideK_correct` 把 `decideAll` 的等价假设换成 `reach G k` 的等价。 -/
theorem decideAll_correct (G : Fin n → List (Fin n)) (k : ℕ) (u v : Fin n) :
    decideAll G k u v = true ↔ reach G k u v = true := by
  induction k generalizing u v with
  | zero =>
      rw [decideAll_zero_apply, reach_zero_apply]
  | succ k ih =>
      rw [decideAll_succ_apply, reach_succ_apply]
      exact decideK_correct (G := G) (k := k) (sub := decideAll G k)
        (fun a b => ih a b) u v

/-! ## §3 验收 2：更强的一致性 —— 两个判定器作为函数逐字相等 -/

/-- **验收 2（同一性）**：`decideAll G k` 与 `reach G k` 是同一个函数。
`decideK` 展开后与 `reach` 的 `k + 1` 分支是同一个 `any` 表达式，
差别只在子调用是 `decideAll G k` 还是 `reach G k`——由归纳假设替换。 -/
theorem decideAll_eq_reach (G : Fin n → List (Fin n)) (k : ℕ) :
    decideAll G k = reach G k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      funext u v
      rw [decideAll_succ_apply, ih, reach_succ_apply]
      rfl

/-- 同一性的点态推论（与验收 1 同口径，独立给出）。 -/
theorem decideAll_correct' (G : Fin n → List (Fin n)) (k : ℕ) (u v : Fin n) :
    decideAll G k u v = true ↔ reach G k u v = true := by
  rw [decideAll_eq_reach]

/-! ## §4 实测：链 `0 → 1 → 2 → 3`（`n = 4`） -/

/-- 四节点链：`0→1→2→3`。 -/
def chainD : Fin 4 → List (Fin 4) :=
  fun i => if i = 0 then [1] else if i = 1 then [2] else if i = 2 then [3] else []

-- `k = 0` 层就是一条边：`0 → 1` 为真。
#eval decideAll chainD 0 0 1
-- `k = 1` 层是恰 2 步：`0 → 2` 为真。
#eval decideAll chainD 1 0 2
-- `k = 1` 层上 `0 → 1`（一条边不算两步）为假。
#eval decideAll chainD 1 0 1
-- `k = 2` 层是恰 4 步：`0 → 3` 只有 3 步，判假。
#eval decideAll chainD 2 0 3

/-- 真例：`k = 1` 层 `0 ⇝ 2`（恰 2 步）。 -/
example : decideAll chainD 1 0 2 = true := by decide

/-- 假例：`k = 2` 层 `0 ⇝ 3`（3 步 ≠ 4 步）。 -/
example : decideAll chainD 2 0 3 = false := by decide

/-- 与 `reach` 并置：`decideAll 2` 与 `reach 2` 在链上取同值。 -/
example : decideAll chainD 2 0 3 = reach chainD 2 0 3 := by
  rw [decideAll_eq_reach]

/-! ## §5 数字：`2 ≠ 1`、`3 ≠ 2` -/

/-- `2 ≠ 1`。 -/
theorem num_two_ne_one_o : (2 : ℕ) ≠ 1 := by decide

/-- `3 ≠ 2`。 -/
theorem num_three_ne_two : (3 : ℕ) ≠ 2 := by decide

/-- 分层真的不同：链上 `k = 1` 与 `k = 0` 对 `0 ⇝ 2` 判值相反（`2` 步 vs `1` 步）。 -/
example : decideAll chainD 1 0 2 ≠ decideAll chainD 0 0 2 := by decide

/-! ## §6 公理自检 -/

#print axioms decideAll_correct
#print axioms decideAll_eq_reach
#print axioms decideAll_correct'
#print axioms num_two_ne_one_o
#print axioms num_three_ne_two

end PvsNP
