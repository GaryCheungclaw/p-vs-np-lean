/-
# L13m · 归纳步骨架：`k` 层判定器 ⇒ `k + 1` 层判定器（抽象层）

本文件**只新建**，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。
只 import `PvsNP.SavitchSpecGeneral` 与 `PvsNP.SavitchBridgeK0Uncond`。

## 本卡做什么（以及不做什么）

* 做：把「每层跑一圈、枚举 `n` 个中点、每个中点两次子调用」抽象成一个判定器
  `decideK sub G u v`——`sub` 是**上一层**的判定器（任意布尔函数），
  `decideK` 只负责「枚举中点 + 两次调用 + 与」。
  证：**只要** `sub` 在 `k` 层与 `reach` 等价，`decideK sub` 就在 `k + 1` 层与
  `reach` 等价。这就是桥的**归纳步骨架**。
* 不做：`sub` 这台机器怎么实现（带面怎么读、两次子调用怎么省空间）——
  那是后面几张卡的事。**本卡不碰真机**，纯抽象层。
* 基例拼接：`decideK_one` 拿 `reach_zero`（`k = 0` 层 ⟺ 一条边）当 `sub` 的
  等价证明，得到 `k = 1` 层的完整判定器；k = 0 侧的机器桥已由 L13k 无条件给出。

## `reach` vs `reachZ`（别混）

* 本卡主线用 **`reach`**（`k = 0` 只认一条边，即「恰 `2^k` 步」）：
  `decideK_correct` / `decideK_one` 都对 `reach`。
* 同一个骨架对 **`reachZ`**（`k = 0` 认零长）也逐字成立，见 `decideKZ_correct`；
  它走 `reachZ_succ_apply`（与 `reachZ_succ` 同一条展开引理）。
  两者是**同一个抽象**、只是基例口径不同——本卡不把两者混为一谈。

## 公理账

文末 `#print axioms` 只 `propext` / `Classical.choice` / `Quot.sound`
（`decide` 的项走 `of_decide_eq_true` 一类的定义性归约，不引公理）。
-/
import PvsNP.SavitchSpecGeneral
import PvsNP.SavitchBridgeK0Uncond

namespace PvsNP

variable {n : ℕ}

/-! ## §1 抽象判定器：一层 = 枚举中点 + 两次子调用 -/

/-- **层判定器**：在 `u`、`v` 之间枚举中点 `w`，要求 `sub u w` 与 `sub w v`
同时为真。`sub` 是上一层判定器（任意布尔函数）；`G` 只为接口对齐保留
（真正用到 `G` 的是 `sub`，见 `decideK_one` 的实例化）。 -/
def decideK (sub : Fin n → Fin n → Bool) (_G : Fin n → List (Fin n))
    (u v : Fin n) : Bool :=
  (List.finRange n).any fun w => sub u w && sub w v

/-! ## §2 归纳步（验收 1、2）：`k` 层等价 ⇒ `k + 1` 层等价，对 `reach` -/

section Step

variable {G : Fin n → List (Fin n)} {k : ℕ} {sub : Fin n → Fin n → Bool}

/-- **归纳步骨架（主线，`reach` 口径）**：
若 `sub` 与 `reach G k` 在每对端点上等价，则 `decideK sub` 与 `reach G (k+1)` 等价。

证明只用 `reach` 在 `k+1` 的展开式（`reach_succ_apply`，`rfl`）：
两边都是「枚举 `finRange n` 里某个中点、两次子调用都真」，差别仅在
子调用是 `sub` 还是 `reach G k`，由 `hsub` 逐点替换。 -/
theorem decideK_correct (hsub : ∀ a b, sub a b = true ↔ reach G k a b = true)
    (u v : Fin n) :
    decideK sub G u v = true ↔ reach G (k + 1) u v = true := by
  have hd : decideK sub G u v
      = (List.finRange n).any (fun w => sub u w && sub w v) := rfl
  rw [hd, reach_succ_apply, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨w, -, hb⟩
    refine ⟨w, List.mem_finRange w, ?_⟩
    rw [Bool.and_eq_true] at hb ⊢
    exact ⟨(hsub u w).1 hb.1, (hsub w v).1 hb.2⟩
  · rintro ⟨w, -, hb⟩
    refine ⟨w, List.mem_finRange w, ?_⟩
    rw [Bool.and_eq_true] at hb ⊢
    exact ⟨(hsub u w).2 hb.1, (hsub w v).2 hb.2⟩

/-- **同一骨架，`reachZ` 口径**（零长基例版）：把 `reach` 换成 `reachZ`
逐字成立，走 `reachZ_succ_apply`。与 `decideK_correct` 是同一个抽象，
只是比较对象不同——用来钉住「`reach` ≠ `reachZ`，但归纳结构一致」。 -/
theorem decideKZ_correct (hsub : ∀ a b, sub a b = true ↔ reachZ G k a b = true)
    (u v : Fin n) :
    decideK sub G u v = true ↔ reachZ G (k + 1) u v = true := by
  have hd : decideK sub G u v
      = (List.finRange n).any (fun w => sub u w && sub w v) := rfl
  rw [hd, reachZ_succ_apply, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨w, -, hb⟩
    refine ⟨w, List.mem_finRange w, ?_⟩
    rw [Bool.and_eq_true] at hb ⊢
    exact ⟨(hsub u w).1 hb.1, (hsub w v).1 hb.2⟩
  · rintro ⟨w, -, hb⟩
    refine ⟨w, List.mem_finRange w, ?_⟩
    rw [Bool.and_eq_true] at hb ⊢
    exact ⟨(hsub u w).2 hb.1, (hsub w v).2 hb.2⟩

end Step

/-! ## §3 与基例拼接（验收 3）：`k = 1` 层的完整判定器 -/

/-- `decide (Adj G · ·)` 与 `reach G 0` 等价（`reach_zero` 的反向）。 -/
theorem decide_adj_iff_reach_zero (G : Fin n → List (Fin n)) (a b : Fin n) :
    decide (Adj G a b) = true ↔ reach G 0 a b = true := by
  rw [decide_eq_true_iff]
  exact (reach_zero G a b).symm

/-- **`k = 1` 判定器**：子调用取「一条边」，得到 `reach G 1` 的完整判定器。
这就是「k = 0 桥（L13k 无条件）＋ 本卡归纳步 ⇒ k = 1 桥」的抽象侧收口。 -/
theorem decideK_one (G : Fin n → List (Fin n)) (u v : Fin n) :
    decideK (fun a b => decide (Adj G a b)) G u v = true ↔
      reach G 1 u v = true :=
  decideK_correct (G := G) (k := 0) (sub := fun a b => decide (Adj G a b))
    (decide_adj_iff_reach_zero G) u v

/-! ## §4 实测：链 `0 → 1 → 2` 上 `decideK` 的几个值（与 `reach 1` 对照） -/

/-- 链：`0 → 1 → 2`。 -/
def chain3 : Fin 3 → List (Fin 3) :=
  fun i => if i = 0 then [1] else if i = 1 then [2] else []

-- 两步（经中点 1）：`0 ⇝ 2` 为真。
#eval decideK (fun a b => decide (Adj chain3 a b)) chain3 0 2
-- `0 ⇝ 1` 不是两步路（要恰 2 步；一条边在 k = 1 不算）：为假。
#eval decideK (fun a b => decide (Adj chain3 a b)) chain3 0 1
-- `1 ⇝ 2`：一步边，两步判定为假。
#eval decideK (fun a b => decide (Adj chain3 a b)) chain3 1 2

/-- 真例：`0 ⇝ 2`，与 `reach chain3 1 0 2` 一致。 -/
example : decideK (fun a b => decide (Adj chain3 a b)) chain3 0 2 = true := by
  decide

/-- 假例：`0 ⇝ 1` 两步判假，而 `reach chain3 0 0 1` 一步为真——
「`reach` 恰 `2^k` 步」与 `reachZ`「≤ `2^k` 步」的分界在 `k = 1` 已可见。 -/
example : decideK (fun a b => decide (Adj chain3 a b)) chain3 0 1 = false := by
  decide

/-- `decideK_one` 在链图上落地：判真 ⟺ `reach 1` 判真。 -/
example : decideK (fun a b => decide (Adj chain3 a b)) chain3 0 2 = true ∧
    reach chain3 1 0 2 = true :=
  ⟨by decide, (decideK_one chain3 0 2).1 (by decide)⟩

/-! ## §5 数字：`1 ≠ 0`、`2 ≠ 1`（带具体值的 `≠`） -/

/-- `1 ≠ 0`。 -/
theorem num_one_ne_zero : (1 : ℕ) ≠ 0 := by decide

/-- `2 ≠ 1`。 -/
theorem num_two_ne_one : (2 : ℕ) ≠ 1 := by decide

/-- 具体化：`k = 1` 层的真值与 `k = 0` 层不同（链上 `0 ⇝ 2`）。 -/
example : reach chain3 0 0 2 ≠ true := by decide

/-! ## §6 公理自检 -/

#print axioms decideK_correct
#print axioms decideKZ_correct
#print axioms decide_adj_iff_reach_zero
#print axioms decideK_one
#print axioms num_one_ne_zero
#print axioms num_two_ne_one

end PvsNP
