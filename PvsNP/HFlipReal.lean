import PvsNP.HSemAssembly

/-!
# T18 · `hflip` 落地：符号翻转是**免费的**，剩下的只有「内层机真的算 OTM」

## 0. 判断（先说结论）

现场：`HSemAssembly.hsem_of_device` 的两条假设是 `DeviceLayer`（机器层，T17 在做）
和

```
hflip : ∀ m s, s.length = m →
  ((∃ t, B.run t (homeAt B.start s) = homeAt B.reject s) ↔ OtmAccept j s)
```

**判断：`hflip` 是「结构性假设」，不是可由现有机器证明的命题。** 三条依据：

1. **`B` 是自由参数。** `hflip` 量化在一台任意 `B : TM Qb (Option Bool)` 上；
   对任意 `B` 它显然假（取 `B` 恒接受即可）。所以它不可能作为定理成立，
   只能是「`B` 长这样」的规格。
2. **`OtmAccept` 是带 oracle 的语义。** `OtmAccept j y` 展开是
   `((enumDecider j).M.orun upspaceOracle …).cfg.state = accept`，而
   `upspaceOracle`（`SpaceSim.lean`）是 `∃ i x, w = tagEncode i x ∧ acceptsInSpace …`
   这种**无界存在**定义的 `noncomputable` 函数。要让一台 `TM` 复现它，
   必须先有「解 tag → 挑 `spaceDeciderOf i` → 在同一指数下跑起来」那台机器
   （`AskVsOracle` 里记的缺口 `¬ SubAnswerSpec (boundedOracle D) D`），
   而 `OracleAsk.query_space_unbounded` 又证明**单一固定预算**答不全所有 tag。
3. **但 `hflip` 里的「符号翻转」那一半是免费的。** `TM.step` 确定性 +
   停机态是驻点（`EnumLoop.InnerOK` 已给「逐候选干净停机」与 `accept ≠ reject`）
   ⇒ 「跑到 reject」与「跑到 accept」互斥且穷尽。本文件把这一半**证死**。

## 1. 本文件交付

| 件 | 内容 | 状态 |
|---|---|---|
| `not_both` | 同一候选不可能既跑到 accept 又跑到 reject（确定性 + 驻点）| ✅ 证 |
| `reach_reject_iff_not_reach_accept` | `InnerOK` ⇒ 「跑到 reject」⟺「跑不到 accept」| ✅ 证 |
| `HFlip` / `FlipAccept` | 两条假设的**数据化形式**（`reject ↔ OTM` / `accept ↔ ¬OTM`）| 定义 |
| `hflip_of_flipAccept` | 去翻转版 ⇒ 原 `hflip`（**符号翻转零成本**）| ✅ 证 |
| `flipAccept_of_hflip` | 反向：原 `hflip` ⇒ 去翻转版 | ✅ 证 |
| `hflip_iff_flipAccept` | 两者**等价**（在 `InnerOK` 下，逐字）| ✅ 证 |
| `hsem_of_device_flipAccept` | 于是 `hsem` 的语义前提可只写 accept 侧 | ✅ 证（接 `hsem_of_device`）|
| `FlipAccept`（Prop）| **剩余唯一义务**：内层机是全的补语言判定器 | ❌ 未证（= 缺机器）|

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace HFlipReal

open TM
open Polynomial
open PvsNP.EnumLoop
open PvsNP.SelfRefSem (OtmAccept)

/-! ## 2. 两条假设的数据化形式

`hflip` 原文是 **reject 侧**：内层机**拒绝** ⟺ OTM **接受**。
去翻转版是 **accept 侧**：内层机**接受** ⟺ OTM **不接受**。
两者在 `InnerOK`（干净停机 + `accept ≠ reject`）下等价（下面证）。
注意 `FlipAccept` 就是「`B` 是一台全的**补**判定器」——它才是真正缺的那台机器。 -/

variable {Qb : Type} [DecidableEq Qb]

/-- 原 `hflip` 的逐字形状（reject 侧）。 -/
def HFlip (B : TM Qb (Option Bool)) (j : ℕ) : Prop :=
  ∀ m : ℕ, ∀ s : List Bool, s.length = m →
    ((∃ t : ℕ, B.run t (homeAt B.start s) = homeAt B.reject s) ↔ OtmAccept j s)

/-- 去符号翻转的 accept 侧：内层机 `B` **接受** ⟺ 证书**不是** OTM 接受。
读法：`B` 是一台**全的、决定 `OtmAccept j` 之补**的判定器（`InnerOK` 给的全性）。 -/
def FlipAccept (B : TM Qb (Option Bool)) (j : ℕ) : Prop :=
  ∀ m : ℕ, ∀ s : List Bool, s.length = m →
    ((∃ t : ℕ, B.run t (homeAt B.start s) = homeAt B.accept s) ↔ ¬ OtmAccept j s)

/-! ## 3. 符号翻转是免费的（确定性 + 驻点）

`TM.step` 在停机态是驻点（`TM.step_of_halted`），所以一旦跑到 `homeAt accept s`
就永远停在那儿；跑到 `homeAt reject s` 同理。两者状态不同 ⇒ 不可能都到达。 -/

/-- `homeAt accept s ≠ homeAt reject s`（由 `accept ≠ reject` 与状态投影）。 -/
theorem homeAt_acc_ne_rej (B : TM Qb (Option Bool)) (hne : B.accept ≠ B.reject)
    (s : List Bool) : homeAt B.accept s ≠ homeAt B.reject s := by
  intro h
  have h1 : (homeAt B.accept s).state = B.accept := homeAt_state_self B.accept s
  have h2 : (homeAt B.reject s).state = B.reject := homeAt_state_self B.reject s
  exact hne (by rw [← h1, ← h2]; exact congrArg Cfg.state h)

/-- **互斥**：同一候选不可能既跑到 accept 又跑到 reject。 -/
theorem not_both (B : TM Qb (Option Bool)) (hne : B.accept ≠ B.reject) (s : List Bool) :
    ¬ ((∃ t : ℕ, B.run t (homeAt B.start s) = homeAt B.accept s) ∧
       (∃ t : ℕ, B.run t (homeAt B.start s) = homeAt B.reject s)) := by
  rintro ⟨⟨t1, h1⟩, ⟨t2, h2⟩⟩
  have hfix_acc : ∀ n : ℕ, B.run n (homeAt B.accept s) = homeAt B.accept s :=
    fun n => B.run_of_halted (Or.inl (homeAt_state_self B.accept s)) n
  have hfix_rej : ∀ n : ℕ, B.run n (homeAt B.reject s) = homeAt B.reject s :=
    fun n => B.run_of_halted (Or.inr (homeAt_state_self B.reject s)) n
  rcases le_total t1 t2 with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hsame : homeAt B.reject s = homeAt B.accept s := by
      rw [← h2, B.run_add t1 k (homeAt B.start s), h1, hfix_acc]
    exact (homeAt_acc_ne_rej B hne s) hsame.symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hsame : homeAt B.accept s = homeAt B.reject s := by
      rw [← h1, B.run_add t2 k (homeAt B.start s), h2, hfix_rej]
    exact (homeAt_acc_ne_rej B hne s) hsame

/-- **穷尽性 + 互斥性**：`InnerOK`（逐候选干净停机、`accept ≠ reject`）下，
「跑到 reject」⟺「跑不到 accept」。这就是 `hflip` 里的「符号翻转」的全部内容。 -/
theorem reach_reject_iff_not_reach_accept {B : TM Qb (Option Bool)} {m b : ℕ}
    (hb : InnerOK B m b) {s : List Bool} (hlen : s.length = m) :
    ((∃ t : ℕ, B.run t (homeAt B.start s) = homeAt B.reject s) ↔
      ¬ (∃ t : ℕ, B.run t (homeAt B.start s) = homeAt B.accept s)) := by
  constructor
  · rintro ⟨t, ht⟩ ⟨t', ht'⟩
    exact not_both B hb.ne s ⟨⟨t', ht'⟩, ⟨t, ht⟩⟩
  · intro hna
    obtain ⟨t, -, hdisj, -⟩ := hb.clean s hlen
    rcases hdisj with h | h
    · exact absurd ⟨t, h⟩ hna
    · exact ⟨t, h⟩

/-! ## 4. 两条假设等价（`InnerOK` 下，逐字双向） -/

/-- **去翻转 ⇒ 原 `hflip`**：accept 侧规格 + `InnerOK` ⇒ reject 侧规格。 -/
theorem hflip_of_flipAccept {j : ℕ} {B : TM Qb (Option Bool)} {bb : ℕ → ℕ}
    (hok : ∀ m : ℕ, InnerOK B m (bb m)) (h : FlipAccept B j) : HFlip B j := by
  intro m s hlen
  have h1 := reach_reject_iff_not_reach_accept (hb := hok m) (s := s) hlen
  have h2 := h m s hlen
  rw [h1, h2]
  exact ⟨fun hn => Classical.not_not.mp hn, fun hp => Classical.not_not.mpr hp⟩

/-- **原 `hflip` ⇒ 去翻转**（反向，同样只靠 `InnerOK`）。 -/
theorem flipAccept_of_hflip {j : ℕ} {B : TM Qb (Option Bool)} {bb : ℕ → ℕ}
    (hok : ∀ m : ℕ, InnerOK B m (bb m)) (h : HFlip B j) : FlipAccept B j := by
  intro m s hlen
  have h1 := reach_reject_iff_not_reach_accept (hb := hok m) (s := s) hlen
  have h2 := h m s hlen
  have h3 : ¬ (∃ t : ℕ, B.run t (homeAt B.start s) = homeAt B.accept s)
      ↔ OtmAccept j s := h1.symm.trans h2
  constructor
  · intro ha ho
    exact (h3.mpr ho) ha
  · intro hno
    by_contra hna
    exact hno (h3.mp hna)

/-- **等价**：在 `InnerOK` 下，`hflip`（reject 侧）与 `FlipAccept`（accept 侧）**逐字等价**。
也就是说：`hsem` 的语义前提里**没有**「符号翻转」这一项，只剩「内层机 = 证书判定器」。 -/
theorem hflip_iff_flipAccept {j : ℕ} {B : TM Qb (Option Bool)} {bb : ℕ → ℕ}
    (hok : ∀ m : ℕ, InnerOK B m (bb m)) : HFlip B j ↔ FlipAccept B j :=
  ⟨flipAccept_of_hflip hok, hflip_of_flipAccept hok⟩

/-! ## 5. 接回 `hsem`：语义前提可只写 accept 侧

`HSemAssembly.hsem_of_device` 要 `hflip`；现在可以用 `FlipAccept` 换掉它。 -/

/-- **`hsem`（accept 侧假设版）**：`DeviceLayer` + 「内层机是全的补判定器」⇒ `HSem`。 -/
theorem hsem_of_device_flipAccept {j : ℕ} {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) {B : TM Qb (Option Bool)} (bb : ℕ → ℕ)
    (h : FlipAccept B j) (hD : PvsNP.HSemAssembly.DeviceLayer M T B q bb) :
    PvsNP.SelfRefSem.HSem j q M T :=
  PvsNP.HSemAssembly.hsem_of_device M T B bb (hflip_of_flipAccept hD.1 h) hD

/-! ## 6. 剩余义务的精确形状（不给 sorry，只给 Prop）

`FlipAccept B j` 就是剩余义务，它的机器含义：

* `B` 对每个长度 `m` 的串都**停机**（`InnerOK.clean` 给上界 `bb m`）；
* 出口 accept ⟺ `¬ OtmAccept j s`。

换成「要有哪台机器」：一台 `TM`，它在 `homeAt B.start s` 上
1. 把 `s` 解成 oracle 查询的 tag（若无 tag，答 `false`）；
2. 按 tag 选 `spaceDeciderOf i`，在同一指数 `d_i` 下跑 `acceptsInSpace`；
3. 答案取反后走到 accept/reject。
这条**不可**由「单一固定预算子机」给出：`OracleAsk.query_space_unbounded`
说对任何预算 `D` 都有 tag 的忠实答案超出 `|z|^D + D`。
所以 `FlipAccept` 不是 `DeviceLayer` 的推论，而是一台**新机器**的规格。 -/

/-- 剩余义务的精确形式（机器无关的读法）：存在一台对 `OtmAccept j` 之补全判定的内层机。 -/
def ResidualObligation (j : ℕ) : Prop :=
  ∃ (Q : Type) (_ : DecidableEq Q) (B : TM Q (Option Bool)) (bb : ℕ → ℕ),
    (∀ m : ℕ, InnerOK B m (bb m)) ∧
    ∀ m : ℕ, ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, B.run t (homeAt B.start s) = homeAt B.accept s) ↔ ¬ OtmAccept j s)

/-- `FlipAccept` ⇒ `ResidualObligation`（把机器打包进去）。 -/
theorem residual_of_flipAccept {j : ℕ} {B : TM Qb (Option Bool)} {bb : ℕ → ℕ}
    (hok : ∀ m : ℕ, InnerOK B m (bb m)) (h : FlipAccept B j) : ResidualObligation j :=
  ⟨Qb, inferInstance, B, bb, hok, h⟩

/-! ## 7. 公理审计 -/

#print axioms PvsNP.HFlipReal.not_both
#print axioms PvsNP.HFlipReal.reach_reject_iff_not_reach_accept
#print axioms PvsNP.HFlipReal.hflip_of_flipAccept
#print axioms PvsNP.HFlipReal.flipAccept_of_hflip
#print axioms PvsNP.HFlipReal.hflip_iff_flipAccept
#print axioms PvsNP.HFlipReal.hsem_of_device_flipAccept

end HFlipReal
end PvsNP
