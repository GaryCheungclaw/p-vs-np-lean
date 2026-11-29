import PvsNP.HFlipReal

/-!
# T19 · `FlipAccept` 的可满足性（设计判断，不造机器）

## 0. 结论先说（三个问题的答案）

**Q1：`FlipAccept` 里那台 `B` 是普通 TM 还是 OTM？**

普通 TM，**没有 oracle 槽**。三处逐字依据：

* `PvsNP/TuringMachine.lean:33` `structure TM (Q Γ : Type)` 只有
  `start accept reject blank inp δ` 七个字段 —— 第二个参数 `Γ` 是**带字母表**，不是 oracle。
* `PvsNP/Relativization.lean:24` `structure OTM (Q Γ : Type) extends TM Q Γ` 才加
  `ask yes no wr`；`Relativization.lean:50` `def orun (O : List Bool → Bool) : ℕ → OCfg → OCfg`
  —— **oracle 是运行时的显式参数**，不在机器里。
* `HFlipReal.lean:76` `def FlipAccept (B : TM Qb (Option Bool)) (j : ℕ) : Prop`：`B` 的类型是
  `TM`（不是 `OTM`），里面出现的运行算子是 `B.run`（`TM.run`，两参），
  而 `OtmAccept`（`SelfRefSem.lean:63`）那一侧才有 `orun upspaceOracle`。
  `Option Bool` 只是三符号带字母表 `{none, some false, some true}`（`TagPrinter.lean:29`
  同一套），是设备把 oracle 答案**当带符号**读的载体，不是 oracle 接口。

**Q2：`FlipAccept` 可满足吗？**

* **不是"不可满足"**：本文件给了一个**具体可满足实例**
  `flipAccept_satisfiable : ∃ j B, FlipAccept B j`
  （取 `j` = 一律拒绝的 OTM，`B` = 一开始就接受的那台；零步即成立）。
* **也不是定理**：`flipAccept_not_universal` 给出反例
  （取 `j` = 一开始就接受的 OTM，`B` 全接受 ⇒ `FlipAccept` 假）。
  `B` 是自由参数，所以 `∀ B, FlipAccept B j` 对有些 `j` 直接假（`HFlipReal.lean:18` 同款论证）。
* 因此 `FlipAccept` 是**一台机器的规格**：对每个 `j` 是「存在这样的 `B`」这种存在命题，
  在框架里**既未证也未反证**。而 T7 的 `OracleAsk.query_space_unbounded`（`OracleAsk.lean:104`）
  否定的只是「**单一固定多项式空间预算**能忠实回答所有 tag」
  （`AnswersUpspaceInSpace D` 里的 `fun n => n ^ D + D`），
  它**不**否定「一台不带 oracle、但空间不受限的 TM」——两者不是同一句话，
  所以**不能**拿 T7 判 `FlipAccept` 不可满足（那样写就是假定理）。

**Q3：这套框架的 `hsem` 要求什么？**

要求**造出判定器**，不是允许调用 oracle：`hsem_of_device`（`HSemAssembly`）的语义前提
`FlipAccept B j` 量化在 `TM` 上，`B` 的每一次运行都是 `TM.run`，没有任何地方能塞
`List Bool → Bool`。换句话说：`hsem` 的全部"oracle 含量"都压在 `OtmAccept` 那一侧，
`B` 这一侧必须**自己**复现那些答案（这正是 T7 说固定空间子机做不到的地方）。

## 1. 本文件交付

| 件 | 内容 | 状态 |
|---|---|---|
| `flipAccept_unfold` | `FlipAccept` 展开成只含 `TM.run` 的形状（无 oracle 参数，可核对） | ✅ `Iff.rfl` |
| `otmAccept_unfold` | `OtmAccept` 展开：**那一侧**才有 `orun upspaceOracle` | ✅ `rfl` |
| `flipAccept_of_never_otm` | 通用判据：`B` 全接受 ∧ 证书无一被 OTM 接受 ⇒ `FlipAccept` | ✅ 证 |
| `not_flipAccept_of_always_accept` | 通用反例形状：`B` 全接受 ∧ 某证书被接受 ⇒ `¬ FlipAccept` | ✅ 证 |
| `acceptAllTM` / `rejectOTM` / `acceptOTM` | 三台平凡机（`Q = Bool` 或 `Fin 2`） | 定义 |
| `jReject` / `jAccept` | 由 `enumDecider_surjective` 取到的两个编号 | 定义 |
| `not_otmAccept_jReject` | 一律拒绝的 `j`：`OtmAccept` 恒假 | ✅ 证 |
| `otmAccept_jAccept` | 一律接受的 `j`：`OtmAccept` 恒真 | ✅ 证 |
| `flipAccept_satisfiable` | **可满足**（存在 `j`、`B`） | ✅ 证 |
| `flipAccept_not_universal` | **不是定理**（存在 `j` 使某 `B` 失败） | ✅ 证 |

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。

## 2. 与 T7 的关系（精确边界，写清不越界）

`query_space_unbounded (D) : ∃ i z, 2 ≤ |z| ∧ |z|^D + D < |z|^(d_i) + d_i`
（`OracleAsk.lean:104`）否定的命题是 `AnswersUpspaceInSpace D`
（`OracleAsk.lean:60`：`∃ M : TM (Fin k) (Fin m), ComputesBoolInSpace M upspaceOracle (fun n => n ^ D + D)`）
——**带空间上界**的那一款。`FlipAccept` 的类型里**没有 `D`**，也没有任何空间上界，
所以它是 T7 留白的那一档：「一台机器、预算不设限」。本文件因此不说
「`FlipAccept` 不可满足」，只说：**它在框架内是待建的机器，而不是矛盾**；
且**任何**用固定空间子机去接的做法都被 T7 判死（`OracleAsk.upspaceOracleTrunc_ne` 同一条理由：
截断就是换了 oracle）。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace FlipAcceptSat

open TM
open Polynomial
open PvsNP.EnumLoop
open PvsNP.SelfRefSem (OtmAccept)
open PvsNP.HFlipReal (FlipAccept)

variable {Qb : Type} [DecidableEq Qb]

/-! ## 3. 两台运行算子并排：`TM.run`（无 oracle） vs `OTM.orun`（吃 oracle）

这一节只做**类型层**的核对，不涉及任何语义假设。 -/

/-- `FlipAccept` 展开后只出现 `TM.run`：`TM.run B t c`（两参）。
注意 `B.run` 就是 `TM.run B`，**没有** `List Bool → Bool` 这个位置。 -/
theorem flipAccept_unfold (B : TM Qb (Option Bool)) (j : ℕ) :
    FlipAccept B j ↔
      ∀ m : ℕ, ∀ s : List Bool, s.length = m →
        ((∃ t : ℕ, TM.run B t (homeAt B.start s) = homeAt B.accept s) ↔ ¬ OtmAccept j s) :=
  Iff.rfl

/-- `OtmAccept` 展开：`orun` 的**第一个显式参数**就是 oracle `upspaceOracle`。
即：oracle 含量全在这一侧，`B` 那一侧一格都没有。 -/
theorem otmAccept_unfold (j : ℕ) (y : List Bool) :
    OtmAccept j y =
      (((enumDecider j).M.orun upspaceOracle ((enumDecider j).p.eval y.length)
        ((enumDecider j).M.oinit y)).cfg.state = (enumDecider j).M.accept) :=
  rfl

/-! ## 4. 机器无关的两条判据（`FlipAccept` 的逻辑骨架）

`FlipAccept B j` 是「B 跑到 accept ⟺ 证书不被 OTM 接受」。所以：

* `OtmAccept j` 恒假 + `B` 全接受 ⇒ `FlipAccept` 成立（**存在性**的钥匙）；
* `OtmAccept j` 有真点 + `B` 全接受 ⇒ `FlipAccept` 假（**非定理**的钥匙）。
-/

/-- `B` 对每个输入都能跑到 accept（全接受机）。 -/
def AlwaysAccepts (B : TM Qb (Option Bool)) : Prop :=
  ∀ s : List Bool, ∃ t : ℕ, B.run t (homeAt B.start s) = homeAt B.accept s

/-- **可满足的一半**：`B` 全接受、`OtmAccept j` 恒假 ⇒ `FlipAccept B j`。 -/
theorem flipAccept_of_never_otm {B : TM Qb (Option Bool)} {j : ℕ}
    (hB : AlwaysAccepts B) (hj : ∀ s : List Bool, ¬ OtmAccept j s) : FlipAccept B j := by
  intro m s _
  exact ⟨fun _ => hj s, fun _ => hB s⟩

/-- **非定理的一半**：`B` 全接受、`OtmAccept j` 有真点 ⇒ `¬ FlipAccept B j`。 -/
theorem not_flipAccept_of_always_accept {B : TM Qb (Option Bool)} {j : ℕ}
    (hB : AlwaysAccepts B) (hj : ∃ s : List Bool, OtmAccept j s) : ¬ FlipAccept B j := by
  intro h
  obtain ⟨s, hs⟩ := hj
  exact (h s.length s rfl).mp (hB s) hs

/-! ## 5. 三台平凡机 -/

/-- 一开始就接受（`start = accept = true`，`reject = false`）。 -/
def acceptAllTM : TM Bool (Option Bool) where
  start := true
  accept := true
  reject := false
  blank := none
  inp := some
  δ := fun _ _ => (true, none, Dir.stay)

/-- 一律拒绝的 OTM（`start = reject = 0`，`accept = 1`；零步即停在 `reject`）。 -/
def rejectOTM : OTM (Fin 2) (Fin 1) where
  start := 0
  accept := 1
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)
  ask := 0
  yes := 0
  no := 0
  wr := fun _ _ => none

/-- 一律接受的 OTM（`start = accept = 0`，`reject = 1`；零步即在 `accept`）。 -/
def acceptOTM : OTM (Fin 2) (Fin 1) where
  start := 0
  accept := 0
  reject := 1
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)
  ask := 0
  yes := 0
  no := 0
  wr := fun _ _ => none

theorem acceptAllTM_always : AlwaysAccepts acceptAllTM := fun _ => ⟨0, rfl⟩

/-! ## 6. 两个编号（`enumDecider` 满射） -/

/-- 一律拒绝的 decider（多项式 `0`）。 -/
noncomputable def rejectDec : OracleDecider := ⟨2, 1, rejectOTM, 0⟩

/-- 一律接受的 decider（多项式 `0`）。 -/
noncomputable def acceptDec : OracleDecider := ⟨2, 1, acceptOTM, 0⟩

/-- 取「一律拒绝」那个编号。 -/
noncomputable def jReject : ℕ := Classical.choose (enumDecider_surjective rejectDec)

theorem enumDecider_jReject : enumDecider jReject = rejectDec :=
  Classical.choose_spec (enumDecider_surjective rejectDec)

/-- 取「一律接受」那个编号。 -/
noncomputable def jAccept : ℕ := Classical.choose (enumDecider_surjective acceptDec)

theorem enumDecider_jAccept : enumDecider jAccept = acceptDec :=
  Classical.choose_spec (enumDecider_surjective acceptDec)

/-! ## 7. 零步语义：`p = 0` 时 `orun` 不动，状态就是 `start` -/

theorem oinit_state (M : OTM (Fin 2) (Fin 1)) (s : List Bool) :
    (M.oinit s).cfg.state = M.start := by
  cases s <;> rfl

/-- `p = 0` ⇒ 跑 0 步 ⇒ 状态仍是 `start`。 -/
theorem orun_eval_zero (M : OTM (Fin 2) (Fin 1)) (p : ℕ[X]) (hp : p = 0) (s : List Bool) :
    (M.orun upspaceOracle (p.eval s.length) (M.oinit s)).cfg.state = M.start := by
  subst hp
  rw [Polynomial.eval_zero]
  exact oinit_state M s

/-! ## 8. 两个编号上的 `OtmAccept` 真值（两个极端） -/

/-- 「一律拒绝」的编号：`OtmAccept` 恒假。 -/
theorem not_otmAccept_jReject (s : List Bool) : ¬ OtmAccept jReject s := by
  unfold OtmAccept
  rw [enumDecider_jReject]
  cases s with
  | nil => simp [rejectDec, rejectOTM, OTM.orun, OTM.oinit, TM.init, Polynomial.eval_zero]
  | cons b bs => simp [rejectDec, rejectOTM, OTM.orun, OTM.oinit, TM.init, Polynomial.eval_zero]

/-- 「一律接受」的编号：`OtmAccept` 恒真。 -/
theorem otmAccept_jAccept (s : List Bool) : OtmAccept jAccept s := by
  unfold OtmAccept
  rw [enumDecider_jAccept]
  cases s with
  | nil => simp [acceptDec, acceptOTM, OTM.orun, OTM.oinit, TM.init, Polynomial.eval_zero]
  | cons b bs => simp [acceptDec, acceptOTM, OTM.orun, OTM.oinit, TM.init, Polynomial.eval_zero]

/-! ## 9. 主结论：可满足 ∧ 非定理

**可满足**：`FlipAccept` 不是「在这套框架里不可满足」的那类命题 —— 它有一个具体实例。
**非定理**：它也不是对任意 `B` 都成立的事（`B` 是自由参数，全接受机就是反例）。
合起来：它是**一台机器的规格**，只能作为假设/义务传下去，不能当定理用。
-/

/-- **可满足**：存在一个 `j` 与一台普通 `TM` 使 `FlipAccept` 成立。 -/
theorem flipAccept_satisfiable :
    ∃ (j : ℕ) (B : TM Bool (Option Bool)), FlipAccept B j :=
  ⟨jReject, acceptAllTM, flipAccept_of_never_otm acceptAllTM_always not_otmAccept_jReject⟩

/-- **不是定理**：存在 `j`，使得「对所有机器 `B` 都有 `FlipAccept B j`」为假。 -/
theorem flipAccept_not_universal :
    ∃ j : ℕ,
      ¬ (∀ (Q : Type) (_ : DecidableEq Q) (B : TM Q (Option Bool)), FlipAccept B j) :=
  ⟨jAccept, fun h =>
    not_flipAccept_of_always_accept acceptAllTM_always ⟨[], otmAccept_jAccept []⟩
      (h Bool inferInstance acceptAllTM)⟩

/-! ## 10. 公理审计 -/

#print axioms PvsNP.FlipAcceptSat.flipAccept_unfold
#print axioms PvsNP.FlipAcceptSat.otmAccept_unfold
#print axioms PvsNP.FlipAcceptSat.flipAccept_of_never_otm
#print axioms PvsNP.FlipAcceptSat.not_flipAccept_of_always_accept
#print axioms PvsNP.FlipAcceptSat.not_otmAccept_jReject
#print axioms PvsNP.FlipAcceptSat.otmAccept_jAccept
#print axioms PvsNP.FlipAcceptSat.flipAccept_satisfiable
#print axioms PvsNP.FlipAcceptSat.flipAccept_not_universal

end FlipAcceptSat
end PvsNP
