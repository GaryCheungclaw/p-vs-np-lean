/-
# E25：`PolyNTIME` 的闭合性（并 / 交 / 补 / 重编码），以及 E21 前提与 E23 障碍的对齐

本文件**只新建**，不改任何既有 `.lean`。基于

* `PvsNP/PolyNTIMESingle.lean` 的单机 `PolyNTIME`
  （`∃ M acc cf kf, 全分支在 cf(n+1)^kf 内停机 ∧ L x ↔ 该界内接受`），
* `PvsNP/WrapperObstruction.lean`（E23）的 `SingleWrapperHypothesis` 障碍与
  `encSurj` / `encInj` 两个具体编码，

做三件事，并把「真证成的」与「降级为显式假设的」严格分开（§7 是总账）。

## 1. 补封闭（§2）

**结论**：本文件**不**声称 `PolyNTIME` 对补封闭：该命题等价于 `NP = coNP`，
是开放问题，不能在这里证。真证成的是：

* `NTIME_compl_of_det` / `PolyNTIME_compl_of_det`：**确定机**（`Det`）在
  「`t` 时刻恰有一个格局且已停机」时，把接受集取反 `!acc` 得到补语言
  （复用 E14 的 `acceptsWithin_compl`）。
* `PolyNTIME_compl_of_DTIME`：多项式 `DTIME ⊆ PolyNTIME` 的补版（直接由 E14
  `DTIME_poly_subset_coPolyNTIME` 得到）。
* `flip_acc_not_complement`：**机器检验的反例**，说明对一般非确定机
  「取反接受集」并不给出补语言：存在 `M acc t L`，`L` 由 `(M, acc, t)` 判定，
  但 `!acc` 在同一个 `t` 上接受**全部**输入，而 `¬L` 为空。
  所以 §2 的确定机前提不是装饰，是必需的。

## 2. 有限并 / 交（§3）

**真证成（零假设）**：

* `acceptsWithin_or` + `NTIME_or_same` / `PolyNTIME_union_sameMachine`：
  **同一台**机器上，把接受集取 `||` 恰好得到语言并（存在性语义对 `∨` 天然分配）。
* `PolyNTIME_union_sameMachine_bounds`：同机但**两个不同的多项式时间界**，
  取 `(cf₁+cf₂)(n+1)^(kf₁+kf₂)` 支配两者（`NTIME_mono_same` + `poly_bound_add`）。
* `acceptsWithin_and_of_det` + `NTIME_and_same_of_det` /
  `PolyNTIME_inter_sameMachine_det`：**同一台确定机**上，把接受集取 `&&`
  恰好得到语言交（唯一路径使「同一条分支」成立）。
* `PolyNTIME_inter_sameMachine_det_bounds`：同确定机、两个不同时间界的交；
  两条界下的唯一接受路径必须**重合**（否则先停机的那条已把运行集清空）。

**降级为显式假设**：两台**不同**机器之间的并 / 交需要「机器合成」（乘积机 /
首步非确定分派 + 状态嵌入模拟关系）。本仓库的 `NondetTM` 模型（`Cfg` 用
`List` 表示左右带）没有现成的状态/字母表嵌入模拟引理，本文件不做这个构造。
因此把机器合成写成两条**命名假设**：

* `MachineOrCombine`（`NTIME_or_same` 的两机版，见 §3.3），
* `MachineAndCombine`（两机交版），

并证明它们**蕴含** `PolyNTIME` 的并 / 交封闭（`PolyNTIME_union_of_combine` /
`PolyNTIME_inter_of_combine`），以及有限并的列表版
（`PolyNTIME_list_union_of_combine`）。假设的非空性由 §3.2 的同机定理给出：
同机情形是这两条假设的实例。

## 3. 多项式时间重编码（§4）

**降级**：`PolyRecodeClosed`（对任意多项式长度界的 `g`，`L ↦ L ∘ g` 保持
`PolyNTIME`）写成显式假设。缺口是**顺序合成**：跑 `g` 的机器、把输出带当输入
再跑 `L` 的机器，需要输出带约定 + 回头 + 状态嵌入，本仓库没有。
**真证成的特例**：常数重编码（`PolyNTIME_comp_const`，**无条件**成立：
常语言只能是 `⊤` 或 `∅`）与恒等重编码（`PolyNTIME_comp_id`）——
它们说明 `PolyRecodeClosed` 的结论形状不是空话。

## 4. E21 的 `hEnc` 与 E23 的满射障碍（§5）

E21 的 `hEnc`（本文件 `SizeBoundEnc`）：

    ∃ cE kE, ∀ f, Formula.size f ≤ cE * ((enc f).length + 1) ^ kE

这是「编码不把公式压得太短」的**下界**。E23 证明：`enc` 满射 ⇒
`¬ SingleWrapperHypothesis enc`，从而 E21 的条件式主定理在满射编码上不可用。

**机器检验的事实（不是猜想）**：

* `sizeBoundEnc_encInj`：单射非满射的 `encInj` **满足** `hEnc`（取 `cE=2, kE=1`）；
* `not_sizeBoundEnc_encSurj`：满射的 `encSurj` **不满足** `hEnc`
  （它把所有非变元公式压成 `[]`，而 `size (neg^m ⊥) = m+1` 无界）；
* `two_regimes`：上面两条合起来 —— `hEnc` 有一个非满射实例（`encInj`），
  而 E23 的具体满射编码 `encSurj` 不满足 `hEnc`；
* `no_conflict`：E23 的障碍与 E21 的 `hEnc` **不冲突**的精确形式：
  在 `encSurj` 上 E21 的前提 `hEnc` 失败（定理不适用），E23 的 `hW` 也失败
  （障碍成立）；在 `encInj` 上 `hEnc` 成立而 E23 的障碍不适用（非满射）。
  换言之：E21 的主定理从不在 E23 的反例上被实例化，二者没有矛盾。

**附带审计发现（机器检验）**：`Formula.size` 无界（`not_bounded_size`），
所以 E21 §7 的 `kE = 0` 分支前提 `∃ cE, ∀ f, size f ≤ cE` **不可满足**
（`no_kE_zero_bound`）。因此 E21 的 `famSimulates_of_kE_zero` 与
`NP_subset_PolyNTIME_of_checkTape_kE_zero` 是**空真**，不能当作
`FamSimulates` 非空性的证据；本文件 `sizeBoundEnc_encInj` 给出的
`kE = 1` 实例才是非空见证。

**明确没证**：`hEnc ⇒ ¬ Surjective enc`。本文件**不证它，也不证其否定**：
`two_regimes` 只给出两个分别成立的实例（`hEnc ∧ ¬满射` 与 `满射 ∧ ¬hEnc`），
这**不足以**反驳该蕴含。附带的计数观察说明该蕴含很可能不成立：
`kE ≥ 1` 时，大小 ≤ `c(N+1)^k` 的公式数约为 `4^{c(N+1)^k}`，
远多于长度 ≤ `N` 的串数 `2^{N+1}`，计数不产生矛盾（但这只是启发式，
本文件没有形式化，也没有构造出 `hEnc` 的满射实例）。

## 5. 反退化（§6）

* `singleton_nil_mem_PolyNTIME`：具体语言 `{[]}`（**非**全体、**非**空）
  属于 `PolyNTIME`，用一台 3 状态显式机器（读头符号直接判定）机检；
* `empty_mem_PolyNTIME`（§1 证明，供 §3.3 的有限并使用）：空语言属于 `PolyNTIME`；
* `pairTT_not_mem_NTIME_zero`（复用 E14）：`{[true,true]} ∉ NTIME 0`；
* `not_forall_PolyNTIME` / `PolyNTIME_ne_top`（复用 E21）：存在不在
  `PolyNTIME` 里的语言，故上面的成员资格不是「类等于全集」式的废话。

零 `sorry` / `admit` / 新增 `axiom`；公理足迹见 §8。
-/

import PvsNP.WrapperObstruction
import Mathlib.Data.Nat.Pairing

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PvsNP.PolyNTIMEClosure

open PvsNP.NondetTMReal
open PvsNP.ProofSystemReal
open PvsNP.PolyNTIMESingle (encSurj encInj fcode SingleWrapperHypothesis
  not_hW_of_surjective encInj_not_surjective encSurj_surjective
  pairTT_not_mem_NTIME_zero not_forall_PolyNTIME PolyNTIME_ne_top)

/-- 本文件统一使用 E21/E23 的**单机** `PolyNTIME`。 -/
abbrev PolyNTIME (L : Lang) : Prop := PvsNP.PolyNTIMESingle.PolyNTIME L

/-! ## 1. 语言外延与基本搬运 -/

/-- 语言逐点等价 ⇒ `PolyNTIME` 成员资格不变（同机同界）。 -/
theorem PolyNTIME_congr {L₁ L₂ : Lang} (h : ∀ x : List Bool, L₁ x ↔ L₂ x)
    (hL : PolyNTIME L₁) : PolyNTIME L₂ := by
  obtain ⟨M, acc, cf, kf, htot, hmem⟩ := hL
  refine ⟨M, acc, cf, kf, htot, fun x => ?_⟩
  exact (h x).symm.trans (hmem x)

/-- `PolyNTIME` 与 E14 的 `∃ c k, NTIME (n ↦ c(n+1)^k)` 形式等价（复用 E21）。 -/
theorem PolyNTIME_iff_NTIME_poly (L : Lang) :
    PolyNTIME L ↔ ∃ c k : Nat, NTIME (fun n => c * (n + 1) ^ k) L :=
  PvsNP.PolyNTIMESingle.PolyNTIME_iff_E14 L

/-- 空语言属于 `PolyNTIME`（全拒绝的平凡机）。 -/
theorem empty_mem_PolyNTIME : PolyNTIME (fun _ : List Bool => False) := by
  refine ⟨trivialMachine, (fun _ => false), 1, 0, ?_, ?_⟩
  · intro x c hc
    have h1 : 1 * (x.length + 1) ^ 0 = 1 := by simp
    rw [h1] at hc
    have hnil : run trivialMachine 1 (init trivialMachine x) = [] :=
      run_one_of_halted trivialMachine (by rfl)
    rw [hnil] at hc
    exact absurd hc (by simp)
  · intro x
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨s, hs, c, hc, hh, ha⟩
      simp at ha

/-! ## 2. 补封闭：确定机可证，非确定机有机器检验的反例 -/

/-- **确定机的补**：`Det` + 「`t` 时刻恰有一个已停机的格局」⇒ 取反接受集得到补语言。

这是 `acceptsWithin_compl`（E14 §6）的 `NTIME` 包装。 -/
theorem NTIME_compl_of_det (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool)
    (f : Nat → Nat) (L : Lang) (hdet : Det M)
    (huniq : ∀ x : List Bool, ∃ c : C M, run M (f x.length) (init M x) = [c])
    (hhalt : ∀ x : List Bool, ∀ c : C M, run M (f x.length) (init M x) = [c] →
      Halted M c)
    (hmem : ∀ x : List Bool, L x ↔ AcceptsWithin M acc x (f x.length)) :
    NTIME f (fun x => ¬ L x) := by
  refine ⟨M, (fun q => !acc q), ?_, fun x => ?_⟩
  · intro x c hc
    obtain ⟨c0, hc0⟩ := huniq x
    rw [hc0] at hc
    have hce : c = c0 := by simpa using hc
    rw [hce]
    exact hhalt x c0 hc0
  · have hkey : AcceptsWithin M (fun q => !acc q) x (f x.length) ↔
        ¬ AcceptsWithin M acc x (f x.length) :=
      acceptsWithin_compl M hdet acc x (f x.length) (huniq x)
        (fun c hc => hhalt x c hc)
    constructor
    · intro hnx
      exact hkey.mpr (fun hA => hnx ((hmem x).mpr hA))
    · intro hA hL
      exact hkey.mp hA ((hmem x).mp hL)

/-- `PolyNTIME` 的确定机补封闭（多项式界版本）。 -/
theorem PolyNTIME_compl_of_det (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool)
    (cf kf : Nat) (L : Lang) (hdet : Det M)
    (huniq : ∀ x : List Bool, ∃ c : C M, run M (cf * (x.length + 1) ^ kf) (init M x) = [c])
    (hhalt : ∀ x : List Bool, ∀ c : C M,
      run M (cf * (x.length + 1) ^ kf) (init M x) = [c] → Halted M c)
    (hmem : ∀ x : List Bool, L x ↔ AcceptsWithin M acc x (cf * (x.length + 1) ^ kf)) :
    PolyNTIME (fun x => ¬ L x) :=
  ⟨M, (fun q => !acc q), cf, kf,
    (fun x c hc => by
      obtain ⟨c0, hc0⟩ := huniq x
      rw [hc0] at hc
      have hce : c = c0 := by simpa using hc
      rw [hce]; exact hhalt x c0 hc0),
    (fun x => by
      have hkey : AcceptsWithin M (fun q => !acc q) x (cf * (x.length + 1) ^ kf) ↔
          ¬ AcceptsWithin M acc x (cf * (x.length + 1) ^ kf) :=
        acceptsWithin_compl M hdet acc x (cf * (x.length + 1) ^ kf) (huniq x)
          (fun c hc => hhalt x c hc)
      constructor
      · intro hnx; exact hkey.mpr (fun hA => hnx ((hmem x).mpr hA))
      · intro hA hL; exact hkey.mp hA ((hmem x).mp hL))⟩

/-- **多项式 `DTIME` 的补封闭**（复用 E14 `DTIME_poly_subset_coPolyNTIME`）。 -/
theorem PolyNTIME_compl_of_DTIME {L : Lang}
    (h : ∃ c k : Nat, DTIME (fun n => c * (n + 1) ^ k) L) :
    PolyNTIME (fun x => ¬ L x) :=
  (PvsNP.PolyNTIMESingle.PolyNTIME_iff_E14 _).mpr
    (DTIME_poly_subset_coPolyNTIME h)

/-! ### 2.1 反例：非确定机「取反接受集」不是补 -/

/-- 两台分支的机器：起始态同时非确定地跳到接受态 1 与拒绝态 2，两者立即停机。 -/
def tbM : NondetTM where
  nQ := 2
  nΓ := 1
  start := 0
  blank := 0
  inp := fun _ => 1
  stepN := fun q a =>
    if (q : Nat) = 0 then [(1, a, Dir.stay), (2, a, Dir.stay)] else []

/-- 只接受状态 1。 -/
def tbAcc : Fin (tbM.nQ + 1) → Bool :=
  fun q => if (q : Nat) = 1 then true else false

def tbAcceptCfg (x : List Bool) : C tbM :=
  match x with
  | [] => { state := 1, left := [], head := 0, right := [] }
  | _ :: bs => { state := 1, left := [], head := 1, right := bs.map tbM.inp }

def tbRejectCfg (x : List Bool) : C tbM :=
  match x with
  | [] => { state := 2, left := [], head := 0, right := [] }
  | _ :: bs => { state := 2, left := [], head := 1, right := bs.map tbM.inp }

theorem tb_run_one_nil :
    run tbM 1 (init tbM []) = [tbAcceptCfg [], tbRejectCfg []] := rfl

theorem tb_run_one_cons (b : Bool) (bs : List Bool) :
    run tbM 1 (init tbM (b :: bs)) = [tbAcceptCfg (b :: bs), tbRejectCfg (b :: bs)] :=
  rfl

theorem tb_halted_accept (x : List Bool) : Halted tbM (tbAcceptCfg x) := by
  cases x <;> rfl

theorem tb_halted_reject (x : List Bool) : Halted tbM (tbRejectCfg x) := by
  cases x <;> rfl

theorem tb_acc_accept (x : List Bool) : tbAcc (tbAcceptCfg x).state = true := by
  cases x <;> rfl

theorem tb_acc_reject (x : List Bool) : tbAcc (tbRejectCfg x).state = false := by
  cases x <;> simp [tbAcc, tbRejectCfg, tbM]

theorem tb_accepts (x : List Bool) : AcceptsWithin tbM tbAcc x 1 := by
  refine ⟨1, le_rfl, tbAcceptCfg x, ?_, tb_halted_accept x, tb_acc_accept x⟩
  cases x with
  | nil => rw [tb_run_one_nil]; simp
  | cons b bs => rw [tb_run_one_cons b bs]; simp

theorem tb_flip_accepts (x : List Bool) :
    AcceptsWithin tbM (fun q => !tbAcc q) x 1 := by
  refine ⟨1, le_rfl, tbRejectCfg x, ?_, tb_halted_reject x, ?_⟩
  · cases x with
    | nil => rw [tb_run_one_nil]; simp
    | cons b bs => rw [tb_run_one_cons b bs]; simp
  · have h := tb_acc_reject x
    simp [h]

/-- **机器检验的反例**：存在 `M acc t L`，`L` 由 `(M, acc, t)` 判定，
但把接受集取反后接受的**不是**补语言（这里 `L = ⊤`，取反后仍接受一切）。 -/
theorem flip_acc_not_complement :
    ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (t : Nat) (L : Lang),
      (∀ x, L x ↔ AcceptsWithin M acc x t) ∧
      ¬ (∀ x, (¬ L x) ↔ AcceptsWithin M (fun q => !acc q) x t) := by
  refine ⟨tbM, tbAcc, 1, (fun _ => True), ?_, ?_⟩
  · intro x; exact ⟨fun _ => tb_accepts x, fun _ => trivial⟩
  · intro hall
    exact (hall []).mpr (tb_flip_accepts []) trivial

/-! ## 3. 有限并 / 交 -/

/-! ### 3.1 同机：并（非确定，无额外假设） -/

/-- 接受集取 `||` 恰好是语言的并（同机，同界）。 -/
theorem acceptsWithin_or (M : NondetTM) (acc₁ acc₂ : Fin (M.nQ + 1) → Bool)
    (x : List Bool) (t : Nat) :
    AcceptsWithin M (fun q => acc₁ q || acc₂ q) x t ↔
      AcceptsWithin M acc₁ x t ∨ AcceptsWithin M acc₂ x t := by
  constructor
  · rintro ⟨s, hs, c, hc, hh, ha⟩
    have ha' : acc₁ c.state = true ∨ acc₂ c.state = true := by
      simpa using ha
    rcases ha' with ha' | ha'
    · exact Or.inl ⟨s, hs, c, hc, hh, ha'⟩
    · exact Or.inr ⟨s, hs, c, hc, hh, ha'⟩
  · rintro (⟨s, hs, c, hc, hh, ha⟩ | ⟨s, hs, c, hc, hh, ha⟩)
    · exact ⟨s, hs, c, hc, hh, by simp [ha]⟩
    · exact ⟨s, hs, c, hc, hh, by simp [ha]⟩

/-- 同机并的 `NTIME` 版（零假设）。 -/
theorem NTIME_or_same (M : NondetTM) (acc₁ acc₂ : Fin (M.nQ + 1) → Bool)
    (f : Nat → Nat) (L₁ L₂ : Lang)
    (htot : ∀ x : List Bool, ∀ c ∈ run M (f x.length) (init M x), Halted M c)
    (h₁ : ∀ x : List Bool, L₁ x ↔ AcceptsWithin M acc₁ x (f x.length))
    (h₂ : ∀ x : List Bool, L₂ x ↔ AcceptsWithin M acc₂ x (f x.length)) :
    NTIME f (fun x => L₁ x ∨ L₂ x) := by
  refine ⟨M, (fun q => acc₁ q || acc₂ q), htot, fun x => ?_⟩
  rw [acceptsWithin_or]
  exact ⟨fun h => h.elim (fun h1 => Or.inl ((h₁ x).mp h1))
      (fun h2 => Or.inr ((h₂ x).mp h2)),
    fun h => h.elim (fun h1 => Or.inl ((h₁ x).mpr h1))
      (fun h2 => Or.inr ((h₂ x).mpr h2))⟩

/-- 同机并的 `PolyNTIME` 版（零假设）。 -/
theorem PolyNTIME_union_sameMachine (M : NondetTM)
    (acc₁ acc₂ : Fin (M.nQ + 1) → Bool) (cf kf : Nat) (L₁ L₂ : Lang)
    (htot : ∀ x : List Bool, ∀ c ∈ run M (cf * (x.length + 1) ^ kf) (init M x),
      Halted M c)
    (h₁ : ∀ x : List Bool, L₁ x ↔ AcceptsWithin M acc₁ x (cf * (x.length + 1) ^ kf))
    (h₂ : ∀ x : List Bool, L₂ x ↔ AcceptsWithin M acc₂ x (cf * (x.length + 1) ^ kf)) :
    PolyNTIME (fun x => L₁ x ∨ L₂ x) :=
  ⟨M, (fun q => acc₁ q || acc₂ q), cf, kf, htot, fun x => by
    rw [acceptsWithin_or]
    exact ⟨fun h => h.elim (fun h1 => Or.inl ((h₁ x).mp h1))
        (fun h2 => Or.inr ((h₂ x).mp h2)),
      fun h => h.elim (fun h1 => Or.inl ((h₁ x).mpr h1))
        (fun h2 => Or.inr ((h₂ x).mpr h2))⟩⟩


/-- 时间界放大但**保持同一台机器 / 同一个接受集**（`NTIME_mono` 的强化版）。 -/
theorem NTIME_mono_same (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool)
    {f g : Nat → Nat} (hfg : ∀ n, f n ≤ g n) {L : Lang}
    (htot : ∀ x : List Bool, ∀ c ∈ run M (f x.length) (init M x), Halted M c)
    (hmem : ∀ x : List Bool, L x ↔ AcceptsWithin M acc x (f x.length)) :
    (∀ x : List Bool, ∀ c ∈ run M (g x.length) (init M x), Halted M c) ∧
      (∀ x : List Bool, L x ↔ AcceptsWithin M acc x (g x.length)) := by
  constructor
  · intro x c hc
    by_cases hle : g x.length = f x.length
    · rw [hle] at hc; exact htot x c hc
    · have hlt : f x.length + 1 ≤ g x.length := by
        rcases lt_or_eq_of_le (hfg x.length) with h | h
        · omega
        · exact absurd h.symm hle
      have hnil : run M (f x.length + 1 + (g x.length - (f x.length + 1)))
          (init M x) = [] :=
        run_nil_of_all_halted M (init M x) (htot x) (g x.length - (f x.length + 1))
      have heq : f x.length + 1 + (g x.length - (f x.length + 1)) = g x.length := by omega
      rw [heq] at hnil
      rw [hnil] at hc
      exact absurd hc (by simp)
  · intro x
    constructor
    · intro hx
      exact acceptsWithin_mono M acc x (hfg x.length) ((hmem x).mp hx)
    · intro hx
      exact (hmem x).mpr
        (acceptsWithin_of_le_of_total M acc x (htot x) (hfg x.length) hx)

/-- 多项式界相加（`cf₁(n+1)^kf₁ ≤ (cf₁+cf₂)(n+1)^(kf₁+kf₂)`）。 -/
theorem poly_bound_add (c₁ k₁ c₂ k₂ n : Nat) :
    c₁ * (n + 1) ^ k₁ ≤ (c₁ + c₂) * (n + 1) ^ (k₁ + k₂) := by
  have h1 : (n + 1) ^ k₁ ≤ (n + 1) ^ (k₁ + k₂) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc c₁ * (n + 1) ^ k₁ ≤ (c₁ + c₂) * (n + 1) ^ k₁ :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ (c₁ + c₂) * (n + 1) ^ (k₁ + k₂) := Nat.mul_le_mul_left _ h1

/-- **同机并，两个不同的多项式时间界**（取 `(cf₁+cf₂)(n+1)^(kf₁+kf₂)` 支配两者）。 -/
theorem PolyNTIME_union_sameMachine_bounds (M : NondetTM)
    (acc₁ acc₂ : Fin (M.nQ + 1) → Bool) (cf₁ kf₁ cf₂ kf₂ : Nat) (L₁ L₂ : Lang)
    (htot₁ : ∀ x : List Bool, ∀ c ∈ run M (cf₁ * (x.length + 1) ^ kf₁) (init M x),
      Halted M c)
    (h₁ : ∀ x : List Bool, L₁ x ↔ AcceptsWithin M acc₁ x (cf₁ * (x.length + 1) ^ kf₁))
    (htot₂ : ∀ x : List Bool, ∀ c ∈ run M (cf₂ * (x.length + 1) ^ kf₂) (init M x),
      Halted M c)
    (h₂ : ∀ x : List Bool, L₂ x ↔ AcceptsWithin M acc₂ x (cf₂ * (x.length + 1) ^ kf₂)) :
    PolyNTIME (fun x => L₁ x ∨ L₂ x) := by
  obtain ⟨htot₁', h₁'⟩ := NTIME_mono_same M acc₁
    (f := fun n => cf₁ * (n + 1) ^ kf₁)
    (g := fun n => (cf₁ + cf₂) * (n + 1) ^ (kf₁ + kf₂))
    (fun n => poly_bound_add cf₁ kf₁ cf₂ kf₂ n) htot₁ h₁
  obtain ⟨_htot₂', h₂'⟩ := NTIME_mono_same M acc₂
    (f := fun n => cf₂ * (n + 1) ^ kf₂)
    (g := fun n => (cf₁ + cf₂) * (n + 1) ^ (kf₁ + kf₂))
    (fun n => by
      have hc : cf₂ + cf₁ = cf₁ + cf₂ := Nat.add_comm _ _
      have hk : kf₂ + kf₁ = kf₁ + kf₂ := Nat.add_comm _ _
      simpa [hc, hk] using poly_bound_add cf₂ kf₂ cf₁ kf₁ n) htot₂ h₂
  refine ⟨M, (fun q => acc₁ q || acc₂ q), cf₁ + cf₂, kf₁ + kf₂, htot₁', fun x => ?_⟩
  rw [acceptsWithin_or]
  exact ⟨fun h => h.elim (fun h1 => Or.inl ((h₁' x).mp h1))
      (fun h2 => Or.inr ((h₂' x).mp h2)),
    fun h => h.elim (fun h1 => Or.inl ((h₁' x).mpr h1))
      (fun h2 => Or.inr ((h₂' x).mpr h2))⟩

/-! ### 3.2 同机：交（确定机，零额外假设） -/

/-- 确定机 + 唯一格局：接受集取 `&&` 恰好是语言的交。 -/
theorem acceptsWithin_and_of_det (M : NondetTM) (hdet : Det M)
    (acc₁ acc₂ : Fin (M.nQ + 1) → Bool) (x : List Bool) (t : Nat)
    (huniq : ∃ c : C M, run M t (init M x) = [c])
    (hhalt : ∀ c : C M, run M t (init M x) = [c] → Halted M c) :
    AcceptsWithin M (fun q => acc₁ q && acc₂ q) x t ↔
      AcceptsWithin M acc₁ x t ∧ AcceptsWithin M acc₂ x t := by
  obtain ⟨ct, hct⟩ := huniq
  have hcth : Halted M ct := hhalt ct hct
  have key : ∀ {s : Nat} {c : C M}, s ≤ t → run M s (init M x) = [c] → Halted M c →
      c = ct := by
    intro s c hs hrun hh
    by_cases hst : s = t
    · subst hst; rw [hrun] at hct; exact (by simpa using hct : c = ct)
    · have hnil1 : run M (s + 1) (init M x) = [] := by
        rw [run_succ, hrun, flatMap_singleton, step_of_halted M hh]
      have hnil2 : run M t (init M x) = [] := by
        have heq : s + 1 + (t - (s + 1)) = t := by omega
        rw [← heq]
        exact run_nil_add M (init M x) (s + 1) (t - (s + 1)) hnil1
      rw [hnil2] at hct
      exact absurd hct (by simp)
  constructor
  · rintro ⟨s, hs, c, hc, hh, ha⟩
    have ha' : acc₁ c.state = true ∧ acc₂ c.state = true := by
      simpa using ha
    exact ⟨⟨s, hs, c, hc, hh, ha'.1⟩, ⟨s, hs, c, hc, hh, ha'.2⟩⟩
  · rintro ⟨⟨s₁, hs₁, c₁, hc₁, hh₁, ha₁⟩, ⟨s₂, hs₂, c₂, hc₂, hh₂, ha₂⟩⟩
    have hr₁ : run M s₁ (init M x) = [c₁] := det_run_eq_singleton M hdet hc₁
    have hr₂ : run M s₂ (init M x) = [c₂] := det_run_eq_singleton M hdet hc₂
    have hc₁' : c₁ = ct := key hs₁ hr₁ hh₁
    have hc₂' : c₂ = ct := key hs₂ hr₂ hh₂
    rw [hc₁'] at ha₁
    rw [hc₂'] at ha₂
    exact ⟨t, le_rfl, ct, by rw [hct]; simp, hcth, by simp [ha₁, ha₂]⟩

/-- 同机交的 `NTIME` 版（确定机，零额外假设）。 -/
theorem NTIME_and_same_of_det (M : NondetTM) (hdet : Det M)
    (acc₁ acc₂ : Fin (M.nQ + 1) → Bool) (f : Nat → Nat) (L₁ L₂ : Lang)
    (huniq : ∀ x : List Bool, ∃ c : C M,
      run M (f x.length) (init M x) = [c] ∧ Halted M c)
    (h₁ : ∀ x : List Bool, L₁ x ↔ AcceptsWithin M acc₁ x (f x.length))
    (h₂ : ∀ x : List Bool, L₂ x ↔ AcceptsWithin M acc₂ x (f x.length)) :
    NTIME f (fun x => L₁ x ∧ L₂ x) := by
  refine ⟨M, (fun q => acc₁ q && acc₂ q), ?_, fun x => ?_⟩
  · intro x c hc
    obtain ⟨c0, hc0, hh0⟩ := huniq x
    rw [hc0] at hc
    have hce : c = c0 := by simpa using hc
    rw [hce]; exact hh0
  · obtain ⟨c0, hc0, hh0⟩ := huniq x
    have hkey := acceptsWithin_and_of_det M hdet acc₁ acc₂ x (f x.length) ⟨c0, hc0⟩
      (fun c hc => by
        rw [hc0] at hc
        have hce : c0 = c := by simpa using hc
        rw [← hce]; exact hh0)
    constructor
    · intro h
      exact hkey.mpr ⟨(h₁ x).mp h.1, (h₂ x).mp h.2⟩
    · intro h
      exact ⟨(h₁ x).mpr (hkey.mp h).1, (h₂ x).mpr (hkey.mp h).2⟩

/-- 同机交的 `PolyNTIME` 版（确定机，零额外假设）。 -/
theorem PolyNTIME_inter_sameMachine_det (M : NondetTM) (hdet : Det M)
    (acc₁ acc₂ : Fin (M.nQ + 1) → Bool) (cf kf : Nat) (L₁ L₂ : Lang)
    (huniq : ∀ x : List Bool, ∃ c : C M,
      run M (cf * (x.length + 1) ^ kf) (init M x) = [c] ∧ Halted M c)
    (h₁ : ∀ x : List Bool, L₁ x ↔ AcceptsWithin M acc₁ x (cf * (x.length + 1) ^ kf))
    (h₂ : ∀ x : List Bool, L₂ x ↔ AcceptsWithin M acc₂ x (cf * (x.length + 1) ^ kf)) :
    PolyNTIME (fun x => L₁ x ∧ L₂ x) :=
  ⟨M, (fun q => acc₁ q && acc₂ q), cf, kf,
    (fun x c hc => by
      obtain ⟨c0, hc0, hh0⟩ := huniq x
      rw [hc0] at hc
      have hce : c = c0 := by simpa using hc
      rw [hce]; exact hh0),
    (fun x => by
      obtain ⟨c0, hc0, hh0⟩ := huniq x
      have hkey := acceptsWithin_and_of_det M hdet acc₁ acc₂ x
        (cf * (x.length + 1) ^ kf) ⟨c0, hc0⟩
        (fun c hc => by
          rw [hc0] at hc
          have hce : c0 = c := by simpa using hc
          rw [← hce]; exact hh0)
      constructor
      · intro h; exact hkey.mpr ⟨(h₁ x).mp h.1, (h₂ x).mp h.2⟩
      · intro h; exact ⟨(h₁ x).mpr (hkey.mp h).1, (h₂ x).mpr (hkey.mp h).2⟩)⟩


/-- **同机交，两个不同的多项式时间界**（确定机；`&&` 的见证必须是**同一条**
已停机路径，两条界下的唯一路径因此必须重合）。 -/
theorem PolyNTIME_inter_sameMachine_det_bounds (M : NondetTM) (hdet : Det M)
    (acc₁ acc₂ : Fin (M.nQ + 1) → Bool) (cf₁ kf₁ cf₂ kf₂ : Nat) (L₁ L₂ : Lang)
    (htot₁ : ∀ x : List Bool, ∀ c ∈ run M (cf₁ * (x.length + 1) ^ kf₁) (init M x),
      Halted M c)
    (h₁ : ∀ x : List Bool, L₁ x ↔ AcceptsWithin M acc₁ x (cf₁ * (x.length + 1) ^ kf₁))
    (htot₂ : ∀ x : List Bool, ∀ c ∈ run M (cf₂ * (x.length + 1) ^ kf₂) (init M x),
      Halted M c)
    (h₂ : ∀ x : List Bool, L₂ x ↔ AcceptsWithin M acc₂ x (cf₂ * (x.length + 1) ^ kf₂)) :
    PolyNTIME (fun x => L₁ x ∧ L₂ x) := by
  obtain ⟨htot₁', h₁'⟩ := NTIME_mono_same M acc₁
    (f := fun n => cf₁ * (n + 1) ^ kf₁)
    (g := fun n => (cf₁ + cf₂) * (n + 1) ^ (kf₁ + kf₂))
    (fun n => poly_bound_add cf₁ kf₁ cf₂ kf₂ n) htot₁ h₁
  obtain ⟨_htot₂', h₂'⟩ := NTIME_mono_same M acc₂
    (f := fun n => cf₂ * (n + 1) ^ kf₂)
    (g := fun n => (cf₁ + cf₂) * (n + 1) ^ (kf₁ + kf₂))
    (fun n => by
      have hc : cf₂ + cf₁ = cf₁ + cf₂ := Nat.add_comm _ _
      have hk : kf₂ + kf₁ = kf₁ + kf₂ := Nat.add_comm _ _
      simpa [hc, hk] using poly_bound_add cf₂ kf₂ cf₁ kf₁ n) htot₂ h₂
  refine ⟨M, (fun q => acc₁ q && acc₂ q), cf₁ + cf₂, kf₁ + kf₂, htot₁', fun x => ?_⟩
  constructor
  · rintro ⟨hL₁, hL₂⟩
    obtain ⟨s₁, hs₁, c₁, hc₁, hh₁, ha₁⟩ := (h₁' x).mp hL₁
    obtain ⟨s₂, hs₂, c₂, hc₂, hh₂, ha₂⟩ := (h₂' x).mp hL₂
    have hs : s₁ = s₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hrun1 : run M s₁ (init M x) = [c₁] := det_run_eq_singleton M hdet hc₁
        have hnil1 : run M (s₁ + 1) (init M x) = [] := by
          rw [run_succ, hrun1, flatMap_singleton, step_of_halted M hh₁]
        have hnil2 : run M s₂ (init M x) = [] := by
          have heq : s₁ + 1 + (s₂ - (s₁ + 1)) = s₂ := by omega
          rw [← heq]
          exact run_nil_add M (init M x) (s₁ + 1) (s₂ - (s₁ + 1)) hnil1
        rw [hnil2] at hc₂
        exact absurd hc₂ (by simp)
      · have hrun2 : run M s₂ (init M x) = [c₂] := det_run_eq_singleton M hdet hc₂
        have hnil2 : run M (s₂ + 1) (init M x) = [] := by
          rw [run_succ, hrun2, flatMap_singleton, step_of_halted M hh₂]
        have hnil1 : run M s₁ (init M x) = [] := by
          have heq : s₂ + 1 + (s₁ - (s₂ + 1)) = s₁ := by omega
          rw [← heq]
          exact run_nil_add M (init M x) (s₂ + 1) (s₁ - (s₂ + 1)) hnil2
        rw [hnil1] at hc₁
        exact absurd hc₁ (by simp)
    subst hs
    have hrun : run M s₁ (init M x) = [c₁] := det_run_eq_singleton M hdet hc₁
    have hc₂' : c₂ = c₁ := by
      rw [hrun] at hc₂
      simpa using hc₂
    rw [hc₂'] at ha₂
    exact ⟨s₁, hs₁, c₁, hc₁, hh₁, by simp [ha₁, ha₂]⟩
  · rintro ⟨s, hs, c, hc, hh, ha⟩
    have ha' : acc₁ c.state = true ∧ acc₂ c.state = true := by simpa using ha
    exact ⟨(h₁' x).mpr ⟨s, hs, c, hc, hh, ha'.1⟩,
      (h₂' x).mpr ⟨s, hs, c, hc, hh, ha'.2⟩⟩

/-! ### 3.3 不同机器：合成接口（显式降级） -/

/-- **机器级「或」合成**（降级假设）：任给两台机与多项式界，存在一台机在自己的
多项式界上全停机，且接受的恰是两台机接受集的并。

这是 §3.1 同机结果的两机版；缺口是状态嵌入 + 首步非确定分派（构造未做）。 -/
def MachineOrCombine : Prop :=
  ∀ (M₁ : NondetTM) (acc₁ : Fin (M₁.nQ + 1) → Bool)
    (M₂ : NondetTM) (acc₂ : Fin (M₂.nQ + 1) → Bool) (c₁ k₁ c₂ k₂ : Nat),
    ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (c k : Nat),
      (∀ x : List Bool, ∀ c' ∈ run M (c * (x.length + 1) ^ k) (init M x),
        Halted M c') ∧
      (∀ x : List Bool,
        AcceptsWithin M acc x (c * (x.length + 1) ^ k) ↔
          AcceptsWithin M₁ acc₁ x (c₁ * (x.length + 1) ^ k₁) ∨
          AcceptsWithin M₂ acc₂ x (c₂ * (x.length + 1) ^ k₂))

/-- **机器级「与」合成**（降级假设，两机交版）。 -/
def MachineAndCombine : Prop :=
  ∀ (M₁ : NondetTM) (acc₁ : Fin (M₁.nQ + 1) → Bool)
    (M₂ : NondetTM) (acc₂ : Fin (M₂.nQ + 1) → Bool) (c₁ k₁ c₂ k₂ : Nat),
    ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (c k : Nat),
      (∀ x : List Bool, ∀ c' ∈ run M (c * (x.length + 1) ^ k) (init M x),
        Halted M c') ∧
      (∀ x : List Bool,
        AcceptsWithin M acc x (c * (x.length + 1) ^ k) ↔
          AcceptsWithin M₁ acc₁ x (c₁ * (x.length + 1) ^ k₁) ∧
          AcceptsWithin M₂ acc₂ x (c₂ * (x.length + 1) ^ k₂))

/-- `MachineOrCombine` ⇒ `PolyNTIME` 对并封闭。 -/
theorem PolyNTIME_union_of_combine (hc : MachineOrCombine) {L₁ L₂ : Lang}
    (h₁ : PolyNTIME L₁) (h₂ : PolyNTIME L₂) :
    PolyNTIME (fun x => L₁ x ∨ L₂ x) := by
  obtain ⟨M₁, acc₁, c₁, k₁, htot₁, hmem₁⟩ := h₁
  obtain ⟨M₂, acc₂, c₂, k₂, htot₂, hmem₂⟩ := h₂
  obtain ⟨M, acc, c, k, htot, hiff⟩ := hc M₁ acc₁ M₂ acc₂ c₁ k₁ c₂ k₂
  refine ⟨M, acc, c, k, htot, fun x => ?_⟩
  rw [hiff x]
  exact ⟨fun h => h.elim (fun h1 => Or.inl ((hmem₁ x).mp h1))
      (fun h2 => Or.inr ((hmem₂ x).mp h2)),
    fun h => h.elim (fun h1 => Or.inl ((hmem₁ x).mpr h1))
      (fun h2 => Or.inr ((hmem₂ x).mpr h2))⟩

/-- `MachineAndCombine` ⇒ `PolyNTIME` 对交封闭。 -/
theorem PolyNTIME_inter_of_combine (hc : MachineAndCombine) {L₁ L₂ : Lang}
    (h₁ : PolyNTIME L₁) (h₂ : PolyNTIME L₂) :
    PolyNTIME (fun x => L₁ x ∧ L₂ x) := by
  obtain ⟨M₁, acc₁, c₁, k₁, htot₁, hmem₁⟩ := h₁
  obtain ⟨M₂, acc₂, c₂, k₂, htot₂, hmem₂⟩ := h₂
  obtain ⟨M, acc, c, k, htot, hiff⟩ := hc M₁ acc₁ M₂ acc₂ c₁ k₁ c₂ k₂
  refine ⟨M, acc, c, k, htot, fun x => ?_⟩
  rw [hiff x]
  exact ⟨fun h => ⟨(hmem₁ x).mp h.1, (hmem₂ x).mp h.2⟩,
    fun h => ⟨(hmem₁ x).mpr h.1, (hmem₂ x).mpr h.2⟩⟩

/-- **有限并**：`MachineOrCombine` ⇒ 任意有限族的并仍属于 `PolyNTIME`。 -/
theorem PolyNTIME_list_union_of_combine (hc : MachineOrCombine) (l : List Lang)
    (hl : ∀ L ∈ l, PolyNTIME L) :
    PolyNTIME (fun x => ∃ L ∈ l, L x) := by
  induction l with
  | nil =>
      have hempty : (fun x : List Bool => ∃ L ∈ ([] : List Lang), L x) =
          (fun _ => False) := by
        funext x
        exact propext ⟨fun h => by obtain ⟨L, hL, _⟩ := h; simp at hL,
          fun h => absurd h (by simp)⟩
      rw [hempty]
      exact empty_mem_PolyNTIME
  | cons a l ih =>
      have ha : PolyNTIME a := hl a (by simp)
      have hl' : ∀ L ∈ l, PolyNTIME L := fun L hL => hl L (by simp [hL])
      have hrest : PolyNTIME (fun x => ∃ L ∈ l, L x) := ih hl'
      have hunion : PolyNTIME (fun x => a x ∨ ∃ L ∈ l, L x) :=
        PolyNTIME_union_of_combine hc ha hrest
      refine PolyNTIME_congr (L₁ := fun x => a x ∨ ∃ L ∈ l, L x) ?_ hunion
      intro x
      exact ⟨fun h => h.elim (fun ha' => ⟨a, by simp, ha'⟩)
          (fun ⟨L, hL, hx⟩ => ⟨L, by simp [hL], hx⟩),
        fun h => by
          obtain ⟨L, hL, hx⟩ := h
          simp at hL
          rcases hL with rfl | hL
          · exact Or.inl hx
          · exact Or.inr ⟨L, hL, hx⟩⟩

/-! ## 4. 多项式时间重编码 -/

/-- 多项式长度界（重编码的**长度**条件；可计算性单独见 `PolyRecodeClosed`）。 -/
def PolyLengthMap (g : List Bool → List Bool) : Prop :=
  ∃ c k : Nat, ∀ x : List Bool, (g x).length ≤ c * (x.length + 1) ^ k

/-- **重编码封闭（显式降级）**：对任意多项式长度的 `g`，`L ↦ L ∘ g` 保持
`PolyNTIME`。缺口是顺序合成（跑 `g`、把输出带当输入再跑 `L`），见文件头 §3。 -/
def PolyRecodeClosed : Prop :=
  ∀ (g : List Bool → List Bool) (L : Lang), PolyNTIME L → PolyLengthMap g →
    PolyNTIME (fun x => L (g x))

/-- **常数重编码（零假设）**：`g ≡ c` 时 `L ∘ g` 是常语言，必在 `PolyNTIME`。 -/
theorem PolyNTIME_comp_const {g : List Bool → List Bool} {c : List Bool}
    (hg : ∀ x : List Bool, g x = c) (L : Lang) :
    PolyNTIME (fun x => L (g x)) := by
  by_cases hc : L c
  · have htop : (fun x : List Bool => L (g x)) = (fun _ => True) := by
      funext x
      rw [hg x]
      exact propext ⟨fun _ => trivial, fun _ => hc⟩
    rw [htop]
    exact PvsNP.PolyNTIMESingle.univ_mem_PolyNTIME
  · have hempty : (fun x : List Bool => L (g x)) = (fun _ => False) := by
      funext x
      rw [hg x]
      exact propext ⟨fun h => absurd h hc, fun h => absurd h (by simp)⟩
    rw [hempty]
    exact empty_mem_PolyNTIME

/-- **恒等重编码（零假设）**。 -/
theorem PolyNTIME_comp_id {L : Lang} (hL : PolyNTIME L) :
    PolyNTIME (fun x => L x) :=
  hL

/-! ## 5. E21 的 `hEnc` 与 E23 的满射障碍 -/

/-- E21 `NP_subset_PolyNTIME_of_checkTape` 的编码假设 `hEnc`（原样）。 -/
def SizeBoundEnc (enc : Formula → List Bool) : Prop :=
  ∃ cE kE : Nat, ∀ f : Formula, Formula.size f ≤ cE * ((enc f).length + 1) ^ kE

/-- `size (neg^m ⊥) = m + 1`（供反例用）。 -/
theorem size_iterNeg : ∀ m : Nat,
    Formula.size (Nat.rec Formula.falsum (fun _ f => Formula.neg f) m) = m + 1 := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih => simp [Formula.size, ih]

/-- `encSurj` 把一切非变元公式压成 `[]`，于是 `hEnc` 失败。 -/
theorem not_sizeBoundEnc_encSurj : ¬ SizeBoundEnc encSurj := by
  rintro ⟨cE, kE, h⟩
  have h1 := h (Nat.rec Formula.falsum (fun _ f => Formula.neg f) cE)
  have h2 : encSurj (Nat.rec Formula.falsum (fun _ f => Formula.neg f) cE) = [] := by
    induction cE with
    | zero => rfl
    | succ n ih => rfl
  rw [h2] at h1
  simp at h1
  rw [size_iterNeg] at h1
  omega

/-- `size f ≤ 2 * fcode f + 2`。 -/
theorem size_le_fcode : ∀ f : Formula, Formula.size f ≤ 2 * fcode f + 2 := by
  intro f
  induction f with
  | var n => simp [Formula.size, fcode]; omega
  | falsum => simp [Formula.size, fcode]
  | neg f ih =>
      simp only [Formula.size, fcode]
      omega
  | conj f g ihf ihg =>
      simp only [Formula.size, fcode]
      have hp := Nat.add_le_pair (fcode f) (fcode g)
      omega
  | disj f g ihf ihg =>
      simp only [Formula.size, fcode]
      have hp := Nat.add_le_pair (fcode f) (fcode g)
      omega

/-- **单射非满射的 `encInj` 满足 `hEnc`**（`cE = 2, kE = 1`）。 -/
theorem sizeBoundEnc_encInj : SizeBoundEnc encInj := by
  refine ⟨2, 1, fun f => ?_⟩
  have h := size_le_fcode f
  have hlen : (encInj f).length = fcode f := by simp [encInj]
  rw [hlen]
  have h2 : 2 * (fcode f + 1) ^ 1 = 2 * fcode f + 2 := by
    rw [pow_one]; ring
  rw [h2]
  exact h


/-- `Formula.size` **无界**：不存在常数界住所有公式的大小。
（因此 E21 的 `kE = 0` 分支 `∃ cE, ∀ f, size f ≤ cE` 是空前提。） -/
theorem not_bounded_size : ¬ ∃ cE : Nat, ∀ f : Formula, Formula.size f ≤ cE := by
  rintro ⟨cE, h⟩
  have h1 := h (Nat.rec Formula.falsum (fun _ f => Formula.neg f) cE)
  rw [size_iterNeg] at h1
  omega

/-- **E21 `kE = 0` 分支的前提是空的**：对任何编码，
`∃ cE, ∀ f, size f ≤ cE * ((enc f).length+1)^0` 都不成立。 -/
theorem no_kE_zero_bound (enc : Formula → List Bool) :
    ¬ ∃ cE : Nat, ∀ f : Formula,
      Formula.size f ≤ cE * ((enc f).length + 1) ^ 0 := by
  rintro ⟨cE, h⟩
  exact not_bounded_size ⟨cE, fun f => by simpa using h f⟩

/-- **两个 regime 分别有实例**（机器检验）：`encInj` 满足 `hEnc` 且非满射；
`encSurj` 满射但不满足 `hEnc`。这只说明两个前提各自都能满足，
**不**说明 `hEnc` 与满射性互不决定（本文件未证 `hEnc ⇒ ¬满射`，也未证其否定）。 -/
theorem two_regimes :
    SizeBoundEnc encInj ∧ ¬ Function.Surjective encInj ∧
    Function.Surjective encSurj ∧ ¬ SizeBoundEnc encSurj :=
  ⟨sizeBoundEnc_encInj, encInj_not_surjective, encSurj_surjective,
    not_sizeBoundEnc_encSurj⟩

/-- **不冲突（精确形式）**：满射时 E23 的障碍成立（`hW` 不可满足），
所以 E21 的条件式主定理在任何满射编码上都不会被实例化。 -/
theorem no_conflict (enc : Formula → List Bool) (hsurj : Function.Surjective enc) :
    ¬ PvsNP.PolyNTIMESingle.SingleWrapperHypothesis enc :=
  not_hW_of_surjective enc hsurj

/-- 具体实例：`encSurj` 上 `hW` 失败 **且**  E21 的 `hEnc` 也失败。
两条前提同时不成立，故 E21 主定理与 E23 反例没有矛盾（定理只是不适用）。 -/
theorem no_conflict_encSurj :
    ¬ PvsNP.PolyNTIMESingle.SingleWrapperHypothesis encSurj ∧
      ¬ SizeBoundEnc encSurj :=
  ⟨PvsNP.PolyNTIMESingle.not_hW_encSurj, not_sizeBoundEnc_encSurj⟩

/-! ## 6. 反退化：具体语言的成员资格 -/

/-! ### 6.1 `{[]} ∈ PolyNTIME`（3 状态显式机器） -/

/-- 读头符号直接判定：起始态读到空白（⇔ 输入为空）→ 接受态 1；
读到输入位 → 拒绝态 2。两者立即停机。 -/
def nilM : NondetTM where
  nQ := 2
  nΓ := 1
  start := 0
  blank := 0
  inp := fun _ => 1
  stepN := fun q a =>
    if (q : Nat) = 0 then
      (if (a : Nat) = 0 then [(1, 0, Dir.stay)] else [(2, 1, Dir.stay)])
    else []

def nilAcc : Fin (nilM.nQ + 1) → Bool :=
  fun q => if (q : Nat) = 1 then true else false

def nilCfgAccept : C nilM := { state := 1, left := [], head := 0, right := [] }

def nilCfgReject (bs : List Bool) : C nilM :=
  { state := 2, left := [], head := 1, right := bs.map nilM.inp }

def nilCfgInit : C nilM := { state := 0, left := [], head := 0, right := [] }

theorem nil_run_one_nil : run nilM 1 (init nilM []) = [nilCfgAccept] := rfl

theorem nil_run_one_cons (b : Bool) (bs : List Bool) :
    run nilM 1 (init nilM (b :: bs)) = [nilCfgReject bs] := rfl

theorem nil_halted_accept : Halted nilM nilCfgAccept := rfl
theorem nil_halted_reject (bs : List Bool) : Halted nilM (nilCfgReject bs) := rfl
theorem nil_halted_init_nil : ¬ Halted nilM nilCfgInit := by
  simp [Halted, nilCfgInit, nilM]
theorem nil_acc_accept : nilAcc nilCfgAccept.state = true := rfl
theorem nil_acc_reject (bs : List Bool) : nilAcc (nilCfgReject bs).state = false := by
  simp [nilAcc, nilCfgReject, nilM]

theorem nil_mem : AcceptsWithin nilM nilAcc [] 1 := by
  refine ⟨1, le_rfl, nilCfgAccept, ?_, nil_halted_accept, nil_acc_accept⟩
  rw [nil_run_one_nil]; simp

theorem nil_not_mem_cons (b : Bool) (bs : List Bool) :
    ¬ AcceptsWithin nilM nilAcc (b :: bs) 1 := by
  rintro ⟨s, hs, c, hc, hh, ha⟩
  interval_cases s
  · rw [run_zero] at hc
    have hc' : c = init nilM (b :: bs) := by simpa using hc
    rw [hc'] at hh
    exact absurd hh (by simp [Halted, init, nilM])
  · rw [nil_run_one_cons b bs] at hc
    have hc' : c = nilCfgReject bs := by simpa using hc
    rw [hc'] at ha
    exact absurd ha (by simp [nilAcc, nilCfgReject, nilM])

/-- **具体非平凡语言 `{[]}` 属于 `PolyNTIME`**（时间界 `1 = 1 * (n+1)^0`）。 -/
theorem singleton_nil_mem_PolyNTIME : PolyNTIME (fun x : List Bool => x = []) := by
  refine ⟨nilM, nilAcc, 1, 0, ?_, ?_⟩
  · intro x c hc
    have h1 : 1 * (x.length + 1) ^ 0 = 1 := by simp
    rw [h1] at hc
    cases x with
    | nil =>
        rw [nil_run_one_nil] at hc
        have hc' : c = nilCfgAccept := by simpa using hc
        rw [hc']; exact nil_halted_accept
    | cons b bs =>
        rw [nil_run_one_cons b bs] at hc
        have hc' : c = nilCfgReject bs := by simpa using hc
        rw [hc']; exact nil_halted_reject bs
  · intro x
    constructor
    · intro hx
      rw [hx]
      exact nil_mem
    · intro hacc
      by_contra hne
      cases x with
      | nil => exact hne rfl
      | cons b bs => exact absurd hacc (nil_not_mem_cons b bs)

/-- `{[]}` 不是全体语言（`[true]` 是反例），也不是空语言。 -/
theorem singleton_nil_ne_univ : (fun x : List Bool => x = []) ≠ (fun _ => True) := by
  intro h
  have : ([true] : List Bool) = [] := by
    have := congrFun h [true]
    simpa using this.symm
  exact absurd this (by simp)

/-- `{[]}` 不是空语言（`[]` 本身就是见证）。 -/
theorem singleton_nil_ne_empty : (fun x : List Bool => x = []) ≠ (fun _ => False) := by
  intro h
  have h1 : (fun x : List Bool => x = []) [] := rfl
  rw [h] at h1
  exact h1

/-! ### 6.2 复用 E14/E21 的反退化 -/

/-- `{[true,true]} ∉ NTIME 0`（E14 的具体反例）。 -/
theorem pairTT_not_mem_zero : ¬ NTIME (fun _ => 0) pairTT :=
  pairTT_not_mem_NTIME_zero

/-- 存在不在 `PolyNTIME` 里的语言（E21 的基数论证）。 -/
theorem exists_not_mem_PolyNTIME : ¬ (∀ L : Lang, PolyNTIME L) :=
  not_forall_PolyNTIME

/-- `PolyNTIME` 不等于全集。 -/
theorem PolyNTIME_ne_top' : (PolyNTIME : (Lang → Prop)) ≠ ⊤ :=
  PolyNTIME_ne_top

/-! ## 7. 诚实账（总账）

### 7.1 真正证成（零新增假设）

| 定理 | 内容 |
|---|---|
| `PolyNTIME_congr` | 逐点等价的语言成员资格相同 |
| `PolyNTIME_compl_of_det` | 确定机（唯一格局 + 全停机）⇒ 补在 `PolyNTIME` |
| `PolyNTIME_compl_of_DTIME` | 多项式 `DTIME` ⇒ 补在 `PolyNTIME`（复用 E14） |
| `flip_acc_not_complement` | **反例**：非确定机取反接受集 ≠ 补 |
| `acceptsWithin_or` / `NTIME_or_same` / `PolyNTIME_union_sameMachine` | 同机并 |
| `acceptsWithin_and_of_det` / `NTIME_and_same_of_det` / `PolyNTIME_inter_sameMachine_det` | 同确定机交 |
| `NTIME_mono_same` / `poly_bound_add` | 同机放大时间界（保留机器与接受集） |
| `PolyNTIME_union_sameMachine_bounds` | 同机并，**不同时间界取和** |
| `PolyNTIME_inter_sameMachine_det_bounds` | 同确定机交，**不同时间界取和** |
| `PolyNTIME_union_of_combine` | `MachineOrCombine` ⇒ 并封闭 |
| `PolyNTIME_inter_of_combine` | `MachineAndCombine` ⇒ 交封闭 |
| `PolyNTIME_list_union_of_combine` | `MachineOrCombine` ⇒ 有限并封闭 |
| `PolyNTIME_comp_const` / `PolyNTIME_comp_id` | 常数 / 恒等重编码 |
| `sizeBoundEnc_encInj` | `encInj` 满足 E21 的 `hEnc` |
| `not_sizeBoundEnc_encSurj` | `encSurj` **不**满足 `hEnc` |
| `not_bounded_size` / `no_kE_zero_bound` | `Formula.size` 无界 ⇒ E21 的 `kE = 0` 分支前提为空 |
| `two_regimes` | `hEnc` 有非满射实例；E23 的具体满射编码不满足 `hEnc` |
| `no_conflict` / `no_conflict_encSurj` | E21 前提与 E23 障碍不冲突（精确形式） |
| `singleton_nil_mem_PolyNTIME` | 具体非平凡语言 `{[]} ∈ PolyNTIME` |
| `empty_mem_PolyNTIME` | 空语言 `∈ PolyNTIME` |
| `pairTT_not_mem_zero` / `exists_not_mem_PolyNTIME` / `PolyNTIME_ne_top'` | 反退化（复用 E14/E21） |

### 7.2 降级为显式假设（逐条点名）

1. **`MachineOrCombine`（§3.3）**：两台不同 `NondetTM` 的并合成。
   *为什么证不出*：需要状态嵌入 `Fin (nQ₁+1) ⊕ Fin (nQ₂+1) ↪ Fin (nQ+3)`、
   `Fin.castLE` 下的逐格局模拟关系 `run M t (init M x) = map embed (run Mᵢ t ...)`、
   以及首步非确定分派后的「多一步」时间账。本仓库的 `NondetTM`（`Cfg` 带
   `List` 左右带）没有这套引理；通用模型 `TM Q Γ` 里倒是有
   `TM.reindex`（`PvsNP/Reindex.lean`）与 `TM.seq`（`PvsNP/Seq.lean`），
   但那是**另一个**模型（状态/字母表是任意类型、`Cfg` 带 `space`），
   不能直接搬到 `NondetTM`。§3.1/§3.2 的同机定理是该假设的非空实例。
2. **`MachineAndCombine`（§3.3）**：同上，交版；另外交集还需要「同一条分支
   同时两个接受集为真」，非确定机必须用乘积 / 同步模拟，工作量更大。
3. **`PolyRecodeClosed`（§4）**：多项式时间重编码封闭。
   *为什么证不出*：顺序合成需要输出带约定（读回 `g` 的结果）、回头、
   以输出为输入重启 `L` 的机器，并给出两段时间相加的多项式界。通用模型有
   `TM.seq`，但 `NondetTM` 没有对应构造。§4 只证了常数 / 恒等两个特例，
   说明结论形状非空。
4. **`hEnc ⇒ ¬ Surjective enc`（§5）**：**没证，也没证其否定**。
   `two_regimes` 只给出两个分别成立的实例：`encInj`（`hEnc` 成立、非满射）
   与 `encSurj`（满射、`hEnc` 失败）。这不足以反驳该蕴含；本文件把它列为
   开放缺口，而不是悄悄当成已证。

### 7.3 明确没有证的东西

* `PolyNTIME` 对补封闭（一般非确定机）——这是 `NP = coNP` 级别的命题，
  本文件只证确定机情形并给出「取反接受集」无效的具体反例。
* 不同机器之间的并 / 交封闭（只有条件式 + 同机特例）。
* 一般重编码封闭（只有条件式 + 常数 / 恒等特例）。
* `hEnc ⇒ ¬ Surjective enc`。
* 任何 `P ≠ NP` / `NP ≠ coNP` 或下界。
-/

/-! ## 8. 公理足迹 -/

#print axioms PolyNTIME_congr
#print axioms PolyNTIME_iff_NTIME_poly
#print axioms NTIME_compl_of_det
#print axioms PolyNTIME_compl_of_det
#print axioms PolyNTIME_compl_of_DTIME
#print axioms flip_acc_not_complement
#print axioms acceptsWithin_or
#print axioms NTIME_or_same
#print axioms PolyNTIME_union_sameMachine
#print axioms acceptsWithin_and_of_det
#print axioms NTIME_and_same_of_det
#print axioms PolyNTIME_inter_sameMachine_det
#print axioms NTIME_mono_same
#print axioms poly_bound_add
#print axioms PolyNTIME_union_sameMachine_bounds
#print axioms PolyNTIME_inter_sameMachine_det_bounds
#print axioms PolyNTIME_union_of_combine
#print axioms PolyNTIME_inter_of_combine
#print axioms PolyNTIME_list_union_of_combine
#print axioms PolyNTIME_comp_const
#print axioms PolyNTIME_comp_id
#print axioms size_iterNeg
#print axioms not_bounded_size
#print axioms no_kE_zero_bound
#print axioms not_sizeBoundEnc_encSurj
#print axioms size_le_fcode
#print axioms sizeBoundEnc_encInj
#print axioms two_regimes
#print axioms no_conflict
#print axioms no_conflict_encSurj
#print axioms singleton_nil_mem_PolyNTIME
#print axioms empty_mem_PolyNTIME
#print axioms singleton_nil_ne_univ
#print axioms singleton_nil_ne_empty
#print axioms pairTT_not_mem_zero
#print axioms exists_not_mem_PolyNTIME
#print axioms PolyNTIME_ne_top'

end PvsNP.PolyNTIMEClosure
