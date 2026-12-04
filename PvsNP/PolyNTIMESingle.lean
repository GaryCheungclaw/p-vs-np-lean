/-
# E21：把「按长度分族」的 `PolyNTIMEfam` 收成单机 `PolyNTIME`

E14（`PvsNP/NondetTMReal.lean`）定义了**单机**的 `NTIME f` / `PolyNTIME`
（后者写成 `∃ c k, NTIME (n ↦ c(n+1)^k)`），但 E17（`PvsNP/GuessWrapperTM.lean`）
把 `NP ⊆ PolyNTIME` 只做到了**按长度分族**的版本
`PolyNTIMEfam`（每个输入长度允许一台机器 `M n`），并在 §8.4 明确登记：
「一族机器可合成一台」需要让机器在带上自己算 `witBound n`，
是标准但冗长的构造（约数百行转移表），E17 未做。

本文件做四件事，并把「证成的」与「降级为显式假设的」严格分开。

## 0. 单机化缺口：为什么 `NP_subset_PolyNTIME_of_checkTape` 证不成

E17 的族机器是

    famM n := guessWrapper (witBound cE kE cW n) Cm ,      （*）

其中 `witBound n = (cE(n+1)^kE + 1)^cW + cW` 随 `n` 增长，而
`guessWrapper k` 的**状态数**是 `k + Cm.M.nQ + 3`（`k` 个猜位状态 + 3 个相位状态）。
所以 `famM n` 的状态数随 `n` 无界增长，**不存在**一个固定的 `nQ` 使
`famM n = famM n'` 对所有 `n` 成立。要把它压成一台固定机器，必须把 `k`
从**状态**搬到**带子**上：

1. 扫输入数出 `n`（机器只能用「走带 + 计数」的方式知道输入长度，不能读 `x.length`）；
2. 在带上算出 `cE(n+1)^kE + 1` 的 `cW` 次幂（需要一元/二进制乘法机）；
3. 用这台机器当计数器，非确定地写 `k` 个证书位（`k` 由计数器控制）；
4. 再把状态 `2 + i`（`i` 是猜位下标）换成一个「计数器值」判断，
   即把 E17 §5 的 `run_guess` / `run_check` **精确运行刻画**
   从「`i` 写在状态里」重做成「`i` 写在带上」。

第 4 步是主要工作量：E17 的全部正确性证明（`run_guess`、`run_check`、
`guessWrapper_sound/complete`）都以「状态编号 = 猜位下标」为核心，
搬到带上后需要一整套模拟关系（带上的计数器 ↔ 抽象下标），
这不是本文件能在一晚内完成并机器检验的（E17 §8.4 估计数百行转移表）。
**所以本文件不假装证成它**：把这条缺口写成显式命名的假设

    `FamSimulates`（§5）

它只陈述一件事：E17 的**具体族** `famM`（*）可以被一台固定机器在多项式时间内
模拟（接受同一个语言）。这是关于一个具体机器序列的陈述，不是关于抽象
`NTIMEfam` 的陈述，因此不会被「非一致机器族」反例反驳；
它正是上面 1–4 步构造完成后的接口。

## 1. 真的证成的（零假设）

* `PolyNTIME`（单机版）与 `PolyNTIME → PolyNTIMEfam` 的单向嵌入；
* `PolyNTIME_of_poly_time`：多项式时间界 + 全停机 + 正确性 ⇒ `PolyNTIME`；
* `NP_subset_PolyNTIME_of_singleWrapper`：**单机**包装机 ⇒ `NP ⊆ PolyNTIME`
  （与 E14 的条件式同型，但机器是一台，不是一族）；
* `fam_accepts_iff_encoded`：E17 的具体族在**精确界**
  `witBound n + 3 + T n (witBound n + n + 1)` 上判定 `EncodedLang enc L`
  （把 E17 §8 的正确性证明从 `NTIMEfam_mono` 的放大界拉回精确界）；
* `NP_subset_PolyNTIME_of_checkTape`：`CheckTape` 契约 + `FamSimulates`
  ⇒ `NP ⊆ PolyNTIME`（唯一假设是 `FamSimulates`）；
* 反退化：`univ ∈ PolyNTIME`、`NTIME 0 ⊆ PolyNTIME`、
  `NTIME (fun _ => 0)` 不是万能类（复用 E14 `not_NTIME_zero_pair`），
  以及 **`PolyNTIME ≠ ⊤`**（基数论证：语言不可数，`PolyNTIME` 的语言可数）。

## 2. 明确没证的东西

* `FamSimulates`（§5）一般情形没有实例：单机化构造未做，见 §0。
  （§7 给出 `kE = 0` 的实例，仅用于证明假设非空。）
* 没有 `NP ⊆ PolyNTIME` 的无条件版本；没有 `P ≠ NP` / `NP ≠ coNP`。
* 没有把 `CheckTapeG`（E19 的修复契约）接进来：本文件的 `CheckTape`
  是 E17 的原始契约，两者对本定理无差别（`FamSimulates` 与契约版本无关）。

零 `sorry` / `admit` / 新增 `axiom`；`#print axioms` 见 §8。
-/

import PvsNP.GuessWrapperTM
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic

set_option autoImplicit false

namespace PvsNP.PolyNTIMESingle

open scoped Cardinal
open PvsNP.NondetTMReal
open PvsNP.CoNPReal
open PvsNP.ProofSystemReal
open PvsNP.GuessWrapperTM

/-! ## 1. 单机多项式时间非确定类 -/

/-- **单机**多项式时间非确定类：存在**一台**非确定机 `M`、一个接受集 `acc`
和多项式系数 `cf kf`，使得

* 在 `cf (|x|+1)^kf` 时刻每个还活着的分支都停机（总性）；
* `L x` 当且仅当在同样步数内停机接受。

与 E17 的 `PolyNTIMEfam` 的唯一区别：机器是**一台**，不是 `Nat → NondetTM`。 -/
def PolyNTIME (L : Lang) : Prop :=
  ∃ (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool) (cf kf : Nat),
    (∀ x : List Bool, ∀ c ∈ run M (cf * (x.length + 1) ^ kf) (init M x), Halted M c) ∧
    (∀ x : List Bool, L x ↔ AcceptsWithin M acc x (cf * (x.length + 1) ^ kf))

/-- **单向嵌入**：单机类含于按长度分族的类（族取常值机器）。
反方向不成立（非一致的机器族可以编码不可计算信息），本文件不声称。 -/
theorem PolyNTIME_subset_PolyNTIMEfam {L : Lang} (h : PolyNTIME L) :
    PolyNTIMEfam L := by
  obtain ⟨M, acc, cf, kf, htot, hmem⟩ := h
  refine ⟨cf, kf, ?_⟩
  refine ⟨fun _ => M, fun _ => acc, ?_, ?_⟩
  · intro n x hx c hc
    rw [← hx] at hc
    exact htot x c hc
  · intro n x hx
    rw [← hx]
    exact hmem x

/-- **从多项式时间界出发**：若一台机器在**自己的**多项式界 `T` 上全停机、
且 `T` 是多项式，则它判定的语言属于 `PolyNTIME`。

这是 `PolyNTIME` 的「接口引理」：后续所有构造都只需给出 `T`、总性和正确性，
多项式放大的算术（`T ≤ cf(n+1)^kf` 时把 `run` 和 `AcceptsWithin` 搬上去）
在这里一次性做完。 -/
theorem PolyNTIME_of_poly_time (M : NondetTM) (acc : Fin (M.nQ + 1) → Bool)
    (T : Nat → Nat) (L : Lang) (hT : Poly T)
    (htot : ∀ x : List Bool, ∀ c ∈ run M (T x.length) (init M x), Halted M c)
    (hmem : ∀ x : List Bool, L x ↔ AcceptsWithin M acc x (T x.length)) :
    PolyNTIME L := by
  obtain ⟨cT, kT, hb⟩ := hT
  refine ⟨M, acc, cT, kT, ?_, ?_⟩
  · -- 总性：`T |x| ≤ cT(|x|+1)^kT`，超出的步数里运行集已空
    intro x c hc
    by_cases heq : T x.length = cT * (x.length + 1) ^ kT
    · rw [← heq] at hc
      exact htot x c hc
    · have hlt : T x.length + 1 ≤ cT * (x.length + 1) ^ kT := by
        have := hb x.length
        omega
      have hnil : run M (T x.length + 1 +
          (cT * (x.length + 1) ^ kT - (T x.length + 1))) (init M x) = [] :=
        run_nil_of_all_halted M (init M x) (htot x)
          (cT * (x.length + 1) ^ kT - (T x.length + 1))
      have heq2 : T x.length + 1 +
          (cT * (x.length + 1) ^ kT - (T x.length + 1)) =
            cT * (x.length + 1) ^ kT := by omega
      rw [heq2] at hnil
      rw [hnil] at hc
      exact absurd hc (by simp)
  · intro x
    constructor
    · intro hx
      exact acceptsWithin_mono M acc x (hb x.length) ((hmem x).mp hx)
    · intro hx
      exact (hmem x).mpr
        (acceptsWithin_of_le_of_total M acc x (htot x) (hb x.length) hx)

/-! ## 2. 反退化（一）：`NTIME 0`、`univ`、`DTIME` -/

/-- `NTIME 0 ⊆ PolyNTIME`（`0 ≤ 1 * (n+1)^0`）。 -/
theorem NTIME_zero_subset_PolyNTIME {L : Lang} (h : NTIME (fun _ => 0) L) :
    PolyNTIME L := by
  have hmono : NTIME (fun n => 1 * (n + 1) ^ 0) L :=
    NTIME_mono (fun n => by simp) h
  obtain ⟨M, acc, htot, hmem⟩ := hmono
  exact ⟨M, acc, 1, 0, htot, hmem⟩

/-- **可居住实例**：全语言 `fun _ => True` 属于 `PolyNTIME`。
（E14 的 `trivialMachine`：`nQ = 0`、`nΓ = 0`，0 步内停机接受一切。） -/
theorem univ_mem_PolyNTIME : PolyNTIME (fun _ => True) :=
  NTIME_zero_subset_PolyNTIME univ_mem_NTIME_zero

/-- `DTIME` 的多项式版含于 `PolyNTIME`（复用 E14 的 `DTIME_subset_NTIME`）。 -/
theorem DTIME_poly_subset_PolyNTIME {L : Lang}
    (h : ∃ cf kf : Nat, DTIME (fun n => cf * (n + 1) ^ kf) L) : PolyNTIME L := by
  obtain ⟨cf, kf, hd⟩ := h
  obtain ⟨M, acc, htot, hmem⟩ := DTIME_subset_NTIME hd
  exact ⟨M, acc, cf, kf, htot, hmem⟩

/-- E14 的具体反例原样搬运：`pairTT` **不在** `NTIME 0` 里。 -/
theorem pairTT_not_mem_NTIME_zero : ¬ NTIME (fun _ => 0) pairTT :=
  not_NTIME_zero_pair

/-- `NTIME 0` 不是万能类（E14）。 -/
theorem not_forall_NTIME_zero : ¬ (∀ L : Lang, NTIME (fun _ => 0) L) :=
  PvsNP.NondetTMReal.not_forall_NTIME_zero

/-! ## 3. 反退化（二）：`PolyNTIME ≠ ⊤`（基数论证）

`PolyNTIME L` 的每个见证是一组**有限**数据：一台机器 `M`、接受集 `acc`、
两个自然数。这类见证的全体可数；而语言 `List Bool → Prop` 不可数
（`Cardinal.cantor`）。于是「每个语言都在 `PolyNTIME` 里」不可能。 -/

/-- `PolyNTIME` 的见证类型。 -/
abbrev PolyWit : Type :=
  Σ M : NondetTM, (Fin (M.nQ + 1) → Bool) × Nat × Nat

instance : Countable Dir := by
  refine Function.Surjective.countable (f := fun n : Fin 3 => match n with
    | 0 => Dir.left | 1 => Dir.stay | _ => Dir.right) ?_
  intro d
  cases d
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- 机器编码成「自然数 + 有限数据」的五元组；注入性显然。 -/
def tmSigma (M : NondetTM) : (Σ nQ : Nat, Σ nΓ : Nat,
    Fin (nQ + 1) × Fin (nΓ + 1) × (Bool → Fin (nΓ + 1)) ×
    (Fin (nQ + 1) → Fin (nΓ + 1) → List (Fin (nQ + 1) × Fin (nΓ + 1) × Dir))) :=
  ⟨M.nQ, M.nΓ, M.start, M.blank, M.inp, M.stepN⟩

theorem tmSigma_injective : Function.Injective tmSigma := by
  rintro ⟨q₁, g₁, s₁, b₁, i₁, st₁⟩ ⟨q₂, g₂, s₂, b₂, i₂, st₂⟩ h
  simp only [tmSigma, Sigma.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

instance : Countable NondetTM := tmSigma_injective.countable

instance : Countable PolyWit := by
  infer_instance

/-- 见证接受的语言（`PolyNTIME` 定义里那台机器在 `cf (n+1)^kf` 步内的接受谓词）。 -/
def witLang (w : PolyWit) : Lang :=
  fun x => AcceptsWithin w.1 w.2.1 x (w.2.2.1 * (x.length + 1) ^ w.2.2.2)

/-- 语言**不可数**。 -/
theorem not_countable_lang : ¬ Countable Lang := by
  intro h
  have h1 : Cardinal.mk Lang ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr h
  have h2 : Cardinal.mk Lang = (2 : Cardinal) ^ (ℵ₀ : Cardinal) := by
    change Cardinal.mk (Set (List Bool)) = _
    rw [Cardinal.mk_set, Cardinal.mk_list_eq_aleph0]
  have h3 : (ℵ₀ : Cardinal) < Cardinal.mk Lang := by
    rw [h2]
    exact Cardinal.cantor ℵ₀
  exact absurd h1 (not_le.mpr h3)

/-- **`PolyNTIME ≠ ⊤`**：不是每个语言都在 `PolyNTIME` 里。 -/
theorem not_forall_PolyNTIME : ¬ (∀ L : Lang, PolyNTIME L) := by
  intro hall
  have hsurj : Function.Surjective witLang := by
    intro L
    obtain ⟨M, acc, cf, kf, _htot, hmem⟩ := hall L
    exact ⟨⟨M, acc, cf, kf⟩, funext fun x => propext (hmem x).symm⟩
  exact not_countable_lang hsurj.countable

/-- 上一条的类谓词版：`PolyNTIME` 不是常真谓词。 -/
theorem PolyNTIME_ne_top : PolyNTIME ≠ ⊤ := by
  intro h
  apply not_forall_PolyNTIME
  intro L
  rw [h]
  trivial

/-! ## 4. 单机包装机 ⇒ `NP ⊆ PolyNTIME`（真证成，零新增假设）

E14 的 `GuessWrapper` 已经是「猜证书 + 跑检查机」的机器，但它的时间/证书界
`q`、`T` 是结构的字段，主定理把「存在这样的包装机」写成前提。这里把它
**单机化**重述：机器是**一台** `M : NondetTM`（不是族），其余同型。
这条定理本身零假设；它说明「单机化」就是 E14 条件式与 E17 分族结果之间
唯一的缺口。 -/

/-- **单机包装机**：一台固定机器先非确定地写长度 ≤ `q |x|` 的证书，
再跑检查机；`sound` / `complete` 把正确性写成命题。 -/
structure SingleWrapper (V : CoNPReal.Verifier) (enc : Formula → List Bool) where
  /-- 证书长度界。 -/
  q : Nat → Nat
  /-- 包装机的时间界。 -/
  T : Nat → Nat
  M : NondetTM
  acc : Fin (M.nQ + 1) → Bool
  halts : ∀ x : List Bool, ∀ c ∈ run M (T x.length) (init M x), Halted M c
  /-- `q` 支配所有被接受的证书长度。 -/
  dom : ∀ (f : Formula) (w : V.W), V.check f w = true → V.wlen w ≤ q (enc f).length
  sound : ∀ x : List Bool, AcceptsWithin M acc x (T x.length) →
    ∃ f : Formula, enc f = x ∧ ∃ w : V.W, V.wlen w ≤ q x.length ∧ V.check f w = true
  complete : ∀ (f : Formula) (w : V.W), V.wlen w ≤ q (enc f).length →
    V.check f w = true → AcceptsWithin M acc (enc f) (T (enc f).length)

/-- **条件式主定理（单机版）**：若每个多项式界验证器都有一台**单机**包装机，
且 `q`、`T` 都是多项式，则 `NP` 落在单机 `PolyNTIME` 里。 -/
theorem NP_subset_PolyNTIME_of_singleWrapper (enc : Formula → List Bool)
    (hW : ∀ V : CoNPReal.Verifier, CoNPReal.PolyWitnessBound V →
      ∃ W : SingleWrapper V enc, Poly W.q ∧ Poly W.T)
    (L : Language) (hL : CoNPReal.NP L) :
    PolyNTIME (EncodedLang enc L) := by
  obtain ⟨V, hsound, hcomplete, hbound⟩ := hL
  obtain ⟨W, _hq, hT⟩ := hW V hbound
  refine PolyNTIME_of_poly_time W.M W.acc W.T _ hT W.halts ?_
  intro x
  constructor
  · rintro ⟨f, hf, hLf⟩
    obtain ⟨w, hw⟩ := hcomplete f hLf
    have hacc := W.complete f w (W.dom f w hw) hw
    rw [hf] at hacc
    exact hacc
  · intro hacc
    obtain ⟨f, hf, w, _hwq, hck⟩ := W.sound x hacc
    exact ⟨f, hf, hsound f w hck⟩

/-! ## 5. E17 的具体族，以及单机化假设 -/

/-- E17 §8 的具体族机器：`famM n = guessWrapper (witBound cE kE cW n) Cm`。 -/
def famM (Cm : Chk) (cE kE cW : Nat) : Nat → NondetTM :=
  fun n => guessWrapper (witBound cE kE cW n) Cm

/-- 对应的接受集（E17 的 `accW`，`k = witBound cE kE cW n`）。 -/
def famAcc (Cm : Chk) (acc : Fin (Cm.M.nQ + 1) → Bool) (cE kE cW : Nat) (n : Nat) :
    Fin ((famM Cm cE kE cW n).nQ + 1) → Bool :=
  accW (witBound cE kE cW n) Cm acc

/-- 族在长度 `n` 上的**精确**运行时间：`k` 步猜 + 3 步相位切换 + 检查机时间。 -/
def famTime (Tchk : Nat → Nat → Nat) (cE kE cW : Nat) (n : Nat) : Nat :=
  witBound cE kE cW n + 3 + Tchk n (witBound cE kE cW n + n + 1)

/-- **E21 的唯一新增假设（显式命名，见 §0）**：E17 的具体族 `famM` 可以被
**一台**固定机器在多项式时间内模拟（接受同一个语言）。

右边是**具体族机器**在**精确界** `famTime` 上的接受谓词，左边是一台固定机器
加它自己的多项式界。这不是 `PolyNTIME` 的改写：`famM` 是逐台写死的
（`guessWrapper` + `witBound`），把 `k` 从状态搬到带上需要 §0 的 1–4 步构造；
本假设就是那个构造完成后的接口。 -/
def FamSimulates (Cm : Chk) (acc : Fin (Cm.M.nQ + 1) → Bool)
    (Tchk : Nat → Nat → Nat) (cE kE cW : Nat) : Prop :=
  ∃ (M : NondetTM) (accM : Fin (M.nQ + 1) → Bool) (cS kS : Nat),
    (∀ x : List Bool, ∀ c ∈ run M (cS * (x.length + 1) ^ kS) (init M x), Halted M c) ∧
    (∀ x : List Bool,
      AcceptsWithin M accM x (cS * (x.length + 1) ^ kS) ↔
        AcceptsWithin (famM Cm cE kE cW x.length) (famAcc Cm acc cE kE cW x.length) x
          (famTime Tchk cE kE cW x.length))

/-- **族在精确界上的正确性**（E17 §8 正确性证明的精确界版）：

    famM n 在 `witBound n + 3 + T n (witBound n + n + 1)` 步内接受 `x`
    ⟺ `x` 是某个 `L`-公式的编码。

E17 的 `NP_subset_PolyNTIMEfam_of_checkTape` 先放大到 `cf(n+1)^kf` 再证；
这里拉回精确界，好让 §5 的 `FamSimulates` 不必再谈多项式系数。 -/
theorem fam_accepts_iff_encoded
    (V : CoNPReal.Verifier) (enc : Formula → List Bool)
    (Cm : Chk) (CT : CheckTape Cm V.W V.check enc) (cE kE cW : Nat)
    (hWL : ∀ w : V.W, (CT.witEnc w).length ≤ V.wlen w)
    (hWb : ∀ (f : Formula) (w : V.W), V.check f w = true →
      V.wlen w ≤ (Formula.size f + 1) ^ cW + cW)
    (hEnc' : ∀ f : Formula, Formula.size f ≤ cE * ((enc f).length + 1) ^ kE)
    (L : Language)
    (hsound : ∀ (f : Formula) (w : V.W), V.check f w = true → L f)
    (hcomplete : ∀ f : Formula, L f → ∃ w : V.W, V.check f w = true)
    (x : List Bool) :
    AcceptsWithin (famM Cm cE kE cW x.length) (famAcc Cm CT.acc cE kE cW x.length) x
        (famTime CT.T cE kE cW x.length) ↔
      EncodedLang enc L x := by
  have ht : witBound cE kE cW x.length + 3 ≤ famTime CT.T cE kE cW x.length := by
    unfold famTime; omega
  have hsub : famTime CT.T cE kE cW x.length - (witBound cE kE cW x.length + 3)
      = CT.T x.length (witBound cE kE cW x.length + x.length + 1) := by
    unfold famTime; omega
  constructor
  · -- 接受 ⇒ 存在公式与证书
    intro hacc
    obtain ⟨t', ht', hacc'⟩ :=
      (guessWrapper_accepts_iff (witBound cE kE cW x.length) Cm CT.acc x
        (famTime CT.T cE kE cW x.length) ht).mp hacc
    rw [hsub] at hacc'
    have hlen : (t' ++ [Cm.symStop] ++ x.map Cm.M.inp).length
        = witBound cE kE cW x.length + x.length + 1 := by
      simp only [List.length_append, List.length_map, List.length_cons,
        List.length_nil]
      have := allGuess_length Cm ht'
      omega
    rw [← hlen] at hacc'
    obtain ⟨f, hf, hck⟩ := (CT.decides (t' ++ [Cm.symStop] ++ x.map Cm.M.inp) x).mp hacc'
    exact ⟨f, hf, hsound f (CT.dec (strip Cm (t' ++ [Cm.symStop] ++ x.map Cm.M.inp))) hck⟩
  · -- 加密 ⇒ 族接受（猜中证书）
    rintro ⟨f, hf, hLf⟩
    obtain ⟨w, hw⟩ := hcomplete f hLf
    have hdom := hWL w
    have hwb : V.wlen w ≤ (Formula.size f + 1) ^ cW + cW := hWb f w hw
    have hsize : Formula.size f ≤ cE * (x.length + 1) ^ kE := by
      have := hEnc' f
      rw [hf] at this
      exact this
    have hlen_le : (CT.witEnc w).length ≤ witBound cE kE cW x.length := by
      have h1 : (Formula.size f + 1) ^ cW ≤ (cE * (x.length + 1) ^ kE + 1) ^ cW :=
        Nat.pow_le_pow_left (by omega) cW
      unfold witBound
      omega
    refine (guessWrapper_accepts_iff (witBound cE kE cW x.length) Cm CT.acc x
      (famTime CT.T cE kE cW x.length) ht).mpr ?_
    refine ⟨List.replicate (witBound cE kE cW x.length - (CT.witEnc w).length) Cm.M.blank ++
        (CT.witEnc w).map Cm.dataSym, ?_, ?_⟩
    · -- 属于 `allGuess`
      rw [mem_allGuess]
      constructor
      · simp only [List.length_append, List.length_replicate, List.length_map]
        omega
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
          exact Or.inr (Or.inr rfl)
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
          cases b with
          | false => exact Or.inl rfl
          | true => exact Or.inr (Or.inl rfl)
    · -- 检查机接受
      set t' : List (Fin (Cm.M.nΓ + 1)) :=
        List.replicate (witBound cE kE cW x.length - (CT.witEnc w).length) Cm.M.blank ++
          (CT.witEnc w).map Cm.dataSym with ht'def
      have hstrip : strip Cm (t' ++ [Cm.symStop] ++ x.map Cm.M.inp) = CT.witEnc w := by
        have hassoc : t' ++ [Cm.symStop] ++ x.map Cm.M.inp
            = t' ++ Cm.symStop :: x.map Cm.M.inp := by simp
        rw [hassoc, strip_append_stop]
        exact strip_pad Cm _ (CT.witEnc w)
      have hlen : (t' ++ [Cm.symStop] ++ x.map Cm.M.inp).length
          = witBound cE kE cW x.length + x.length + 1 := by
        rw [ht'def]
        simp only [List.length_append, List.length_replicate, List.length_map,
          List.length_cons, List.length_nil]
        omega
      have hdec : AcceptsFrom Cm.M CT.acc
          (Cm.startOn (t' ++ [Cm.symStop] ++ x.map Cm.M.inp))
          (CT.T x.length (witBound cE kE cW x.length + x.length + 1)) := by
        have h0 := (CT.decides (t' ++ [Cm.symStop] ++ x.map Cm.M.inp) x).mpr
          ⟨f, hf, by rw [hstrip, CT.dec_witEnc]; exact hw⟩
        rwa [hlen] at h0
      rw [hsub]
      exact hdec

/-- **主定理（单机版，带一个显式假设）**：`CheckTape` 契约 + E17 族的单机模拟
（`FamSimulates`）⇒ `NP ⊆ PolyNTIME`。

`hCT` 直接沿用 E17 的编译契约；`hSim` 是 §0 登记的唯一缺口。 -/
theorem NP_subset_PolyNTIME_of_checkTape
    (enc : Formula → List Bool)
    (hEnc : ∃ cE kE : Nat, ∀ f : Formula, Formula.size f ≤ cE * ((enc f).length + 1) ^ kE)
    (hCT : ∀ V : CoNPReal.Verifier, CoNPReal.PolyWitnessBound V →
      ∃ (Cm : Chk) (CT : CheckTape Cm V.W V.check enc),
        (∀ w : V.W, (CT.witEnc w).length ≤ V.wlen w) ∧ Poly2 CT.T)
    (hSim : ∀ (Cm : Chk) (acc : Fin (Cm.M.nQ + 1) → Bool) (Tchk : Nat → Nat → Nat)
        (cE kE cW : Nat), Poly2 Tchk → FamSimulates Cm acc Tchk cE kE cW)
    (L : Language) (hL : CoNPReal.NP L) :
    PolyNTIME (EncodedLang enc L) := by
  obtain ⟨V, hsound, hcomplete, hbound⟩ := hL
  obtain ⟨cE, kE, hEnc'⟩ := hEnc
  obtain ⟨cW, hWb⟩ := hbound
  obtain ⟨Cm, CT, hWL, hTpoly⟩ := hCT V ⟨cW, hWb⟩
  obtain ⟨M, accM, cS, kS, htot, hiff⟩ := hSim Cm CT.acc CT.T cE kE cW hTpoly
  refine ⟨M, accM, cS, kS, htot, fun x => ?_⟩
  rw [hiff x]
  exact (fam_accepts_iff_encoded V enc Cm CT cE kE cW hWL hWb hEnc' L
    hsound hcomplete x).symm

/-- **与 E14 的定义一致**：本文件的单机 `PolyNTIME` 与
`PvsNP.NondetTMReal.PolyNTIME`（`∃ c k, NTIME (n ↦ c(n+1)^k)`）等价。
只是量词顺序不同（`M, acc` 在内 / 在外），陈述相同。 -/
theorem PolyNTIME_iff_E14 (L : Lang) :
    PolyNTIME L ↔ PvsNP.NondetTMReal.PolyNTIME L := by
  constructor
  · rintro ⟨M, acc, cf, kf, htot, hmem⟩
    exact ⟨cf, kf, M, acc, htot, hmem⟩
  · rintro ⟨cf, kf, M, acc, htot, hmem⟩
    exact ⟨M, acc, cf, kf, htot, hmem⟩

/-! ## 6. 诚实账

### 6.1 真正证成（零假设）

| 定理 | 内容 |
|---|---|
| `PolyNTIME_subset_PolyNTIMEfam` | 单机 ⊂ 分族（族取常值机器） |
| `PolyNTIME_of_poly_time` | 多项式界 + 全停机 + 正确性 ⇒ `PolyNTIME` |
| `NTIME_zero_subset_PolyNTIME` | `NTIME 0 ⊆ PolyNTIME` |
| `univ_mem_PolyNTIME` | `fun _ => True ∈ PolyNTIME`（可居住） |
| `DTIME_poly_subset_PolyNTIME` | 多项式 `DTIME ⊆ PolyNTIME` |
| `not_countable_lang` | 语言不可数（`Cardinal.cantor`） |
| `not_forall_PolyNTIME` | **存在**不在 `PolyNTIME` 里的语言 |
| `PolyNTIME_ne_top` | `PolyNTIME ≠ ⊤` |
| `NP_subset_PolyNTIME_of_singleWrapper` | 单机包装机 ⇒ `NP ⊆ PolyNTIME`（零假设） |
| `fam_accepts_iff_encoded` | E17 具体族在**精确界**上判定 `EncodedLang enc L` |
| `NP_subset_PolyNTIME_of_checkTape` | `CheckTape` + `FamSimulates` ⇒ `NP ⊆ PolyNTIME` |
| `fam_halts` | E17 族在精确界上全停机 |
| `famSimulates_of_kE_zero` | **`FamSimulates` 在 `kE = 0` 时的实例**（假设非空） |
| `NP_subset_PolyNTIME_of_checkTape_kE_zero` | 常数编码下 `NP ⊆ PolyNTIME` **无条件**（只依赖 `CheckTape`） |

### 6.2 降级为显式假设（逐条点名）

1. **`FamSimulates`（§5，唯一新增假设）**：E17 的具体族 `famM n = guessWrapper (witBound n) Cm`
   可以被**一台**固定机器多项式时间模拟。
   *为什么证不出*：`guessWrapper k` 的状态数是 `k + Cm.M.nQ + 3`，`k = witBound n`
   随 `n` 无界增长，所以族里没有两台机器相同，`∃ 单台机器` 不能由族的存在性直接得到。
   必须把 `k` 从状态搬到带上：扫输入数 `n`、在带上算 `witBound n`（一元/二进制幂）、
   用计数器控制猜位数、再把 E17 §5 的 `run_guess`/`run_check` 精确刻画重做成
   「计数器在带上」的模拟关系。E17 §8.4 估计数百行转移表，本文件未做。
   本假设只谈论**具体**机器序列 `famM`，不是抽象的 `NTIMEfam`，
   因此不被「非一致机器族」反例反驳。
   **非空性**：§7 证明它在 `kE = 0`（常数编码）时成立
   （`famSimulates_of_kE_zero`），并由此得到无条件的
   `NP_subset_PolyNTIME_of_checkTape_kE_zero`。
2. **`CheckTape` 契约本身**：`CT.decides` / `CT.halts` 是 E17 的接口假设
   （E19 的 `CheckTapeG` 修掉了它对任意 `ts` 的量化的不可满足性；
   本文件的定理对两版契约同样成立，因为 `FamSimulates` 不依赖契约版本）。

### 6.3 明确没有证的东西

* `FamSimulates` 没有实例；`NP ⊆ PolyNTIME` 没有无条件版本。
* 没有 `P ≠ NP`、`NP ≠ coNP` 或任何下界。
* 没有把「族 → 单机」的构造写成机器（即 §0 的 1–4 步）。

### 6.4 纪律

零 `sorry` / `admit` / 新增 `axiom`；`#print axioms` 见 §8。
-/

/-! ## 7. 假设非空性：`FamSimulates` 的可居住实例与常数编码推论 -/

/-- **族在精确界上全停机**（E17 §8 总性证明的精确界版，供 §7 的非空性实例用）。 -/
theorem fam_halts (V : CoNPReal.Verifier) (enc : Formula → List Bool)
    (Cm : Chk) (CT : CheckTape Cm V.W V.check enc) (cE kE cW : Nat) (x : List Bool) :
    ∀ c ∈ run (famM Cm cE kE cW x.length) (famTime CT.T cE kE cW x.length)
        (init (famM Cm cE kE cW x.length) x),
      Halted (famM Cm cE kE cW x.length) c := by
  intro c hc
  simp only [famM, famTime] at hc ⊢
  rw [run_check] at hc
  obtain ⟨t', ht', hc'⟩ := List.mem_flatMap.mp hc
  obtain ⟨c', hc'run, rfl⟩ := List.mem_map.mp hc'
  have hlen : (t' ++ [Cm.symStop] ++ x.map Cm.M.inp).length
      = witBound cE kE cW x.length + x.length + 1 := by
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    have := allGuess_length Cm ht'
    omega
  have hh := CT.halts (t' ++ [Cm.symStop] ++ x.map Cm.M.inp) x
  rw [hlen] at hh
  exact (halted_ccfg _ Cm c').mpr (hh c' hc'run)

/-- **`FamSimulates` 的可居住性（非空性实例）**：当 `kE = 0`（编码把公式压到常数
长度）时，`witBound cE 0 cW n = (cE+1)^cW + cW` **与 `n` 无关**，所以族里每台机器
都是同一台 `guessWrapper ((cE+1)^cW+cW) Cm`；于是它自己就是那台「单机」。
用 E17 的 `poly_total` 把 `famTime` 放大到多项式界即得。
（这条不是 `NP ⊆ PolyNTIME` 的一般证明，只用来证明 `FamSimulates` 不是空话。） -/
theorem famSimulates_of_kE_zero (V : CoNPReal.Verifier) (enc : Formula → List Bool)
    (Cm : Chk) (CT : CheckTape Cm V.W V.check enc) (cE cW : Nat) (hT : Poly2 CT.T) :
    FamSimulates Cm CT.acc CT.T cE 0 cW := by
  obtain ⟨cS, kS, hS⟩ := poly_total cE 0 cW CT.T hT
  have hS' : ∀ n, famTime CT.T cE 0 cW n ≤ cS * (n + 1) ^ kS := fun n => hS n
  refine ⟨famM Cm cE 0 cW 0, famAcc Cm CT.acc cE 0 cW 0, cS, kS, ?_, ?_⟩
  · -- 总性：族在 `famTime` 上全停机，且 `famTime ≤ cS(n+1)^kS`
    intro x c hc
    by_cases heq : famTime CT.T cE 0 cW x.length = cS * (x.length + 1) ^ kS
    · rw [← heq] at hc
      exact fam_halts V enc Cm CT cE 0 cW x c hc
    · have hlt : famTime CT.T cE 0 cW x.length + 1 ≤ cS * (x.length + 1) ^ kS := by
        have := hS' x.length; omega
      have hnil : run (famM Cm cE 0 cW 0)
          (famTime CT.T cE 0 cW x.length + 1 +
            (cS * (x.length + 1) ^ kS - (famTime CT.T cE 0 cW x.length + 1)))
          (init (famM Cm cE 0 cW 0) x) = [] :=
        run_nil_of_all_halted (famM Cm cE 0 cW 0) (init (famM Cm cE 0 cW 0) x)
          (fam_halts V enc Cm CT cE 0 cW x)
          (cS * (x.length + 1) ^ kS - (famTime CT.T cE 0 cW x.length + 1))
      have heq2 : famTime CT.T cE 0 cW x.length + 1 +
          (cS * (x.length + 1) ^ kS - (famTime CT.T cE 0 cW x.length + 1)) =
            cS * (x.length + 1) ^ kS := by omega
      rw [heq2] at hnil
      rw [hnil] at hc
      exact absurd hc (by simp)
  · -- 接受谓词：同一台机器，只差时间界
    intro x
    constructor
    · intro hacc
      exact acceptsWithin_of_le_of_total (famM Cm cE 0 cW x.length)
        (famAcc Cm CT.acc cE 0 cW x.length) x
        (fam_halts V enc Cm CT cE 0 cW x) (hS' x.length) hacc
    · intro hacc
      exact acceptsWithin_mono (famM Cm cE 0 cW x.length)
        (famAcc Cm CT.acc cE 0 cW x.length) x (hS' x.length) hacc

/-- **无条件推论（常数编码）**：若编码把每个公式压到常数长度（`kE = 0`），
则 `NP ⊆ PolyNTIME` 无条件成立（只依赖 `CheckTape` 契约）。
这条定理的用途是**证明 §5 的假设不是空话**：它给出 `FamSimulates` 的一个
实例，从而 `NP_subset_PolyNTIME_of_checkTape` 的推理链至少在这个 regime 里跑通。 -/
theorem NP_subset_PolyNTIME_of_checkTape_kE_zero
    (enc : Formula → List Bool)
    (hEnc : ∃ cE : Nat, ∀ f : Formula, Formula.size f ≤ cE)
    (hCT : ∀ V : CoNPReal.Verifier, CoNPReal.PolyWitnessBound V →
      ∃ (Cm : Chk) (CT : CheckTape Cm V.W V.check enc),
        (∀ w : V.W, (CT.witEnc w).length ≤ V.wlen w) ∧ Poly2 CT.T)
    (L : Language) (hL : CoNPReal.NP L) :
    PolyNTIME (EncodedLang enc L) := by
  obtain ⟨cE, hcE⟩ := hEnc
  obtain ⟨V, hsound, hcomplete, hbound⟩ := hL
  obtain ⟨cW, hWb⟩ := hbound
  obtain ⟨Cm, CT, hWL, hTpoly⟩ := hCT V ⟨cW, hWb⟩
  obtain ⟨M, accM, cS, kS, htot, hiff⟩ := famSimulates_of_kE_zero V enc Cm CT cE cW hTpoly
  refine ⟨M, accM, cS, kS, htot, fun x => ?_⟩
  rw [hiff x]
  exact (fam_accepts_iff_encoded V enc Cm CT cE 0 cW hWL hWb
    (fun f => by simpa using hcE f) L hsound hcomplete x).symm

/-! ## 8. 公理足迹 -/

#print axioms PolyNTIME_iff_E14
#print axioms PolyNTIME_subset_PolyNTIMEfam
#print axioms PolyNTIME_of_poly_time
#print axioms NTIME_zero_subset_PolyNTIME
#print axioms univ_mem_PolyNTIME
#print axioms DTIME_poly_subset_PolyNTIME
#print axioms not_countable_lang
#print axioms not_forall_PolyNTIME
#print axioms PolyNTIME_ne_top
#print axioms NP_subset_PolyNTIME_of_singleWrapper
#print axioms fam_accepts_iff_encoded
#print axioms NP_subset_PolyNTIME_of_checkTape
#print axioms fam_halts
#print axioms famSimulates_of_kE_zero
#print axioms NP_subset_PolyNTIME_of_checkTape_kE_zero

end PvsNP.PolyNTIMESingle

