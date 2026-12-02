/-
# S2-L3 · Savitch 接线：`ReachabilityDecider` + 机器缺口的精确形状

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 0. 诚实登记（先读这一段）

交接卡 2.2 要的是「判定 `Reachable` 的 `SpaceDecider` 实例」。**这一条本文件做不到，
也不假装做到**，原因不是没努力，而是前提不成立：

* `DblEval.evalDbl` 是**纯函数**，不是 `TM (Fin k) (Fin m)`：没有转移表、没有带。
  `DblEval` §11.1 自己写明了这一点；
* 更要紧的是 `DblEval` §9 已经机检了**反面**：`evalCalls_ge_pow` 证明最坏调用数
  `≥ (2n)^k`，在 `k = log₂ n + 1` 处是 `n^{O(log n)}`，**不是多项式**。
  所以「它已给了步数 ≤ 多项式，把包装写薄」这条路**不存在**——
  任何真机都会跑指数步（Savitch 只承诺空间）。
* 真机缺的是**编译器**：把递归 `check(k,u,v)` 编成单带 `TM`（输入图编码 + 显式栈 +
  逐帧 `runInSpace` 不变式）。这是几千行的工程量，不是一次会话能落地的；
  留一个 `axiom` 或一个空壳 `SpaceDecider` 就是假定理，本文件不做。

那么本文件给什么（全部真证、可机检）：

1. `reachDecide`：**Savitch 深度上的决策函数**（`k = log₂ n + 1`），
   并打包成 `ReachabilityDecider`（决策函数 + 正确性 + **写明常数**的位界）；
2. `acceptScan`：外层再套一个 `∃`（「存在一个接受格局编码」），机检它是
   **非确定机接受性** `M.NAccepts x (2^k)` 的判定器——这正是切片语言
   `∃ y, |y| = q(|x|) ∧ (机器接受 y)` 的那个 `∃` 结构；
3. `SavitchLiftMachineOpen`：**缺口**写成 `Prop`（照 `OpenGaps` 惯例，只登记不断言），
   预算用 Savitch 的真账 `doublingSpace (doublingDepth n) n`，不是多项式轮廓；
4. 一条**一致性桥**：若缺口被填上，那台机器与 `reachDecide` 逐点一致
   （所以 `reachDecide` 就是那台机器该实现的语义，不是另一个东西）。

## 1. 空间账（常数写死）

`doublingSpace (log₂ n + 1) n = (log₂ n + 2) · (3(log₂ n + 2) + 1) ≤ 4 (log₂ n + 2)²`。

即：**深度 `log₂ n + 2` 帧、每帧 `3(log₂ n + 2) + 1` 位，常数 = 4**。
-/

import PvsNP.DblEval
import PvsNP.SpaceSim

set_option linter.unusedVariables false

namespace PvsNP

/-! ## §2 位界的三条显式等式（常数 = 4） -/

/-- 深度：`log₂ n + 1` 层递归 ⇒ `log₂ n + 2` 帧。 -/
theorem reachDecide_depth (n : ℕ) : evalDepth (doublingDepth n) = Nat.log2 n + 2 := by
  rw [evalDepth_eq, doublingDepth]

/-- 位数 = `深度 × (每帧 + 1 位控制)` = `doublingSpace`（`DblEval` 原样转述）。 -/
theorem reachDecide_spaceBits_eq (n : ℕ) :
    evalDepth (doublingDepth n) * (frameBits n + 1) = doublingSpace (doublingDepth n) n :=
  eval_depth_frame_space n (doublingDepth n)

/-- **常数 4 的 `log²` 界**（`^2` 写法）。 -/
theorem reachDecide_space_le_sq (n : ℕ) :
    doublingSpace (doublingDepth n) n ≤ 4 * (Nat.log2 n + 2) ^ 2 := by
  have h := doublingSpace_log_sq n
  have hr : 4 * (Nat.log2 n + 2) * (Nat.log2 n + 2) = 4 * (Nat.log2 n + 2) ^ 2 := by ring
  rwa [hr] at h

/-- 逐项展开（便于人工核对常数）：`(L+2)·(3(L+2)+1)`，`L = log₂ n`。 -/
theorem reachDecide_space_explicit (n : ℕ) :
    doublingSpace (doublingDepth n) n = (Nat.log2 n + 2) * (3 * (Nat.log2 n + 2) + 1) := by
  unfold doublingSpace doublingDepth frameBits
  ring

/-! ## §3 判定函数 `reachDecide` -/

/-- **可达性决策函数**（Savitch 深度 `k = log₂ n + 1`）。

`n` 是顶点上界（输入长度给的常数），`evalDbl` 只在 `[0,n)` 里枚举中点。
可执行（`Bool` 值、纯递归），但**不是** `TM`——见 §0 与 §5。 -/
def reachDecide (adj : ℕ → List ℕ) (n u v : ℕ) : Bool :=
  evalDbl adj n (doublingDepth n) u v

/-- 展开式：`reachDecide` 就是 `evalDbl` 在 `log₂ n + 1` 层。 -/
theorem reachDecide_eq_evalDbl (adj : ℕ → List ℕ) (n u v : ℕ) :
    reachDecide adj n u v = evalDbl adj n (Nat.log2 n + 1) u v := by
  unfold reachDecide doublingDepth
  rfl

/-- **主定理（决策函数判 `Reachable`）**：顶点都在 `[0,n)`、起点 `< n` 时，
`reachDecide adj n u v = true ↔ Reachable adj u v`。 -/
theorem reachDecide_iff_reachable (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) {u : ℕ} (hu : u < n) (v : ℕ) :
    reachDecide adj n u v = true ↔ Reachable adj u v := by
  rw [reachDecide_eq_evalDbl]
  exact evalDbl_reachable adj hbound hu v

/-- 换「判 `DblT`」的形状。 -/
theorem reachDecide_iff_dblT (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) {u : ℕ} (hu : u < n) (v : ℕ) :
    reachDecide adj n u v = true ↔ DblT adj (Nat.log2 n + 1) u v := by
  rw [reachDecide_eq_evalDbl]
  exact evalDbl_correct adj hbound (Nat.log2 n + 1) hu v

/-- **自反的直接版**：`u ⇝ u` 判真（空游走），只要 `u < n`。
（不借 `hbound`：直接归纳 `evalDbl`，取中点 `w = u`。） -/
theorem evalDbl_self (adj : ℕ → List ℕ) (n : ℕ) :
    ∀ (k u : ℕ), u < n → evalDbl adj n k u u = true
  | 0, u, _ => by simp [evalDbl]
  | k + 1, u, hu => by
      rw [evalDbl_succ]
      refine List.any_eq_true.2 ⟨u, List.mem_range.2 hu, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨evalDbl_self adj n k u hu, evalDbl_self adj n k u hu⟩

/-- **自反**：`reachDecide adj n u u = true`，只要 `u < n`。 -/
theorem reachDecide_self (adj : ℕ → List ℕ) {n u : ℕ} (hu : u < n) :
    reachDecide adj n u u = true :=
  evalDbl_self adj n (doublingDepth n) u hu

/-! ## §4 打包：`ReachabilityDecider`（决策函数 + 正确性 + 位界）

⚠️ 这**不是** `SpaceDecider`（后者要求 `M : TM (Fin k) (Fin m)`）。
它是那台真机**必须实现**的语义，加上 Savitch 的位数账。机器缺口见 §6。 -/

/-- **可达性决策器**：纯函数决策器 + 三条账。 -/
structure ReachabilityDecider (adj : ℕ → List ℕ) (n : ℕ)
    (hbound : ∀ a b, b ∈ adj a → b < n) where
  /-- 决策函数：两个顶点进，Bool 出。 -/
  decide : ℕ → ℕ → Bool
  /-- 正确性：窗口内判的就是 `Reachable`。 -/
  correct : ∀ {u v : ℕ}, u < n → v < n → (decide u v = true ↔ Reachable adj u v)
  /-- 递归栈位数（Savitch 的空间账）。 -/
  spaceBits : ℕ
  /-- 位数账 = `doublingSpace (log₂ n + 1) n`（逐字相等）。 -/
  spaceBits_eq : spaceBits = doublingSpace (doublingDepth n) n
  /-- 常数写死：`≤ 4 (log₂ n + 2)²`。 -/
  spaceBits_le : spaceBits ≤ 4 * (Nat.log2 n + 2) ^ 2

/-- **主交付**：`reachDecide` 装成 `ReachabilityDecider`。 -/
def reachabilityDecider (adj : ℕ → List ℕ) (n : ℕ)
    (hbound : ∀ a b, b ∈ adj a → b < n) : ReachabilityDecider adj n hbound where
  decide := reachDecide adj n
  correct := fun {u v} hu _ => reachDecide_iff_reachable adj hbound hu v
  spaceBits := doublingSpace (doublingDepth n) n
  spaceBits_eq := rfl
  spaceBits_le := reachDecide_space_le_sq n

/-- 装出来的决策器在角上是对的：`decide u u = true`。 -/
theorem reachabilityDecider_self (adj : ℕ → List ℕ) (n : ℕ)
    (hbound : ∀ a b, b ∈ adj a → b < n) {u : ℕ} (hu : u < n) :
    (reachabilityDecider adj n hbound).decide u u = true :=
  reachDecide_self adj hu

/-! ## §5 外层 `∃`：`acceptScan` 判非确定机接受性

切片语言是 `∃ y, |y| = q(|x|) ∧ (机器接受 y)`。它在格局图上的等价形状是
「存在 `< n` 的接受格局编码 `v`，从起点可达」——**又一次图搜索**，
所以 Savitch 判定器可以直接用（外层扫描只多一个计数器 + 1 位标志）。 -/

/-- **带接受谓词的扫描**：在 `[0,n)` 里找 `v`，使 `u ⇝ v` 且 `isAcc v`。 -/
def acceptScan (adj : ℕ → List ℕ) (n k u : ℕ) (isAcc : ℕ → Bool) : Bool :=
  (List.range n).any (fun v => evalDbl adj n k u v && isAcc v)

/-- **扫描的语义**：真 ⟺ 窗口里存在 `DblBdd` 成立且 `isAcc` 为真的 `v`。 -/
theorem acceptScan_true_iff (adj : ℕ → List ℕ) (n k u : ℕ) (isAcc : ℕ → Bool) :
    acceptScan adj n k u isAcc = true ↔
      ∃ v, v < n ∧ DblBdd adj n k u v ∧ isAcc v = true := by
  unfold acceptScan
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hb⟩
    rw [Bool.and_eq_true] at hb
    exact ⟨v, List.mem_range.1 hv,
      (evalDbl_true_iff_DblBdd adj n k u v).1 hb.1, hb.2⟩
  · rintro ⟨v, hv, hdb, ha⟩
    exact ⟨v, List.mem_range.2 hv, by
      rw [Bool.and_eq_true]
      exact ⟨(evalDbl_true_iff_DblBdd adj n k u v).2 hdb, ha⟩⟩

/-- **主定理（`∃` 层的 Savitch）**：`acceptScan` 判 `M.NAccepts x (2^k)`（**完整 `↔`**）。

前提：编码可解、`cfgAdj` 的边都 `< n`、起点编码 `< n`、
`isAcc` 在窗口内与 `AcceptVertex` 一致。 -/
theorem acceptScan_iff_naccepts {Q Γ : Type} [DecidableEq Q] (M : NTM Q Γ)
    {enc : Cfg Q Γ → ℕ} {dec : ℕ → Option (Cfg Q Γ)}
    (hdec : ∀ c, dec (enc c) = some c) {n : ℕ}
    (hbound : ∀ a b, b ∈ M.cfgAdj enc dec a → b < n)
    {x : List Bool} (hstart : enc (M.init x) < n) (isAcc : ℕ → Bool)
    (hisAcc : ∀ v, v < n → (isAcc v = true ↔ M.AcceptVertex dec v)) (k : ℕ) :
    acceptScan (M.cfgAdj enc dec) n k (enc (M.init x)) isAcc = true
      ↔ M.NAccepts x (2 ^ k) := by
  rw [acceptScan_true_iff]
  constructor
  · rintro ⟨v, hv, hdb, ha⟩
    have hdT : DblT (M.cfgAdj enc dec) k (enc (M.init x)) v :=
      (dblT_iff_dbl (M.cfgAdj enc dec) k _ v).2
        ((dblBdd_iff (M.cfgAdj enc dec) hbound k hstart).1 hdb)
    exact M.naccepts_of_dblT hdec x k hdT ((hisAcc v hv).1 ha)
  · intro hacc
    obtain ⟨v, hdT, haV⟩ := (M.naccepts_budget_iff hdec x k).1 hacc
    have hv : v < n := dblT_endpoint_lt (M.cfgAdj enc dec) hbound k hstart hdT
    exact ⟨v, hv, (dblBdd_iff (M.cfgAdj enc dec) hbound k hstart).2
      ((dblT_iff_dbl (M.cfgAdj enc dec) k _ v).1 hdT), (hisAcc v hv).2 haV⟩

/-- **Savitch 深度上的 `∃`-扫描（切片语言的等价形状）**：
`acceptScan` 在 `k = log₂ n + 1` 层为真 ⟺ **存在一个从 `u` 可达、且 `isAcc` 为真的顶点**。

这就是切片语言 `∃ y, |y| = q(|x|) ∧ …` 的图论形状：外层 `∃` = 「存在一个可达的见证顶点」。 -/
theorem acceptScan_iff_exists_reachable (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) {u : ℕ} (hu : u < n) (isAcc : ℕ → Bool) :
    acceptScan adj n (Nat.log2 n + 1) u isAcc = true
      ↔ ∃ v, Reachable adj u v ∧ isAcc v = true := by
  rw [acceptScan_true_iff]
  constructor
  · rintro ⟨v, hv, hdb, ha⟩
    have hdbl : Dbl adj (Nat.log2 n + 1) u v :=
      (dblBdd_iff adj hbound (Nat.log2 n + 1) hu).1 hdb
    exact ⟨v, (reachable_iff_doubling_log adj hbound u v).2 hdbl, ha⟩
  · rintro ⟨v, hr, ha⟩
    have hdbl : Dbl adj (Nat.log2 n + 1) u v :=
      (reachable_iff_doubling_log adj hbound u v).1 hr
    have hv : v < n := dbl_endpoint_lt adj hbound (Nat.log2 n + 1) hu hdbl
    exact ⟨v, hv, (dblBdd_iff adj hbound (Nat.log2 n + 1) hu).2 hdbl, ha⟩

/-- **可计算的 `Decidable` 见证**：`reachDecide` 把 `Reachable` 变成可判定的。

（不是全局 `instance`，避免和经典实例打架；调用时显式给 `hbound` / `hu`。） -/
def reachableDecidable (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) {u v : ℕ} (hu : u < n) :
    Decidable (Reachable adj u v) :=
  if h : reachDecide adj n u v = true then
    isTrue ((reachDecide_iff_reachable adj hbound hu v).1 h)
  else
    isFalse (fun hr => h ((reachDecide_iff_reachable adj hbound hu v).2 hr))

/-- **空间裕度**：外层扫描的计数器 + 1 位标志（`log₂ n + 4` 位）塞得进**多一层**帧
（`doublingSpace (k+1) = doublingSpace k + (frameBits n + 1)`，
而 `frameBits n + 1 = 3(log₂ n + 2) + 1 ≥ log₂ n + 4`）。 -/
theorem acceptScan_space_slack (n k : ℕ) :
    doublingSpace k n + (Nat.log2 n + 4) ≤ doublingSpace (k + 1) n := by
  rw [doublingSpace_succ]
  unfold frameBits
  omega

/-- 加上外层 `∃` 的账之后，仍是 `O(log²)`：**常数 5**。 -/
theorem acceptScan_space_le_five (n : ℕ) :
    doublingSpace (doublingDepth n) n + (Nat.log2 n + 4)
      ≤ 5 * (Nat.log2 n + 2) ^ 2 := by
  have h := doublingSpace_log_sq n
  have h2 : Nat.log2 n + 4 ≤ (Nat.log2 n + 2) ^ 2 := by nlinarith
  nlinarith

/-! ## §6 缺口：机器层（`SavitchLiftMachineOpen`）

下面这条**只登记，不断言**（照 `OpenGaps.SavitchStackMachineOpen` 的惯例）。
预算用 Savitch 真账 `doublingSpace (doublingDepth n) n`，而不是多项式轮廓
`|x|^d + d`——因为本文件已把它算清（§2），机器要做的正是**实现它**。
-/

/-- **缺口①-b'（L3 唯一还差的一步）**：把 `reachDecide` 的递归**编译成一台真机**。

存在 `SpaceDecider s`，使对任何编码输入 `encode u v n`（`u,v < n`），
`M` 在 `doublingSpace (doublingDepth n) n` 格空间内接受 ⟺ `Reachable adj u v`。

**挡住**：`SliceGapFor` 的机器层（= `NPSPACE ⊆ PSPACE` 的 Savitch 抬升）。

**为什么不在这里证**：`SpaceDecider` 要求 `M : TM (Fin k) (Fin m)`，而 `evalDbl`
是纯函数；从递归到单带 `TM` 需要「输入图编码 + 显式栈 + 逐帧 `runInSpace`
不变式」三层机械工作。这是缺口，不是笔误。 -/
def SavitchLiftMachineOpen (adj : ℕ → List ℕ) (encode : ℕ → ℕ → ℕ → List Bool) : Prop :=
  ∃ s : SpaceDecider, ∀ (u v n : ℕ), u < n → v < n →
    (acceptsInSpace s.M (encode u v n) (doublingSpace (doublingDepth n) n) = true
      ↔ Reachable adj u v)

/-- **一致性桥（真证）**：若缺口被填上，那台机器与 `reachDecide` 逐点一致。

所以 `reachDecide` 不是「另一套语义」：它就是缺口右端的那个谓词。
（要 `hbound` 才能把 `Reachable` 换成 `reachDecide`；否则图可能走出窗口。） -/
theorem machine_agrees_with_reachDecide (adj : ℕ → List ℕ)
    {encode : ℕ → ℕ → ℕ → List Bool} (h : SavitchLiftMachineOpen adj encode)
    {n : ℕ} (hbound : ∀ a b, b ∈ adj a → b < n) {u v : ℕ} (hu : u < n) (hv : v < n) :
    ∃ s : SpaceDecider,
      (acceptsInSpace s.M (encode u v n) (doublingSpace (doublingDepth n) n) = true
        ↔ reachDecide adj n u v = true) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, ?_⟩
  rw [hs u v n hu hv]
  exact (reachDecide_iff_reachable adj hbound hu v).symm

/-! ## §7 边界自检（`decide` 钉几个具体图） -/

/-- 三环 `0 → 1 → 2 → 0`：`0 ⇝ 2` 判真（`0→1→2`）。 -/
example : reachDecide adjCycle3 3 0 2 = true := by decide

/-- 三环：`2 ⇝ 0` 判真（一条边）。 -/
example : reachDecide adjCycle3 3 2 0 = true := by decide

/-- 单向线图 `0 → 1`：`1 ⇝ 0` 判假（有向，不可逆）。 -/
example : reachDecide (fun a => if a = 0 then [1] else []) 3 1 0 = false := by decide

/-- 单向线图：`0 ⇝ 1` 判真。 -/
example : reachDecide (fun a => if a = 0 then [1] else []) 3 0 1 = true := by decide

/-- 自反：`reachDecide` 在 `u < n` 时判真。 -/
example : reachDecide adjCycle3 3 1 1 = true := by decide

/-- 深度：`n = 4` 时 `log₂ 4 + 2 = 4` 帧。 -/
example : evalDepth (doublingDepth 4) = 4 := by decide

/-- 展开式核对（`n = 4`）：`doublingSpace 3 4 = 4 · (3·4 + 1) = 52`。 -/
example : doublingSpace (doublingDepth 4) 4 = 4 * (3 * (2 + 2) + 1) := by decide

/-! ## §8 公理自检 -/

#print axioms reachDecide_depth
#print axioms reachDecide_space_le_sq
#print axioms reachDecide_space_explicit
#print axioms reachDecide_iff_reachable
#print axioms reachDecide_iff_dblT
#print axioms evalDbl_self
#print axioms reachDecide_self
#print axioms reachabilityDecider_self
#print axioms acceptScan_true_iff
#print axioms acceptScan_iff_exists_reachable
#print axioms reachableDecidable
#print axioms acceptScan_iff_naccepts
#print axioms acceptScan_space_slack
#print axioms acceptScan_space_le_five
#print axioms machine_agrees_with_reachDecide

end PvsNP
