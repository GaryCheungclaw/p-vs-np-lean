import PvsNP.PspaceOracle
import PvsNP.OracleVerifiers
import PvsNP.BudgetGap
import PvsNP.HornerIter

/-!
# L9b（B 路线）：精确预算打印机的**接口层**

`PspaceOracle.§5` 把 `PSPACE ⊆ OracleP codeOracle2` 压到一条义务上：

```
PSPACE.ExactQueryPrinter s  --  有 OTM，在 codeOracle2 下多项式时间判定
                            --  {x | acceptsInSpace s.M x (|x|^s.d + s.d)}
```

本文件**不造机器**（造机器的清单见 `../NOTES_L9B_PRINTER.md`），只做两件事：

## §1–§2 把义务钉成**最锐**的形式

`PrintsExactQueryAt s g`：一台 OTM 在**多项式步**内停在**询问态**，缓冲**逐字等于**

```
codeQuery s x (g |x|) = unary |x| ++ x ++ unary (g |x|) ++ codeTail s
```

这是 `ExactQueryPrinter s` 的**充分形式**（且有资格叫「打印机」）：它一旦成立，
判定机只是「打印完再走一步按 oracle 答案落 accept/reject」。

## §3 一步到判定机（本文件的主定理）

`exactQueryPrinterAt_of_prints`：`PrintsExactQueryAt s g` ⇒
`ODecidesInTime M codeOracle2 {x | acceptsInSpace s.M x (g |x|)} (fun n => p.eval n)`。
关键两步：

* 询问态 `M.ask` **不是**停机态 ⇒ 第 `T+1` 步就是 `M.answer c (codeOracle2 c.buf)`；
* `codeOracle2_codeQuery`（点值等式）把 oracle 的答案换成
  `acceptsInSpace s.M x (g |x|) = true`。

步数多项式取 `C·(X+1)^D + 1`；停机后多跑不动（`orun_of_halted`）。

## §4 目标口径与主定理

`PrintsExactQuery s := PrintsExactQueryAt s (fun n => n ^ s.d + s.d)`；
于是 `pspace_subset_oracleP_codeOracle2_of_prints`：
**打印机义务（对每个 `SpaceDecider`）⇒ `PSPACE ⊆ OracleP codeOracle2`，无条件**。

## §5 为什么必须**精确**（不许拿链上 `padLen` 顶）

`padLen_printer_offByOne`：仓库里现成的链上预算 `padLen (d+1) |x|` 在
`BudgetGap.ceTM` 上把「拒绝」说成「接受」——预算偏大不是无害的。
所以 §4 的 `g` 必须是 `|x|^s.d + s.d` 本身，不能换成任何 `≥` 它的可打印函数。

判据：零 sorry / 零 admit；公理 ⊆ {propext, Classical.choice, Quot.sound}。
-/

namespace PvsNP

open Polynomial

/-! ## §1 多项式步数 -/

/-- 步数多项式有界（`C·(n+1)^D` 口径，与仓库 `PolyStep` 同形；单独定义避免命名冲突）。 -/
def PolyBoundedSteps (T : ℕ → ℕ) : Prop := ∃ C D : ℕ, ∀ n, T n ≤ C * (n + 1) ^ D

/-- 多跑一步仍是多项式步数（本文件 §3 用它把「打印步数」抬到「判定步数」）。 -/
theorem polyBoundedSteps_succ {T : ℕ → ℕ} (h : PolyBoundedSteps T) :
    PolyBoundedSteps (fun n => T n + 1) := by
  obtain ⟨C, D, hT⟩ := h
  refine ⟨C + 1, D, fun n => ?_⟩
  have hpos : 0 < (n + 1) ^ D := Nat.pow_pos (by omega)
  calc T n + 1 ≤ C * (n + 1) ^ D + 1 := by have := hT n; omega
    _ ≤ C * (n + 1) ^ D + (n + 1) ^ D := by omega
    _ = (C + 1) * (n + 1) ^ D := by ring

/-! ## §2 缺口的最锐形式：打印出**精确**查询串 -/

/-- **精确预算打印机（任意预算函数版）**。

一台 `OTM (Fin k) (Fin m)`，在多项式步数 `T` 内停在**询问态** `M.ask`，
并且**缓冲逐字等于** `codeQuery s x (g |x|)`。

另外四条是「询问后落接受/拒绝」的接口条件（§3 全部用上）：
`ask` 不是停机态、`yes = accept`、`no = reject`、`accept ≠ reject`。 -/
def PrintsExactQueryAt (s : SpaceDecider) (g : ℕ → ℕ) : Prop :=
  ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (T : ℕ → ℕ),
    PolyBoundedSteps T ∧ M.ask ≠ M.accept ∧ M.ask ≠ M.reject ∧
      M.yes = M.accept ∧ M.no = M.reject ∧ M.accept ≠ M.reject ∧
      ∀ x : List Bool,
        (M.orun codeOracle2 (T x.length) (M.oinit x)).cfg.state = M.ask ∧
        (M.orun codeOracle2 (T x.length) (M.oinit x)).buf =
          codeQuery s x (g x.length)

/-- **目标口径**：预算函数就是语言定义里的那个 `|x|^s.d + s.d`。 -/
def PrintsExactQuery (s : SpaceDecider) : Prop :=
  PrintsExactQueryAt s (fun n => n ^ s.d + s.d)

/-- 打印机的语言（这就是 `ExactQueryPrinter` 里要判的那个集合）。 -/
abbrev PrintedLang (s : SpaceDecider) (g : ℕ → ℕ) : Language :=
  {x : List Bool | acceptsInSpace s.M x (g x.length) = true}

/-! ## §3 打印机 ⇒ 判定机 -/

/-- **主引理**：打印出 `codeQuery s x (g |x|)` 的 OTM，就是一个**多项式时间判定机**
（`codeOracle2` 下）判 `{x | acceptsInSpace s.M x (g |x|)}`。

证明骨架：`T` 步时停在询问态（未停机）；第 `T+1` 步 = `M.answer c (codeOracle2 c.buf)`；
`yes = accept`、`no = reject` 使它一落即停机；答案语义 = 点值等式 `codeOracle2_codeQuery`。 -/
theorem exactQueryPrinterAt_of_prints (s : SpaceDecider) (g : ℕ → ℕ)
    (h : PrintsExactQueryAt s g) :
    ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (p : ℕ[X]),
      ODecidesInTime M codeOracle2 (PrintedLang s g) (fun n => p.eval n) := by
  obtain ⟨k, m, M, T, ⟨C, D, hT⟩, haskA, haskR, hyes, hno, hacc, hpt⟩ := h
  refine ⟨k, m, M, Polynomial.C C * (Polynomial.X + 1) ^ D + 1, fun x => ?_⟩
  obtain ⟨hstate, hbuf⟩ := hpt x
  set c : OCfg (Fin k) (Fin m) := M.orun codeOracle2 (T x.length) (M.oinit x) with hc
  -- 询问态不是停机态
  have hnh : ¬ M.toTM.halted c.cfg := by
    rintro (h | h)
    · exact haskA (hstate.symm.trans h)
    · exact haskR (hstate.symm.trans h)
  -- 第 `T+1` 步：按 oracle 答案落 yes/no
  have hstep : M.orun codeOracle2 (T x.length + 1) (M.oinit x)
      = M.answer c (codeOracle2 (codeQuery s x (g x.length))) := by
    rw [OTM.orun_add, hc]
    show M.orun codeOracle2 1 c = _
    rw [show M.orun codeOracle2 1 c = M.ostep codeOracle2 c from rfl]
    simp only [OTM.ostep, if_neg hnh, if_pos hstate]
    rw [hbuf]
  -- 落点状态与停机
  have hansState : (M.answer c (codeOracle2 (codeQuery s x (g x.length)))).cfg.state
      = if codeOracle2 (codeQuery s x (g x.length)) then M.accept else M.reject := by
    simp only [OTM.answer, hyes, hno]
  have hansHalt : M.toTM.halted
      (M.orun codeOracle2 (T x.length + 1) (M.oinit x)).cfg := by
    rw [hstep]
    show (M.answer c (codeOracle2 (codeQuery s x (g x.length)))).cfg.state = M.accept ∨
      (M.answer c (codeOracle2 (codeQuery s x (g x.length)))).cfg.state = M.reject
    rw [hansState]
    cases codeOracle2 (codeQuery s x (g x.length)) <;> simp
  -- 步数：`p |x| = C*(|x|+1)^D + 1 ≥ T |x| + 1`
  set K : ℕ := (Polynomial.C C * (Polynomial.X + 1) ^ D + 1 : ℕ[X]).eval x.length with hK
  have hpolyK : K = C * (x.length + 1) ^ D + 1 := by
    rw [hK]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  have hTK : T x.length + 1 ≤ K := by
    rw [hpolyK]
    have := hT x.length
    omega
  -- 停机后多跑不动
  have hrunK : M.orun codeOracle2 K (M.oinit x)
      = M.orun codeOracle2 (T x.length + 1) (M.oinit x) := by
    conv_lhs => rw [show K = (T x.length + 1) + (K - (T x.length + 1)) from by omega]
    rw [OTM.orun_add]
    exact OTM.orun_of_halted (M := M) codeOracle2 hansHalt _
  constructor
  · rw [hrunK]; exact hansHalt
  · rw [hrunK, hstep, hansState]
    cases hb : codeOracle2 (codeQuery s x (g x.length)) with
    | false =>
      simp only [if_false, Bool.false_eq_true, Set.mem_ofPred_eq]
      refine ⟨fun hcontra => absurd hcontra.symm hacc, fun hacc' => ?_⟩
      have htrue : codeOracle2 (codeQuery s x (g x.length)) = true :=
        (codeOracle2_codeQuery s x (g x.length)).2 hacc'
      rw [hb] at htrue
      exact absurd htrue (by simp)
    | true =>
      simp only [if_true, Set.mem_ofPred_eq]
      refine ⟨fun _ => (codeOracle2_codeQuery s x (g x.length)).1 hb, fun _ => trivial⟩

/-! ## §4 目标口径 + 主定理（无条件版，前提就是打印机义务） -/

/-- **`PrintsExactQuery s` ⇒ `ExactQueryPrinter s`**（`PspaceOracle.§5` 定义的那个结构）。 -/
theorem exactQueryPrinter_holds (s : SpaceDecider) (h : PrintsExactQuery s) :
    ExactQueryPrinter s :=
  exactQueryPrinterAt_of_prints s (fun n => n ^ s.d + s.d) h

/-- **主定理（B 路线）**：只要对每个 `SpaceDecider` 都有一台精确预算打印机，
就有 `PSPACE ⊆ OracleP codeOracle2` —— **无条件**（没有停机口径、没有额外前提）。 -/
theorem pspace_subset_oracleP_codeOracle2_of_prints
    (h : ∀ s : SpaceDecider, PrintsExactQuery s) : PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_oracleP_codeOracle2_of_exactPrinter
    (fun s => exactQueryPrinter_holds s (h s))

/-- 同一个主定理，前提写成整条 B 路线义务的名字（方便交接卡引用）。 -/
def ExactPrinterGap : Prop := ∀ s : SpaceDecider, PrintsExactQuery s

theorem pspace_subset_oracleP_codeOracle2_of_gap (h : ExactPrinterGap) :
    PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_oracleP_codeOracle2_of_prints h

/-! ## §5 为什么必须**精确**：链上 `padLen` 顶不上

`BudgetGap.naive_padLen_bridge_fails` 给的反例机器 `ceTM`（状态 `Fin 3`、字母 `Fin 2`、
一路右移读空白即接受）在这里重写成「预算偏大 ⇒ 语言不同」的最短形式：
`s = ⟨3, 2, ceTM, 0⟩` 的精确预算恒为 `|x|^0 + 0 = 1`，而链上预算是 `padLen 1 1 = 46`。 -/

/-- **预算偏大不是无害的**：存在 `SpaceDecider s` 与输入 `x`，
使链上预算 `padLen (s.d+1) |x|` 接受、而精确预算 `|x|^s.d + s.d` 拒绝。 -/
theorem padLen_printer_offByOne :
    ∃ (s : SpaceDecider) (x : List Bool),
      acceptsInSpace s.M x (padLen (s.d + 1) x.length) = true ∧
        acceptsInSpace s.M x (x.length ^ s.d + s.d) = false := by
  refine ⟨⟨3, 2, ceTM, 0⟩, [true], ?_, ?_⟩
  · show acceptsInSpace ceTM [true] (padLen 1 1) = true
    rw [padLen_one_one]
    exact ceTM_acc_fortySix
  · have h1 : ([true] : List Bool).length ^ (0 : ℕ) + 0 = 1 := by simp
    show acceptsInSpace ceTM [true] (([true] : List Bool).length ^ (0 : ℕ) + 0) = false
    rw [h1]
    exact ceTM_acc_one

/-! ## §6 现成算术件对接到「精确预算」上（本文件只验身份，不造机器）

B 路线不需要新的乘法机：`MulU.mulU_run`（`PvsNP/MulU.lean:1096`）已经给出
**精确**乘积块；`HornerIter.accK`（`PvsNP/HornerIter.lean:65`）是「`a ↦ a*n+c`」
的迭代闭式。取 `a = 1, c = 0, k = s.d`，它**正好**是 `|x|^s.d`：

下面这条把这句话机器验一遍（下一棒拿它当 `1^{n^d}` 的数值身份）。 -/

/-- **`accK` 的闭式**：`k` 轮「乘 `n` 加 0」从 `a` 出发 = `a * n^k`。 -/
theorem accK_pow (n k a : ℕ) : HornerIter.accK n 0 k a = a * n ^ k := by
  induction k generalizing a with
  | zero => simp [HornerIter.accK]
  | succ k ih =>
    show HornerIter.accK n 0 k (a * n + 0) = a * n ^ (k + 1)
    rw [ih, Nat.add_zero, Nat.pow_succ]
    ring

/-- 目标预算的乘方部分：`accK` 从 `1` 出发走 `k = s.d` 轮 = `|x|^s.d`。 -/
theorem accK_pow_one (n k : ℕ) : HornerIter.accK n 0 k 1 = n ^ k := by
  rw [accK_pow, Nat.one_mul]

end PvsNP

#print axioms PvsNP.polyBoundedSteps_succ
#print axioms PvsNP.exactQueryPrinterAt_of_prints
#print axioms PvsNP.exactQueryPrinter_holds
#print axioms PvsNP.pspace_subset_oracleP_codeOracle2_of_prints
#print axioms PvsNP.pspace_subset_oracleP_codeOracle2_of_gap
#print axioms PvsNP.padLen_printer_offByOne
#print axioms PvsNP.accK_pow
#print axioms PvsNP.accK_pow_one
