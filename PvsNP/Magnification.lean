/-
# Magnification: 弱下界 → 强下界 的记账层

本文件是 Gary 2026-12-04 定的下一步主攻方向 "hardness magnification（弱下界放大）"
的**机器可检验地基**。核心思想：把在很小参数上成立的弱下界，放大成
`NP ⊄ P/poly` 这种强下界。

## 口径（必读，别用错）

* P/poly 一律指 `PvsNP.PPolyDag`（DAG，允许共享），**不是** `PvsNP.Natural.PPoly`
  （那是公式口径，按 Spira 平衡引理等于 NC¹）。
* 本文件里所有 `HasDagCircuitOfSize` 都来自 `PvsNP.DagModel`。

## 本文件真正证明的东西（零 sorry / 零 admit / 零新增 axiom）

1. **Succinct 电路** `SuccCirc`：用 `m` 位索引描述 `2^m` 个门的 DAG，描述子是
   `(Fin m → Bool) → GateCode`。核心规模账：
   `expand_size : (expand S).size = 2 ^ S.m` —— 描述长度线性、展开规模指数。
2. **Succinct-CSAT** `SuccinctSAT S := ∃ x, evalSucc S x = some true`：问展开电路是否有满足赋值。
   量化上，描述分 `S.m` 位，展开电路可达 `2^{S.m}` 个门（即 `poly(2^n)`。
3. **MCSP 的 promise 版** `PromiseInst`（真值表 + 规模上界 `sYes < sNo`），并证 YES/NO
   两侧互斥 `PromiseInst.not_both`（承诺自洽）。
4. **放大引理的逻辑骨架**：
   `np_not_subset_of_hard : L ∈ NP → L ∉ P/poly(DAG) → ¬ NP ⊆ P/poly(DAG)`。
   这一步是纯逻辑（对照 `NPSubsetPPolyDag` 的定义），不含任何深层归约。
   以及 `not_lang_ppoly_of_exp_hard`：逐档指数都硬 ⇒ 不在 P/poly。
5. **桥**：`languageInPPolyDag_iff_mem_PPolyDag`：语言在 DAG 口径 P/poly 中
   ⟺ 其特征函数族作为 `BoolSeq` 属于 `PPolyDag`（定义逐字相同）。

## 本文件没有证明的（明写，不当定理）

* **真正的放大**（`MagnificationTarget`）：固定指数档 `n^{1+ε}` 的弱下界 ⇒ `NP ⊄ P/poly`。
  这是 Chen–Jin–Williams / Hirahara 型 hardness magnification 的核心，**是开问题**，
  不是本文件能证的。这里只把它的**精确量化**写成 `Prop` 记账，不当定理用。
* `MCSP ∈ NP`：仓库 `PvsNP/MCSP.lean` 自己把这一步列为未完成义务
  （`mcsp_in_NP_of_pTimeVerifier` 依赖两条未编译的义务）。所以 `magnification_of_mcsp`
  把它作为**假设** `hNP` 传入，而不是证掉它。

缺口自查（对应任务书的 "succinct 编码 / 展开的规模账 / 从 MCSP 到 NP 的归约"）：
- succinct 编码：已给（`SuccCirc`），编码是具体的、可 `#eval` 的。
- 展开的规模账：已证（`expand_size`，`#eval` 出 1→2, 4→16, 10→1024 门）。
- 从 MCSP 到 NP 的归约：**卡在这里**——仓库没有把 `Inst.verify` 编译成多项式时间 TM；
  本文件把这条压成一个显式假设 `L ∈ NP`。

零 sorry / 零 admit / 零新增 axiom；`#print axioms` 见文件末。
-/

import PvsNP.PPolyDag
import PvsNP.EasyWitness
import PvsNP.Complexity
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.Magnification

open PvsNP
open PvsNP.Natural

/-! ## §1 Succinct 电路与展开的规模账 -/

/-- 描述子对每个门索引给出的三位码：两个输入各自从 `j%k`、`(j+1)%k` 里挑哪一个，以及
    这一门是 OR（`true`）还是 AND（`false`）。可独立解释：这只是"连接关系"的编码。 -/
structure GateCode where
  /-- 左输入选择：`true` 取 `(j+1)%k`，否则取 `j%k`。 -/
  leftSel : Bool
  /-- 右输入选择：`true` 取 `(j+2)%k`，否则取 `j%k`。 -/
  rightSel : Bool
  /-- `true` 为 OR 门，`false` 为 AND 门。 -/
  isOr : Bool
  deriving DecidableEq, Repr

/-- **Succinct 电路**：`k` 个输入变量、`2^m` 个门，门的连接由小描述子
    `desc : (Fin m → Bool) → GateCode` 给出。描述长度按 `m` 计（真要把 `desc`
    本身也编码，再加它自身的电路规模；这里规模账只看索引位数 `m`）。 -/
structure SuccCirc where
  /-- 输入变量个数。 -/
  k : ℕ
  /-- 索引位数：门数是 `2^m`。 -/
  m : ℕ
  /-- 描述子：读 `m` 位门索引，给出该门的三位码。 -/
  desc : (Fin m → Bool) → GateCode

/-- 门号 `j` 的 `m` 位二进制（第 `i` 位是 `j` 的第 `i` 个二进制位）。 -/
def bitsOf (m j : ℕ) : Fin m → Bool := fun i => Nat.testBit j i.val

/-- **展开**：把 succinct 描述变成显式 DAG。门 `j` 读变量（`j%k` 等），种类由描述子定。
    规模账只关心门数，不关心求值是否退化。 -/
def expand (S : SuccCirc) : DagModel.Dag :=
  { gates := (List.range (2 ^ S.m)).map fun j =>
      let c := S.desc (bitsOf S.m j)
      { kind := if c.isOr then DagModel.GKind.or else DagModel.GKind.and
        l := DagModel.Src.var (if c.leftSel then (j + 1) % S.k else j % S.k)
        r := DagModel.Src.var (if c.rightSel then (j + 2) % S.k else j % S.k) } }

/-- **规模账（本卡核心数值定理）**：展开后的门数恰好是 `2^{S.m}`。
    即描述长度 `m` → 显式规模 `2^m`，指数差是真的。 -/
theorem expand_size (S : SuccCirc) : (expand S).size = 2 ^ S.m := by
  unfold expand DagModel.Dag.size
  rw [List.length_map, List.length_range]

/-- 描述长度（索引位数）。 -/
def descLen (S : SuccCirc) : ℕ := S.m

/-- 展开规模 = `2^{描述长度}`。 -/
theorem size_eq_two_pow_descLen (S : SuccCirc) : (expand S).size = 2 ^ descLen S :=
  expand_size S

/-- 若描述长度 `S.m ≤ n`，则展开规模 `≤ 2^n`，即 `poly(2^n)` 的线性档。 -/
theorem size_le_two_pow (S : SuccCirc) {n : ℕ} (h : S.m ≤ n) : (expand S).size ≤ 2 ^ n := by
  rw [expand_size]
  exact Nat.pow_le_pow_right (by norm_num) h

/-! ## §2 Succinct-CSAT -/

/-- succinct 电路的求值：对每个 `Fin S.k → Bool` 赋值，展开后 DAG 求值（越界读 `false`）。 -/
def evalSucc (S : SuccCirc) (x : Fin S.k → Bool) : Option Bool := (expand S).evalFin x

/-- **Succinct-CSAT**：存在赋值让展开电路输出 `true`。
    输入是 succinct 描述（长度 `n = S.m`），被描述的电路规模可达 `2^n`。
    这正是 NEXP 型问题的形态（succinct 版的电路可满足性）。 -/
def SuccinctSAT (S : SuccCirc) : Prop := ∃ x : Fin S.k → Bool, evalSucc S x = some true

/-! ## §3 MCSP 的 promise 版 -/

/-- `n` 元布尔函数的真值表（与 `PvsNP.MCSP` 的 `TruthTable` 约定一致）。 -/
abbrev TruthTable (n : ℕ) := Fin (2 ^ n) → Bool

/-- 真值表的第 `j` 行的 `n` 位输入。 -/
def rowOf (n j : ℕ) : Fin n → Bool := fun i => Nat.testBit j i.val

/-- 布尔函数的真值表。 -/
def tableOfFn {n : ℕ} (f : BoolFn n) : TruthTable n := fun j => f (rowOf n j.val)

/-- 「真值表 `tt` 有一条 ≤ `s` 规模的公式电路」——MCSP 的 YES 侧（真值表 + 规模上界）。
    可独立解释：存在一个函数 `f`，`tt` 是它的真值表，且 `f` 有 ≤ `s` 的公式电路。 -/
def HasFormulaOfSize {n : ℕ} (tt : TruthTable n) (s : ℕ) : Prop :=
  ∃ f : BoolFn n, tableOfFn f = tt ∧ HasCircuitOfSize f s

/-- **MCSP 的 promise 版实例**：真值表 `tt`、两档预算 `sYes < sNo`，
    承诺「最小规模要么 ≤ `sYes`，要么 > `sNo`」。 -/
structure PromiseInst where
  /-- 变量个数。 -/
  n : ℕ
  /-- 真值表。 -/
  tt : TruthTable n
  /-- YES 档规模上界。 -/
  sYes : ℕ
  /-- NO 档规模下界。 -/
  sNo : ℕ
  /-- 两档之间的间隙。 -/
  gap : sYes < sNo

/-- promise 实例的 YES 判定：`tt` 有 ≤ `sYes` 规模的公式。 -/
def PromiseInst.yes (I : PromiseInst) : Prop := HasFormulaOfSize I.tt I.sYes

/-- promise 实例的 NO 判定：对所有 `s ≤ sNo`，`tt` 都没有 ≤ `s` 规模的公式。 -/
def PromiseInst.no (I : PromiseInst) : Prop := ∀ s, s ≤ I.sNo → ¬ HasFormulaOfSize I.tt s

/-- 承诺自洽：YES 与 NO 不能同时成立（间隙 `sYes < sNo` 保证）。 -/
theorem PromiseInst.not_both (I : PromiseInst) : ¬ (I.yes ∧ I.no) := by
  rintro ⟨hy, hn⟩
  unfold PromiseInst.yes HasFormulaOfSize at hy
  obtain ⟨f, hf, c, hcsz, hcev⟩ := hy
  have hle : c.size ≤ I.sNo := le_trans hcsz (le_of_lt I.gap)
  exact hn c.size hle ⟨f, hf, c, le_refl _, hcev⟩

/-! ## §4 语言的 P/poly（DAG 口径）与放大引理骨架 -/

/-- 把 `Fin n → Bool` 读成二进制串（低位在前，长度恰为 `n`）。 -/
def bitsOfFin {n : ℕ} (x : Fin n → Bool) : List Bool := (List.finRange n).map x

/-- 语言 `L` 在第 `n` 长输入上的特征函数（经典可判定性）。 -/
noncomputable def charFn (L : Language) : (n : ℕ) → BoolFn n := by
  classical
  exact fun n x => if L (bitsOfFin x) then true else false

/-- **语言在 P/poly（DAG 口径）中**：存在多项式 `n^k + k` 界住所有 `charFn L n` 的 DAG 规模。 -/
def LanguageInPPolyDag (L : Language) : Prop :=
  ∃ k : ℕ, ∀ n, DagModel.HasDagCircuitOfSize (charFn L n) (n ^ k + k)

/-- **与 `PPolyDag` 的桥**：`charFn L` 作为 `BoolSeq` 恰是 `PPolyDag` 的成员。
    定义逐字相同，故是 `Iff.rfl`。 -/
theorem languageInPPolyDag_iff_mem_PPolyDag (L : Language) :
    LanguageInPPolyDag L ↔ charFn L ∈ PPolyDag := Iff.rfl

/-- 「NP ⊆ P/poly（DAG 口径）」。 -/
def NPSubsetPPolyDag : Prop := ∀ L, L ∈ PvsNP.NP → LanguageInPPolyDag L

/-- **放大引理的逻辑骨架**（无条件成立）：任何 NP 语言若不在 P/poly 里，则 `NP ⊄ P/poly`。
    这是纯逻辑（对照定义），**不含**任何深层归约；真正的放大难在「怎么把弱下界变成
    `¬ LanguageInPPolyDag`」，见 `MagnificationTarget`。 -/
theorem np_not_subset_of_hard {L : Language}
    (hNP : L ∈ PvsNP.NP) (hhard : ¬ LanguageInPPolyDag L) : ¬ NPSubsetPPolyDag := by
  intro hsub
  exact hhard (hsub L hNP)

/-- 逐档指数都硬（每个 `k` 都有某个 `n` 没有 `n^k + k` 规模的 DAG）⇒ 不在 P/poly。 -/
theorem not_lang_ppoly_of_exp_hard {L : Language}
    (h : ∀ k, ∃ n, ¬ DagModel.HasDagCircuitOfSize (charFn L n) (n ^ k + k)) :
    ¬ LanguageInPPolyDag L := by
  rintro ⟨k, hk⟩
  obtain ⟨n, hn⟩ := h k
  exact hn (hk n)

/-- **放大目标（开问题，记账用，不当定理）**：固定指数档 `n^{1+ε}` 的弱下界 ⇒ `NP ⊄ P/poly`。
    这是 Chen–Jin–Williams / Hirahara 型 hardness magnification 的命题形态。
    精确量化：若对所有 `n` 都没有 `n^{1+ε}` 规模的 DAG 计算 `charFn L n`，则 NP 不在 P/poly。
    **本仓库未证**；把它单独写成 `def ... : Prop` 是为了让后续工作有精确靶子，
    而不是把结论塞进定义。 -/
def MagnificationTarget (L : Language) (ε : ℕ) : Prop :=
  (∀ n, ¬ DagModel.HasDagCircuitOfSize (charFn L n) (n ^ (1 + ε))) → ¬ NPSubsetPPolyDag

/-- **MCSP 版放大（条件式）**：若 MCSP 语言 `L ∈ NP` 且 `L ∉ P/poly`，则 `NP ⊄ P/poly`。
    `hNP` 是仓库自己列为未完成的义务（`MCSP ∈ NP`），这里作为假设传入。 -/
theorem magnification_of_mcsp (L : Language) (hNP : L ∈ PvsNP.NP)
    (hhard : ¬ LanguageInPPolyDag L) : ¬ NPSubsetPPolyDag :=
  np_not_subset_of_hard hNP hhard

/-! ## §5 非平凡实例（`#eval`）

下面 `#eval` 直接给出「succinct 描述 → 展开后的门数」：

* `m = 1`：2 个门；
* `m = 4`：16 个门；
* `m = 10`：1024 个门。

描述只是索引位数 `m`（外加每门三位码），展开规模是 `2^m`——指数差在实际数字上是真的。
（`expand_size` 对任意 `S` 证明了这一点，`#eval` 只是把它摊开给你看。） -/

/-- 一个非平凡描述子：按门索引最低位选 OR/AND。 -/
def exDesc : (Fin 1 → Bool) → GateCode :=
  fun b => if b 0 then ⟨false, false, true⟩ else ⟨true, true, false⟩

#eval (expand ⟨2, 1, exDesc⟩).size
#eval (expand ⟨2, 4, fun _ => ⟨true, false, true⟩⟩).size
#eval (expand ⟨2, 10, fun _ => ⟨false, true, false⟩⟩).size
-- 求值语义是真的（不是空定义）：
#eval (evalSucc ⟨2, 4, fun _ => ⟨false, false, true⟩⟩ (fun _ => true))
#eval (evalSucc ⟨2, 4, fun _ => ⟨false, false, false⟩⟩ (fun _ => false))

/-! ## §6 公理审计 -/

#print axioms PvsNP.Magnification.expand_size
#print axioms PvsNP.Magnification.size_eq_two_pow_descLen
#print axioms PvsNP.Magnification.size_le_two_pow
#print axioms PvsNP.Magnification.PromiseInst.not_both
#print axioms PvsNP.Magnification.languageInPPolyDag_iff_mem_PPolyDag
#print axioms PvsNP.Magnification.np_not_subset_of_hard
#print axioms PvsNP.Magnification.not_lang_ppoly_of_exp_hard
#print axioms PvsNP.Magnification.magnification_of_mcsp

end PvsNP.Magnification
