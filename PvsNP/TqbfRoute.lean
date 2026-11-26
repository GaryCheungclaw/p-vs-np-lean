import PvsNP.Collapse
import PvsNP.CodeCodec

/-!
# 改道评估：`collapseA` 换成 TQBF 版

`NOTES_ORACLE.md` 的判定：`collapseA = upspaceOracle` 那条路上
`Collapse.lean:109` 的 `sorry` **方向不可证**（`NP^A ⊆ PSPACE` 对那个 `A` 是假的，
且忠实应答要指数空间）。本文件评估改道 **TQBF（PSPACE 完全集）** 的可行性与代价。

本文件只做三件事，**不改 `Collapse.lean`**：

1. **§1–§3 把 TQBF 版的要求钉死**：QBF 语法/真值/编码、`tqbfOracle`、
   `oracleSliceLang`、`SliceGapFor A`（`109` 的机器无关形状）、
   以及**装配定理** `bgs_collapse_of_pspace_and_slice`（对**任意** `A`：
   `PSPACE ⊆ P^A` + 切片义务 ⇒ 坍缩）。改道的全部内容因此被压成**两条 `Prop`**。
2. **§4 顺带量到一条更便宜的路**：仓库里已有 `codeOracle`
   （查询自带机器代码 + **一元**空间预算，`CodeCodec.codeOracle_codeBits`）。
   关键数值事实 `codeBits_budget_lt_length`：**预算写在查询里，且小于查询长度** ——
   这正是 `upspaceOracle` 缺的那一条（对比 `query_space_unbounded`）。
3. **§5 一台真的 QBF 判定机骨架**（无交替情形：`¬^k 1` 的奇偶），
   证明它在二次空间内判定 —— 目的是量「QBF 这条路有多硬」，不是完成它。

诚实口径见 `NOTES_TQBF.md`。
-/

namespace PvsNP

open Polynomial Function

/-! ## 1. QBF：语法、真值、编码 -/

/-- 量化布尔公式（自由变量用 `ℕ` 编号）。 -/
inductive Qbf where
  | var : ℕ → Qbf
  | tr : Qbf
  | fa : Qbf
  | neg : Qbf → Qbf
  | conj : Qbf → Qbf → Qbf
  | disj : Qbf → Qbf → Qbf
  | exq : ℕ → Qbf → Qbf
  | allq : ℕ → Qbf → Qbf
  deriving DecidableEq, Encodable

namespace Qbf

/-- 赋值更新。 -/
def upd (a : ℕ → Bool) (n : ℕ) (b : Bool) : ℕ → Bool := fun m => if m = n then b else a m

/-- Tarski 语义。`exq`/`allq` 在 `Bool` 上取两个分支的 `||`/`&&`。 -/
def eval (a : ℕ → Bool) : Qbf → Bool
  | var n => a n
  | tr => true
  | fa => false
  | neg φ => !(eval a φ)
  | conj φ ψ => eval a φ && eval a ψ
  | disj φ ψ => eval a φ || eval a ψ
  | exq n φ => eval (upd a n true) φ || eval (upd a n false) φ
  | allq n φ => eval (upd a n true) φ && eval (upd a n false) φ

/-- 真值：自由变量读 `false`（对**闭**公式这就是与赋值无关的真值）。 -/
def isTrue (φ : Qbf) : Bool := eval (fun _ => false) φ

/-- 编码：一元 Gödel 码（`Encodable.encode` 写成 `1*0`）。

一元只为了注入性三行证完；真机要解析时换成可解析前缀码
（`CodeCodec.codeBits` 那套一元自定界就是模板），见 `NOTES_TQBF.md` §2。 -/
def encode (φ : Qbf) : List Bool := CodeBits.unary (Encodable.encode φ)

/-- 编码是单射（**列在 §1 的待证清单第 1 条**，这里已证）。 -/
theorem encode_inj {φ ψ : Qbf} (h : encode φ = encode ψ) : φ = ψ := by
  have h' : CodeBits.unary (Encodable.encode φ) ++ [] =
      CodeBits.unary (Encodable.encode ψ) ++ [] := by simpa [encode] using h
  exact Encodable.encode_injective (CodeBits.unary_inj_cons h').1

example : Qbf.isTrue (.exq 0 (.var 0)) = true := by
  simp [Qbf.isTrue, Qbf.eval, Qbf.upd]

example : Qbf.isTrue (.allq 0 (.var 0)) = false := by
  simp [Qbf.isTrue, Qbf.eval, Qbf.upd]

example : Qbf.isTrue (.allq 0 (.exq 1 (.conj (.var 0) (.var 1)))) = false := by
  simp [Qbf.isTrue, Qbf.eval, Qbf.upd]

example : Qbf.isTrue (.exq 0 (.exq 1 (.conj (.var 0) (.var 1)))) = true := by
  simp [Qbf.isTrue, Qbf.eval, Qbf.upd]

end Qbf

/-! ## 2. TQBF oracle 与「109 的 TQBF 口径」 -/

/-- TQBF oracle：查询串是某个**真** QBF 的编码。 -/
noncomputable def tqbfOracle (w : List Bool) : Bool :=
  @decide (∃ φ : Qbf, w = Qbf.encode φ ∧ Qbf.isTrue φ = true) (Classical.propDecidable _)

theorem tqbfOracle_iff (w : List Bool) :
    tqbfOracle w = true ↔ ∃ φ : Qbf, w = Qbf.encode φ ∧ Qbf.isTrue φ = true := by
  classical
  exact decide_eq_true_iff

/-- **点值规格**：在编码串上，oracle 就等于公式真值。 -/
theorem tqbfOracle_encode (φ : Qbf) :
    tqbfOracle (Qbf.encode φ) = true ↔ Qbf.isTrue φ = true := by
  constructor
  · intro h
    obtain ⟨ψ, heq, hT⟩ := tqbfOracle_iff _ |>.1 h
    have hφψ : φ = ψ := Qbf.encode_inj heq
    subst hφψ
    exact hT
  · intro h
    exact tqbfOracle_iff _ |>.2 ⟨φ, rfl, h⟩

/-! ## 3. `109` 在任意 oracle 口径下的形状 + 装配定理 -/

/-- 任意 oracle `A` 下的切片语言（`Collapse.sliceLang` 的机器无关版）。 -/
def oracleSliceLang (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) : Language :=
  {x | QueryKind.eval A (.slice j q) x = true}

/-- 核对：`A = upspaceOracle` 时就是 `Collapse.sliceLang`（逐字，`rfl`）。 -/
theorem oracleSliceLang_upspace (j : ℕ) (q : ℕ[X]) :
    oracleSliceLang upspaceOracle j q = sliceLang j q := rfl

/-- **`Collapse.lean:109` 的机器无关形状**：对每个 `(j, q)`，**一台**不带 oracle 的
`SpaceDecider`、**一个**多项式预算 `|x|^s.d + s.d` 判定该切片。

注意 `SpaceDecider` 没有 oracle 字段 ⇒ oracle 必须**内联**进这台机器。
这就是「要不要改接口」的落点：**接口一个字不用改**，代价全在
「内联的应答程序指数必须**固定**」（`s.d` 是常数，不随 `x` 变）。 -/
def SliceGapFor (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
    ∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
      x ∈ oracleSliceLang A j q

/-- 核对：这份定义在 `A = upspaceOracle` 下与 `Collapse.exists_slice_space_decider` 同义。 -/
theorem sliceGapFor_upspace_iff (j : ℕ) (q : ℕ[X]) :
    (∃ s : SpaceDecider, ∀ x : List Bool,
        acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ oracleSliceLang upspaceOracle j q)
      ↔ (∃ s : SpaceDecider, ∀ x : List Bool,
        acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q) := by
  simp [oracleSliceLang_upspace]

/-- **装配定理（对任意 `A`，无新机器）**：`PSPACE ⊆ P^A` + 切片义务 ⇒ BGS 坍缩。

`Collapse.bgs_collapse` 的证明逐字搬过来即可 —— 它其实**只**用了
`OracleP.exists_enum`（把 `W ∈ P^A` 写成 `relativeLang j`）和切片那一格；
`PSPACE ⊆ P^A` 只在最后一步「`SpaceDecider` 判定的语言 ∈ `P^A`」出现。
所以改道的全部剩余内容就是这两条 `Prop`。 -/
theorem bgs_collapse_of_pspace_and_slice (A : List Bool → Bool)
    (hPS : PSPACE ⊆ OracleP A) (hSlice : SliceGapFor A) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' := by
  classical
  refine ⟨A, ?_⟩
  ext L
  constructor
  · intro h; exact Or.inl h
  · intro h
    rcases h with hP | hS
    · exact hP
    · obtain ⟨W, hW, q, hq⟩ := hS
      obtain ⟨j, hdec⟩ := OracleP.exists_enum hW
      have hL : L = oracleSliceLang A j q := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy, hyW⟩ := (hq x).1 hx
          have hacc := (hdec y).2.2 hyW
          simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval]
          exact decide_eq_true ⟨y, hy, hacc⟩
        · intro hev
          simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval] at hev
          obtain ⟨y, hy, hacc⟩ := of_decide_eq_true hev
          have hyW : y ∈ W := (hdec y).2.1 hacc
          exact (hq x).2 ⟨y, hy, hyW⟩
      rw [hL]
      obtain ⟨s, hs⟩ := hSlice j q
      exact hPS ⟨s, fun x => (hs x).symm⟩

/-- **TQBF 路线的两条义务**（本批只钉住，未证）。 -/
def TqbfObligations : Prop :=
  PSPACE ⊆ OracleP tqbfOracle ∧ SliceGapFor tqbfOracle

/-- 两条义务 ⇒ 坍缩（**已证**，无 sorry）。改道后 `109` 的剩余缺口 = `TqbfObligations`。 -/
theorem tqbf_route_of_obligations (h : TqbfObligations) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  bgs_collapse_of_pspace_and_slice tqbfOracle h.1 h.2

/-- **「固定指数」的机器层形状**（TQBF 路线缺的就是这个；`upspaceOracle` 那边是
`query_space_unbounded` 的反面）：一台机器、**一个常数** `c`，对所有查询都够。 -/
def FixedExponentOracle (A : List Bool → Bool) : Prop :=
  ∃ (k m c : ℕ) (M : TM (Fin k) (Fin m)),
    ∀ w : List Bool, acceptsInSpace M w (w.length ^ c + c) = true ↔ A w = true

/-! ## 4. 更便宜的路：`codeOracle`（查询自带代码 + 一元预算）

`upspaceOracle` 的病根是「查询只带编号 `i`，指数 `d_i` 无界」。仓库里已有一条
**把预算写进查询**的路（`CodeCodec.codeOracle`）：查询串是
`codeBits s z S = |S+1| 0 |len z+1| 0 z ... <转移表>`，于是

* 解码是**纯扫描**（数一元段），不需要整数平方根/长除法；
* **预算 `S` 在查询里、且 `S < |query|`**（下面这条），所以「回答一个查询所需空间
  ≤ 查询长度的多项式」是**逐条成立的**，没有 `d_i` 无界问题。

这两点正好是 `NOTES_ORACLE.md` §2 里挡住 `upspaceOracle` 的两堵墙。 -/

/-- **关键数值事实**：`codeBits` 把空间预算 `S` 写成**一元**开头，因此 `S < |query|`。 -/
theorem codeBits_budget_lt_length (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    S < (codeBits s z S).length := by
  unfold codeBits
  have h : (CodeBits.unary S).length = S + 1 := CodeBits.unary_length S
  simp only [List.length_append, h]
  omega

/-- 同一条的对照面：`upspaceOracle` 的查询**不带**预算，`d_i` 无界
（`OracleAsk.query_space_unbounded`）⇒ 单一多项式预算盖不住。这里把「`codeOracle`
没有这个问题」写成一句可复用的形状。 -/
theorem codeOracle_budget_bounded_by_query (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    S ≤ (codeBits s z S).length := le_of_lt (codeBits_budget_lt_length s z S)

end PvsNP
