/-
S2-N16 · DAG 电路模型（共享子电路，纯 List，无依赖类型）

## 为什么另起一个模型（CARD §0）

`PvsNP/NaturalProofs.lean` 里的 `Circuit` 是**公式树**：`size (and c d) = c.size + d.size + 1`
看着是加法，但复合 `Circuit.comp` 的规模是**乘积**（N14 机检：`size_comp_le : ≤ R₂.size * R₁.size`），
所以 `T` 层叠起来是 `S^T`，指数。这不是 bug，是 formula 类 = NC¹ 的本质；而 `P ⊆ NC¹` 是公开问题，
所以拿公式规模去接「多项式时间 ⇒ 小电路」在数学上不可能。

Razborov–Rudich 用的是 **DAG**（共享子电路）：DAG 上复合是**加法**，`T` 层是 `T * S`。

`NaturalProofs.lean` 里的 `DagCircuit` 只有 `size` 没有 `eval`，`Gate` 用 `Fin g` 做依赖下标。
本文件定义**自足**的新模型：只依赖 `List`，不用依赖类型；越界引用在 `eval` 里返回 `none`
（不必先证良构性）。

## 与 CARD 的两处偏差（报告里单列）

1. `Dag.eval` 的赋值取 `ℕ → Bool`（`Dag.evalAux` 的 `x` 本来就是 `ℕ → Bool`）；面向 `Fin n` 的
   接口是 `Dag.evalFin`，`HasDagCircuitOfSize` 用它。语义完全一致
   （`evalFin D x = D.eval (extend x)`，越界变量读 `false`），但纯 `ℕ → Bool` 让 §2/§3 干净得多。
2. `GKind` 里没有 `var` 门，所以 `Dag.var i` 用单门 `and (var i) (var i)`（`x i && x i = x i`）表示变量，
   规模仍是 1。恒等式，不是放宽。

## 公理

零 `sorry` / `admit` / 新 `axiom`；结尾 `#print axioms` 审计。
-/
import Mathlib.Tactic

namespace PvsNP.DagModel

/-! ## §0 布尔函数（本地别名，与 `PvsNP.Natural.BoolFn` 同形） -/

/-- `n` 位布尔函数。 -/
abbrev BoolFn (n : ℕ) := (Fin n → Bool) → Bool

/-- `(some a).bind f = f a`（`Option.bind` 定义即如此，这里显式化方便 `rw`）。 -/
theorem opt_some_bind {α β : Type} (a : α) (f : α → Option β) :
    (some a).bind f = f a := rfl

/-! ## §1 语法：源、门种类、门、DAG -/

/-- 一个门的输入来源：第 `i` 个**输入变量**，或前面第 `j` 个门的输出（0 起、从头数）。
越界 = 非法 DAG，`eval` 返回 `none`。 -/
inductive Src where
  | var (i : ℕ)
  | gate (j : ℕ)
  deriving DecidableEq, Repr

namespace Src

/-- 把「前面第 `j` 个门」整体后移 `k` 位（变量不动）。用于把一段门表接在另一段后面。 -/
def shift (k : ℕ) : Src → Src
  | var i => var i
  | gate j => gate (j + k)

/-- 复合用：`var i ↦ gate (f i)`（`D₂` 的第 `i` 个输入取 `D₁` 的第 `f i` 个门），
`gate j ↦ gate (j + k)`（`D₂` 内部引用后移 `k`）。 -/
def compose (f : ℕ → ℕ) (k : ℕ) : Src → Src
  | var i => gate (f i)
  | gate j => gate (j + k)

end Src

/-- 门的种类。 -/
inductive GKind where
  | const (b : Bool)
  | not
  | and
  | or
  deriving DecidableEq, Repr

/-- 一个门。`l`/`r` 是下标形式；`const` 忽略两者，`not` 只用 `l`。 -/
structure DGate where
  kind : GKind
  l : Src
  r : Src
  deriving DecidableEq, Repr

namespace DGate

/-- 整门后移（变量不动）。 -/
def shift (k : ℕ) (g : DGate) : DGate :=
  { g with l := g.l.shift k, r := g.r.shift k }

/-- 整门按 `f` 重定向变量、内部引用后移 `k`。 -/
def compose (f : ℕ → ℕ) (k : ℕ) (g : DGate) : DGate :=
  { g with l := g.l.compose f k, r := g.r.compose f k }

end DGate

/-- DAG = 门表；输出 = 最后一个门的输出。 -/
structure Dag where
  gates : List DGate

/-! ## §2 求值 -/

/-- 单源求值。`acc` 是**已算出的门输出**，按门表顺序从头排列：
`gate j` 取 `acc[j]`，越界 → `none`。 -/
def srcEval (x : ℕ → Bool) (acc : List Bool) : Src → Option Bool
  | .var i => some (x i)
  | .gate j => acc[j]?

/-- 单门求值；任一输入越界 → `none`。 -/
def gateEval (x : ℕ → Bool) (acc : List Bool) (g : DGate) : Option Bool :=
  match g.kind with
  | .const b => some b
  | .not => (srcEval x acc g.l).map Bool.not
  | .and =>
      match srcEval x acc g.l, srcEval x acc g.r with
      | some a, some b => some (a && b)
      | _, _ => none
  | .or =>
      match srcEval x acc g.l, srcEval x acc g.r with
      | some a, some b => some (a || b)
      | _, _ => none

/-- 依次算完门表，返回**全部**门输出（从头到尾）。任一越界 → `none`。 -/
def evalList (x : ℕ → Bool) : List Bool → List DGate → Option (List Bool)
  | acc, [] => some acc
  | acc, g :: gs => (gateEval x acc g).bind fun v => evalList x (acc ++ [v]) gs

/-! ### §2.1 求值用的 List 小引理 -/

theorem evalList_length (x : ℕ → Bool) (gs : List DGate) :
    ∀ (acc acc' : List Bool), evalList x acc gs = some acc' →
      acc'.length = acc.length + gs.length := by
  induction gs with
  | nil =>
      intro acc acc' h
      simp only [evalList, Option.some.injEq] at h
      rw [h]
      simp
  | cons g gs ih =>
      intro acc acc' h
      simp only [evalList] at h
      cases hg : gateEval x acc g with
      | none => simp [hg] at h
      | some v =>
          rw [hg, opt_some_bind] at h
          rw [ih (acc ++ [v]) acc' h]
          simp [List.length_append]
          omega

/-- 门表拼接：先算 `gs₁`，再把结果喂给 `gs₂`。 -/
theorem evalList_append (x : ℕ → Bool) (gs₁ gs₂ : List DGate) :
    ∀ acc, evalList x acc (gs₁ ++ gs₂) =
      (evalList x acc gs₁).bind (fun acc' => evalList x acc' gs₂) := by
  induction gs₁ with
  | nil => intro acc; rfl
  | cons g gs ih =>
      intro acc
      simp only [List.cons_append, evalList, ih]
      rw [Option.bind_assoc]

theorem evalList_single (x : ℕ → Bool) (acc : List Bool) (g : DGate) (v : Bool)
    (h : gateEval x acc g = some v) : evalList x acc [g] = some (acc ++ [v]) := by
  simp only [evalList]
  rw [h, opt_some_bind]

theorem getLast?_concat_singleton (l : List Bool) (v : Bool) :
    List.getLast? (l ++ [v]) = some v := by
  rw [List.getLast?_append]
  rfl

theorem getLast?_append_of_getLast? {l₁ l₂ : List Bool} {b : Bool}
    (h : l₂.getLast? = some b) : (l₁ ++ l₂).getLast? = some b := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  rw [List.getLast?_append, getLast?_concat_singleton]
  rfl

/-- `l₁[i]? = some b` ⇒ 接上 `l₂` 后仍取到 `b`。 -/
theorem getElem?_append_left_of_some {l₁ l₂ : List Bool} {i : ℕ} {b : Bool}
    (h : l₁[i]? = some b) : (l₁ ++ l₂)[i]? = some b := by
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left hlt, h]

/-- `l.getLast? = some a` ⇒ 末尾下标取到 `a`。 -/
theorem getElem?_last {l : List Bool} {a : Bool} (h : l.getLast? = some a) :
    l[l.length - 1]? = some a := by
  rw [← List.getLast?_eq_getElem?]
  exact h

theorem length_pos_of_getLast? {l : List Bool} {a : Bool} (h : l.getLast? = some a) :
    0 < l.length := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

/-! ### §2.2 后移 / 复合下单门求值不变 -/

theorem srcEval_shift (x : ℕ → Bool) (pre mid : List Bool) (s : Src) :
    srcEval x (pre ++ mid) (s.shift pre.length) = srcEval x mid s := by
  cases s with
  | var i => rfl
  | gate j =>
      simp only [Src.shift, srcEval]
      rw [List.getElem?_append_right (by omega)]
      rw [Nat.add_sub_cancel]

theorem gateEval_shift (x : ℕ → Bool) (pre mid : List Bool) (g : DGate) :
    gateEval x (pre ++ mid) (g.shift pre.length) = gateEval x mid g := by
  obtain ⟨k, l, r⟩ := g
  cases k <;> simp [gateEval, DGate.shift, srcEval_shift]

theorem srcEval_compose (x xs : ℕ → Bool) (f : ℕ → ℕ) (pre mid : List Bool)
    (hf : ∀ i, pre[f i]? = some (xs i)) (s : Src) :
    srcEval x (pre ++ mid) (s.compose f pre.length) = srcEval xs mid s := by
  cases s with
  | var i =>
      simp only [Src.compose, srcEval]
      rw [getElem?_append_left_of_some (hf i)]
  | gate j =>
      simp only [Src.compose, srcEval]
      rw [List.getElem?_append_right (by omega)]
      rw [Nat.add_sub_cancel]

theorem gateEval_compose (x xs : ℕ → Bool) (f : ℕ → ℕ) (pre mid : List Bool)
    (hf : ∀ i, pre[f i]? = some (xs i)) (g : DGate) :
    gateEval x (pre ++ mid) (g.compose f pre.length) = gateEval xs mid g := by
  obtain ⟨k, l, r⟩ := g
  cases k <;> simp [gateEval, DGate.compose, srcEval_compose, hf]

/-- 一段门表整段后移：语义不变，只是把已有输出接在前面。 -/
theorem evalList_shift (x : ℕ → Bool) (gs : List DGate) (pre : List Bool) :
    ∀ (mid acc : List Bool), evalList x mid gs = some acc →
      evalList x (pre ++ mid) (gs.map (DGate.shift pre.length)) = some (pre ++ acc) := by
  induction gs with
  | nil =>
      intro mid acc h
      simp only [List.map_nil, evalList, Option.some.injEq] at h ⊢
      rw [h]
  | cons g gs ih =>
      intro mid acc h
      simp only [List.map_cons, evalList] at h ⊢
      rw [gateEval_shift]
      cases hg : gateEval x mid g with
      | none => simp [hg] at h
      | some v =>
          simp only [hg, opt_some_bind] at h ⊢
          have := ih (mid ++ [v]) acc h
          simpa [List.append_assoc] using this

/-- 一段门表整段复合：`pre` 充当 `xs` 的 lookup 表。 -/
theorem evalList_compose (x xs : ℕ → Bool) (f : ℕ → ℕ) (gs : List DGate) (pre : List Bool)
    (hf : ∀ i, pre[f i]? = some (xs i)) :
    ∀ (mid acc : List Bool), evalList xs mid gs = some acc →
      evalList x (pre ++ mid) (gs.map (DGate.compose f pre.length)) = some (pre ++ acc) := by
  induction gs with
  | nil =>
      intro mid acc h
      simp only [List.map_nil, evalList, Option.some.injEq] at h ⊢
      rw [h]
  | cons g gs ih =>
      intro mid acc h
      simp only [List.map_cons, evalList] at h ⊢
      rw [gateEval_compose x xs f pre mid hf]
      cases hg : gateEval xs mid g with
      | none => simp [hg] at h
      | some v =>
          simp only [hg, opt_some_bind] at h ⊢
          have := ih (mid ++ [v]) acc h
          simpa [List.append_assoc] using this

/-! ## §3 DAG 接口：规模、求值、基本砖 -/

namespace Dag

/-- 规模 = 门数。 -/
def size (D : Dag) : ℕ := D.gates.length

/-- 求值（赋值为 `ℕ → Bool`；越界 → `none`）。 -/
def evalAux (x : ℕ → Bool) (acc : List Bool) (gs : List DGate) : Option Bool :=
  (evalList x acc gs).bind List.getLast?

/-- DAG 求值：输出 = 最后一个门的输出。 -/
def eval (D : Dag) (x : ℕ → Bool) : Option Bool := evalAux x [] D.gates

/-- 把 `n` 位赋值延拓成 `ℕ → Bool`（越界读 `false`）。 -/
def extend {n : ℕ} (x : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then x ⟨i, h⟩ else false

/-- 面向 `Fin n` 的求值接口。 -/
def evalFin {n : ℕ} (D : Dag) (x : Fin n → Bool) : Option Bool := D.eval (extend x)

/-- 末尾追加一个门。 -/
def push (D : Dag) (g : DGate) : Dag := ⟨D.gates ++ [g]⟩

/-- 单门变量：`and (var i) (var i)`（= `x i`），规模 1。 -/
def var (i : ℕ) : Dag := ⟨[{ kind := .and, l := .var i, r := .var i }]⟩

/-- 单门常量。 -/
def const (b : Bool) : Dag := ⟨[{ kind := .const b, l := .var 0, r := .var 0 }]⟩

/-- 末尾追加 `not` 门（引用 `D` 的最后一个门）。 -/
def not (D : Dag) : Dag := D.push { kind := .not, l := .gate (D.size - 1), r := .var 0 }

/-- `D₁` 后接（后移过的）`D₂`，再追加 `and` 门。 -/
def and (D₁ D₂ : Dag) : Dag :=
  (⟨D₁.gates ++ D₂.gates.map (DGate.shift D₁.size)⟩ : Dag).push
    { kind := .and, l := .gate (D₁.size - 1), r := .gate (D₁.size + D₂.size - 1) }

/-- 同 `and`，换成 `or`。 -/
def or (D₁ D₂ : Dag) : Dag :=
  (⟨D₁.gates ++ D₂.gates.map (DGate.shift D₁.size)⟩ : Dag).push
    { kind := .or, l := .gate (D₁.size - 1), r := .gate (D₁.size + D₂.size - 1) }

/-- **复合**：`D₂` 的门接在 `D₁` 后面；`D₂` 的 `var i` 重定向到 `D₁` 的第 `f i` 个门。 -/
def compose (D₁ : Dag) (f : ℕ → ℕ) (D₂ : Dag) : Dag :=
  ⟨D₁.gates ++ D₂.gates.map (DGate.compose f D₁.size)⟩

/-! ### §3.1 规模 -/

theorem size_push (D : Dag) (g : DGate) : (D.push g).size = D.size + 1 := by
  simp [push, size]

theorem size_var (i : ℕ) : (var i).size = 1 := rfl

theorem size_const (b : Bool) : (const b).size = 1 := rfl

theorem size_not (D : Dag) : (D.not).size = D.size + 1 := by
  rw [not, size_push]

/-- **加法**：`and` 的规模恰好是两边之和 + 1（对比公式复合的乘积）。 -/
theorem size_and (D₁ D₂ : Dag) : (and D₁ D₂).size = D₁.size + D₂.size + 1 := by
  simp [and, push, size, Nat.add_assoc]

theorem size_or (D₁ D₂ : Dag) : (or D₁ D₂).size = D₁.size + D₂.size + 1 := by
  simp [or, push, size, Nat.add_assoc]

/-- 卡面要求的弱形式。 -/
theorem size_and_le (D₁ D₂ : Dag) : (and D₁ D₂).size ≤ D₁.size + D₂.size + 1 :=
  le_of_eq (size_and D₁ D₂)

theorem size_or_le (D₁ D₂ : Dag) : (or D₁ D₂).size ≤ D₁.size + D₂.size + 1 :=
  le_of_eq (size_or D₁ D₂)

/-- **本卡的核心**：复合规模 = 两边规模之和（**加法**，精确等式）。 -/
theorem size_compose (D₁ : Dag) (f : ℕ → ℕ) (D₂ : Dag) :
    (compose D₁ f D₂).size = D₁.size + D₂.size := by
  simp [compose, size, List.length_map]

/-! ### §3.2 求值 -/

/-- 从 `D.eval x = some a` 取出整串门输出。 -/
theorem eval_iff (D : Dag) (x : ℕ → Bool) (a : Bool) :
    D.eval x = some a ↔
      ∃ vs : List Bool, evalList x [] D.gates = some vs ∧ vs.getLast? = some a := by
  unfold eval evalAux
  exact Option.bind_eq_some_iff

theorem evalList_length' (D : Dag) (x : ℕ → Bool) (vs : List Bool)
    (h : evalList x [] D.gates = some vs) : vs.length = D.size := by
  have := evalList_length x D.gates [] vs h
  simpa [size, Nat.add_comm] using this

theorem eval_pos (D : Dag) (x : ℕ → Bool) {a : Bool} (h : D.eval x = some a) :
    0 < D.size := by
  obtain ⟨vs, hV, hlast⟩ := (eval_iff D x a).mp h
  rw [← evalList_length' D x vs hV]
  exact length_pos_of_getLast? hlast

/-- 追加一个门：只要新门在「已有全部输出」上求得 `v`，整体输出就是 `v`。 -/
theorem eval_push (D : Dag) (g : DGate) (x : ℕ → Bool) (vs : List Bool) (v : Bool)
    (hV : evalList x [] D.gates = some vs) (hg : gateEval x vs g = some v) :
    (D.push g).eval x = some v := by
  unfold push eval evalAux
  rw [evalList_append, hV, opt_some_bind]
  rw [evalList_single x vs g v hg, opt_some_bind]
  exact getLast?_concat_singleton vs v

theorem eval_var (i : ℕ) (x : ℕ → Bool) : (var i).eval x = some (x i) := by
  have := eval_push ⟨[]⟩ { kind := .and, l := .var i, r := .var i } x [] (x i && x i)
    rfl (by simp [gateEval, srcEval, Bool.and_self])
  simpa [var, push, Bool.and_self] using this

theorem eval_const (b : Bool) (x : ℕ → Bool) : (const b).eval x = some b := by
  have := eval_push ⟨[]⟩ { kind := .const b, l := .var 0, r := .var 0 } x [] b
    rfl (by simp [gateEval])
  simpa [const, push] using this

theorem eval_not (D : Dag) (x : ℕ → Bool) {a : Bool} (hD : D.eval x = some a) :
    (D.not).eval x = some (!a) := by
  obtain ⟨vs, hV, hlast⟩ := (eval_iff D x a).mp hD
  have hlen : vs.length = D.size := evalList_length' D x vs hV
  have hlook : vs[D.size - 1]? = some a := by
    rw [← hlen]
    exact getElem?_last hlast
  refine eval_push D { kind := .not, l := .gate (D.size - 1), r := .var 0 } x vs (!a) hV ?_
  simp [gateEval, srcEval, hlook]

/-- `and`/`or` 的两条 look-up 准备（两边都有非空门表，最后门分别取到 `a`/`b`）。 -/
theorem binary_lookups (D₁ D₂ : Dag) (x : ℕ → Bool) {a b : Bool}
    (h₁ : D₁.eval x = some a) (h₂ : D₂.eval x = some b) :
    ∃ v₁s v₂s : List Bool,
      evalList x [] D₁.gates = some v₁s ∧ evalList x [] D₂.gates = some v₂s ∧
      (v₁s ++ v₂s)[D₁.size - 1]? = some a ∧
      (v₁s ++ v₂s)[D₁.size + D₂.size - 1]? = some b := by
  obtain ⟨v₁s, hV₁, hlast₁⟩ := (eval_iff D₁ x a).mp h₁
  obtain ⟨v₂s, hV₂, hlast₂⟩ := (eval_iff D₂ x b).mp h₂
  have hlen₁ : v₁s.length = D₁.size := evalList_length' D₁ x v₁s hV₁
  have hlen₂ : v₂s.length = D₂.size := evalList_length' D₂ x v₂s hV₂
  have hpos₁ : 0 < D₁.size := by rw [← hlen₁]; exact length_pos_of_getLast? hlast₁
  have hpos₂ : 0 < D₂.size := by rw [← hlen₂]; exact length_pos_of_getLast? hlast₂
  refine ⟨v₁s, v₂s, hV₁, hV₂, ?_, ?_⟩
  · rw [List.getElem?_append_left (by omega), ← hlen₁]
    exact getElem?_last hlast₁
  · rw [List.getElem?_append_right (by omega)]
    have hidx : D₁.size + D₂.size - 1 - v₁s.length = D₂.size - 1 := by omega
    rw [hidx, ← hlen₂]
    exact getElem?_last hlast₂

/-- `and` 的组合门表求值。 -/
theorem evalList_andGate (D₁ D₂ : Dag) (x : ℕ → Bool) {a b : Bool}
    (h₁ : D₁.eval x = some a) (h₂ : D₂.eval x = some b) :
    ∃ v₁s v₂s : List Bool,
      evalList x [] (D₁.gates ++ D₂.gates.map (DGate.shift D₁.size)) = some (v₁s ++ v₂s) ∧
      gateEval x (v₁s ++ v₂s)
        { kind := .and, l := .gate (D₁.size - 1), r := .gate (D₁.size + D₂.size - 1) }
        = some (a && b) ∧
      gateEval x (v₁s ++ v₂s)
        { kind := .or, l := .gate (D₁.size - 1), r := .gate (D₁.size + D₂.size - 1) }
        = some (a || b) := by
  obtain ⟨v₁s, v₂s, hV₁, hV₂, hA, hB⟩ := binary_lookups D₁ D₂ x h₁ h₂
  have hlen₁ : v₁s.length = D₁.size := evalList_length' D₁ x v₁s hV₁
  have hVand : evalList x []
      (D₁.gates ++ D₂.gates.map (DGate.shift D₁.size)) = some (v₁s ++ v₂s) := by
    rw [evalList_append, hV₁, opt_some_bind, ← hlen₁]
    simpa using evalList_shift x D₂.gates v₁s [] v₂s hV₂
  refine ⟨v₁s, v₂s, hVand, ?_, ?_⟩
  · simp [gateEval, srcEval, hA, hB]
  · simp [gateEval, srcEval, hA, hB]

theorem eval_and (D₁ D₂ : Dag) (x : ℕ → Bool) {a b : Bool}
    (h₁ : D₁.eval x = some a) (h₂ : D₂.eval x = some b) :
    (and D₁ D₂).eval x = some (a && b) := by
  obtain ⟨v₁s, v₂s, hVand, hAnd, -⟩ := evalList_andGate D₁ D₂ x h₁ h₂
  exact eval_push ⟨D₁.gates ++ D₂.gates.map (DGate.shift D₁.size)⟩
    { kind := .and, l := .gate (D₁.size - 1), r := .gate (D₁.size + D₂.size - 1) }
    x (v₁s ++ v₂s) (a && b) hVand hAnd

theorem eval_or (D₁ D₂ : Dag) (x : ℕ → Bool) {a b : Bool}
    (h₁ : D₁.eval x = some a) (h₂ : D₂.eval x = some b) :
    (or D₁ D₂).eval x = some (a || b) := by
  obtain ⟨v₁s, v₂s, hVand, -, hOr⟩ := evalList_andGate D₁ D₂ x h₁ h₂
  exact eval_push ⟨D₁.gates ++ D₂.gates.map (DGate.shift D₁.size)⟩
    { kind := .or, l := .gate (D₁.size - 1), r := .gate (D₁.size + D₂.size - 1) }
    x (v₁s ++ v₂s) (a || b) hVand hOr

/-! ### §3.3 复合的语义 -/

/-- 复合求值：`D₁` 算出 `v₁s`，`f` 把 `D₂` 的输入 `i` 指到 `v₁s[f i]`，则整体输出 = `D₂` 的输出。 -/
theorem eval_compose (D₁ D₂ : Dag) (f : ℕ → ℕ) (x xs : ℕ → Bool) (v₁s : List Bool)
    (hV : evalList x [] D₁.gates = some v₁s)
    (hf : ∀ i, v₁s[f i]? = some (xs i)) {b : Bool} (h₂ : D₂.eval xs = some b) :
    (compose D₁ f D₂).eval x = some b := by
  obtain ⟨v₂s, hV₂, hlast₂⟩ := (eval_iff D₂ xs b).mp h₂
  have hlen₁ : v₁s.length = D₁.size := evalList_length' D₁ x v₁s hV
  have hcomp : evalList x v₁s (D₂.gates.map (DGate.compose f v₁s.length)) =
      some (v₁s ++ v₂s) := by
    simpa using evalList_compose x xs f D₂.gates v₁s hf [] v₂s hV₂
  unfold compose eval evalAux
  rw [evalList_append, hV, opt_some_bind, ← hlen₁, hcomp, opt_some_bind]
  exact getLast?_append_of_getLast? hlast₂

end Dag

/-! ## §4 DAG 口径的「有小电路」 -/

/-- **DAG 口径的「有小电路」**：对所有 `n` 位输入都必须求值成功并等于 `f`。 -/
def HasDagCircuitOfSize {n : ℕ} (f : BoolFn n) (s : ℕ) : Prop :=
  ∃ D : Dag, D.size ≤ s ∧ ∀ x : Fin n → Bool, D.evalFin x = some (f x)

theorem hasDagCircuitOfSize_mono {n : ℕ} {f : BoolFn n} {s s' : ℕ}
    (h : s ≤ s') (H : HasDagCircuitOfSize f s) : HasDagCircuitOfSize f s' := by
  obtain ⟨D, hD, hf⟩ := H
  exact ⟨D, le_trans hD h, hf⟩

/-- 变量（投影）函数有小 DAG：规模 1。 -/
theorem eval_var_extend {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (Dag.var i.val).eval (Dag.extend x) = some (x i) := by
  rw [Dag.eval_var]
  congr 1
  simp [Dag.extend, i.isLt]

theorem hasDag_var {n : ℕ} (i : Fin n) : HasDagCircuitOfSize (fun x => x i) 1 :=
  ⟨Dag.var i.val, by simp [Dag.size_var], fun x => eval_var_extend i x⟩

theorem eval_const_extend {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    (Dag.const b).eval (Dag.extend x) = some b :=
  Dag.eval_const b (Dag.extend x)

theorem hasDag_const {n : ℕ} (b : Bool) : HasDagCircuitOfSize (n := n) (fun _ => b) 1 :=
  ⟨Dag.const b, by simp [Dag.size_const], fun x => eval_const_extend b x⟩

/-- **加法的实证**：两个有界电路 `and` 起来的规模是 `s + t + 1`（不是 `s * t`）。 -/
theorem hasDag_and {n : ℕ} {f g : BoolFn n} {s t : ℕ}
    (hf : HasDagCircuitOfSize f s) (hg : HasDagCircuitOfSize g t) :
    HasDagCircuitOfSize (fun x => f x && g x) (s + t + 1) := by
  obtain ⟨D₁, h₁, hf'⟩ := hf
  obtain ⟨D₂, h₂, hg'⟩ := hg
  refine ⟨Dag.and D₁ D₂, ?_, ?_⟩
  · have := Dag.size_and D₁ D₂
    omega
  · intro x
    show (Dag.and D₁ D₂).eval (Dag.extend x) = some (f x && g x)
    rw [Dag.eval_and D₁ D₂ (Dag.extend x) (hf' x) (hg' x)]

theorem hasDag_or {n : ℕ} {f g : BoolFn n} {s t : ℕ}
    (hf : HasDagCircuitOfSize f s) (hg : HasDagCircuitOfSize g t) :
    HasDagCircuitOfSize (fun x => f x || g x) (s + t + 1) := by
  obtain ⟨D₁, h₁, hf'⟩ := hf
  obtain ⟨D₂, h₂, hg'⟩ := hg
  refine ⟨Dag.or D₁ D₂, ?_, ?_⟩
  · have := Dag.size_or D₁ D₂
    omega
  · intro x
    show (Dag.or D₁ D₂).eval (Dag.extend x) = some (f x || g x)
    rw [Dag.eval_or D₁ D₂ (Dag.extend x) (hf' x) (hg' x)]

theorem hasDag_not {n : ℕ} {f : BoolFn n} {s : ℕ}
    (hf : HasDagCircuitOfSize f s) : HasDagCircuitOfSize (fun x => !f x) (s + 1) := by
  obtain ⟨D, hD, hf'⟩ := hf
  refine ⟨Dag.not D, ?_, ?_⟩
  · have := Dag.size_not D
    omega
  · intro x
    show (Dag.not D).eval (Dag.extend x) = some (!f x)
    rw [Dag.eval_not D (Dag.extend x) (hf' x)]

/-! ## §5 公理审计 -/

#print axioms PvsNP.DagModel.Dag.size_compose
#print axioms PvsNP.DagModel.Dag.size_and
#print axioms PvsNP.DagModel.evalList_shift
#print axioms PvsNP.DagModel.evalList_compose
#print axioms PvsNP.DagModel.Dag.eval_and
#print axioms PvsNP.DagModel.Dag.eval_or
#print axioms PvsNP.DagModel.Dag.eval_not
#print axioms PvsNP.DagModel.Dag.eval_compose
#print axioms PvsNP.DagModel.hasDag_and
#print axioms PvsNP.DagModel.hasDag_var

end PvsNP.DagModel
