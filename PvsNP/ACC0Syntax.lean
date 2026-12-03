/-
  PvsNP/ACC0Syntax.lean  —  E8: ACC⁰ 的**语法**落地

  ## 这个文件是什么

  E7（`RouteWilliams3.lean`，本仓库中实际可见的先行版本是 `RouteWilliams.lean`）
  把 Williams 三步写成了条件式，但其中 `CircuitClass` 只是**语义占位**：
  `InClass : (Nat → Bool) → Nat → Prop` 直接谈真值表，没有「电路长什么样」。
  E7 自己在缺口清单第 9 条承认：「ACC⁰ 的语法没有定义」。

  本文件补的就是这一层，给出**可判定的、具体的**语法对象：

  1. `Gate`    ：AND / OR / NOT / 输入 / 常量 / MOD_m 六种门；
  2. `Node`    ：门 + 所在电平（level），一个 `Circuit` 是**按拓扑序排列的节点表**，
                 每条引用只能指向表中更靠前的节点（`WellFormed` 的第三 conjunct），
                 且被引用节点的电平严格更小 —— 这就是「分层 DAG」；
  3. `Circuit.depth` / `Circuit.fanin` / `Circuit.size` 都是显式字段或定义；
  4. `ACC0 d m : Class`：深度 ≤ d、规模 ≤ `(n+3)^c`、MOD 门模数固定为 m 的语法类；
  5. 结构引理（全部真证，零 sorry）：
     - `ACC0` 对深度单调；子电路（前缀）深度/规模不超过原电路；
     - `ACC0 d m` 对 AND / OR 封闭，深度只 +1（即 +O(1)）；NOT 封闭**未实现**（见 §11）；
     - `ACC0 0 m` 恰好等于「恒假语言」；
     - 真算术：`n * f ≤ (f + 1) ^ n`，以及窄电路的规模界
       `size ≤ (fanin+1)^depth`（带窄性前提，见 §10 的诚实说明）。
  6. `acc0_subset_circuitClass`：把新语法接回 `RouteWilliams.lean` 的 `CircuitClass`
     / `SubsetC`（**不是** `Language → Prop` 形状 —— 见 §7 的形状说明）。

  ## 这个文件不是什么

  * **没有**证明 NEXP ⊄ ACC⁰，**没有**证明 P ≠ NP，也没有证明 ACC⁰ 的 SAT 算法存在。
    这里全部是**语法与组合引理**：定义 + 可机械检验的结构性质。
  * `ACC0 d m` 是「深度 ≤ d 的切片」，完整的 ACC⁰ 是 `⋃ d, ACC0 d m`；
    本文件没有把并集写成 `Class`（用不上，且会让单调性引理变复杂）。
  * 规模界用的是 `(n+3)^c`（多项式；底数取 3 是为了让 n = 0 时也有 ≥ 1 的余量），
    不是精确的多项式度数账本。
  * 语义是**总函数**：越界引用一律读 `false`（`List.getD` 的默认值），
    所以 `WellFormed` 是「语法合法性」而不是「求值必须先检查」。
-/

import PvsNP.RouteWilliams

namespace PvsNP.ACC0Syntax

/-! ## §1 门（Gate）

六种门。引用一律是**自然数下标**，语义上指向「当前节点之前已经算出的值表」。
`inp i` 指向输入串的第 i 位；`const b` 是常量。 -/

inductive Gate where
  /-- 读输入的第 i 位 -/
  | inp (i : Nat)
  /-- 常量门 -/
  | const (b : Bool)
  /-- 二元 AND：两个操作数是先前节点的下标 -/
  | and (a b : Nat)
  /-- 二元 OR -/
  | or (a b : Nat)
  /-- 一元 NOT -/
  | not (a : Nat)
  /-- MOD_m 门：当且仅当 args 中取值为 true 的个数 ≡ 0 (mod k) 时输出 true。
      （`k = 0` 时 `% 0 = 0`，恒真；ACC⁰ 里只用 k = m ≥ 2，见 `UsesModOnly`。） -/
  | mod (k : Nat) (args : List Nat)

namespace Gate

/-- 门引用的下标表。 -/
def refs : Gate → List Nat
  | inp _ => []
  | const _ => []
  | and a b => [a, b]
  | or a b => [a, b]
  | not a => [a]
  | mod _ args => args

/-- 门的扇入（操作数个数）。 -/
def arity : Gate → Nat
  | inp _ => 0
  | const _ => 0
  | and _ _ => 2
  | or _ _ => 2
  | not _ => 1
  | mod _ args => args.length

/-- 总语义：`x` 是输入串，`vals` 是此前所有节点的值（下标即节点编号）。
    越界引用读 `false`。 -/
def eval (x vals : List Bool) : Gate → Bool
  | inp i => x.getD i false
  | const b => b
  | and a b => vals.getD a false && vals.getD b false
  | or a b => vals.getD a false || vals.getD b false
  | not a => !vals.getD a false
  | mod k args =>
      decide ((args.map (fun i => if vals.getD i false then 1 else 0)).foldr (· + ·) 0 % k = 0)

/-- 把「引用下标」整体平移 `off`。`inp`/`const` 不动（它们不吃 `vals`）。 -/
def shift (off : Nat) : Gate → Gate
  | inp i => inp i
  | const b => const b
  | and a b => and (a + off) (b + off)
  | or a b => or (a + off) (b + off)
  | not a => not (a + off)
  | mod k args => mod k (args.map (fun i => i + off))

/-- 「这个门只允许模数为 m 的 MOD 门」。 -/
def AllModEq (m : Nat) : Gate → Prop
  | mod k _ => k = m
  | _ => True

@[simp] theorem refs_shift (off : Nat) (g : Gate) :
    (g.shift off).refs = g.refs.map (fun i => i + off) := by
  cases g <;> simp [shift, refs]

@[simp] theorem arity_shift (off : Nat) (g : Gate) : (g.shift off).arity = g.arity := by
  cases g <;> simp [shift, arity]

@[simp] theorem allModEq_shift (m off : Nat) (g : Gate) :
    (g.shift off).AllModEq m = g.AllModEq m := by
  cases g <;> simp [shift, AllModEq]

end Gate

/-! ## §2 分层 DAG：节点、电路、求值 -/

/-- 一个节点 = 一个门 + 它所在的电平（层号）。 -/
structure Node where
  gate : Gate
  level : Nat

namespace Node

/-- 节点整体平移（电平不变，门内引用平移）。 -/
def shift (off : Nat) (n : Node) : Node := ⟨n.gate.shift off, n.level⟩

@[simp] theorem shift_gate (off : Nat) (n : Node) : (n.shift off).gate = n.gate.shift off := rfl
@[simp] theorem shift_level (off : Nat) (n : Node) : (n.shift off).level = n.level := rfl

end Node

/-- 分层 DAG 电路。

* `nodes` 按**拓扑序**排列：第 j 个节点的引用必须 < j；
* `level` 必须严格小于所引用节点的 level（`WellFormed` 第 3 条）；
* `depth` 是显式声明的深度，`WellFormed` 保证所有节点 level < depth；
* `fanin` 是显式声明的最大扇入。 -/
structure Circuit where
  nodes : List Node
  fanin : Nat
  depth : Nat

namespace Circuit

/-- 规模 = 节点数。 -/
def size (C : Circuit) : Nat := C.nodes.length

/-- 语法合法性：

1. 每个门的扇入不超过 `fanin`；
2. 每个节点的电平严格小于 `depth`；
3. 每条引用指向更靠前的节点，且那个节点的电平严格更小。

第 3 条同时给出「DAG（无环）」与「分层」两个性质。 -/
def WellFormed (C : Circuit) : Prop :=
  (∀ n ∈ C.nodes, n.gate.arity ≤ C.fanin) ∧
  (∀ n ∈ C.nodes, n.level < C.depth) ∧
  (∀ (j : Nat) (n : Node), C.nodes[j]? = some n →
    ∀ i ∈ n.gate.refs,
      i < j ∧ ∃ m, C.nodes[i]? = some m ∧ m.level < n.level)

/-- 只使用模数为 `m` 的 MOD 门。 -/
def UsesModOnly (C : Circuit) (m : Nat) : Prop :=
  ∀ n ∈ C.nodes, n.gate.AllModEq m

/-- 求值的一步：把当前节点的值追加到值表末尾。 -/
def step (x : List Bool) (vals : List Bool) (n : Node) : List Bool :=
  vals ++ [n.gate.eval x vals]

/-- 按拓扑序折出整张值表。 -/
def vals (C : Circuit) (x : List Bool) : List Bool :=
  C.nodes.foldl (step x) []

/-- 电路输出 = 最后一个节点的值（空电路输出 `false`，即恒 0）。 -/
def eval (C : Circuit) (x : List Bool) : Bool :=
  (C.vals x).getD ((C.vals x).length - 1) false

/-- 取前 k 个节点得到的子电路（深度字段原样保留，是安全的上界）。 -/
def take (C : Circuit) (k : Nat) : Circuit :=
  { C with nodes := C.nodes.take k }

@[simp] theorem size_take (C : Circuit) (k : Nat) : (C.take k).size ≤ C.size := by
  simp only [size, take, List.length_take]
  omega

@[simp] theorem depth_take (C : Circuit) (k : Nat) : (C.take k).depth ≤ C.depth :=
  Nat.le_refl _

/-- 空电路求值为 `false`。 -/
@[simp] theorem eval_nil (x : List Bool) :
    (⟨[], 0, 0⟩ : Circuit).eval x = false := by
  simp [eval, vals]

end Circuit

/-! ## §3 值表的两个基本引理

组合封闭性的全部技术内容就在这里：值表是 `foldl` 追加出来的，
所以「拼接 + 平移」必须与「先算左半、再算右半」对得上。 -/

theorem getD_append_len (vs ws : List Bool) (i : Nat) :
    (vs ++ ws).getD (vs.length + i) false = ws.getD i false := by
  induction vs with
  | nil => simp
  | cons a as ih =>
      simp only [List.length_cons, List.cons_append, Nat.succ_add]
      rw [List.getD_cons_succ]
      exact ih

theorem getD_append_left (vs ws : List Bool) (i : Nat) (h : i < vs.length) :
    (vs ++ ws).getD i false = vs.getD i false := by
  induction vs generalizing i with
  | nil => simp at h
  | cons a as ih =>
      cases i with
      | zero => rfl
      | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
          simp only [List.cons_append, List.getD_cons_succ]
          exact ih k h

/-- 平移后的门在 `vs ++ ws` 上求值，等于原门在 `ws` 上求值（偏移正好是 `vs.length`）。 -/
theorem Gate.eval_shift (x vs ws : List Bool) (g : Gate) :
    (g.shift vs.length).eval x (vs ++ ws) = g.eval x ws := by
  cases g with
  | inp i => rfl
  | const b => rfl
  | and a b =>
      simp only [Gate.shift, Gate.eval]
      rw [Nat.add_comm a vs.length, Nat.add_comm b vs.length, getD_append_len, getD_append_len]
  | or a b =>
      simp only [Gate.shift, Gate.eval]
      rw [Nat.add_comm a vs.length, Nat.add_comm b vs.length, getD_append_len, getD_append_len]
  | not a =>
      simp only [Gate.shift, Gate.eval]
      rw [Nat.add_comm a vs.length, getD_append_len]
  | mod k args =>
      simp only [Gate.shift, Gate.eval]
      have hmap :
          (args.map (fun i => i + vs.length)).map
              (fun i => if (vs ++ ws).getD i false then 1 else 0)
            = args.map (fun i => if ws.getD i false then 1 else 0) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply]
        rw [Nat.add_comm, getD_append_len]
      rw [hmap]

/-- 值表在「左半段后接右半段」上的折，等于两段各自折出来的值表拼接。
    这是 `List.foldl_append` 的直接推论，但要把 accumulator 显式写出来。 -/
theorem foldl_append_vals (x : List Bool) (ns₁ ns₂ : List Node) (init : List Bool) :
    (ns₁ ++ ns₂).foldl (Circuit.step x) init
      = ns₂.foldl (Circuit.step x) (ns₁.foldl (Circuit.step x) init) :=
  List.foldl_append ..

/-- **核心引理**：把一段节点整体平移 `off` 后，从值表 `A` 开始折，
    结果 = `A.take off` 接上「原节点从 `A.drop off` 开始折」。

    直觉：`A` 的前 `off` 位是电路左边已经算好的值（原样保留），
    后面是这段自己的值（按 `A.drop off` 续算）。 -/
theorem foldl_shift_nodes (x : List Bool) (ns : List Node) :
    ∀ (A : List Bool) (off : Nat), off ≤ A.length →
      (ns.map (Node.shift off)).foldl (Circuit.step x) A
        = A.take off ++ ns.foldl (Circuit.step x) (A.drop off) := by
  induction ns with
  | nil =>
      intro A off _
      simp [List.take_append_drop]
  | cons n ns ih =>
      intro A off hoff
      have hv : (Node.shift off n).gate.eval x A = n.gate.eval x (A.drop off) := by
        have hlen : (A.take off).length = off := by
          rw [List.length_take]; omega
        have hsplit : A.take off ++ A.drop off = A := List.take_append_drop ..
        have h := Gate.eval_shift x (A.take off) (A.drop off) n.gate
        rw [hlen, hsplit] at h
        exact h
      have htake : (A ++ [n.gate.eval x (A.drop off)]).take off = A.take off := by
        rw [List.take_append_of_le_length hoff]
      have hdrop : (A ++ [n.gate.eval x (A.drop off)]).drop off
          = A.drop off ++ [n.gate.eval x (A.drop off)] := by
        rw [List.drop_append]
        simp [Nat.sub_eq_zero_of_le hoff]
      simp only [List.map_cons, List.foldl_cons, Circuit.step, hv]
      rw [ih (A ++ [n.gate.eval x (A.drop off)]) off (by simp; omega), htake, hdrop]

/-! ## §4 ACC⁰ 的语法定义 -/

/-- 一个「类」就是语言的集合（谓词）。`Class` 与 `RouteWilliams.lean` 的 `BinLang`
    定义域相同（`List Bool → Prop`），所以两者可以直接对接。 -/
def Class : Type := (List Bool → Prop) → Prop

/-- **ACC⁰ 的深度-d、模数-m 切片（语法版）**：

`ACC0 d m L` 当且仅当存在常数 c，使得对每个长度 n，都存在一个
* 语法合法（`WellFormed`：扇入有界、电平有界、引用只指向更早且电平更小的节点）、
* 只用模数为 `m` 的 MOD 门（`UsesModOnly m`）、
* 深度 ≤ d、
* 规模 ≤ `(n+3)^c`
的电路 C，且 C 在长度 n 的输入上正确计算 L。

注意：这里没有任何 `CircuitClass` 式的语义占位 —— `Circuit` 是具体的节点表，
`eval` 是具体函数。 -/
def ACC0 (d m : Nat) : Class :=
  fun L => ∃ c : Nat, ∀ n : Nat, ∃ C : Circuit,
    C.WellFormed ∧ C.UsesModOnly m ∧ C.depth ≤ d ∧ C.size ≤ (n + 3) ^ c ∧
    ∀ x : List Bool, x.length = n → (L x ↔ C.eval x = true)

/-! ## §5 深度单调性与深度 0 -/

/-- **深度单调**：`ACC0 d m ⊆ ACC0 d' m`（`d ≤ d'`）。
    这是「恒定深度」这句话的形式内容：切片随深度单调增长。 -/
theorem acc0_mono {d d' m : Nat} (hdd : d ≤ d') {L : List Bool → Prop}
    (h : ACC0 d m L) : ACC0 d' m L := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n => by
    obtain ⟨C, h1, h2, h3, h4, h5⟩ := hc n
    exact ⟨C, h1, h2, Nat.le_trans h3 hdd, h4, h5⟩⟩

/-- **深度 0 的切片恰是恒假语言**。

证明要点：`depth = 0` 加上 `WellFormed` 的「每个节点 level < depth」迫使
节点表为空；空电路的求值恒为 `false`。反过来，恒假语言用空电路（c = 0）实现。

这条引理的作用是钉死定义不是空的：`ACC0 0 m` 有确切、非平凡的语义内容
（它排除了一切在某个输入上为真的语言）。 -/
theorem acc0_zero_iff (m : Nat) (L : List Bool → Prop) :
    ACC0 0 m L ↔ ∀ x, ¬ L x := by
  constructor
  · rintro ⟨c, hc⟩ x hL
    obtain ⟨C, hWF, -, hd, -, hev⟩ := hc x.length
    have hd0 : C.depth = 0 := by omega
    have hnil : C.nodes = [] := by
      cases hns : C.nodes with
      | nil => rfl
      | cons a as =>
          have ha : a ∈ C.nodes := by rw [hns]; simp
          have hlt := hWF.2.1 a ha
          rw [hd0] at hlt
          exact absurd hlt (Nat.not_lt_zero a.level)
    have hev' : C.eval x = false := by
      simp [Circuit.eval, Circuit.vals, hnil]
    have h := hev x rfl
    rw [hev'] at h
    exact absurd (h.mp hL) (by simp)
  · intro h
    refine ⟨0, fun n => ?_⟩
    refine ⟨{ nodes := [], fanin := 0, depth := 0 }, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Circuit.WellFormed]
    · simp [Circuit.UsesModOnly]
    · simp
    · simp [Circuit.size]
    · intro x _
      have hx : ¬ L x := h x
      simp [Circuit.eval, Circuit.vals, hx]

/-! ## §6 组合封闭：AND / OR / NOT

技术核心是：把两个电路「并联」——左半段的节点表原样保留，右半段的节点表整体
平移 `C₁.size`（引用下标加偏移），最后追加一个二元门读左、右两个输出。
深度只 +1（即 +O(1)），规模是两者之和 +1。 -/

@[simp] theorem Node.refs_shift (off : Nat) (n : Node) :
    (n.shift off).gate.refs = n.gate.refs.map (fun i => i + off) := by
  cases n with
  | mk g l => simp [Node.shift, Gate.refs_shift]

/-- 二元门的选择。做成归纳类型是为了让 `refs` 能被证明论地展开成两个下标。 -/
inductive BinOp where
  | and
  | or

namespace BinOp

/-- 二元门对应的 `Gate` 构造子。 -/
def gate : BinOp → Nat → Nat → Gate
  | and, a, b => Gate.and a b
  | or, a, b => Gate.or a b

@[simp] theorem arity_gate (op : BinOp) (a b : Nat) : (op.gate a b).arity ≤ 2 := by
  cases op <;> simp [gate, Gate.arity]

theorem refs_gate (op : BinOp) (a b i : Nat) (h : i ∈ (op.gate a b).refs) :
    i = a ∨ i = b := by
  cases op <;> simpa [gate, Gate.refs] using h

end BinOp

/-- 两个电路并联 + 一个二元门。 -/
def combineWith (op : BinOp) (C₁ C₂ : Circuit) : Circuit where
  nodes := C₁.nodes ++ (C₂.nodes.map (Node.shift C₁.size) ++
            [⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1), max C₁.depth C₂.depth⟩])
  fanin := max C₁.fanin (max C₂.fanin 2)
  depth := max C₁.depth C₂.depth + 1

/-- `combineWith` 的节点表（显式 append 形式，供 `getElem?` 引理改写）。 -/
theorem combineWith_nodes (op : BinOp) (C₁ C₂ : Circuit) :
    (combineWith op C₁ C₂).nodes =
      C₁.nodes ++ (C₂.nodes.map (Node.shift C₁.size) ++
        [⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1), max C₁.depth C₂.depth⟩]) := rfl

theorem mem_combineWith_nodes {op : BinOp} {C₁ C₂ : Circuit} {n : Node} :
    n ∈ (combineWith op C₁ C₂).nodes ↔
      n ∈ C₁.nodes ∨ n ∈ C₂.nodes.map (Node.shift C₁.size) ∨
        n = ⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1), max C₁.depth C₂.depth⟩ := by
  simp only [combineWith_nodes, List.mem_append, List.mem_singleton]

/-- 「最后一个节点」存在，且它的电平 < depth。 -/
theorem exists_last_node (C : Circuit) (hWF : C.WellFormed) (h : 0 < C.size) :
    ∃ m, C.nodes[C.size - 1]? = some m ∧ m.level < C.depth := by
  have hlt : C.size - 1 < C.nodes.length := by
    simp only [Circuit.size] at h ⊢
    omega
  exact ⟨C.nodes.get ⟨C.size - 1, hlt⟩, List.getElem?_eq_getElem hlt,
    hWF.2.1 _ (List.getElem_mem hlt)⟩

theorem combineWith_usesMod (op : BinOp) {C₁ C₂ : Circuit} {m : Nat}
    (h1 : C₁.UsesModOnly m) (h2 : C₂.UsesModOnly m) :
    (combineWith op C₁ C₂).UsesModOnly m := by
  intro n hn
  rw [mem_combineWith_nodes] at hn
  rcases hn with hn | hn | hn
  · exact h1 n hn
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
    simpa using h2 k hk
  · subst hn
    cases op <;> simp [BinOp.gate, Gate.AllModEq]

/-- 组合后的电路语法合法。 -/
theorem combineWith_wf (op : BinOp) {C₁ C₂ : Circuit}
    (h1 : C₁.WellFormed) (h2 : C₂.WellFormed)
    (hs1 : 0 < C₁.size) (hs2 : 0 < C₂.size) :
    (combineWith op C₁ C₂).WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 扇入
    intro n hn
    rw [mem_combineWith_nodes] at hn
    rcases hn with hn | hn | hn
    · exact Nat.le_trans (h1.1 n hn) (Nat.le_max_left _ _)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
      simp only [Node.shift_gate, Gate.arity_shift]
      exact Nat.le_trans (h2.1 k hk)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · subst hn
      exact Nat.le_trans (BinOp.arity_gate op _ _)
        (Nat.le_trans (Nat.le_max_right C₂.fanin 2)
          (Nat.le_max_right C₁.fanin (max C₂.fanin 2)))
  · -- (2) 电平 < depth
    intro n hn
    rw [mem_combineWith_nodes] at hn
    rcases hn with hn | hn | hn
    · exact Nat.lt_of_lt_of_le (h1.2.1 n hn)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _))
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
      simp only [Node.shift_level]
      exact Nat.lt_of_lt_of_le (h2.2.1 k hk)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
    · subst hn
      exact Nat.lt_succ_self _
  · -- (3) 引用：更早 + 电平更小
    intro j n hj i hi
    rw [combineWith_nodes] at hj
    by_cases hj1 : j < C₁.nodes.length
    · -- 左半段
      have hjC : C₁.nodes[j]? = some n := by
        have h := hj
        rw [List.getElem?_append_left hj1] at h
        exact h
      obtain ⟨hij, m, hm, hml⟩ := h1.2.2 j n hjC i hi
      refine ⟨hij, m, ?_, hml⟩
      have hlooki : (combineWith op C₁ C₂).nodes[i]? = C₁.nodes[i]? := by
        rw [combineWith_nodes]
        exact List.getElem?_append_left (Nat.lt_trans hij hj1)
      rw [hlooki, hm]
    · -- 右半段或末尾
      have hj2 : C₁.nodes.length ≤ j := Nat.le_of_not_lt hj1
      have hj' : (C₂.nodes.map (Node.shift C₁.size) ++
            [⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1),
              max C₁.depth C₂.depth⟩])[j - C₁.nodes.length]? = some n := by
        have h := hj
        rw [List.getElem?_append_right hj2] at h
        exact h
      by_cases hk : j - C₁.nodes.length < (C₂.nodes.map (Node.shift C₁.size)).length
      · -- 右半段内部
        have hk' : (C₂.nodes.map (Node.shift C₁.size))[j - C₁.nodes.length]? = some n := by
          have h := hj'
          rw [List.getElem?_append_left hk] at h
          exact h
        have hmap : Option.map (Node.shift C₁.size) (C₂.nodes[j - C₁.nodes.length]?) = some n := by
          rw [← List.getElem?_map]
          exact hk'
        obtain ⟨m, hm, hn⟩ := Option.map_eq_some_iff.mp hmap
        subst hn
        have hi' : i ∈ m.gate.refs.map (fun i => i + C₁.size) := by
          simpa using hi
        obtain ⟨r, hr, hri⟩ := List.mem_map.mp hi'
        subst hri
        obtain ⟨hrj, m', hm', hml'⟩ := h2.2.2 (j - C₁.nodes.length) m hm r hr
        refine ⟨?_, Node.shift C₁.size m', ?_, ?_⟩
        · simp only [Circuit.size] at hrj ⊢
          omega
        · have hrlt : r < (C₂.nodes.map (Node.shift C₁.size)).length :=
            Nat.lt_trans hrj hk
          have hlook : (combineWith op C₁ C₂).nodes[r + C₁.size]? =
              (C₂.nodes.map (Node.shift C₁.size))[r]? := by
            rw [combineWith_nodes]
            rw [List.getElem?_append_right (by simp only [Circuit.size]; omega)]
            have hidx : r + C₁.size - C₁.nodes.length = r := by
              simp only [Circuit.size]; omega
            rw [hidx]
            exact List.getElem?_append_left hrlt
          rw [hlook, List.getElem?_map, hm']
          rfl
        · simpa [Node.shift_level] using hml'
      · -- 末尾那个二元门
        have hkge : (C₂.nodes.map (Node.shift C₁.size)).length ≤ j - C₁.nodes.length :=
          Nat.le_of_not_lt hk
        have hj'' : (C₂.nodes.map (Node.shift C₁.size) ++
              [⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1),
                max C₁.depth C₂.depth⟩])[j - C₁.nodes.length]? = some n := hj'
        have hklt : j - C₁.nodes.length <
            (C₂.nodes.map (Node.shift C₁.size) ++
              ([⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1),
                max C₁.depth C₂.depth⟩] : List Node)).length :=
          (List.getElem?_eq_some_iff.mp hj'').1
        have hkeq : j - C₁.nodes.length = (C₂.nodes.map (Node.shift C₁.size)).length := by
          rw [List.length_map]
          apply Nat.le_antisymm
          · have h := hklt
            simp only [List.length_append, List.length_singleton, List.length_map] at h
            omega
          · simpa only [List.length_map] using hkge
        have hnf : n = ⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1),
            max C₁.depth C₂.depth⟩ := by
          have hlast : (C₂.nodes.map (Node.shift C₁.size) ++
              [⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1),
                max C₁.depth C₂.depth⟩])[(C₂.nodes.map (Node.shift C₁.size)).length]? =
              some ⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1),
                max C₁.depth C₂.depth⟩ := by
            simp
          have hlast' : (C₂.nodes.map (Node.shift C₁.size) ++
              [⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1),
                max C₁.depth C₂.depth⟩])[j - C₁.nodes.length]? =
              some ⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1),
                max C₁.depth C₂.depth⟩ := by
            rw [hkeq]
            exact hlast
          exact Option.some.inj (hj''.symm.trans hlast')
        subst hnf
        have hji : j = C₁.size + C₂.size := by
          simp only [Circuit.size, List.length_map] at hkeq ⊢
          omega
        rcases BinOp.refs_gate op (C₁.size - 1) (C₁.size + C₂.size - 1) i hi with hia | hib
        · subst hia
          obtain ⟨m, hm, hml⟩ := exists_last_node C₁ h1 hs1
          refine ⟨?_, m, ?_, ?_⟩
          · simp only [Circuit.size] at hji hs2 ⊢
            omega
          · have hlook : (combineWith op C₁ C₂).nodes[C₁.size - 1]? =
                C₁.nodes[C₁.size - 1]? := by
              rw [combineWith_nodes]
              exact List.getElem?_append_left (by simp only [Circuit.size] at hs1 ⊢; omega)
            rw [hlook, hm]
          · exact Nat.lt_of_lt_of_le hml (Nat.le_max_left _ _)
        · subst hib
          obtain ⟨m, hm, hml⟩ := exists_last_node C₂ h2 hs2
          refine ⟨?_, Node.shift C₁.size m, ?_, ?_⟩
          · simp only [Circuit.size] at hji hs1 ⊢
            omega
          · have hlook : (combineWith op C₁ C₂).nodes[C₁.size + C₂.size - 1]? =
                (C₂.nodes.map (Node.shift C₁.size))[C₂.size - 1]? := by
              rw [combineWith_nodes]
              rw [List.getElem?_append_right (by simp only [Circuit.size] at hs2 ⊢; omega)]
              have hidx : C₁.size + C₂.size - 1 - C₁.nodes.length = C₂.size - 1 := by
                simp only [Circuit.size]; omega
              rw [hidx]
              exact List.getElem?_append_left (by simp only [List.length_map, Circuit.size] at hs2 ⊢; omega)
            rw [hlook, List.getElem?_map, hm]
            rfl
          · simpa [Node.shift_level] using Nat.lt_of_lt_of_le hml (Nat.le_max_right _ _)

/-! ## §7 值表引理与组合求值 -/

theorem foldl_step_length (x : List Bool) (ns : List Node) (init : List Bool) :
    (ns.foldl (Circuit.step x) init).length = init.length + ns.length := by
  induction ns generalizing init with
  | nil => simp
  | cons n ns ih =>
      rw [List.foldl_cons, ih (Circuit.step x init n)]
      show (init ++ [n.gate.eval x init]).length + ns.length = init.length + (n :: ns).length
      rw [List.length_append, List.length_singleton, List.length_cons]
      omega

theorem vals_length (C : Circuit) (x : List Bool) : (C.vals x).length = C.size := by
  show (C.nodes.foldl (Circuit.step x) []).length = C.nodes.length
  rw [foldl_step_length]
  simp

theorem getD_append_singleton (vs : List Bool) (v : Bool) :
    (vs ++ [v]).getD vs.length false = v := by
  simp

/-- 右半段整体平移后从 `C₁.vals` 起折，得到 `C₁.vals ++ C₂.vals`。 -/
theorem foldl_shift_vals (C₁ C₂ : Circuit) (x : List Bool) :
    (C₂.nodes.map (Node.shift C₁.size)).foldl (Circuit.step x) (C₁.vals x)
      = C₁.vals x ++ C₂.vals x := by
  rw [foldl_shift_nodes x C₂.nodes (C₁.vals x) C₁.size
    (by rw [vals_length]; exact Nat.le_refl _)]
  rw [List.take_of_length_le (by rw [vals_length]; exact Nat.le_refl _),
      List.drop_eq_nil_of_le (by rw [vals_length]; exact Nat.le_refl _)]
  rfl

theorem combineWith_vals (op : BinOp) (C₁ C₂ : Circuit) (x : List Bool) :
    (combineWith op C₁ C₂).vals x
      = (C₁.vals x ++ C₂.vals x) ++
        [(op.gate (C₁.size - 1) (C₁.size + C₂.size - 1)).eval x (C₁.vals x ++ C₂.vals x)] := by
  show (C₁.nodes ++ (C₂.nodes.map (Node.shift C₁.size) ++
        ([⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1), max C₁.depth C₂.depth⟩] : List Node))).foldl
        (Circuit.step x) []
      = (C₁.vals x ++ C₂.vals x) ++
        [(op.gate (C₁.size - 1) (C₁.size + C₂.size - 1)).eval x (C₁.vals x ++ C₂.vals x)]
  rw [List.foldl_append, List.foldl_append]
  show ([⟨op.gate (C₁.size - 1) (C₁.size + C₂.size - 1),
          max C₁.depth C₂.depth⟩] : List Node).foldl (Circuit.step x)
        ((C₂.nodes.map (Node.shift C₁.size)).foldl (Circuit.step x) (C₁.vals x))
      = (C₁.vals x ++ C₂.vals x) ++
        [(op.gate (C₁.size - 1) (C₁.size + C₂.size - 1)).eval x (C₁.vals x ++ C₂.vals x)]
  rw [foldl_shift_vals]
  rfl

theorem combineWith_eval (op : BinOp) (C₁ C₂ : Circuit) (x : List Bool) :
    (combineWith op C₁ C₂).eval x
      = (op.gate (C₁.size - 1) (C₁.size + C₂.size - 1)).eval x (C₁.vals x ++ C₂.vals x) := by
  rw [Circuit.eval, combineWith_vals]
  have hidx : ((C₁.vals x ++ C₂.vals x) ++
      [(op.gate (C₁.size - 1) (C₁.size + C₂.size - 1)).eval x
        (C₁.vals x ++ C₂.vals x)]).length - 1
      = (C₁.vals x ++ C₂.vals x).length := by
    simp [List.length_append]
  rw [hidx, getD_append_singleton]

/-- AND 组合的求值等于两个电路求值的 AND。 -/
theorem combineWith_and_eval (C₁ C₂ : Circuit) (x : List Bool)
    (hs1 : 0 < C₁.size) (hs2 : 0 < C₂.size) :
    (combineWith .and C₁ C₂).eval x = (C₁.eval x && C₂.eval x) := by
  rw [combineWith_eval]
  simp only [BinOp.gate, Gate.eval]
  show ((C₁.vals x ++ C₂.vals x).getD (C₁.size - 1) false &&
        (C₁.vals x ++ C₂.vals x).getD (C₁.size + C₂.size - 1) false)
      = ((C₁.vals x).getD ((C₁.vals x).length - 1) false &&
         (C₂.vals x).getD ((C₂.vals x).length - 1) false)
  have hl : C₁.size - 1 < (C₁.vals x).length := by rw [vals_length]; omega
  have h1' : (C₁.vals x ++ C₂.vals x).getD (C₁.size - 1) false
      = (C₁.vals x).getD ((C₁.vals x).length - 1) false := by
    rw [getD_append_left _ _ _ hl, ← vals_length C₁ x]
  have hidx : C₁.size + C₂.size - 1 = C₁.size + (C₂.size - 1) := by omega
  have h2' : (C₁.vals x ++ C₂.vals x).getD (C₁.size + C₂.size - 1) false
      = (C₂.vals x).getD ((C₂.vals x).length - 1) false := by
    rw [hidx, ← vals_length C₁ x, getD_append_len, ← vals_length C₂ x]
  rw [h1', h2']

/-- OR 组合的求值等于两个电路求值的 OR。 -/
theorem combineWith_or_eval (C₁ C₂ : Circuit) (x : List Bool)
    (hs1 : 0 < C₁.size) (hs2 : 0 < C₂.size) :
    (combineWith .or C₁ C₂).eval x = (C₁.eval x || C₂.eval x) := by
  rw [combineWith_eval]
  simp only [BinOp.gate, Gate.eval]
  show ((C₁.vals x ++ C₂.vals x).getD (C₁.size - 1) false ||
        (C₁.vals x ++ C₂.vals x).getD (C₁.size + C₂.size - 1) false)
      = ((C₁.vals x).getD ((C₁.vals x).length - 1) false ||
         (C₂.vals x).getD ((C₂.vals x).length - 1) false)
  have hl : C₁.size - 1 < (C₁.vals x).length := by rw [vals_length]; omega
  have h1' : (C₁.vals x ++ C₂.vals x).getD (C₁.size - 1) false
      = (C₁.vals x).getD ((C₁.vals x).length - 1) false := by
    rw [getD_append_left _ _ _ hl, ← vals_length C₁ x]
  have hidx : C₁.size + C₂.size - 1 = C₁.size + (C₂.size - 1) := by omega
  have h2' : (C₁.vals x ++ C₂.vals x).getD (C₁.size + C₂.size - 1) false
      = (C₂.vals x).getD ((C₂.vals x).length - 1) false := by
    rw [hidx, ← vals_length C₁ x, getD_append_len, ← vals_length C₂ x]
  rw [h1', h2']

/-- 规模为 0 的电路求值恒为 `false`。 -/
theorem eval_eq_false_of_size_zero (C : Circuit) (h : C.size = 0) (x : List Bool) :
    C.eval x = false := by
  cases hns : C.nodes with
  | nil => simp [Circuit.eval, Circuit.vals, hns]
  | cons a as =>
      have hlen : C.size = (a :: as).length := by rw [Circuit.size, hns]
      rw [hlen] at h
      simp at h


/-- 组合电路的规模算术：两段各 ≤ `(n+3)^cᵢ`，则总和 +1 ≤ `(n+3)^(max cᵢ + 1)`。 -/
theorem size_bound_of_two {A B n c₁ c₂ : Nat}
    (h1 : A ≤ (n + 3) ^ c₁) (h2 : B ≤ (n + 3) ^ c₂) :
    A + B + 1 ≤ (n + 3) ^ (max c₁ c₂ + 1) := by
  have e1 : A ≤ (n + 3) ^ max c₁ c₂ :=
    Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have e2 : B ≤ (n + 3) ^ max c₁ c₂ :=
    Nat.le_trans h2 (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  have hS1 : 1 ≤ (n + 3) ^ max c₁ c₂ := Nat.one_le_pow _ _ (by omega)
  have hbase : 3 ≤ n + 3 := by omega
  have h3 : (3 : Nat) * (n + 3) ^ max c₁ c₂
      = (n + 3) ^ max c₁ c₂ + (n + 3) ^ max c₁ c₂ + (n + 3) ^ max c₁ c₂ := by
    rw [show (3 : Nat) = 2 + 1 by decide, Nat.add_mul, Nat.two_mul, Nat.one_mul]
  have hA : A + B + 1 ≤ (n + 3) ^ max c₁ c₂ + (n + 3) ^ max c₁ c₂ + 1 :=
    Nat.add_le_add (Nat.add_le_add e1 e2) (Nat.le_refl 1)
  have hstep1 : (n + 3) ^ max c₁ c₂ + (n + 3) ^ max c₁ c₂ + 1
      ≤ (n + 3) ^ max c₁ c₂ + (n + 3) ^ max c₁ c₂ + (n + 3) ^ max c₁ c₂ :=
    Nat.add_le_add_left hS1 _
  have hstep2 : (n + 3) ^ max c₁ c₂ + (n + 3) ^ max c₁ c₂ + (n + 3) ^ max c₁ c₂
      ≤ (n + 3) ^ max c₁ c₂ * (n + 3) := by
    rw [← h3, Nat.mul_comm (3 : Nat) ((n + 3) ^ max c₁ c₂)]
    exact Nat.mul_le_mul_left _ hbase
  have hfin : A + B + 1 ≤ (n + 3) ^ max c₁ c₂ * (n + 3) :=
    Nat.le_trans hA (Nat.le_trans hstep1 hstep2)
  rw [Nat.pow_succ]
  exact hfin

/-! ## §8 ACC⁰ 对 AND / OR 封闭（深度 +1） -/

theorem acc0_and_closed {d m : Nat} {L₁ L₂ : List Bool → Prop}
    (h₁ : ACC0 d m L₁) (h₂ : ACC0 d m L₂) :
    ACC0 (d + 1) m (fun x => L₁ x ∧ L₂ x) := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨max c₁ c₂ + 1, fun n => ?_⟩
  obtain ⟨C₁, hWF₁, hMod₁, hd₁, hsz₁, hev₁⟩ := hc₁ n
  obtain ⟨C₂, hWF₂, hMod₂, hd₂, hsz₂, hev₂⟩ := hc₂ n
  by_cases hs1 : C₁.size = 0
  · -- 左半段恒假 ⇒ 合取恒假
    have hfalse : ∀ x : List Bool, x.length = n → ¬ L₁ x := by
      intro x hx hL
      have h := (hev₁ x hx).mp hL
      rw [eval_eq_false_of_size_zero C₁ hs1 x] at h
      exact absurd h (by simp)
    refine ⟨({ nodes := [], fanin := 0, depth := 0 } : Circuit), ?_, ?_, ?_, ?_, ?_⟩
    · simp [Circuit.WellFormed]
    · simp [Circuit.UsesModOnly]
    · simp
    · simp [Circuit.size]
    · intro x hx
      simp [Circuit.eval, Circuit.vals, hfalse x hx]
  · by_cases hs2 : C₂.size = 0
    · have hfalse : ∀ x : List Bool, x.length = n → ¬ L₂ x := by
        intro x hx hL
        have h := (hev₂ x hx).mp hL
        rw [eval_eq_false_of_size_zero C₂ hs2 x] at h
        exact absurd h (by simp)
      refine ⟨({ nodes := [], fanin := 0, depth := 0 } : Circuit), ?_, ?_, ?_, ?_, ?_⟩
      · simp [Circuit.WellFormed]
      · simp [Circuit.UsesModOnly]
      · simp
      · simp [Circuit.size]
      · intro x hx
        simp [Circuit.eval, Circuit.vals, hfalse x hx]
    · -- 主情形
      have hs1' : 0 < C₁.size := Nat.pos_of_ne_zero hs1
      have hs2' : 0 < C₂.size := Nat.pos_of_ne_zero hs2
      refine ⟨combineWith .and C₁ C₂, ?_, ?_, ?_, ?_, ?_⟩
      · exact combineWith_wf .and hWF₁ hWF₂ hs1' hs2'
      · exact combineWith_usesMod .and hMod₁ hMod₂
      · show max C₁.depth C₂.depth + 1 ≤ d + 1
        have hm : max C₁.depth C₂.depth ≤ d := Nat.max_le.mpr ⟨hd₁, hd₂⟩
        omega
      · -- 规模
        have hsz : (combineWith .and C₁ C₂).size = C₁.size + C₂.size + 1 := by
          simp [Circuit.size, combineWith, List.length_append, List.length_map]
          omega
        rw [hsz]
        exact size_bound_of_two hsz₁ hsz₂
      · intro x hx
        rw [combineWith_and_eval C₁ C₂ x hs1' hs2', Bool.and_eq_true]
        exact ⟨fun h => ⟨(hev₁ x hx).mp h.1, (hev₂ x hx).mp h.2⟩,
               fun h => ⟨(hev₁ x hx).mpr h.1, (hev₂ x hx).mpr h.2⟩⟩

theorem acc0_or_closed {d m : Nat} {L₁ L₂ : List Bool → Prop}
    (h₁ : ACC0 d m L₁) (h₂ : ACC0 d m L₂) :
    ACC0 (d + 1) m (fun x => L₁ x ∨ L₂ x) := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨max c₁ c₂ + 1, fun n => ?_⟩
  obtain ⟨C₁, hWF₁, hMod₁, hd₁, hsz₁, hev₁⟩ := hc₁ n
  obtain ⟨C₂, hWF₂, hMod₂, hd₂, hsz₂, hev₂⟩ := hc₂ n
  by_cases hs1 : C₁.size = 0
  · -- 左半段恒假 ⇒ L₁ ∨ L₂ ≡ L₂
    have hfalse : ∀ x : List Bool, x.length = n → ¬ L₁ x := by
      intro x hx hL
      have h := (hev₁ x hx).mp hL
      rw [eval_eq_false_of_size_zero C₁ hs1 x] at h
      exact absurd h (by simp)
    refine ⟨C₂, hWF₂, hMod₂, Nat.le_trans hd₂ (Nat.le_succ d), ?_, ?_⟩
    · exact Nat.le_trans hsz₂ (Nat.le_trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
    · intro x hx
      constructor
      · rintro (h | h)
        · exact absurd h (hfalse x hx)
        · exact (hev₂ x hx).mp h
      · intro h
        exact Or.inr ((hev₂ x hx).mpr h)
  · by_cases hs2 : C₂.size = 0
    · have hfalse : ∀ x : List Bool, x.length = n → ¬ L₂ x := by
        intro x hx hL
        have h := (hev₂ x hx).mp hL
        rw [eval_eq_false_of_size_zero C₂ hs2 x] at h
        exact absurd h (by simp)
      refine ⟨C₁, hWF₁, hMod₁, Nat.le_trans hd₁ (Nat.le_succ d), ?_, ?_⟩
      · exact Nat.le_trans hsz₁ (Nat.le_trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
      · intro x hx
        constructor
        · rintro (h | h)
          · exact (hev₁ x hx).mp h
          · exact absurd h (hfalse x hx)
        · intro h
          exact Or.inl ((hev₁ x hx).mpr h)
    · have hs1' : 0 < C₁.size := Nat.pos_of_ne_zero hs1
      have hs2' : 0 < C₂.size := Nat.pos_of_ne_zero hs2
      refine ⟨combineWith .or C₁ C₂, ?_, ?_, ?_, ?_, ?_⟩
      · exact combineWith_wf .or hWF₁ hWF₂ hs1' hs2'
      · exact combineWith_usesMod .or hMod₁ hMod₂
      · show max C₁.depth C₂.depth + 1 ≤ d + 1
        have hm : max C₁.depth C₂.depth ≤ d := Nat.max_le.mpr ⟨hd₁, hd₂⟩
        omega
      · have hsz : (combineWith .or C₁ C₂).size = C₁.size + C₂.size + 1 := by
          simp [Circuit.size, combineWith, List.length_append, List.length_map]
          omega
        rw [hsz]
        exact size_bound_of_two hsz₁ hsz₂
      · intro x hx
        rw [combineWith_or_eval C₁ C₂ x hs1' hs2', Bool.or_eq_true]
        exact ⟨fun h => h.elim (fun h1 => Or.inl ((hev₁ x hx).mp h1))
          (fun h2 => Or.inr ((hev₂ x hx).mp h2)),
          fun h => h.elim (fun h1 => Or.inl ((hev₁ x hx).mpr h1))
          (fun h2 => Or.inr ((hev₂ x hx).mpr h2))⟩

/-! ## §9 与 `RouteWilliams.lean` 的接口

`RouteWilliams.lean` 里的 `CircuitClass` **不是** `Language → Prop` 形状，而是

```
structure CircuitClass where
  InClass   : (Nat → Bool) → Nat → Prop
  sizeBound : Nat → Nat
```

即「按长度分层的真值表 + 规模上界」。所以桥不是把 `ACC0 d m` 直接当成
`CircuitClass`，而是**构造**一个 `CircuitClass` 实例：`InClass f n` 说
「存在一个合法的 ACC⁰ 电路，其输出真值表逐位等于 f」，`sizeBound n = (n+3)^c`。
这条桥是形式上可检验的，不是注释。 -/

open PvsNP (CircuitClass SubsetC BinLang bitsToNat bitsToNat_inj_of_length_eq)

/-- 由 ACC⁰ 的语法参数构造 `CircuitClass` 实例。 -/
def toCircuitClass (d m c : Nat) : CircuitClass where
  InClass := fun f n => ∃ C : Circuit,
    C.WellFormed ∧ C.UsesModOnly m ∧ C.depth ≤ d ∧ C.size ≤ (n + 3) ^ c ∧
    ∀ x : List Bool, x.length = n → (f (bitsToNat x) = true ↔ C.eval x = true)
  sizeBound := fun n => (n + 3) ^ c

/-- **桥**：任何 `ACC0 d m` 语言都落在某个 `CircuitClass` 的 `SubsetC` 里。

方向说明：`ACC0` 的语法家庭 ⇒ 每长度一个真值表 ⇒ `CircuitClass.InClass`。
（反向不成立：`CircuitClass` 允许任意真值表，不要求来自 ACC⁰ 电路；
所以这条桥是单向的，恰好是我们需要的方向。） -/
theorem acc0_subset_circuitClass {d m : Nat} {L : BinLang} (h : ACC0 d m L) :
    ∃ C : CircuitClass, SubsetC C L := by
  classical
  obtain ⟨c, hc⟩ := h
  refine ⟨toCircuitClass d m c, ?_⟩
  intro n
  obtain ⟨Cn, hWF, hMod, hd, hsz, hev⟩ := hc n
  refine ⟨fun k => decide (∃ x : List Bool, x.length = n ∧ bitsToNat x = k ∧
      Cn.eval x = true), ⟨Cn, hWF, hMod, hd, hsz, ?_⟩, ?_⟩
  · intro x hx
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy, hbits, hyv⟩
      have hyx : y = x := bitsToNat_inj_of_length_eq (hy.trans hx.symm) hbits
      simpa [hyx] using hyv
    · intro hxv
      exact ⟨x, hx, rfl, hxv⟩
  · intro x hx
    have h1 : L x ↔ Cn.eval x = true := hev x hx
    have h2 : (decide (∃ y : List Bool, y.length = n ∧ bitsToNat y = bitsToNat x ∧
        Cn.eval y = true) = true) ↔ Cn.eval x = true := by
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨y, hy, hbits, hyv⟩
        have hyx : y = x := bitsToNat_inj_of_length_eq (hy.trans hx.symm) hbits
        simpa [hyx] using hyv
      · intro hxv
        exact ⟨x, hx, rfl, hxv⟩
    exact h1.trans h2.symm

/-! ## §10 真算术

两件事：

1. `nat_mul_le_pow : n * f ≤ (f + 1) ^ n` —— 树形电路规模界 `size ≤ (fanin+1)^depth`
   的算术内核；
2. `size_le_pow_of_narrow` —— 对**窄**分层 DAG（`size ≤ depth * fanin`）把上一条
   用到电路上，得到 `size ≤ (fanin+1)^depth`。

诚实说明：一般的分层 DAG **不**满足 `size ≤ (fanin+1)^depth`（一层可以任意宽，
例如深度 2、扇入 2 的 DNF 有 2^n 个节点）。所以这里把窄性作为显式前提，
而不是声称它对所有电路成立。 -/

/-- 纯算术：`n * f ≤ (f + 1) ^ n`。 -/
theorem nat_mul_le_pow (f n : Nat) : n * f ≤ (f + 1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hpos : 1 ≤ (f + 1) ^ k := Nat.one_le_pow k (f + 1) (by omega)
      have h1 : (k + 1) * f = k * f + f := Nat.succ_mul k f
      rw [h1, Nat.pow_succ]
      have h3 : f ≤ f * (f + 1) ^ k := by
        have := Nat.mul_le_mul_left f hpos
        simpa using this
      have h5 : (f + 1) ^ k + f * (f + 1) ^ k = (f + 1) ^ k * (f + 1) := by
        rw [Nat.mul_succ, Nat.mul_comm f ((f + 1) ^ k), Nat.add_comm]
      exact Nat.le_trans (Nat.add_le_add ih h3) (Nat.le_of_eq h5)

/-- 窄电路：节点数不超过 `depth * fanin`。 -/
def Narrow (C : Circuit) : Prop := C.size ≤ C.depth * C.fanin

/-- 窄电路的规模界：`size ≤ (fanin + 1) ^ depth`。 -/
theorem size_le_pow_of_narrow (C : Circuit) (h : Narrow C) :
    C.size ≤ (C.fanin + 1) ^ C.depth :=
  Nat.le_trans h (nat_mul_le_pow C.fanin C.depth)

/-! ## §12 没做的事（诚实清单）

* **NOT 封闭没有实现**。`ACC0` 的定义允许 NOT 门（`Gate.not`），但本文只证了
  AND / OR 的封闭性；补 NOT 只是再加一个 `notCircuit` 构造 + 类似 §6 的 WF 证明，
  没有原则性障碍，但本卡没做。
* **没有证明 ACC⁰ 的 SAT 算法存在，也没有证明任何下界**。`williams_acc0` 那一层
  的条件式仍然依赖 E7 的 `hAlg`（研究级假设）；本文件只把它的**语法前提**具体化。
* **`Narrow` 是充分条件，不是定理**：一般分层 DAG 的规模不受 `(fanin+1)^depth`
  约束（一层可以任意宽）。所以 `size_le_pow_of_narrow` 的前提是诚实的窄性假设。
* **`CircuitClass` 形状不匹配**（见 §9）：E7 的 `CircuitClass` 是
  `InClass : (Nat → Bool) → Nat → Prop` 的结构体，不是 `Language → Prop`，
  所以桥是「构造一个 `CircuitClass` 实例」而不是「`ACC0 d m` 直接就是一个
  `CircuitClass`」。`RouteWilliams3.lean` 在本仓库中**不存在**（只有 E1 版
  `RouteWilliams.lean`），桥是对着实际存在的 `RouteWilliams.lean` 接的。
-/


/-! ## §12 非空性自检（`ACC0` 不是空类） -/

/-- 恒假语言在 `ACC0 0 m` 里（空电路）。 -/
example (m : Nat) : ACC0 0 m (fun _ => False) :=
  (acc0_zero_iff m _).mpr (fun _ h => h)

/-- 非常值语言 `x₀` 在 `ACC0 1 2` 里：单个 `inp 0` 节点，深度 1、规模 1。 -/
example : ACC0 1 2 (fun x => x.getD 0 false = true) := by
  refine ⟨0, fun n => ?_⟩
  refine ⟨{ nodes := [⟨Gate.inp 0, 0⟩], fanin := 0, depth := 1 },
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro m hm
      simp only [List.mem_singleton] at hm
      subst hm
      simp [Gate.arity]
    · intro m hm
      simp only [List.mem_singleton] at hm
      subst hm
      simp
    · intro j m hj i hi
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          have hm : m = ⟨Gate.inp 0, 0⟩ := by simpa using hj.symm
          subst hm
          simp [Gate.refs] at hi
      | succ k => simp at hj
  · intro m hm
    simp only [List.mem_singleton] at hm
    subst hm
    simp [Gate.AllModEq]
  · simp
  · simp [Circuit.size]
  · intro x _
    simp [Circuit.eval, Circuit.vals, Circuit.step, Gate.eval]

/-! ## §13 公理足迹自检 -/

#print axioms acc0_zero_iff
#print axioms acc0_and_closed
#print axioms acc0_or_closed
#print axioms combineWith_wf
#print axioms acc0_subset_circuitClass
#print axioms acc0_mono
#print axioms nat_mul_le_pow
#print axioms size_bound_of_two

end PvsNP.ACC0Syntax
