/-
  PvsNP/ACC0ValsLocate.lean  —  E53

  夜班 E1 车线 · **值表定位引理**（基础设施卡，不含新结论）。

  ## 为什么需要这张卡

  E50（`ACC0ModThreeDepthMinimal.lean`）机检了 `no_depth_one`，但
  `no_depth_two` / `no_depth_three`（`SmallGateOK` + fanin ≤ 2 片段内）没证出来。
  E50 自己诊断的卡点是：缺一条「第 j 个节点的值 = 它的门作用在**它之前**那段值表上」
  的定位引理 —— 也就是 `(C.vals x).getD j = (C.nodes[j]).gate.eval x ((C.vals x).take j)`。
  没有它，任何「逐节点归纳值函数形状」的论证都无法启动。

  ## 本文件给什么

  真实定义（`ACC0Syntax.lean`）是

  ```
  Circuit.step x vals n = vals ++ [n.gate.eval x vals]
  Circuit.vals C x      = C.nodes.foldl (Circuit.step x) []
  ```

  即 `vals` **确实是 foldl**（`step` 是 snoc）。围绕它给出：

  1. `foldl_step_eq_append`：`step` 只往后追加，所以 `foldl` 结果是 `init ++ rest`；
  2. `vals_take`：值表的前 j 位 = 前 j 个节点折出来的值表
     （`(C.vals x).take j = (C.nodes.take j).foldl (step x) []`）；
  3. **`vals_getD`（主引理）**：`j < C.nodes.length` 时
     `(C.vals x).getD j false = (C.nodes[j]).gate.eval x ((C.vals x).take j)`；
  4. `vals_getD_lt`：把前提换成 `j < (C.vals x).length`（经 `Circuit.vals_length`）；
  5. `eval_eq_last`：输出 = 最后一个节点的门作用在「前 size-1 个节点的值表」上；
  6. `level_zero_refs_nil`：`WellFormed` + `depth ≤ 2` + `level = 0` ⇒ 该节点无引用。
     这是 E50 在 `no_depth_one` 里手写的那一步，抽出来给 depth-2 用。

  ## 本文件不是什么

  * **没有**证明 `no_depth_two` / `no_depth_three`；
  * 没有把「depth ≤ 2 的层 0/层 1 函数只有有限多种」这条组合事实落地 ——
    那需要在 `vals_getD` 之上再做一次 5×5（或位掩码 8 bit）的有限枚举，
    见 `RESULT_E53.md` 的降级清单；
  * 没有 `sorry`、没有新 `axiom`、没有改既有定义。
-/

import PvsNP.ACC0ModThreeConditional
import PvsNP.ACC0ModThreeSmallCircuit

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace ACC0ValsLocate

open ACC0Syntax

/-! ## §1 追加型 foldl 的基本形状 -/

/-- `step` 只在末尾追加，所以从 `init` 折出来的结果一定是 `init ++ rest`。 -/
theorem foldl_step_eq_append (x : List Bool) (ns : List Node) (init : List Bool) :
    ∃ rest, ns.foldl (Circuit.step x) init = init ++ rest := by
  induction ns generalizing init with
  | nil => exact ⟨[], by simp⟩
  | cons n ns ih =>
      rw [List.foldl_cons]
      obtain ⟨rest, hrest⟩ := ih (Circuit.step x init n)
      refine ⟨[n.gate.eval x init] ++ rest, ?_⟩
      rw [hrest, Circuit.step, List.append_assoc]

/-- 值表的前 `j` 位，就是前 `j` 个节点单独折出来的值表。 -/
theorem vals_take (C : Circuit) (x : List Bool) (j : Nat) (hj : j ≤ C.nodes.length) :
    (C.vals x).take j = (C.nodes.take j).foldl (Circuit.step x) [] := by
  have hlen : ((C.nodes.take j).foldl (Circuit.step x) []).length = j := by
    rw [foldl_step_length, List.length_take, Nat.min_eq_left hj]
    simp
  obtain ⟨rest, hrest⟩ :=
    foldl_step_eq_append x (C.nodes.drop j) ((C.nodes.take j).foldl (Circuit.step x) [])
  have h : C.nodes = C.nodes.take j ++ C.nodes.drop j := (List.take_append_drop j C.nodes).symm
  conv_lhs => rw [Circuit.vals, h, List.foldl_append, hrest]
  rw [List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]

/-- 取前缀不会改变下标 `j < 前缀长度` 处的 `getD`。 -/
theorem getD_append_of_lt {α : Type} (a b : List α) (j : Nat) (hj : j < a.length) (d : α) :
    (a ++ b).getD j d = a.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
  simp [hj]

/-- 尾部追加一位后，下标 `vs.length` 处读到的正是这个新值。 -/
theorem getD_append_singleton_of_length {α : Type} (vs : List α) (v d : α) (j : Nat)
    (h : vs.length = j) : (vs ++ [v]).getD j d = v := by
  subst h
  simp

/-! ## §2 定位引理（本卡的主交付） -/

/-- **值表定位引理**：第 `j` 个节点的值，等于第 `j` 个门作用在
    「它之前那 `j` 个节点算出来的值表」上。

    这就是 E50 缺的那一条：它把 `foldl` 的累加器和节点下标对上了。 -/
theorem vals_getD (C : Circuit) (x : List Bool) (j : Nat) (hj : j < C.nodes.length) :
    (C.vals x).getD j false = (C.nodes[j]).gate.eval x ((C.vals x).take j) := by
  -- 值表前 j 位就是前 j 个节点的值
  have htakej : (C.vals x).take j = (C.nodes.take j).foldl (Circuit.step x) [] :=
    vals_take C x j (Nat.le_of_lt hj)
  -- 节点表在 j 处拆成 take j ++ [nodes[j]]
  have htake : C.nodes.take (j + 1) = C.nodes.take j ++ [C.nodes[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    rfl
  -- 前 j+1 个节点折出来的值表长度 = j+1
  have hlen1 : ((C.nodes.take (j + 1)).foldl (Circuit.step x) []).length = j + 1 := by
    rw [foldl_step_length, List.length_take, Nat.min_eq_left (by omega)]
    simp
  -- 前 j 个节点折出来的值表长度 = j
  have hlenj : ((C.nodes.take j).foldl (Circuit.step x) []).length = j := by
    rw [foldl_step_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
    simp
  -- 整张值表 = 前 j+1 个节点的值表 ++ 剩下的（`step` 只追加）
  obtain ⟨rest, hrest⟩ := foldl_step_eq_append x (C.nodes.drop (j + 1))
    ((C.nodes.take (j + 1)).foldl (Circuit.step x) [])
  have hsplit : C.vals x =
      (C.nodes.take (j + 1)).foldl (Circuit.step x) [] ++ rest := by
    have hnodes : C.nodes = C.nodes.take (j + 1) ++ C.nodes.drop (j + 1) :=
      (List.take_append_drop (j + 1) C.nodes).symm
    conv_lhs => rw [Circuit.vals, hnodes, List.foldl_append]
    exact hrest
  rw [htakej, hsplit, getD_append_of_lt _ _ j (by rw [hlen1]; omega),
    htake, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, Circuit.step]
  exact getD_append_singleton_of_length _ _ false j hlenj

/-- `j < (C.vals x).length` 版本（用 `vals_length` 换算）。
    因为 Lean 的下标语法 `C.nodes[j]` 在**陈述**里就需要 `j < C.nodes.length`，
    这里改用存在量词把节点交出来，避免为了写陈述而先把前提搬来搬去。 -/
theorem vals_getD_lt (C : Circuit) (x : List Bool) (j : Nat) (hj : j < (C.vals x).length) :
    ∃ n : Node, C.nodes[j]? = some n ∧
      (C.vals x).getD j false = n.gate.eval x ((C.vals x).take j) := by
  have hj' : j < C.nodes.length := by simpa [vals_length, Circuit.size] using hj
  exact ⟨C.nodes[j], List.getElem?_eq_getElem hj', vals_getD C x j hj'⟩

/-! ## §3 输出的形状 -/

/-- 输出 = 最后一个节点的门作用在「前 size-1 个节点的值表」上。 -/
theorem eval_eq_last (C : Circuit) (x : List Bool) (h : 0 < C.nodes.length) :
    C.eval x = (C.nodes[C.nodes.length - 1]).gate.eval x ((C.vals x).take (C.nodes.length - 1)) := by
  rw [Circuit.eval, vals_length, Circuit.size]
  exact vals_getD C x (C.nodes.length - 1) (by omega)

/-! ## §4 depth ≤ 2 的层 0 结构（给 depth-2 用的第一块砖） -/

/-- 电平 0 的节点没有任何引用（引用要求被引用节点的电平严格更小，
    而 `0` 下面没有自然数）。`depth ≤ 2` 时每个节点电平 ≤ 1，所以层 0 节点
    都适用这一条 —— 这正是 E50 `no_depth_one` 里手写的那一步。 -/
theorem level_zero_refs_nil (C : Circuit) (hWF : C.WellFormed)
    {n : Node} (hn : n ∈ C.nodes) (hl : n.level = 0) : n.gate.refs = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr ?_
  intro i hi
  obtain ⟨k, hk, hnk⟩ := List.mem_iff_getElem.mp hn
  have hsome : C.nodes[k]? = some n := by
    rw [List.getElem?_eq_getElem hk, hnk]
  obtain ⟨-, m, -, hml⟩ := hWF.2.2 k n hsome i hi
  omega

/-! ## §5 公理足迹自检 -/

#print axioms foldl_step_eq_append
#print axioms vals_take
#print axioms getD_append_of_lt
#print axioms vals_getD
#print axioms vals_getD_lt
#print axioms eval_eq_last
#print axioms level_zero_refs_nil

end ACC0ValsLocate
end PvsNP
