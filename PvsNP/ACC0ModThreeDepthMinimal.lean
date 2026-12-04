/-
  PvsNP/ACC0ModThreeDepthMinimal.lean  —  E50

  夜班 E1 车线（Williams / ACC⁰）· **最小性机检卡**。

  ## 本卡要机检什么

  E49（`ACC0ModThreePositiveWitness.lean`）造了 n = 3 上的 depth-4 电路 `C3`，
  并在注释里声称「depth 2、depth 3 都不可能」。那条是**纸笔论证、未机检**。
  本卡处理这个缺口。**结论分两半，必须分开读**：

  ### (A) 无条件版本是**假的**（本文件机检）

  E49 的「depth 4 最小」如果读成「`Gate` 语法下不存在 depth ≤ 3 的电路」，
  那是**假的**：`Gate.mod 3 [0,1,2]` 是一个 ternary MOD 门，把三个输入节点
  连到它上面就是 **depth 2**。见 §1 的 `C2` + `C2_correct`：
  depth = 2、fanin = 3，逐点算出 `modThreeFn 3`。
  所以 E49 的最小性**只在 `SmallGateOK`（mod 门 arity ≤ 2）+ fanin ≤ 2 的片段内**
  才可能成立 —— 而 E49 自己在注释里也承认了这一点（「如果 Gate 允许三元 MOD，
  深度 2 就够了」）。§2 机检 `Gate.mod 3 [0,1,2]` 不在 `SmallExactOK` 里，
  把「片段是本质的」也钉死。

  ### (B) 片段内 depth ≤ 1 不可能（本文件机检）

  `no_depth_one_smallgates`：`WellFormed` + `depth ≤ 1` 的电路，无论 fanin 多大，
  输出都只能是常量或单个文字（level 0 的节点不可能有引用），因此算不出 MOD_3。
  这是深度阶梯的第一级，机检、零 sorry。

  ### (C) 片段内 depth ≤ 2 / ≤ 3 —— **未机检**（如实降级）

  见文件末尾 §5 的降级清单。纸笔论证（E49 的那条）依赖「层 1 的函数只有 17 种
  形状（常量、文字、二元 ∧/∨、二元 ¬∧）」这一组合事实，要在 Lean 里落地需要
  先证「第 j 个节点的值表 = 其门作用在引用节点的值表上」这条 `foldl` 定位引理，
  再对 17×17 的组合做有限检查。本卡**没有**把这条纸笔论证包装成定理；
  具体缺口与后续路线见 `RESULT_E50.md` §4（路线 B）与 §6（降级清单）。

  ## 纪律

  * 只新建本文件；不改既有 `.lean`；
  * 没有 `sorry`、没有自造 `axiom`、没有改 `eval` 定义；
  * 所有结论都由 `decide` / 结构引理给出，公理足迹见文末 `#print axioms`。
-/

import PvsNP.ACC0ModThreeConditional
import PvsNP.ACC0ModThreeSmallCircuit

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace ACC0ModThreeDepthMinimal

open ACC0Syntax

/-! ## §1 反例：depth 2 就够（只要允许 ternary MOD 门）

节点表（4 节点）：

| idx | gate            | level |
|-----|-----------------|-------|
| 0   | `inp 0`         | 0     |
| 1   | `inp 1`         | 0     |
| 2   | `inp 2`         | 0     |
| 3   | `mod 3 [0,1,2]` | 1     |

`mod 3` 的语义：args 中 true 的个数 ≡ 0 (mod 3)。三个输入全 0 时计数 0 → true；
全 1 时计数 3 → true；其余计数 1,2 → false。这正是 `MOD_3`。 -/

/-- 4 节点、fanin 3、depth **2** 的电路，在 `{0,1}³` 上算 `MOD_3`。 -/
def C2 : Circuit where
  nodes := [
    ⟨Gate.inp 0, 0⟩,
    ⟨Gate.inp 1, 0⟩,
    ⟨Gate.inp 2, 0⟩,
    ⟨Gate.mod 3 [0, 1, 2], 1⟩]
  fanin := 3
  depth := 2

@[simp] theorem C2_size : C2.size = 4 := rfl
@[simp] theorem C2_depth : C2.depth = 2 := rfl

/-- `C2` 语法合法（fanin 3、level < 2、引用指向更早且 level 更小的节点）。 -/
theorem C2_wf : C2.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 扇入 ≤ 3
    intro n hn
    simp only [C2, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  · -- (2) level < depth
    intro n hn
    simp only [C2, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> simp [C2]
  · -- (3) 引用：更早 + level 更小
    intro j n hj i hi
    have hjlt : j < 4 := by
      by_contra h
      have hnone : C2.nodes[j]? = none := by
        rw [List.getElem?_eq_none]
        simpa [C2] using Nat.le_of_not_lt h
      rw [hnone] at hj
      simp at hj
    interval_cases j
    · simp only [C2, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp [Gate.refs] at hi
    · simp only [C2, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hj
      subst hj
      simp [Gate.refs] at hi
    · simp only [C2, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hj
      subst hj
      simp [Gate.refs] at hi
    · simp only [C2, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hj
      subst hj
      simp only [C2, Gate.refs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨by omega, ⟨⟨Gate.inp 0, 0⟩, rfl, by simp [C2]⟩⟩
      · exact ⟨by omega, ⟨⟨Gate.inp 1, 0⟩, rfl, by simp [C2]⟩⟩
      · exact ⟨by omega, ⟨⟨Gate.inp 2, 0⟩, rfl, by simp [C2]⟩⟩

/-- **`C2` 在 `{0,1}³` 上算出 `MOD_3`**（8 个点逐一 `decide`）。 -/
theorem C2_correct (x : Fin 3 → Bool) :
    C2.eval (List.ofFn x) = ACC0ModThree.modThreeFn 3 x := by
  revert x
  decide

/-- 点自由版。 -/
theorem C2_correct_all :
    ∀ x : Fin 3 → Bool, C2.eval (List.ofFn x) = ACC0ModThree.modThreeFn 3 x :=
  C2_correct

/-! ## §2 片段是本质的：三元 MOD 门不在 `SmallExactOK` 里 -/

/-- `Gate.mod 3 [0,1,2]`（arity = 3）**不**在 E39 的 `SmallExactOK` 片段内。
    这正是为什么 §1 的反例不与 E49 的片段内结论冲突。 -/
theorem ternary_mod_not_small :
    ¬ (Gate.mod 3 [0, 1, 2]).SmallExactOK := by
  simp [Gate.SmallExactOK]

/-- 因此 `C2` 不在 `SmallGateOK` 片段内：E49 的最小性主张必须带这个前提。 -/
theorem C2_not_smallGateOK : ¬ C2.SmallGateOK := by
  intro h
  have hmem : (⟨Gate.mod 3 [0, 1, 2], 1⟩ : Node) ∈ C2.nodes := by simp [C2]
  exact ternary_mod_not_small (h _ hmem)

/-! ## §3 片段内 depth ≤ 1 不可能

关键结构事实：`depth ≤ 1` + `WellFormed` ⇒ 每个节点的 level = 0 ⇒ 每条引用都要求
存在 level < 0 的节点（不可能）⇒ 所有门的 `refs = []` ⇒ 扇入为 0 ⇒
门只能是 `inp` / `const` / `mod k []`。于是输出只能是常量或单个文字。 -/

/-- 扇入为 0 的门，其求值与值表无关。 -/
theorem gate_eval_nil_refs (x : List Bool) (g : Gate) (h : g.refs = []) (vals : List Bool) :
    g.eval x vals = g.eval x [] := by
  cases g with
  | inp i => rfl
  | const b => rfl
  | and a b => simp [Gate.refs] at h
  | or a b => simp [Gate.refs] at h
  | not a => simp [Gate.refs] at h
  | mod k args =>
      simp only [Gate.refs] at h
      cases h
      simp [Gate.eval]

/-- 所有门 `refs = []` 时，值表就是各门在空表上的求值（与累积器无关）。 -/
theorem foldl_step_map_of_refs_nil (x : List Bool) (ns : List Node) (init : List Bool)
    (h : ∀ n ∈ ns, n.gate.refs = []) :
    ns.foldl (fun a nd => Circuit.step x a nd) init
      = init ++ ns.map (fun n => n.gate.eval x []) := by
  induction ns generalizing init with
  | nil => simp
  | cons n ns ih =>
      rw [List.foldl_cons]
      have hn : n.gate.refs = [] := h n (by simp)
      have hstep : Circuit.step x init n = init ++ [n.gate.eval x []] := by
        simp [Circuit.step, gate_eval_nil_refs x n.gate hn]
      rw [hstep, ih (init ++ [n.gate.eval x []]) (fun m hm => h m (by simp [hm]))]
      simp [List.append_assoc]

/-- `Circuit.vals` 的形状。 -/
theorem vals_eq_map_of_refs_nil (C : Circuit) (h : ∀ n ∈ C.nodes, n.gate.refs = [])
    (x : List Bool) :
    C.vals x = C.nodes.map (fun n => n.gate.eval x []) := by
  have := foldl_step_map_of_refs_nil x C.nodes [] h
  simpa [Circuit.vals] using this

/-- 越界 `getD` 读 `false`。 -/
theorem ofFn_getD_ge (x : Fin 3 → Bool) (i : Nat) (hi : 3 ≤ i) :
    (List.ofFn x).getD i false = false := by
  simp [List.getD_eq_getElem?_getD, Nat.not_lt.mpr hi]

/-- 每个 `refs = []` 的门，作为 `{0,1}³` 上的函数，都不等于 `MOD_3`。
    逐类给出区分点（常量 / 文字 / `mod k []` 恒真）。 -/
theorem gate_nil_refs_ne_modThree (g : Gate) (h : g.refs = []) :
    (fun x : Fin 3 → Bool => g.eval (List.ofFn x) []) ≠
      (fun x : Fin 3 → Bool => ACC0ModThree.modThreeFn 3 x) := by
  intro he
  cases g with
  | inp i =>
      by_cases hi : i < 3
      · -- 取「只把第 i 位点亮」的输入：门输出 true，MOD_3 输出 false（计数 1）
        have hne : ¬ (Gate.eval (List.ofFn (fun j : Fin 3 => decide (j.val = i))) []
              (Gate.inp i) = ACC0ModThree.modThreeFn 3 (fun j : Fin 3 => decide (j.val = i))) := by
          interval_cases i <;> decide
        exact hne (congrFun he _)
      · -- 越界 `inp` 恒 false；取全 1 输入，MOD_3 为 true（计数 3）
        have hne : ¬ (Gate.eval (List.ofFn (fun _ : Fin 3 => true)) [] (Gate.inp i)
              = ACC0ModThree.modThreeFn 3 (fun _ : Fin 3 => true)) := by
          intro hh
          rw [show Gate.eval (List.ofFn (fun _ : Fin 3 => true)) [] (Gate.inp i) = false from by
            simpa [Gate.eval] using
              ofFn_getD_ge (fun _ : Fin 3 => true) i (Nat.le_of_not_lt hi)] at hh
          exact absurd hh (by decide)
        exact hne (congrFun he _)
  | const b =>
      cases b
      · have hne : ¬ (Gate.eval (List.ofFn (fun _ : Fin 3 => false)) [] (Gate.const false)
            = ACC0ModThree.modThreeFn 3 (fun _ : Fin 3 => false)) := by decide
        exact hne (congrFun he _)
      · have hne : ¬ (Gate.eval (List.ofFn (fun j : Fin 3 => decide (j.val = 0))) []
            (Gate.const true) = ACC0ModThree.modThreeFn 3 (fun j : Fin 3 => decide (j.val = 0))) := by
          decide
        exact hne (congrFun he _)
  | and a b => simp [Gate.refs] at h
  | or a b => simp [Gate.refs] at h
  | not a => simp [Gate.refs] at h
  | mod k args =>
      -- `mod k []` 恒真；取计数 1 的输入
      simp only [Gate.refs] at h
      cases h
      have hne : ¬ (Gate.eval (List.ofFn (fun j : Fin 3 => decide (j.val = 0))) []
            (Gate.mod k []) = ACC0ModThree.modThreeFn 3 (fun j : Fin 3 => decide (j.val = 0))) := by
        simp [Gate.eval]
        decide
      exact hne (congrFun he _)

/-- **片段内 depth ≤ 1 不可能**：`WellFormed` + `depth ≤ 1` 的电路算不出 `MOD_3`。
    （不需要 `SmallGateOK`，也不需要 fanin 上界：level 0 已经强迫扇入为 0。） -/
theorem no_depth_one (C : Circuit) (hWF : C.WellFormed) (hd : C.depth ≤ 1)
    (h : ∀ x : Fin 3 → Bool, C.eval (List.ofFn x) = ACC0ModThree.modThreeFn 3 x) : False := by
  -- (i) 所有节点 level = 0，因此所有引用都不可能存在
  have hnoRefs : ∀ n ∈ C.nodes, ∀ i ∈ n.gate.refs, False := by
    intro n hn i hi
    have hlvl : n.level = 0 := by
      have := hWF.2.1 n hn
      omega
    obtain ⟨k, hk, hnk⟩ := List.mem_iff_getElem.mp hn
    have hsome : C.nodes[k]? = some n := by
      rw [List.getElem?_eq_getElem hk, hnk]
    obtain ⟨-, m, -, hml⟩ := hWF.2.2 k n hsome i hi
    omega
  have hnil : ∀ n ∈ C.nodes, n.gate.refs = [] :=
    fun n hn => List.eq_nil_iff_forall_not_mem.mpr (fun i hi => hnoRefs n hn i hi)
  -- (ii) 输出 = 最后一个门在空表上的求值
  cases hrev : C.nodes.reverse with
  | nil =>
      -- 空电路：恒 false，但 MOD_3 在 000 上为 true
      have hnodes : C.nodes = [] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hpt := h (fun _ => false)
      simp [Circuit.eval, Circuit.vals, hnodes] at hpt
      exact absurd hpt (by decide)
  | cons last pre =>
      have hnodes : C.nodes = pre.reverse ++ [last] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hev : ∀ x : Fin 3 → Bool,
          C.eval (List.ofFn x) = last.gate.eval (List.ofFn x) [] := by
        intro x
        have hvals := vals_eq_map_of_refs_nil C hnil (List.ofFn x)
        rw [Circuit.eval, hvals, hnodes, List.map_append, List.map_singleton]
        have hidx : (pre.reverse.map (fun n => n.gate.eval (List.ofFn x) []) ++
            [last.gate.eval (List.ofFn x) []]).length - 1 = pre.reverse.length := by
          simp
        rw [hidx]
        have hidx2 : pre.reverse.length =
            (pre.reverse.map (fun n => n.gate.eval (List.ofFn x) [])).length := by simp
        rw [hidx2, ← Nat.add_zero (pre.reverse.map (fun n => n.gate.eval (List.ofFn x) [])).length,
          ACC0Syntax.getD_append_len]
        simp
      have hlast : last.gate.refs = [] := hnil last (by rw [hnodes]; simp)
      exact gate_nil_refs_ne_modThree last.gate hlast
        (funext fun x => (hev x).symm.trans (h x))

/-! ## §4 与 E49 的 `C3` 对照

`C3` 是 9 节点、depth 4、fanin 2、`SmallGateOK` 的电路。本卡的结果说明：

* `C3` 的深度 4 **不是** `Gate` 语法的无条件下界（§1：depth 2 就够，只要允许
  ternary MOD 门）；
* 在 `SmallGateOK` 片段内，depth 1 肯定不够（§3，机检）；
* depth 2 / 3 在片段内是否可能 —— **本卡未机检**（见 `RESULT_E50.md` 降级清单）。

所以「4 是最小」这句话，目前在机检层面**没有**被支持为定理。已机检的只有：
「无条件下最小深度 ≤ 2」（§1 的 `C2` 达成）与「片段内最小深度 > 1」（§3）。 -/

/-! ## §5 公理足迹自检 -/

#print axioms C2_wf
#print axioms C2_correct
#print axioms ternary_mod_not_small
#print axioms C2_not_smallGateOK
#print axioms gate_eval_nil_refs
#print axioms vals_eq_map_of_refs_nil
#print axioms gate_nil_refs_ne_modThree
#print axioms no_depth_one

end ACC0ModThreeDepthMinimal
end PvsNP
