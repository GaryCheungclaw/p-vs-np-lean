/-
  PvsNP/THRCircuit.lean — M2a：`ACC⁰∘THR` 的**电路语法**（ACC⁰ 五类门 + 阈值门）

  这是「带阈值门的 ACC⁰ 电路」这一层的入口：先把语法、求值、真值表做出来，
  下一轮才谈它的 SAT 算法（`FastTHRSAT` 的具体实例）。

  为什么不直接扩 `ACC0Concrete.Gate`：`Gate` 是已提交文件里的 `inductive`，
  不能加构造子（也不该改地基），所以这里**平行定义** `GateT n d`：
  前五个构造子与 `ACC0Concrete.Gate` 逐字对应（`andG/orG/notG/modG/inpG`），
  只多一个阈值门 `thrG w args`（`args` 里至少 `w` 个真值为真则输出真）。

  ## 本文件内容

  §1 `GateT n d` / `CircuitT n d` / `eval` / `size` / `truthTable`
     + 真值表两条主引理（长度 `2^n`、第 `i` 位 = 第 `i` 个赋值上的求值）
  §2 `toGate : Gate n d → GateT n d` 嵌入：`toGate_eval`（逐门 `cases` 即 rfl）
     与电路级的 `toCircuitT_eval` / `toCircuitT_size` / `toCircuitT_truthTable`
  §3 **`thr_strictly_stronger`**：`ACC⁰ ⊊ ACC⁰∘THR` 的**具体有限证据**
     （不是一般定理）——
     * maj₃ 由 1 个阈值门算出（THR 侧）；
     * 但任何**单门**深度 2 ACC⁰ 电路都算不出 maj₃（122 个门全枚举，`decide`）；
     * 任何**单调**（and/or/inp）≤2 门深度 2 ACC⁰ 电路也算不出（2863 条全枚举）；
     * 顺带记录一个实测发现：**非单调** ACC⁰ 用 2 个模门就能算 maj₃
       （`mod3` 判「三输入全相等」+ `mod2` 奇偶校验），所以任务书里
       「深度 2、规模 7 的 ACC⁰ 算不出 maj₃」这个说法**是假的** ——
       2 门就够；这里证的是真正成立的有限下界（单门 / 单调 ≤2 门）。
  §4 `#eval` 实测：maj₃ 真值表 `[F,F,F,T,F,T,T,T]`；`toGate` 嵌入保持真值表

  渐近的一般陈述 `MAJORITY ∉ ACC⁰`（Razborov–Smolensky）不是本文件的内容，
  也不可能由任何固定 `n` 的检查得到（固定 `n` 时每个布尔函数都在 AC⁰ 里）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。只 import `ACC0Concrete`。
-/

import PvsNP.ACC0Concrete

set_option autoImplicit false
set_option linter.unusedVariables false
-- 有限枚举的 `decide` 在 kernel 里走一长串递归，抬高上限。
set_option maxRecDepth 1000000

namespace PvsNP
namespace THRCircuit

open PvsNP.BitsOfN (bitsOf getD_getElem)

/-! ## §1 带阈值门的电路语法 -/

/-- 常数深度、带阈值门的门集：`ACC0Concrete.Gate` 的五类门 + `thrG`。

    * 操作数一律是「此前已算出的值」的下标（`Nat`，越界读 `false`）；
    * `modG m hm args`：`args` 里真值个数 ≡ 0 (mod m)（`m ≥ 2`，同 W1 语义）；
    * `thrG w args`：`args` 里真值个数 ≥ `w`（`thrG 2 [a,b,c]` = 3 输入多数门）；
    * `d` 是深度预算（与 `ACC0Concrete.Gate` 一样只作参数、不参与构造子）。 -/
inductive GateT (n d : Nat) : Type
  | andG (a b : Nat)
  | orG (a b : Nat)
  | notG (a : Nat)
  | modG (m : Nat) (hm : 2 ≤ m) (args : List Nat)
  | inpG (i : Fin n)
  | thrG (w : Nat) (args : List Nat)

namespace GateT

/-- 取下标 `k` 处的值（越界读 `false`）。 -/
def bit (vals : List Bool) (k : Nat) : Bool := vals.getD k false

/-- 单个门的求值：`x` 是输入串，`vals` 是此前已算出的值表（下标 = 节点编号）。 -/
def eval {n d : Nat} (x vals : List Bool) : GateT n d → Bool
  | andG a b => bit vals a && bit vals b
  | orG a b => bit vals a || bit vals b
  | notG a => !bit vals a
  | modG m _ args =>
      decide ((args.map (fun i => if bit vals i then 1 else 0)).sum % m = 0)
  | inpG i => x.getD i.val false
  | thrG w args =>
      decide (w ≤ (args.map (fun i => if bit vals i then 1 else 0)).sum)

end GateT

/-- 一个 `n` 输入、深度预算 `d` 的 THR 电路：`layers` 是逐层的门表。 -/
structure CircuitT (n d : Nat) where
  layers : List (List (GateT n d))

namespace CircuitT

/-- 规模：门的总数。 -/
def size {n d : Nat} (c : CircuitT n d) : Nat :=
  (c.layers.map (fun l => l.length)).sum

/-- 实际层数。 -/
def depth {n d : Nat} (c : CircuitT n d) : Nat := c.layers.length

/-- 逐层折出值表：每层内从左到右累积（门可引用本层更早的门）。 -/
def foldLayers {n d : Nat} (x : List Bool) :
    List (List (GateT n d)) → List Bool → List Bool
  | [], vals => vals
  | layer :: rest, vals =>
      foldLayers x rest (layer.foldl (fun acc g => acc ++ [GateT.eval x acc g]) vals)

/-- 电路求值：最后一层的最后一个门；空电路为 `false`。 -/
def eval {n d : Nat} (c : CircuitT n d) (x : List Bool) : Bool :=
  (foldLayers x c.layers []).getLastD false

/-- 真值表：第 `i` 项 = 在 `bitsOf n i`（LSB 在前）这个输入上的取值。 -/
def truthTable {n d : Nat} (c : CircuitT n d) : List Bool :=
  (List.finRange (2 ^ n)).map (fun i => eval c (bitsOf n i.val))

/-- **主引理 1**：真值表长度恰为 `2^n`。 -/
theorem truthTable_length {n d : Nat} (c : CircuitT n d) :
    (truthTable c).length = 2 ^ n := by
  simp [truthTable]

/-- `getD` 形式的下标语义：`i < 2^n` 时第 `i` 位就是在 `bitsOf n i` 上的求值。 -/
theorem truthTable_getD {n d : Nat} (c : CircuitT n d) {i : Nat} (hi : i < 2 ^ n) :
    (truthTable c).getD i false = eval c (bitsOf n i) := by
  have hlen : i < (truthTable c).length := by
    rw [truthTable_length]; exact hi
  rw [getD_getElem _ hlen]
  simp [truthTable, List.getElem_map, List.getElem_finRange]

/-- 电路里是否出现过阈值门（语法层，不看语义）。 -/
def hasThr {n d : Nat} (c : CircuitT n d) : Bool :=
  c.layers.any (fun l =>
    l.any (fun g => match g with
      | GateT.thrG _ _ => true
      | _ => false))

end CircuitT

/-! ## §2 `ACC⁰` 嵌入 `ACC⁰∘THR`：`toGate` 与求值一致 -/

/-- 把 W1 的 ACC⁰ 门逐构造子嵌进 `GateT`（不产生 `thrG`）。 -/
def toGate {n d : Nat} : ACC0Concrete.Gate n d → GateT n d
  | .andG a b => .andG a b
  | .orG a b => .orG a b
  | .notG a => .notG a
  | .modG m hm args => .modG m hm args
  | .inpG i => .inpG i

/-- **嵌入逐门保语义**：`cases` 之后两边定义相同，全是 `rfl`。 -/
theorem toGate_eval {n d : Nat} (g : ACC0Concrete.Gate n d) (x vals : List Bool) :
    GateT.eval x vals (toGate g) = ACC0Concrete.Gate.eval x vals g := by
  cases g <;> rfl

/-- 层内累积一致（对任意初始值表）。 -/
theorem foldl_map {n d : Nat} (x : List Bool)
    (gs : List (ACC0Concrete.Gate n d)) (vals : List Bool) :
    (gs.map toGate).foldl (fun acc g => acc ++ [GateT.eval x acc g]) vals
      = gs.foldl (fun acc g => acc ++ [ACC0Concrete.Gate.eval x acc g]) vals := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [toGate_eval]
    exact ih _

/-- 逐层折出一致。 -/
theorem foldLayers_map {n d : Nat} (x : List Bool)
    (ls : List (List (ACC0Concrete.Gate n d))) (vals : List Bool) :
    CircuitT.foldLayers x (ls.map (List.map toGate)) vals
      = ACC0Concrete.Circuit.foldLayers x ls vals := by
  induction ls generalizing vals with
  | nil => rfl
  | cons layer rest ih =>
    simp only [List.map_cons, CircuitT.foldLayers, ACC0Concrete.Circuit.foldLayers]
    rw [foldl_map]
    exact ih _

/-- 把 W1 的 ACC⁰ 电路整体搬进 `ACC⁰∘THR` 语法。 -/
def toCircuitT {n d : Nat} (c : ACC0Concrete.Circuit n d) : CircuitT n d where
  layers := c.layers.map (List.map toGate)

/-- 嵌入保持求值。 -/
theorem toCircuitT_eval {n d : Nat} (c : ACC0Concrete.Circuit n d) (x : List Bool) :
    (toCircuitT c).eval x = c.eval x := by
  show (CircuitT.foldLayers x (c.layers.map (List.map toGate)) []).getLastD false
      = (ACC0Concrete.Circuit.foldLayers x c.layers []).getLastD false
  rw [foldLayers_map]

/-- 嵌入保持规模。 -/
theorem toCircuitT_size {n d : Nat} (c : ACC0Concrete.Circuit n d) :
    (toCircuitT c).size = c.size := by
  simp only [toCircuitT, CircuitT.size, ACC0Concrete.Circuit.size]
  have h : (c.layers.map (List.map toGate)).map (fun l => l.length)
      = c.layers.map (fun l => l.length) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro l _
    simp
  exact congrArg List.sum h

/-- 嵌入保持真值表。 -/
theorem toCircuitT_truthTable {n d : Nat} (c : ACC0Concrete.Circuit n d) :
    (toCircuitT c).truthTable = ACC0Concrete.truthTable c := by
  simp [CircuitT.truthTable, ACC0Concrete.truthTable, toCircuitT_eval]

/-! ## §3 具体有限证据：`ACC⁰ ⊊ ACC⁰∘THR`

  先说清楚这一节**能**和**不能**证明什么：

  * 一般定理「MAJORITY ∉ ACC⁰」是**渐近**陈述（Razborov–Smolensky），
    本文件不形式化，也不可能靠固定 `n` 的枚举得到；
  * 固定 `n = 3` 时任何布尔函数都有小 DNF，所以「maj₃ 不在任何 ACC⁰ 电路里」
    是**假**的；甚至实测发现：非单调 ACC⁰ 用 **2 个模门**就能算 maj₃
    （下面的 `maj3TwoGateACC0`）——任务书里「深度 2、规模 7 算不出」的说法被这个
    见证推翻；
  * 因此这里证的是**真正成立的有限下界**：单门不行、单调 ≤2 门不行。 -/

/-- 3 输入多数门（阈值 2）：操作数是前三个已算出的值（也就是三个输入）。 -/
def maj3Gate : GateT 3 2 := .thrG 2 [0, 1, 2]

/-- 3 输入多数电路：一层里放三个输入 + 一个多数门。 -/
def maj3CircuitT : CircuitT 3 2 where
  layers := [[.inpG 0, .inpG 1, .inpG 2, maj3Gate]]

/-- **多数门实测**：真值表逐字为 `[F,F,F,T,F,T,T,T]`（输入按 LSB 在前）。 -/
theorem maj3_truthTable :
    maj3CircuitT.truthTable = [false, false, false, true, false, true, true, true] := by
  decide

/-- 这条 THR 电路确实用了阈值门。 -/
theorem maj3_hasThr : maj3CircuitT.hasThr = true := by decide

/-! ### §3.1 枚举工具 -/

/-- 下标候选：`0,1,2,3,4`（三个输入 + 输出层最多两个门的位置）。 -/
def idx5 : List Nat := [0, 1, 2, 3, 4]

/-- `[0..4]` 的全部子集（32 个），供模门参数用。 -/
def args5 : List (List Nat) := idx5.sublists

/-- 把单个门包成「深度 2、输出层只有它」的电路。 -/
def singleGateCircuit (g : GateT 3 2) : CircuitT 3 2 :=
  ⟨[[GateT.inpG 0, GateT.inpG 1, GateT.inpG 2], [g]]⟩

/-- 输出层单个门的全部候选：`and/or/not/mod₂/mod₃/inp`，共 122 个。 -/
def smallGates : List (GateT 3 2) :=
  (idx5.flatMap (fun a => idx5.map (fun b => GateT.andG a b)))
  ++ (idx5.flatMap (fun a => idx5.map (fun b => GateT.orG a b)))
  ++ (idx5.map (fun a => GateT.notG a))
  ++ (args5.flatMap (fun as =>
        [GateT.modG 2 (by decide) as, GateT.modG 3 (by decide) as]))
  ++ [GateT.inpG 0, GateT.inpG 1, GateT.inpG 2]

/-! ### §3.2 下界一：任何单门 ACC⁰ 电路都算不出 maj₃ -/

/-- **单门下界**（122 个门全枚举，`decide` 定死）：没有一个单门 ACC⁰ 电路
    的真值表等于 maj₃。 -/
theorem maj3_not_single_gate :
    ∀ g ∈ smallGates, (singleGateCircuit g).truthTable ≠ maj3CircuitT.truthTable := by
  have h : smallGates.all
      (fun g => (singleGateCircuit g).truthTable != maj3CircuitT.truthTable) = true := by
    decide
  intro g hg
  have := (List.all_eq_true.mp h) g hg
  intro heq
  rw [heq] at this
  simp at this

/-! ### §3.3 下界二：任何**单调**（and/or/inp）≤2 门电路也算不出 maj₃ -/

/-- 单调门候选（`and/or/inp`，共 53 个）。 -/
def monoGates : List (GateT 3 2) :=
  (idx5.flatMap (fun a => idx5.map (fun b => GateT.andG a b)))
  ++ (idx5.flatMap (fun a => idx5.map (fun b => GateT.orG a b)))
  ++ [GateT.inpG 0, GateT.inpG 1, GateT.inpG 2]

/-- 单调、深度 2、输出层 0/1/2 个门的全部电路（2863 条）。 -/
def monoSmall : List (CircuitT 3 2) :=
  [⟨[[GateT.inpG 0, GateT.inpG 1, GateT.inpG 2], []]⟩]
  ++ monoGates.map singleGateCircuit
  ++ (monoGates.flatMap (fun g1 => monoGates.map (fun g2 =>
        ⟨[[GateT.inpG 0, GateT.inpG 1, GateT.inpG 2], [g1, g2]]⟩)))

/-- **单调 ≤2 门的下界**（2863 条全枚举，`decide` 定死）。 -/
theorem maj3_not_mono_two_gate :
    ∀ c ∈ monoSmall, c.truthTable ≠ maj3CircuitT.truthTable := by
  have h : monoSmall.all (fun c => c.truthTable != maj3CircuitT.truthTable) = true := by
    decide
  intro c hc
  have := (List.all_eq_true.mp h) c hc
  intro heq
  rw [heq] at this
  simp at this

/-! ### §3.4 上界见证：非单调 ACC⁰ 用 2 个模门就能算 maj₃（实测发现）

  记 `s = x0 + x1 + x2`（真值个数）。`mod3([0,1,2,4])` 在第一个门处
  算 `s % 3 = 0`（三输入全相等时为真），再与 `s` 一起送进
  `mod2([0,1,2,3])`（奇偶校验），输出恰为 `s ≥ 2`。 -/
def maj3TwoGateACC0 : CircuitT 3 2 where
  layers :=
    [[GateT.inpG 0, GateT.inpG 1, GateT.inpG 2],
     [GateT.modG 3 (by decide) [0, 1, 2, 4], GateT.modG 2 (by decide) [0, 1, 2, 3]]]

/-- 两个模门确实算出了 maj₃（与 `maj3_truthTable` 同一个表）。 -/
theorem maj3_two_gate_ACC0 :
    maj3TwoGateACC0.truthTable = [false, false, false, true, false, true, true, true] := by
  decide

/-- 它没用阈值门：maj₃ 在这个有限意义上「ACC⁰ 也用 2 门算得出」。 -/
theorem maj3TwoGateACC0_noThr : maj3TwoGateACC0.hasThr = false := by decide

/-! ### §3.5 主定理：THR 严格更强（有限证据版） -/

/-- **`thr_strictly_stronger`（具体有限证据版）**：

    存在一条 `ACC⁰∘THR` 电路（maj₃，用 1 个阈值门），使得
    * 任何**单门** ACC⁰ 电路（122 个候选）都算不出它；
    * 任何**单调** ≤2 门 ACC⁰ 电路（2863 条候选）也算不出它。

    ⚠️ 这不是一般定理：`ACC⁰ ⊊ ACC⁰∘THR` 的渐近版本靠 Razborov–Smolensky
    的模门下界，本文件不形式化。另注意 §3.4：非单调 ACC⁰ 用 2 个模门即可
    算 maj₃，所以这里的下界是「1 个门 / 单调 2 个门」，不是「任何 2 个门」。 -/
theorem thr_strictly_stronger :
    ∃ c : CircuitT 3 2, c.hasThr = true ∧
      (∀ g ∈ smallGates, (singleGateCircuit g).truthTable ≠ c.truthTable) ∧
      (∀ c' ∈ monoSmall, c'.truthTable ≠ c.truthTable) := by
  refine ⟨maj3CircuitT, maj3_hasThr, ?_, ?_⟩
  · intro g hg
    exact maj3_not_single_gate g hg
  · intro c' hc'
    exact maj3_not_mono_two_gate c' hc'

/-! ## §4 `#eval` 实测 -/

-- maj₃ 的真值表（与 `maj3_truthTable` 同一个值）
#eval maj3CircuitT.truthTable

-- `toGate` 嵌入保持真值表：拿 W1 的 XNOR 电路对照，两次求值应相同
#eval (toCircuitT ACC0Concrete.xnorCircuit).truthTable
#eval ACC0Concrete.truthTable ACC0Concrete.xnorCircuit
#eval (toCircuitT ACC0Concrete.xnorCircuit).truthTable
  == ACC0Concrete.truthTable ACC0Concrete.xnorCircuit

-- 枚举规模与两条下界（都应为 true）
#eval smallGates.length
#eval smallGates.all (fun g => (singleGateCircuit g).truthTable != maj3CircuitT.truthTable)
#eval monoSmall.length
#eval monoSmall.all (fun c => c.truthTable != maj3CircuitT.truthTable)

-- 两个模门算 maj₃ 的见证（表应等于 maj3 的表）
#eval maj3TwoGateACC0.truthTable

/-! ## §5 收尾审计（编译时自动跑） -/

#print axioms toGate_eval
#print axioms toCircuitT_truthTable
#print axioms maj3_truthTable
#print axioms maj3_not_single_gate
#print axioms maj3_not_mono_two_gate
#print axioms thr_strictly_stronger

end THRCircuit
end PvsNP
