/-
  PvsNP/ACC0Concrete.lean  —  W1：ACC⁰ 的**具体语法**（把 `RouteWilliams3.CircuitClass` 的语义占位换成真电路）

  `PvsNP/RouteWilliams3.lean` 里的 `CircuitClass` 只有一个抽象类型 `Circuit : Nat → Type`
  和四条字段，文件头自己写着「ACC⁰ 的语法没有形式化」。本文件补的就是这一层：

  * `Gate n d`：常数深度门集 —— `andG / orG / notG / modG (模 m ≥ 2) / inpG`；
  * `Circuit n d`：按层组织的门表（每层内按顺序累积，门引用此前已算出的值）；
  * `eval` / `size` / `truthTable`；
  * **真值表语义的两个主引理**：
      `truthTable_length : (truthTable c).length = 2 ^ n`
      `truthTable_getElem : (truthTable c)[i] = eval c (bitsOf n i)`（`i < 2^n`）
    这是 `CircuitClass` 占位版本里明确缺失的那条「第 i 位 = 第 i 个赋值上的 eval」。
  * `toCircuitClass d`：把这些打包成 `RouteWilliams3.CircuitClass` 的实例。

  语义约定（写清楚，避免「假电路」）：
  * 层号 0 通常放 `inpG`，但 `inpG` 在任意层都直接读输入串 `x`（不读前层）；
  * 同一层内按列表顺序求值，第 k 个门可以引用本层更早的门（拓扑序累积）；
  * 输出 = 最后一个门的值；空电路输出 `false`；
  * 越界引用读 `false`（`List.getD`），不引入 partial。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.BitsOfN
import PvsNP.RouteWilliams3

set_option linter.unusedVariables false

namespace PvsNP
namespace ACC0Concrete

open PvsNP.BitsOfN (bitsOf getD_getElem)

/-! ## §1 门：深度参数化的具体语法 -/

/-- 常数深度电路的六类门（这里五类 + 输入）。

    * `andG a b` / `orG a b` / `notG a`：操作数是「此前已算出的值」的下标；
    * `modG m hm args`：`args` 里真值个数 ≡ 0 (mod m)，`m ≥ 2` 由 `hm` 保证；
    * `inpG i`：直接读输入第 `i` 位（`i : Fin n`，长度安全）。

    `d` 是这条门所在电路的深度预算；门本身不携带层号（层由 `Circuit.layers` 给出）。 -/
inductive Gate (n d : Nat) : Type
  | andG (a b : Nat)
  | orG (a b : Nat)
  | notG (a : Nat)
  | modG (m : Nat) (hm : 2 ≤ m) (args : List Nat)
  | inpG (i : Fin n)

namespace Gate

/-- 取下标 `k` 处的值（越界读 `false`）。 -/
def bit (vals : List Bool) (k : Nat) : Bool := vals.getD k false

/-- 单个门的求值：`x` 是输入串，`vals` 是此前已算出的值表（下标 = 节点编号）。 -/
def eval {n d : Nat} (x vals : List Bool) : Gate n d → Bool
  | andG a b => bit vals a && bit vals b
  | orG a b => bit vals a || bit vals b
  | notG a => !bit vals a
  | modG m _ args =>
      decide ((args.map (fun i => if bit vals i then 1 else 0)).sum % m = 0)
  | inpG i => x.getD i.val false

end Gate

/-! ## §2 电路：按层组织 + 层内拓扑序 -/

/-- 一个 `n` 输入、深度预算 `d` 的电路：`layers` 是逐层的门表。 -/
structure Circuit (n d : Nat) where
  layers : List (List (Gate n d))

namespace Circuit

/-- 规模：门的总数。 -/
def size {n d : Nat} (c : Circuit n d) : Nat :=
  (c.layers.map (fun l => l.length)).sum

/-- 实际层数。 -/
def depth {n d : Nat} (c : Circuit n d) : Nat := c.layers.length

/-- 深度预算成立：实际层数 ≤ `d + 1`（输入层 + `d` 个门层）。 -/
def DepthOK {n d : Nat} (c : Circuit n d) : Prop := c.layers.length ≤ d + 1

/-- 逐层折出值表：每层内从左到右累积（门可引用本层更早的门）。 -/
def foldLayers {n d : Nat} (x : List Bool) :
    List (List (Gate n d)) → List Bool → List Bool
  | [], vals => vals
  | layer :: rest, vals =>
      foldLayers x rest (layer.foldl (fun acc g => acc ++ [Gate.eval x acc g]) vals)

/-- 电路求值：最后一层的最后一个门；空电路为 `false`。 -/
def eval {n d : Nat} (c : Circuit n d) (x : List Bool) : Bool :=
  (foldLayers x c.layers []).getLastD false

end Circuit

/-! ## §3 真值表与两位语义 -/

/-- 真值表：第 `i` 项 = 在 `bitsOf n i`（LSB 在前）这个输入上的取值。 -/
def truthTable {n d : Nat} (c : Circuit n d) : List Bool :=
  (List.finRange (2 ^ n)).map (fun i => Circuit.eval c (bitsOf n i.val))

/-- **主引理 1**：真值表长度恰为 `2^n`。 -/
theorem truthTable_length {n d : Nat} (c : Circuit n d) :
    (truthTable c).length = 2 ^ n := by
  simp [truthTable]

/-- `getD` 形式的下标语义：`i < 2^n` 时第 `i` 位就是在 `bitsOf n i` 上的求值。 -/
theorem truthTable_getD {n d : Nat} (c : Circuit n d) {i : Nat} (hi : i < 2 ^ n) :
    (truthTable c).getD i false = Circuit.eval c (bitsOf n i) := by
  have hlen : i < (truthTable c).length := by
    rw [truthTable_length]; exact hi
  rw [getD_getElem _ hlen]
  simp [truthTable, List.getElem_map, List.getElem_finRange]

/-- **主引理 2**（`getElem` 形式，即任务书里的 `truthTable c[i] = eval c (bitsOf i)`）。 -/
theorem truthTable_getElem {n d : Nat} (c : Circuit n d) (i : Nat) (hi : i < 2 ^ n) :
    (truthTable c)[i]'(by rw [truthTable_length]; exact hi) =
      Circuit.eval c (bitsOf n i) := by
  have hlen : i < (truthTable c).length := by
    rw [truthTable_length]; exact hi
  exact (getD_getElem _ hlen).symm.trans (truthTable_getD c hi)

/-! ## §4 `#eval` 实测：n = 2 的同或（XNOR） -/

/-- `(x0 ∧ x1) ∨ (¬x0 ∧ ¬x1)`，深度 2（输入层 + 2 个门层）。

    层 0：`[x0, x1]`                      下标 0,1
    层 1：`[x0∧x1, ¬x0, ¬x1]`             下标 2,3,4
    层 2：`[¬x0∧¬x1, (x0∧x1)∨(¬x0∧¬x1)]` 下标 5,6（6 是输出） -/
def xnorCircuit : Circuit 2 2 where
  layers :=
    [ [Gate.inpG (0 : Fin 2), Gate.inpG (1 : Fin 2)]
    , [Gate.andG 0 1, Gate.notG 0, Gate.notG 1]
    , [Gate.andG 3 4, Gate.orG 2 5] ]

-- 真值表应为 [true, false, false, true]
#eval truthTable xnorCircuit

-- 规模与层数
#eval (xnorCircuit.size, xnorCircuit.depth)

-- 逐位对照：手算 XNOR
#eval (List.finRange 4).map (fun i =>
  let x := bitsOf 2 i.val
  let a := x.getD 0 false
  let b := x.getD 1 false
  (Circuit.eval xnorCircuit x) == (a == b))

/-! ## §5 打包成 `RouteWilliams3.CircuitClass` -/

/-- 把本文件的具体语法装进 Williams 路线的语义接口。

    注意 `CircuitClass.eval` 的输入是任意 `List Bool`（接口不强制长度），
    这里逐字沿用 `Circuit.eval`；长度正确性由使用方（`Satisfiable` / `SubsetC`）保证。 -/
def toCircuitClass (d : Nat) : RouteWilliams3.CircuitClass where
  Circuit := fun n => Circuit n d
  size := fun _ c => c.size
  eval := fun _ c x => c.eval x
  truthTable := fun _ c => truthTable c
  truthTable_length := fun _ c => truthTable_length c

end ACC0Concrete
end PvsNP
