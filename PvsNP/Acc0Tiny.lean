/-
  PvsNP/Acc0Tiny.lean — n = 2 的小型 ACC⁰ 精确下界实验台（RESULT_UNA §D 的机器部分）

  把 "ACC⁰ 下界" 缩到最小可判决实例 —— 2 个输入、4 个赋值、16 个布尔函数，
  规模 ≤ 3 的电路，门种 {AND, OR, NOT, MOD_3}、扇入 ≤ 2。规模 = 门数。

  本文件给出的是 **真实数字**（`#eval` 穷举 / `by decide`），不是渐近口号：

  * `AND₂` 的最小规模；
  * `XOR₂ = PARITY₂` 在 {AND, OR, NOT} 下的最小规模；
  * 加入 MOD_3 门后该最小规模是否下降；
  * 16 个函数里，规模 ≤ 1 / ≤ 2 / ≤ 3 各能实现几个（两种字母表都算）；
  * 主定理（可判定版）：任何规模 ≤ 2 的电路（含 MOD_3）都算不出 XOR₂。

  ## 编码约定（写清楚，避免空真）

  * 电路 = 门列表，第 i 个门（0 起）可引用源 0,1（输入 x₀,x₁）与门 0..i-1，
    生成时宽度直接取 `2+i`，所以列表顺序就是拓扑序；输出 = 最后一个门的值。
  * 规模 0 的电路按约定输出常量 `false`（`evalGs [] = false`），文档标明。
  * `MOD_3` 取扇入 2 的语义：真值个数 ≡ 0 (mod 3)，两输入时只有 00 为真，即 NOR。
    （与 E37 `ACC0ModThreeSmall` 的 arity-2 结论一致；本文件独立重算。）
  * 这是 **n = 2 的穷举**，不能推广；价值在于给新下界想法一个便宜的反例台。

  零 sorry / 零 admit / 零新 axiom / 零 `native_decide`；只用 `by decide` 在有限可判目标上。
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace PvsNP
namespace Acc0Tiny

/-! ## §1 16 个二元布尔函数 -/

/-- 2 输入布尔函数：4 个赋值上的真值表。 -/
abbrev Fun2 := Fin 4 → Bool

/-- 第 1 个输入位（p ≥ 2）。 -/
def aOf (p : Fin 4) : Bool := decide (2 ≤ p.val)

/-- 第 2 个输入位（p 为奇数）。 -/
def bOf (p : Fin 4) : Bool := decide (p.val % 2 = 1)

def and2 : Fun2 := fun p => aOf p && bOf p
def or2 : Fun2 := fun p => aOf p || bOf p
/-- XOR₂ = PARITY₂（2 输入时二者是同一个函数）。 -/
def xor2 : Fun2 := fun p => aOf p != bOf p

/-- 真值表键，用来去重 / 计数。 -/
def fnKey (f : Fun2) : List Bool := [f 0, f 1, f 2, f 3]

/-- 全部 16 个二元布尔函数（按 4 位真值表编码，低位对 p=0）。 -/
def allFun2 : List Fun2 :=
  (List.range 16).map fun k =>
    (fun p : Fin 4 => decide ((k / 2 ^ p.val) % 2 = 1) : Fun2)

/-! ## §2 门与电路（列表编码，天然是 DAG 的拓扑序） -/

/-- 引用用 `Nat`；合法性由生成器（宽度 `w`）保证，不需要单独 WF 证明。 -/
inductive Gate where
  | and (a b : Nat)
  | or (a b : Nat)
  | not (a : Nat)
  | mod3 (a b : Nat)
deriving DecidableEq, Repr

/-- 燃料式求值：`s` 是源下标（0,1 = 输入；k+2 = 第 k 个门）。 -/
def srcVal (gs : List Gate) (x0 x1 : Bool) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, s =>
    match s with
    | 0 => x0
    | 1 => x1
    | k + 2 =>
      match gs[k]? with
      | none => false
      | some (Gate.and a b) => srcVal gs x0 x1 f a && srcVal gs x0 x1 f b
      | some (Gate.or a b) => srcVal gs x0 x1 f a || srcVal gs x0 x1 f b
      | some (Gate.not a) => !srcVal gs x0 x1 f a
      | some (Gate.mod3 a b) =>
          ((srcVal gs x0 x1 f a).toNat + (srcVal gs x0 x1 f b).toNat) % 3 == 0

/-- 电路输出 = 最后一个门；空电路按约定取 `false`。 -/
def evalGs (gs : List Gate) (x0 x1 : Bool) : Bool :=
  match gs with
  | [] => false
  | _ => srcVal gs x0 x1 (gs.length + 1) (gs.length + 1)

def evalFun (gs : List Gate) : Fun2 := fun p => evalGs gs (aOf p) (bOf p)

/-! ## §3 穷举：规模 n 的全部合法电路 -/

/-- 宽度为 `w` 的一层可用门。 -/
def gatesAt (w : Nat) (withMod : Bool) : List Gate :=
  (List.range w).flatMap (fun a =>
      (List.range w).map fun b => Gate.and a b)
  ++ (List.range w).flatMap (fun a =>
      (List.range w).map fun b => Gate.or a b)
  ++ (List.range w).map (fun a => Gate.not a)
  ++ (if withMod then
        (List.range w).flatMap fun a =>
          (List.range w).map fun b => Gate.mod3 a b
      else [])

/-- 恰好 n 个门的全部电路（第 i 个门宽度 2+i，所以只用引用更早的源）。 -/
def circs : Nat → Bool → List (List Gate)
  | 0, _ => [[]]
  | n + 1, m => (circs n m).flatMap fun gs => (gatesAt (2 + n) m).map fun g => gs ++ [g]

/-- 规模恰好 n 的电路里，是否存在算出 `target` 的。 -/
def realizedAt (n : Nat) (withMod : Bool) (target : Fun2) : Bool :=
  (circs n withMod).any fun gs => evalFun gs == target

/-- 最小规模（找不到 → none）。 -/
def minSize? (maxN : Nat) (withMod : Bool) (target : Fun2) : Option Nat :=
  (List.range (maxN + 1)).findSome? fun n =>
    if realizedAt n withMod target then some n else none

/-- 规模 ≤ maxN 能实现的**不同函数个数**。 -/
def distinctUpTo (maxN : Nat) (withMod : Bool) : Nat :=
  ((List.range (maxN + 1)).flatMap fun n =>
      (circs n withMod).map fun gs => fnKey (evalFun gs)).dedup.length

/-! ## §4 数字（本文件的交付物） -/

-- 16 个函数的真值表键（核账用）
#eval allFun2.map fnKey

-- AND₂ 的最小规模：预期 1（两种字母表都应给 1）
#eval ("AND2 plain", minSize? 3 false and2)
#eval ("AND2 withMod3", minSize? 3 true and2)

-- XOR₂ = PARITY₂ 在 {AND, OR, NOT} 下的最小规模
#eval ("XOR2 plain", minSize? 4 false xor2)

-- 加 MOD_3 后是否变小
#eval ("XOR2 withMod3", minSize? 4 true xor2)

-- 三档计数：{AND,OR,NOT} 字母表（16 个函数里能实现几个）
#eval ("counts plain (<=1,<=2,<=3)",
  (distinctUpTo 1 false, distinctUpTo 2 false, distinctUpTo 3 false))

-- 三档计数：加 MOD_3 的 ACC⁰ 字母表
#eval ("counts withMod3 (<=1,<=2,<=3)",
  (distinctUpTo 1 true, distinctUpTo 2 true, distinctUpTo 3 true))

-- 各规模电路条数（穷举空间大小，可核）
#eval ("circuit counts plain n=0..4", (List.range 5).map fun n => (circs n false).length)
#eval ("circuit counts withMod3 n=0..4", (List.range 5).map fun n => (circs n true).length)

/-! ## §5 主定理（可判定版）：规模 ≤ 2 的电路算不出 XOR₂ -/

set_option maxRecDepth 400000 in
/-- **主定理**：任何规模 n ∈ {0,1,2} 的电路（含 MOD_3 门）都不等于 XOR₂。
    `circs n true` 按构造枚举了规模恰好 n 的全部合法电路（门 i 宽度 2+i），
    所以这条就是 "∀ c : Circuit, size c ≤ 2 → eval c ≠ xor2" 的穷举版。 -/
theorem xor2_needs_three :
    ∀ n ∈ List.range 3, ∀ gs ∈ circs n true, evalFun gs ≠ xor2 := by
  decide

/-- 规模 1 见证：AND₂ 一个门就够（所以 §4 的 "min = 1" 不空）。 -/
theorem and2_size1 : evalFun [Gate.and 0 1] = and2 := by
  decide

/-- 规模 3 见证（用 MOD_3 当 NOR）：
    XOR₂ = NOR(AND(x₀,x₁), NOR(x₀,x₁))。 -/
theorem xor2_with_mod3_size3 :
    evalFun [Gate.and 0 1, Gate.mod3 0 1, Gate.mod3 2 3] = xor2 := by
  decide

/-- 规模 4 见证（{AND,OR,NOT} 字母表够用）：
    XOR₂ = AND(x₀∨x₁, ¬(x₀∧x₁))，四门。 -/
theorem xor2_plain_size4 :
    evalFun [Gate.or 0 1, Gate.and 0 1, Gate.not 3, Gate.and 2 4] = xor2 := by
  decide

set_option maxRecDepth 400000 in
/-- 同口径的纯 Bool 复算（便于审计：全枚举结果为 true）。 -/
theorem xor2_no_small_check :
    (List.range 3).all (fun n =>
      (circs n true).all fun gs => !(evalFun gs == xor2)) = true := by
  decide

end Acc0Tiny
end PvsNP
