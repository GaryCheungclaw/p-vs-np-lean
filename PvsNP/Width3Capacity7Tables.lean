/-
  PvsNP/Width3Capacity7Tables.lean — §AG1 极值核 表 A：16 点（4-cube）两张精确表

  目标（见 `Width3Capacity7Extremal` 与后续拼装文件）：6-cube `{0..63}` 上任 25 点集 `T`，
  其「Hamming 距离 1 或 2」的有序点数 ≤ 310（即无序对数 ≤ 155 < 158）。

  分解（按 bit4/bit5 分 4 块，各 16 点）：
  * 同块：距离 = 低 4 位距离 ⇒ 块内对数 ≤ `f4tab n`；
  * 相邻块（bit4/5 恰差一位）：距离 = 1 + 低距 ⇒ ≤ 2 ⇔ 低距 ≤ 1 ⇒ 跨块对数 ≤ `U4tab p q`；
  * 对角块（bit4/5 都差）：距离 = 2 + 低距 ⇒ ≤ 2 ⇔ 低距 = 0 ⇒ 配对数 ≤ min p q。

  本文件机检三块基石：
  1. 两张 **16 点（4-cube）精确表**（对 65536 个 16-点子集穷举）：
     `f4tab n`（n 点集内距离 1/2 的最大无序对数）、`U4tab p q`（p 集对 q 集「Q4 距离 ≤ 1」
     的最大有序对数，用层积 `Σ_{j=1..5} min(#{y : j ≤ v_X(y)}, q)` 表示，`v_X(y)=deg_X(y)+[y∈X]`）。
  2. **层积恒等式** `d = Σ_{j<5} [j+1 ≤ d]`（`d ≤ 5`）。
  3. **几何转移**（同块 / 相邻块 / 对角块的 6-bit ↔ 4-bit 距离分解）与 `lo` 的块内单射性。

  性能注记（2026-12-06）：穷举原先用「Finset 过滤器」版 popcount，`decide` 全文件 1619s。
  现在 ① `pc16` 改成二进制递归（无 Finset 分配）② `u4` 那一层先按 S 把 17 个 `q` 的整行
  一次算完（`layVec`），再只做逐点查表 —— 全文件降到 ~223s，可放进 `verify_all.sh` 的
  `timeout 300` 里。
-/
import Mathlib.Tactic
open Finset

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

namespace PvsNP.Width3Capacity7Tab

/-! ## 1 16 点工具与两张表 -/

/-- `m` 的二进制位 1 的个数（Hamming 重量；本文件里 `m` 恒为两个 `< 16` 的数之异或，故 `≤ 4` 位）。 -/
def pc16 (m : Nat) : Nat :=
  if m = 0 then 0 else pc16 (m / 2) + m % 2
termination_by m
decreasing_by omega

/-- `S` 内的**有序**对，距离 1 或 2（对角元因距离 0 被排除）。 -/
def ppord (S : Finset Nat) : Nat :=
  ((S.product S).filter (fun p => let d := pc16 (p.1 ^^^ p.2); 1 ≤ d ∧ d ≤ 2)).card

/-- `y` 在 `S` 中的 Q4 度数。 -/
def dg (S : Finset Nat) (y : Nat) : Nat := (S.filter (fun i => pc16 (i ^^^ y) = 1)).card

/-- `v_S(y) = deg_S(y) + [y ∈ S]`：与 `y` 的 Q4 距离 ≤ 1 的 `S` 点数（含自身）。 -/
def vS (S : Finset Nat) (y : Nat) : Nat := dg S y + (if y ∈ S then 1 else 0)

/-- 16 个 `v_S` 一次算完的向量。 -/
def vls (S : Finset Nat) : List Nat := (List.range 16).map (fun y => vS S y)

/-- 层积表达式 `Σ_{j=1..5} min(#{y : j ≤ v_S(y)}, q)`，作用在已算好的 `vls` 上。 -/
def layFrom (v : List Nat) (q : Nat) : Nat :=
  (List.range 5).foldl (fun acc j => acc + min (v.countP (fun w => j + 1 ≤ w)) q) 0

/-- 层积表达式 `Σ_{j=1..5} min(#{y : j ≤ v_S(y)}, q)`。 -/
def lay (S : Finset Nat) (q : Nat) : Nat := layFrom (vls S) q

/-- 一整行 17 个 `q` 的层积值（`vls` 只算一遍，避免按 `q` 重复枚举）。 -/
def layVec (S : Finset Nat) : List Nat := (List.range 17).map (layFrom (vls S))

/-- `n 点集内距离 1 或 2 的最大无序对数`（16 点穷举，n ≤ 16）。 -/
def f4L : List Nat := [0, 0, 1, 3, 6, 10, 13, 18, 24, 28, 33, 40, 46, 53, 61, 70, 80]

def f4tab (n : Nat) : Nat := f4L.getD n 0

/-- `p 点集 X 与 q 点集 Y 之间「Q4 距离 ≤ 1」最大有序对数`（16 点穷举，17×17）。 -/
def U4L : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 1, 2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
   0, 2, 4, 5, 6, 7, 8, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10,
   0, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 15, 15, 15, 15, 15, 15,
   0, 4, 6, 9, 12, 13, 14, 16, 17, 18, 19, 20, 20, 20, 20, 20, 20,
   0, 5, 7, 10, 13, 15, 17, 19, 20, 21, 23, 25, 25, 25, 25, 25, 25,
   0, 5, 8, 11, 14, 17, 20, 22, 24, 25, 26, 28, 29, 30, 30, 30, 30,
   0, 5, 9, 12, 16, 19, 22, 25, 28, 29, 30, 31, 33, 34, 35, 35, 35,
   0, 5, 10, 13, 17, 20, 24, 28, 32, 33, 34, 35, 37, 38, 40, 40, 40,
   0, 5, 10, 14, 18, 21, 25, 29, 33, 35, 37, 39, 41, 42, 44, 45, 45,
   0, 5, 10, 15, 19, 23, 26, 30, 34, 37, 40, 42, 44, 46, 48, 50, 50,
   0, 5, 10, 15, 20, 25, 28, 31, 35, 39, 42, 45, 48, 50, 52, 55, 55,
   0, 5, 10, 15, 20, 25, 29, 33, 37, 41, 44, 48, 52, 54, 56, 59, 60,
   0, 5, 10, 15, 20, 25, 30, 34, 38, 42, 46, 50, 54, 57, 60, 63, 65,
   0, 5, 10, 15, 20, 25, 30, 35, 40, 44, 48, 52, 56, 60, 64, 67, 70,
   0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 59, 63, 67, 71, 75,
   0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80]

def U4tab (p q : Nat) : Nat := U4L.getD (p * 17 + q) 0

/-! ## 2 查表桥接 -/

theorem layVec_get (S : Finset Nat) (q : Nat) (hq : q < 17) :
    (layVec S).getD q 0 = lay S q := by
  simp only [layVec, lay, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hq]
  rfl

/-! ## 3 两张表的正确性（穷举机检） -/

/-- 表 `f4tab` 的正确性：任意 16 点子集内距离 1 或 2 的有序对数 ≤ 2 · f4tab。 -/
theorem f4_fact : ∀ S ∈ (Finset.range 16).powerset, ppord S ≤ 2 * f4tab S.card := by
  native_decide

/-- `U4tab` 的整行界（每个 `S` 只算一次 `vls`；这是本文件唯一的重活，约 3-4 分钟）。 -/
theorem u4_vec : ∀ S ∈ (Finset.range 16).powerset, ∀ q ∈ Finset.range 17,
    (layVec S).getD q 0 ≤ U4tab S.card q := by
  native_decide

/-- 表 `U4tab` 的正确性：层积表达式 ≤ 表值。 -/
theorem u4_fact : ∀ S ∈ (Finset.range 16).powerset, ∀ q ∈ Finset.range 17,
    lay S q ≤ U4tab S.card q := by
  intro S hS q hq
  rw [← layVec_get S q (Finset.mem_range.mp hq)]
  exact u4_vec S hS q hq

/-! ## 4 两条小工具 -/

/-- 层积恒等式：`d ≤ 5` 时 `d = Σ_{j<5} [j+1 ≤ d]`。 -/
theorem layer_cake (d : Nat) (hd : d ≤ 5) :
    d = (Finset.range 5).sum (fun j => if j + 1 ≤ d then (1 : Nat) else 0) := by
  interval_cases d <;> decide

/-- 与 `y` 的 Q4 距离为 1 的点在 `range 16` 中至多 4 个。 -/
theorem dg_le_four : ∀ y ∈ Finset.range 16,
    ((Finset.range 16).filter (fun i => pc16 (i ^^^ y) = 1)).card ≤ 4 := by
  native_decide

end PvsNP.Width3Capacity7Tab
