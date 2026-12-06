/-
  PvsNP/Width3Capacity7Exact.lean — 25 点精确上界 306

  主定理 `assembly_25_le_306`：`T ⊆ {0..63}`、`#T = 25` ⇒
  「Hamming 距离 1 或 2」的有序点数 ≤ **306**（与 `Width3Capacity7Witness310.T306_count`
  的实值 306 相配，故最大值恰为 306；粗界 310 不可达）。

## 与上一轮（C3）的关系 —— 一轮诚实修正

上一轮留下的 `boundF`（未落盘的草稿）**不是合法上界**：它的同块项写成
`2*f4tab p - 2*e`（`e∈{0,1,2}`）却在 `p` 小的时候减出**负数**（`p=1` 时 `-4`），
恰好把 `(1,8,8,8)` 那组压到 306；一旦把负项夹到 0，最大仍是 310（例如
`(1,8,8,8)` 取 `e=(2,0,0,0)`），所以那套算术不能直接 Lean 化。本文件用三处修正：

1. **可及性（reachability）**：每块的类 `cls` 是集合的函数，不是自由参数。`p=1` 的块
   必为 E 类（16 个单点全是极值集）；`p=2` 的块必在 E∪D（全部 120 个二元集恰是
   ppord=2 的 80 个 + ppord=0 的 40 个）；`p=8` 无 D 类（第二层为空）。这既堵住了
   `(1,8,8,8)`/`e=(2,0,0,0)` 的假 310，也让 `tS` 的公式在可达类上**恰好等于**该类的
   真实最大值（Python 全枚举核对：`tS==maxpp: True`）。
2. **按类取表**：相邻块对的 `u4` 上界不是统一的 `U4tab`，而是 `(E,E) → Wtab`、
   `(D,E) → Wdtab`、`(E,D) → Wrtab`，其余退回 `U4tab`。例如 `EE(1,8)=4 < U4tab(1,8)=5`：
   单点对极值 8 点集的闭邻域交 ≤ 4（否则 8 点集含 5 点「十字」，ppord 达不到 48）。
3. **对角项一律用 `min`**（`Dm` 类表在真实最优处不省，且 `min` 已够）。

本文件的 Lean 事实（除 `propext/Classical.choice/Quot.sound` 外只用 `native_decide`
生成的 `_native.native_decide.ax_*` 公理；无 `sorry`、无自声明 `axiom`）：
* `cls_bound` / `cls_allowed`：`ppord` 按类的三层上界（65536 个 16 点子集全枚举）与可及性；
* `u4_EE` / `u4_DE` / `u4_ED`：三张按类表对所有类成员成立（枚举 E/D 显式极值集）；
* `tU_spec`：任意两个 16 点子集的 `u4` ≤ 按类查表值；
* `arith_dichotomy` / `size_mem`：`arithF ≤ 306` 或 `≥ 308`（二分），且 `≥ 308` 时四块大小
  全落在 `{1,2,4,5,7,8}`；
* `boundF_le_306`：所有可达（大小, 类）组合上细化界 ≤ 306（Python 复核 worst=306，bad=0）；
* `assembly_25_le_306`：装配（同块 `same_ref` / 相邻 `cross_ref5, cross_ref4` / 对角 `cross_diag`）。

依赖：`Width3Capacity7Witness310`（带 Tables + 306 见证）+ `Width3Capacity7Assembly`
（分块骨架与粗界各块引理）。**不改**任何既有文件。
-/
import PvsNP.Width3Capacity7Witness310
import PvsNP.Width3Capacity7Assembly
open Finset

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

namespace PvsNP.Width3Capacity7Exact

open PvsNP.Width3Capacity7Tab
open PvsNP.Width3Capacity7Asm
open PvsNP.Width3Capacity7Witness310

/-! ## 1 数据块：极值集表 `ES`/`DS` 与六张查找表（上一轮 Python 全枚举生成） -/

def ES : Nat → Finset (Finset Nat)
  | 1 => {({0} : Finset Nat), ({1} : Finset Nat), ({2} : Finset Nat), ({3} : Finset Nat), ({4} : Finset Nat), ({5} : Finset Nat), ({6} : Finset Nat), ({7} : Finset Nat), ({8} : Finset Nat), ({9} : Finset Nat), ({10} : Finset Nat), ({11} : Finset Nat), ({12} : Finset Nat), ({13} : Finset Nat), ({14} : Finset Nat), ({15} : Finset Nat)}
  | 2 => {({0, 1} : Finset Nat), ({0, 2} : Finset Nat), ({1, 2} : Finset Nat), ({0, 3} : Finset Nat), ({1, 3} : Finset Nat), ({2, 3} : Finset Nat), ({0, 4} : Finset Nat), ({1, 4} : Finset Nat), ({2, 4} : Finset Nat), ({0, 5} : Finset Nat), ({1, 5} : Finset Nat), ({3, 5} : Finset Nat), ({4, 5} : Finset Nat), ({0, 6} : Finset Nat), ({2, 6} : Finset Nat), ({3, 6} : Finset Nat), ({4, 6} : Finset Nat), ({5, 6} : Finset Nat), ({1, 7} : Finset Nat), ({2, 7} : Finset Nat), ({3, 7} : Finset Nat), ({4, 7} : Finset Nat), ({5, 7} : Finset Nat), ({6, 7} : Finset Nat), ({0, 8} : Finset Nat), ({1, 8} : Finset Nat), ({2, 8} : Finset Nat), ({4, 8} : Finset Nat), ({0, 9} : Finset Nat), ({1, 9} : Finset Nat), ({3, 9} : Finset Nat), ({5, 9} : Finset Nat), ({8, 9} : Finset Nat), ({0, 10} : Finset Nat), ({2, 10} : Finset Nat), ({3, 10} : Finset Nat), ({6, 10} : Finset Nat), ({8, 10} : Finset Nat), ({9, 10} : Finset Nat), ({1, 11} : Finset Nat), ({2, 11} : Finset Nat), ({3, 11} : Finset Nat), ({7, 11} : Finset Nat), ({8, 11} : Finset Nat), ({9, 11} : Finset Nat), ({10, 11} : Finset Nat), ({0, 12} : Finset Nat), ({4, 12} : Finset Nat), ({5, 12} : Finset Nat), ({6, 12} : Finset Nat), ({8, 12} : Finset Nat), ({9, 12} : Finset Nat), ({10, 12} : Finset Nat), ({1, 13} : Finset Nat), ({4, 13} : Finset Nat), ({5, 13} : Finset Nat), ({7, 13} : Finset Nat), ({8, 13} : Finset Nat), ({9, 13} : Finset Nat), ({11, 13} : Finset Nat), ({12, 13} : Finset Nat), ({2, 14} : Finset Nat), ({4, 14} : Finset Nat), ({6, 14} : Finset Nat), ({7, 14} : Finset Nat), ({8, 14} : Finset Nat), ({10, 14} : Finset Nat), ({11, 14} : Finset Nat), ({12, 14} : Finset Nat), ({13, 14} : Finset Nat), ({3, 15} : Finset Nat), ({5, 15} : Finset Nat), ({6, 15} : Finset Nat), ({7, 15} : Finset Nat), ({9, 15} : Finset Nat), ({10, 15} : Finset Nat), ({11, 15} : Finset Nat), ({12, 15} : Finset Nat), ({13, 15} : Finset Nat), ({14, 15} : Finset Nat)}
  | 4 => {({0, 1, 2, 3} : Finset Nat), ({0, 1, 2, 4} : Finset Nat), ({0, 1, 3, 5} : Finset Nat), ({0, 1, 4, 5} : Finset Nat), ({0, 2, 3, 6} : Finset Nat), ({0, 2, 4, 6} : Finset Nat), ({0, 3, 5, 6} : Finset Nat), ({0, 4, 5, 6} : Finset Nat), ({1, 2, 3, 7} : Finset Nat), ({1, 2, 4, 7} : Finset Nat), ({1, 3, 5, 7} : Finset Nat), ({1, 4, 5, 7} : Finset Nat), ({2, 3, 6, 7} : Finset Nat), ({2, 4, 6, 7} : Finset Nat), ({3, 5, 6, 7} : Finset Nat), ({4, 5, 6, 7} : Finset Nat), ({0, 1, 2, 8} : Finset Nat), ({0, 1, 4, 8} : Finset Nat), ({0, 2, 4, 8} : Finset Nat), ({1, 2, 4, 8} : Finset Nat), ({0, 1, 3, 9} : Finset Nat), ({0, 1, 5, 9} : Finset Nat), ({0, 3, 5, 9} : Finset Nat), ({1, 3, 5, 9} : Finset Nat), ({0, 1, 8, 9} : Finset Nat), ({0, 2, 3, 10} : Finset Nat), ({0, 2, 6, 10} : Finset Nat), ({0, 3, 6, 10} : Finset Nat), ({2, 3, 6, 10} : Finset Nat), ({0, 2, 8, 10} : Finset Nat), ({0, 3, 9, 10} : Finset Nat), ({0, 8, 9, 10} : Finset Nat), ({1, 2, 3, 11} : Finset Nat), ({1, 2, 7, 11} : Finset Nat), ({1, 3, 7, 11} : Finset Nat), ({2, 3, 7, 11} : Finset Nat), ({1, 2, 8, 11} : Finset Nat), ({1, 3, 9, 11} : Finset Nat), ({1, 8, 9, 11} : Finset Nat), ({2, 3, 10, 11} : Finset Nat), ({2, 8, 10, 11} : Finset Nat), ({3, 9, 10, 11} : Finset Nat), ({8, 9, 10, 11} : Finset Nat), ({0, 4, 5, 12} : Finset Nat), ({0, 4, 6, 12} : Finset Nat), ({0, 5, 6, 12} : Finset Nat), ({4, 5, 6, 12} : Finset Nat), ({0, 4, 8, 12} : Finset Nat), ({0, 5, 9, 12} : Finset Nat), ({0, 8, 9, 12} : Finset Nat), ({0, 6, 10, 12} : Finset Nat), ({0, 8, 10, 12} : Finset Nat), ({0, 9, 10, 12} : Finset Nat), ({8, 9, 10, 12} : Finset Nat), ({1, 4, 5, 13} : Finset Nat), ({1, 4, 7, 13} : Finset Nat), ({1, 5, 7, 13} : Finset Nat), ({4, 5, 7, 13} : Finset Nat), ({1, 4, 8, 13} : Finset Nat), ({1, 5, 9, 13} : Finset Nat), ({1, 8, 9, 13} : Finset Nat), ({1, 7, 11, 13} : Finset Nat), ({1, 8, 11, 13} : Finset Nat), ({1, 9, 11, 13} : Finset Nat), ({8, 9, 11, 13} : Finset Nat), ({4, 5, 12, 13} : Finset Nat), ({4, 8, 12, 13} : Finset Nat), ({5, 9, 12, 13} : Finset Nat), ({8, 9, 12, 13} : Finset Nat), ({2, 4, 6, 14} : Finset Nat), ({2, 4, 7, 14} : Finset Nat), ({2, 6, 7, 14} : Finset Nat), ({4, 6, 7, 14} : Finset Nat), ({2, 4, 8, 14} : Finset Nat), ({2, 6, 10, 14} : Finset Nat), ({2, 8, 10, 14} : Finset Nat), ({2, 7, 11, 14} : Finset Nat), ({2, 8, 11, 14} : Finset Nat), ({2, 10, 11, 14} : Finset Nat), ({8, 10, 11, 14} : Finset Nat), ({4, 6, 12, 14} : Finset Nat), ({4, 8, 12, 14} : Finset Nat), ({6, 10, 12, 14} : Finset Nat), ({8, 10, 12, 14} : Finset Nat), ({4, 7, 13, 14} : Finset Nat), ({4, 8, 13, 14} : Finset Nat), ({7, 11, 13, 14} : Finset Nat), ({8, 11, 13, 14} : Finset Nat), ({4, 12, 13, 14} : Finset Nat), ({8, 12, 13, 14} : Finset Nat), ({3, 5, 6, 15} : Finset Nat), ({3, 5, 7, 15} : Finset Nat), ({3, 6, 7, 15} : Finset Nat), ({5, 6, 7, 15} : Finset Nat), ({3, 5, 9, 15} : Finset Nat), ({3, 6, 10, 15} : Finset Nat), ({3, 9, 10, 15} : Finset Nat), ({3, 7, 11, 15} : Finset Nat), ({3, 9, 11, 15} : Finset Nat), ({3, 10, 11, 15} : Finset Nat), ({9, 10, 11, 15} : Finset Nat), ({5, 6, 12, 15} : Finset Nat), ({5, 9, 12, 15} : Finset Nat), ({6, 10, 12, 15} : Finset Nat), ({9, 10, 12, 15} : Finset Nat), ({5, 7, 13, 15} : Finset Nat), ({5, 9, 13, 15} : Finset Nat), ({7, 11, 13, 15} : Finset Nat), ({9, 11, 13, 15} : Finset Nat), ({5, 12, 13, 15} : Finset Nat), ({9, 12, 13, 15} : Finset Nat), ({6, 7, 14, 15} : Finset Nat), ({6, 10, 14, 15} : Finset Nat), ({7, 11, 14, 15} : Finset Nat), ({10, 11, 14, 15} : Finset Nat), ({6, 12, 14, 15} : Finset Nat), ({10, 12, 14, 15} : Finset Nat), ({7, 13, 14, 15} : Finset Nat), ({11, 13, 14, 15} : Finset Nat), ({12, 13, 14, 15} : Finset Nat)}
  | 5 => {({0, 1, 2, 4, 8} : Finset Nat), ({0, 1, 3, 5, 9} : Finset Nat), ({0, 2, 3, 6, 10} : Finset Nat), ({1, 2, 3, 7, 11} : Finset Nat), ({0, 4, 5, 6, 12} : Finset Nat), ({0, 8, 9, 10, 12} : Finset Nat), ({1, 4, 5, 7, 13} : Finset Nat), ({1, 8, 9, 11, 13} : Finset Nat), ({2, 4, 6, 7, 14} : Finset Nat), ({2, 8, 10, 11, 14} : Finset Nat), ({4, 8, 12, 13, 14} : Finset Nat), ({3, 5, 6, 7, 15} : Finset Nat), ({3, 9, 10, 11, 15} : Finset Nat), ({5, 9, 12, 13, 15} : Finset Nat), ({6, 10, 12, 14, 15} : Finset Nat), ({7, 11, 13, 14, 15} : Finset Nat)}
  | 7 => {({0, 1, 2, 3, 4, 5, 6} : Finset Nat), ({0, 1, 2, 3, 4, 5, 7} : Finset Nat), ({0, 1, 2, 3, 4, 6, 7} : Finset Nat), ({0, 1, 2, 3, 5, 6, 7} : Finset Nat), ({0, 1, 2, 4, 5, 6, 7} : Finset Nat), ({0, 1, 3, 4, 5, 6, 7} : Finset Nat), ({0, 2, 3, 4, 5, 6, 7} : Finset Nat), ({1, 2, 3, 4, 5, 6, 7} : Finset Nat), ({0, 1, 2, 3, 8, 9, 10} : Finset Nat), ({0, 1, 2, 3, 8, 9, 11} : Finset Nat), ({0, 1, 2, 3, 8, 10, 11} : Finset Nat), ({0, 1, 2, 3, 9, 10, 11} : Finset Nat), ({0, 1, 2, 8, 9, 10, 11} : Finset Nat), ({0, 1, 3, 8, 9, 10, 11} : Finset Nat), ({0, 2, 3, 8, 9, 10, 11} : Finset Nat), ({1, 2, 3, 8, 9, 10, 11} : Finset Nat), ({0, 1, 4, 5, 8, 9, 12} : Finset Nat), ({0, 2, 4, 6, 8, 10, 12} : Finset Nat), ({0, 3, 5, 6, 9, 10, 12} : Finset Nat), ({0, 1, 4, 5, 8, 9, 13} : Finset Nat), ({1, 2, 4, 7, 8, 11, 13} : Finset Nat), ({1, 3, 5, 7, 9, 11, 13} : Finset Nat), ({0, 1, 4, 5, 8, 12, 13} : Finset Nat), ({0, 1, 4, 5, 9, 12, 13} : Finset Nat), ({0, 1, 4, 8, 9, 12, 13} : Finset Nat), ({0, 1, 5, 8, 9, 12, 13} : Finset Nat), ({0, 4, 5, 8, 9, 12, 13} : Finset Nat), ({1, 4, 5, 8, 9, 12, 13} : Finset Nat), ({0, 2, 4, 6, 8, 10, 14} : Finset Nat), ({1, 2, 4, 7, 8, 11, 14} : Finset Nat), ({2, 3, 6, 7, 10, 11, 14} : Finset Nat), ({0, 2, 4, 6, 8, 12, 14} : Finset Nat), ({0, 2, 4, 6, 10, 12, 14} : Finset Nat), ({0, 2, 4, 8, 10, 12, 14} : Finset Nat), ({0, 2, 6, 8, 10, 12, 14} : Finset Nat), ({0, 4, 6, 8, 10, 12, 14} : Finset Nat), ({2, 4, 6, 8, 10, 12, 14} : Finset Nat), ({1, 2, 4, 7, 8, 13, 14} : Finset Nat), ({1, 2, 4, 7, 11, 13, 14} : Finset Nat), ({1, 2, 4, 8, 11, 13, 14} : Finset Nat), ({1, 2, 7, 8, 11, 13, 14} : Finset Nat), ({1, 4, 7, 8, 11, 13, 14} : Finset Nat), ({2, 4, 7, 8, 11, 13, 14} : Finset Nat), ({4, 5, 6, 7, 12, 13, 14} : Finset Nat), ({8, 9, 10, 11, 12, 13, 14} : Finset Nat), ({0, 3, 5, 6, 9, 10, 15} : Finset Nat), ({1, 3, 5, 7, 9, 11, 15} : Finset Nat), ({2, 3, 6, 7, 10, 11, 15} : Finset Nat), ({0, 3, 5, 6, 9, 12, 15} : Finset Nat), ({0, 3, 5, 6, 10, 12, 15} : Finset Nat), ({0, 3, 5, 9, 10, 12, 15} : Finset Nat), ({0, 3, 6, 9, 10, 12, 15} : Finset Nat), ({0, 5, 6, 9, 10, 12, 15} : Finset Nat), ({3, 5, 6, 9, 10, 12, 15} : Finset Nat), ({1, 3, 5, 7, 9, 13, 15} : Finset Nat), ({1, 3, 5, 7, 11, 13, 15} : Finset Nat), ({1, 3, 5, 9, 11, 13, 15} : Finset Nat), ({1, 3, 7, 9, 11, 13, 15} : Finset Nat), ({1, 5, 7, 9, 11, 13, 15} : Finset Nat), ({3, 5, 7, 9, 11, 13, 15} : Finset Nat), ({4, 5, 6, 7, 12, 13, 15} : Finset Nat), ({8, 9, 10, 11, 12, 13, 15} : Finset Nat), ({2, 3, 6, 7, 10, 14, 15} : Finset Nat), ({2, 3, 6, 7, 11, 14, 15} : Finset Nat), ({2, 3, 6, 10, 11, 14, 15} : Finset Nat), ({2, 3, 7, 10, 11, 14, 15} : Finset Nat), ({2, 6, 7, 10, 11, 14, 15} : Finset Nat), ({3, 6, 7, 10, 11, 14, 15} : Finset Nat), ({4, 5, 6, 7, 12, 14, 15} : Finset Nat), ({8, 9, 10, 11, 12, 14, 15} : Finset Nat), ({4, 5, 6, 7, 13, 14, 15} : Finset Nat), ({8, 9, 10, 11, 13, 14, 15} : Finset Nat), ({4, 5, 6, 12, 13, 14, 15} : Finset Nat), ({4, 5, 7, 12, 13, 14, 15} : Finset Nat), ({4, 6, 7, 12, 13, 14, 15} : Finset Nat), ({5, 6, 7, 12, 13, 14, 15} : Finset Nat), ({8, 9, 10, 12, 13, 14, 15} : Finset Nat), ({8, 9, 11, 12, 13, 14, 15} : Finset Nat), ({8, 10, 11, 12, 13, 14, 15} : Finset Nat), ({9, 10, 11, 12, 13, 14, 15} : Finset Nat)}
  | 8 => {({0, 1, 2, 3, 4, 5, 6, 7} : Finset Nat), ({0, 1, 2, 3, 8, 9, 10, 11} : Finset Nat), ({0, 1, 4, 5, 8, 9, 12, 13} : Finset Nat), ({0, 2, 4, 6, 8, 10, 12, 14} : Finset Nat), ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat), ({0, 3, 5, 6, 9, 10, 12, 15} : Finset Nat), ({1, 3, 5, 7, 9, 11, 13, 15} : Finset Nat), ({2, 3, 6, 7, 10, 11, 14, 15} : Finset Nat), ({4, 5, 6, 7, 12, 13, 14, 15} : Finset Nat), ({8, 9, 10, 11, 12, 13, 14, 15} : Finset Nat)}
  | _ => ∅

def DS : Nat → Finset (Finset Nat)
  | 2 => {({3, 4} : Finset Nat), ({2, 5} : Finset Nat), ({1, 6} : Finset Nat), ({0, 7} : Finset Nat), ({3, 8} : Finset Nat), ({5, 8} : Finset Nat), ({6, 8} : Finset Nat), ({7, 8} : Finset Nat), ({2, 9} : Finset Nat), ({4, 9} : Finset Nat), ({6, 9} : Finset Nat), ({7, 9} : Finset Nat), ({1, 10} : Finset Nat), ({4, 10} : Finset Nat), ({5, 10} : Finset Nat), ({7, 10} : Finset Nat), ({0, 11} : Finset Nat), ({4, 11} : Finset Nat), ({5, 11} : Finset Nat), ({6, 11} : Finset Nat), ({1, 12} : Finset Nat), ({2, 12} : Finset Nat), ({3, 12} : Finset Nat), ({7, 12} : Finset Nat), ({11, 12} : Finset Nat), ({0, 13} : Finset Nat), ({2, 13} : Finset Nat), ({3, 13} : Finset Nat), ({6, 13} : Finset Nat), ({10, 13} : Finset Nat), ({0, 14} : Finset Nat), ({1, 14} : Finset Nat), ({3, 14} : Finset Nat), ({5, 14} : Finset Nat), ({9, 14} : Finset Nat), ({0, 15} : Finset Nat), ({1, 15} : Finset Nat), ({2, 15} : Finset Nat), ({4, 15} : Finset Nat), ({8, 15} : Finset Nat)}
  | 4 => {({0, 1, 3, 4} : Finset Nat), ({0, 2, 3, 4} : Finset Nat), ({1, 2, 3, 4} : Finset Nat), ({0, 1, 2, 5} : Finset Nat), ({0, 2, 3, 5} : Finset Nat), ({1, 2, 3, 5} : Finset Nat), ({0, 2, 4, 5} : Finset Nat), ({1, 2, 4, 5} : Finset Nat), ({0, 3, 4, 5} : Finset Nat), ({1, 3, 4, 5} : Finset Nat), ({0, 1, 2, 6} : Finset Nat), ({0, 1, 3, 6} : Finset Nat), ({1, 2, 3, 6} : Finset Nat), ({0, 1, 4, 6} : Finset Nat), ({1, 2, 4, 6} : Finset Nat), ({0, 3, 4, 6} : Finset Nat), ({2, 3, 4, 6} : Finset Nat), ({0, 1, 5, 6} : Finset Nat), ({0, 2, 5, 6} : Finset Nat), ({1, 3, 5, 6} : Finset Nat), ({2, 3, 5, 6} : Finset Nat), ({1, 4, 5, 6} : Finset Nat), ({2, 4, 5, 6} : Finset Nat), ({3, 4, 5, 6} : Finset Nat), ({0, 1, 2, 7} : Finset Nat), ({0, 1, 3, 7} : Finset Nat), ({0, 2, 3, 7} : Finset Nat), ({0, 1, 4, 7} : Finset Nat), ({0, 2, 4, 7} : Finset Nat), ({1, 3, 4, 7} : Finset Nat), ({2, 3, 4, 7} : Finset Nat), ({0, 1, 5, 7} : Finset Nat), ({1, 2, 5, 7} : Finset Nat), ({0, 3, 5, 7} : Finset Nat), ({2, 3, 5, 7} : Finset Nat), ({0, 4, 5, 7} : Finset Nat), ({2, 4, 5, 7} : Finset Nat), ({3, 4, 5, 7} : Finset Nat), ({0, 2, 6, 7} : Finset Nat), ({1, 2, 6, 7} : Finset Nat), ({0, 3, 6, 7} : Finset Nat), ({1, 3, 6, 7} : Finset Nat), ({0, 4, 6, 7} : Finset Nat), ({1, 4, 6, 7} : Finset Nat), ({3, 4, 6, 7} : Finset Nat), ({0, 5, 6, 7} : Finset Nat), ({1, 5, 6, 7} : Finset Nat), ({2, 5, 6, 7} : Finset Nat), ({0, 1, 3, 8} : Finset Nat), ({0, 2, 3, 8} : Finset Nat), ({1, 2, 3, 8} : Finset Nat), ({0, 1, 5, 8} : Finset Nat), ({0, 4, 5, 8} : Finset Nat), ({1, 4, 5, 8} : Finset Nat), ({0, 2, 6, 8} : Finset Nat), ({0, 4, 6, 8} : Finset Nat), ({2, 4, 6, 8} : Finset Nat), ({1, 2, 7, 8} : Finset Nat), ({1, 4, 7, 8} : Finset Nat), ({2, 4, 7, 8} : Finset Nat), ({0, 1, 2, 9} : Finset Nat), ({0, 2, 3, 9} : Finset Nat), ({1, 2, 3, 9} : Finset Nat), ({0, 1, 4, 9} : Finset Nat), ({0, 4, 5, 9} : Finset Nat), ({1, 4, 5, 9} : Finset Nat), ({0, 3, 6, 9} : Finset Nat), ({0, 5, 6, 9} : Finset Nat), ({3, 5, 6, 9} : Finset Nat), ({1, 3, 7, 9} : Finset Nat), ({1, 5, 7, 9} : Finset Nat), ({3, 5, 7, 9} : Finset Nat), ({0, 2, 8, 9} : Finset Nat), ({1, 2, 8, 9} : Finset Nat), ({0, 3, 8, 9} : Finset Nat), ({1, 3, 8, 9} : Finset Nat), ({0, 4, 8, 9} : Finset Nat), ({1, 4, 8, 9} : Finset Nat), ({0, 5, 8, 9} : Finset Nat), ({1, 5, 8, 9} : Finset Nat), ({0, 1, 2, 10} : Finset Nat), ({0, 1, 3, 10} : Finset Nat), ({1, 2, 3, 10} : Finset Nat), ({0, 2, 4, 10} : Finset Nat), ({0, 3, 5, 10} : Finset Nat), ({0, 4, 6, 10} : Finset Nat), ({2, 4, 6, 10} : Finset Nat), ({0, 5, 6, 10} : Finset Nat), ({3, 5, 6, 10} : Finset Nat), ({2, 3, 7, 10} : Finset Nat), ({2, 6, 7, 10} : Finset Nat), ({3, 6, 7, 10} : Finset Nat), ({0, 1, 8, 10} : Finset Nat), ({1, 2, 8, 10} : Finset Nat), ({0, 3, 8, 10} : Finset Nat), ({2, 3, 8, 10} : Finset Nat), ({0, 4, 8, 10} : Finset Nat), ({2, 4, 8, 10} : Finset Nat), ({0, 6, 8, 10} : Finset Nat), ({2, 6, 8, 10} : Finset Nat), ({0, 1, 9, 10} : Finset Nat), ({0, 2, 9, 10} : Finset Nat), ({1, 3, 9, 10} : Finset Nat), ({2, 3, 9, 10} : Finset Nat), ({0, 5, 9, 10} : Finset Nat), ({3, 5, 9, 10} : Finset Nat), ({0, 6, 9, 10} : Finset Nat), ({3, 6, 9, 10} : Finset Nat), ({1, 8, 9, 10} : Finset Nat), ({2, 8, 9, 10} : Finset Nat), ({3, 8, 9, 10} : Finset Nat), ({0, 1, 2, 11} : Finset Nat), ({0, 1, 3, 11} : Finset Nat), ({0, 2, 3, 11} : Finset Nat), ({1, 2, 4, 11} : Finset Nat), ({1, 3, 5, 11} : Finset Nat), ({2, 3, 6, 11} : Finset Nat), ({1, 4, 7, 11} : Finset Nat), ({2, 4, 7, 11} : Finset Nat), ({1, 5, 7, 11} : Finset Nat), ({3, 5, 7, 11} : Finset Nat), ({2, 6, 7, 11} : Finset Nat), ({3, 6, 7, 11} : Finset Nat), ({0, 1, 8, 11} : Finset Nat), ({0, 2, 8, 11} : Finset Nat), ({1, 3, 8, 11} : Finset Nat), ({2, 3, 8, 11} : Finset Nat), ({1, 4, 8, 11} : Finset Nat), ({2, 4, 8, 11} : Finset Nat), ({1, 7, 8, 11} : Finset Nat), ({2, 7, 8, 11} : Finset Nat), ({0, 1, 9, 11} : Finset Nat), ({1, 2, 9, 11} : Finset Nat), ({0, 3, 9, 11} : Finset Nat), ({2, 3, 9, 11} : Finset Nat), ({1, 5, 9, 11} : Finset Nat), ({3, 5, 9, 11} : Finset Nat), ({1, 7, 9, 11} : Finset Nat), ({3, 7, 9, 11} : Finset Nat), ({0, 8, 9, 11} : Finset Nat), ({2, 8, 9, 11} : Finset Nat), ({3, 8, 9, 11} : Finset Nat), ({0, 2, 10, 11} : Finset Nat), ({1, 2, 10, 11} : Finset Nat), ({0, 3, 10, 11} : Finset Nat), ({1, 3, 10, 11} : Finset Nat), ({2, 6, 10, 11} : Finset Nat), ({3, 6, 10, 11} : Finset Nat), ({2, 7, 10, 11} : Finset Nat), ({3, 7, 10, 11} : Finset Nat), ({0, 8, 10, 11} : Finset Nat), ({1, 8, 10, 11} : Finset Nat), ({3, 8, 10, 11} : Finset Nat), ({0, 9, 10, 11} : Finset Nat), ({1, 9, 10, 11} : Finset Nat), ({2, 9, 10, 11} : Finset Nat), ({0, 1, 4, 12} : Finset Nat), ({0, 2, 4, 12} : Finset Nat), ({0, 1, 5, 12} : Finset Nat), ({0, 3, 5, 12} : Finset Nat), ({1, 4, 5, 12} : Finset Nat), ({0, 2, 6, 12} : Finset Nat), ({0, 3, 6, 12} : Finset Nat), ({2, 4, 6, 12} : Finset Nat), ({3, 5, 6, 12} : Finset Nat), ({4, 5, 7, 12} : Finset Nat), ({4, 6, 7, 12} : Finset Nat), ({5, 6, 7, 12} : Finset Nat), ({0, 1, 8, 12} : Finset Nat), ({0, 2, 8, 12} : Finset Nat), ({1, 4, 8, 12} : Finset Nat), ({2, 4, 8, 12} : Finset Nat), ({0, 5, 8, 12} : Finset Nat), ({4, 5, 8, 12} : Finset Nat), ({0, 6, 8, 12} : Finset Nat), ({4, 6, 8, 12} : Finset Nat), ({0, 1, 9, 12} : Finset Nat), ({0, 3, 9, 12} : Finset Nat), ({0, 4, 9, 12} : Finset Nat), ({1, 5, 9, 12} : Finset Nat), ({3, 5, 9, 12} : Finset Nat), ({4, 5, 9, 12} : Finset Nat), ({0, 6, 9, 12} : Finset Nat), ({5, 6, 9, 12} : Finset Nat), ({1, 8, 9, 12} : Finset Nat), ({4, 8, 9, 12} : Finset Nat), ({5, 8, 9, 12} : Finset Nat), ({0, 2, 10, 12} : Finset Nat), ({0, 3, 10, 12} : Finset Nat), ({0, 4, 10, 12} : Finset Nat), ({0, 5, 10, 12} : Finset Nat), ({2, 6, 10, 12} : Finset Nat), ({3, 6, 10, 12} : Finset Nat), ({4, 6, 10, 12} : Finset Nat), ({5, 6, 10, 12} : Finset Nat), ({2, 8, 10, 12} : Finset Nat), ({4, 8, 10, 12} : Finset Nat), ({6, 8, 10, 12} : Finset Nat), ({3, 9, 10, 12} : Finset Nat), ({5, 9, 10, 12} : Finset Nat), ({6, 9, 10, 12} : Finset Nat), ({8, 9, 11, 12} : Finset Nat), ({8, 10, 11, 12} : Finset Nat), ({9, 10, 11, 12} : Finset Nat), ({0, 1, 4, 13} : Finset Nat), ({1, 2, 4, 13} : Finset Nat), ({0, 1, 5, 13} : Finset Nat), ({1, 3, 5, 13} : Finset Nat), ({0, 4, 5, 13} : Finset Nat), ({4, 5, 6, 13} : Finset Nat), ({1, 2, 7, 13} : Finset Nat), ({1, 3, 7, 13} : Finset Nat), ({2, 4, 7, 13} : Finset Nat), ({3, 5, 7, 13} : Finset Nat), ({4, 6, 7, 13} : Finset Nat), ({5, 6, 7, 13} : Finset Nat), ({0, 1, 8, 13} : Finset Nat), ({1, 2, 8, 13} : Finset Nat), ({0, 4, 8, 13} : Finset Nat), ({2, 4, 8, 13} : Finset Nat), ({1, 5, 8, 13} : Finset Nat), ({4, 5, 8, 13} : Finset Nat), ({1, 7, 8, 13} : Finset Nat), ({4, 7, 8, 13} : Finset Nat), ({0, 1, 9, 13} : Finset Nat), ({1, 3, 9, 13} : Finset Nat), ({1, 4, 9, 13} : Finset Nat), ({0, 5, 9, 13} : Finset Nat), ({3, 5, 9, 13} : Finset Nat), ({4, 5, 9, 13} : Finset Nat), ({1, 7, 9, 13} : Finset Nat), ({5, 7, 9, 13} : Finset Nat), ({0, 8, 9, 13} : Finset Nat), ({4, 8, 9, 13} : Finset Nat), ({5, 8, 9, 13} : Finset Nat), ({8, 9, 10, 13} : Finset Nat), ({1, 2, 11, 13} : Finset Nat), ({1, 3, 11, 13} : Finset Nat), ({1, 4, 11, 13} : Finset Nat), ({1, 5, 11, 13} : Finset Nat), ({2, 7, 11, 13} : Finset Nat), ({3, 7, 11, 13} : Finset Nat), ({4, 7, 11, 13} : Finset Nat), ({5, 7, 11, 13} : Finset Nat), ({2, 8, 11, 13} : Finset Nat), ({4, 8, 11, 13} : Finset Nat), ({7, 8, 11, 13} : Finset Nat), ({3, 9, 11, 13} : Finset Nat), ({5, 9, 11, 13} : Finset Nat), ({7, 9, 11, 13} : Finset Nat), ({8, 10, 11, 13} : Finset Nat), ({9, 10, 11, 13} : Finset Nat), ({0, 4, 12, 13} : Finset Nat), ({1, 4, 12, 13} : Finset Nat), ({0, 5, 12, 13} : Finset Nat), ({1, 5, 12, 13} : Finset Nat), ({4, 6, 12, 13} : Finset Nat), ({5, 6, 12, 13} : Finset Nat), ({4, 7, 12, 13} : Finset Nat), ({5, 7, 12, 13} : Finset Nat), ({0, 8, 12, 13} : Finset Nat), ({1, 8, 12, 13} : Finset Nat), ({5, 8, 12, 13} : Finset Nat), ({0, 9, 12, 13} : Finset Nat), ({1, 9, 12, 13} : Finset Nat), ({4, 9, 12, 13} : Finset Nat), ({8, 10, 12, 13} : Finset Nat), ({9, 10, 12, 13} : Finset Nat), ({8, 11, 12, 13} : Finset Nat), ({9, 11, 12, 13} : Finset Nat), ({0, 2, 4, 14} : Finset Nat), ({1, 2, 4, 14} : Finset Nat), ({0, 2, 6, 14} : Finset Nat), ({2, 3, 6, 14} : Finset Nat), ({0, 4, 6, 14} : Finset Nat), ({4, 5, 6, 14} : Finset Nat), ({1, 2, 7, 14} : Finset Nat), ({2, 3, 7, 14} : Finset Nat), ({1, 4, 7, 14} : Finset Nat), ({4, 5, 7, 14} : Finset Nat), ({3, 6, 7, 14} : Finset Nat), ({5, 6, 7, 14} : Finset Nat), ({0, 2, 8, 14} : Finset Nat), ({1, 2, 8, 14} : Finset Nat), ({0, 4, 8, 14} : Finset Nat), ({1, 4, 8, 14} : Finset Nat), ({2, 6, 8, 14} : Finset Nat), ({4, 6, 8, 14} : Finset Nat), ({2, 7, 8, 14} : Finset Nat), ({4, 7, 8, 14} : Finset Nat), ({0, 2, 10, 14} : Finset Nat), ({2, 3, 10, 14} : Finset Nat), ({2, 4, 10, 14} : Finset Nat), ({0, 6, 10, 14} : Finset Nat), ({3, 6, 10, 14} : Finset Nat), ({4, 6, 10, 14} : Finset Nat), ({2, 7, 10, 14} : Finset Nat), ({6, 7, 10, 14} : Finset Nat), ({0, 8, 10, 14} : Finset Nat), ({4, 8, 10, 14} : Finset Nat), ({6, 8, 10, 14} : Finset Nat), ({8, 9, 10, 14} : Finset Nat), ({1, 2, 11, 14} : Finset Nat), ({2, 3, 11, 14} : Finset Nat), ({2, 4, 11, 14} : Finset Nat), ({2, 6, 11, 14} : Finset Nat), ({1, 7, 11, 14} : Finset Nat), ({3, 7, 11, 14} : Finset Nat), ({4, 7, 11, 14} : Finset Nat), ({6, 7, 11, 14} : Finset Nat), ({1, 8, 11, 14} : Finset Nat), ({4, 8, 11, 14} : Finset Nat), ({7, 8, 11, 14} : Finset Nat), ({8, 9, 11, 14} : Finset Nat), ({3, 10, 11, 14} : Finset Nat), ({6, 10, 11, 14} : Finset Nat), ({7, 10, 11, 14} : Finset Nat), ({9, 10, 11, 14} : Finset Nat), ({0, 4, 12, 14} : Finset Nat), ({2, 4, 12, 14} : Finset Nat), ({4, 5, 12, 14} : Finset Nat), ({0, 6, 12, 14} : Finset Nat), ({2, 6, 12, 14} : Finset Nat), ({5, 6, 12, 14} : Finset Nat), ({4, 7, 12, 14} : Finset Nat), ({6, 7, 12, 14} : Finset Nat), ({0, 8, 12, 14} : Finset Nat), ({2, 8, 12, 14} : Finset Nat), ({6, 8, 12, 14} : Finset Nat), ({8, 9, 12, 14} : Finset Nat), ({0, 10, 12, 14} : Finset Nat), ({2, 10, 12, 14} : Finset Nat), ({4, 10, 12, 14} : Finset Nat), ({9, 10, 12, 14} : Finset Nat), ({8, 11, 12, 14} : Finset Nat), ({10, 11, 12, 14} : Finset Nat), ({1, 4, 13, 14} : Finset Nat), ({2, 4, 13, 14} : Finset Nat), ({4, 5, 13, 14} : Finset Nat), ({4, 6, 13, 14} : Finset Nat), ({1, 7, 13, 14} : Finset Nat), ({2, 7, 13, 14} : Finset Nat), ({5, 7, 13, 14} : Finset Nat), ({6, 7, 13, 14} : Finset Nat), ({1, 8, 13, 14} : Finset Nat), ({2, 8, 13, 14} : Finset Nat), ({7, 8, 13, 14} : Finset Nat), ({8, 9, 13, 14} : Finset Nat), ({8, 10, 13, 14} : Finset Nat), ({1, 11, 13, 14} : Finset Nat), ({2, 11, 13, 14} : Finset Nat), ({4, 11, 13, 14} : Finset Nat), ({9, 11, 13, 14} : Finset Nat), ({10, 11, 13, 14} : Finset Nat), ({5, 12, 13, 14} : Finset Nat), ({6, 12, 13, 14} : Finset Nat), ({7, 12, 13, 14} : Finset Nat), ({9, 12, 13, 14} : Finset Nat), ({10, 12, 13, 14} : Finset Nat), ({11, 12, 13, 14} : Finset Nat), ({0, 3, 5, 15} : Finset Nat), ({1, 3, 5, 15} : Finset Nat), ({0, 3, 6, 15} : Finset Nat), ({2, 3, 6, 15} : Finset Nat), ({0, 5, 6, 15} : Finset Nat), ({4, 5, 6, 15} : Finset Nat), ({1, 3, 7, 15} : Finset Nat), ({2, 3, 7, 15} : Finset Nat), ({1, 5, 7, 15} : Finset Nat), ({4, 5, 7, 15} : Finset Nat), ({2, 6, 7, 15} : Finset Nat), ({4, 6, 7, 15} : Finset Nat), ({0, 3, 9, 15} : Finset Nat), ({1, 3, 9, 15} : Finset Nat), ({0, 5, 9, 15} : Finset Nat), ({1, 5, 9, 15} : Finset Nat), ({3, 6, 9, 15} : Finset Nat), ({5, 6, 9, 15} : Finset Nat), ({3, 7, 9, 15} : Finset Nat), ({5, 7, 9, 15} : Finset Nat), ({0, 3, 10, 15} : Finset Nat), ({2, 3, 10, 15} : Finset Nat), ({3, 5, 10, 15} : Finset Nat), ({0, 6, 10, 15} : Finset Nat), ({2, 6, 10, 15} : Finset Nat), ({5, 6, 10, 15} : Finset Nat), ({3, 7, 10, 15} : Finset Nat), ({6, 7, 10, 15} : Finset Nat), ({0, 9, 10, 15} : Finset Nat), ({5, 9, 10, 15} : Finset Nat), ({6, 9, 10, 15} : Finset Nat), ({8, 9, 10, 15} : Finset Nat), ({1, 3, 11, 15} : Finset Nat), ({2, 3, 11, 15} : Finset Nat), ({3, 5, 11, 15} : Finset Nat), ({3, 6, 11, 15} : Finset Nat), ({1, 7, 11, 15} : Finset Nat), ({2, 7, 11, 15} : Finset Nat), ({5, 7, 11, 15} : Finset Nat), ({6, 7, 11, 15} : Finset Nat), ({1, 9, 11, 15} : Finset Nat), ({5, 9, 11, 15} : Finset Nat), ({7, 9, 11, 15} : Finset Nat), ({8, 9, 11, 15} : Finset Nat), ({2, 10, 11, 15} : Finset Nat), ({6, 10, 11, 15} : Finset Nat), ({7, 10, 11, 15} : Finset Nat), ({8, 10, 11, 15} : Finset Nat), ({0, 5, 12, 15} : Finset Nat), ({3, 5, 12, 15} : Finset Nat), ({4, 5, 12, 15} : Finset Nat), ({0, 6, 12, 15} : Finset Nat), ({3, 6, 12, 15} : Finset Nat), ({4, 6, 12, 15} : Finset Nat), ({5, 7, 12, 15} : Finset Nat), ({6, 7, 12, 15} : Finset Nat), ({0, 9, 12, 15} : Finset Nat), ({3, 9, 12, 15} : Finset Nat), ({6, 9, 12, 15} : Finset Nat), ({8, 9, 12, 15} : Finset Nat), ({0, 10, 12, 15} : Finset Nat), ({3, 10, 12, 15} : Finset Nat), ({5, 10, 12, 15} : Finset Nat), ({8, 10, 12, 15} : Finset Nat), ({9, 11, 12, 15} : Finset Nat), ({10, 11, 12, 15} : Finset Nat), ({1, 5, 13, 15} : Finset Nat), ({3, 5, 13, 15} : Finset Nat), ({4, 5, 13, 15} : Finset Nat), ({5, 6, 13, 15} : Finset Nat), ({1, 7, 13, 15} : Finset Nat), ({3, 7, 13, 15} : Finset Nat), ({4, 7, 13, 15} : Finset Nat), ({6, 7, 13, 15} : Finset Nat), ({1, 9, 13, 15} : Finset Nat), ({3, 9, 13, 15} : Finset Nat), ({7, 9, 13, 15} : Finset Nat), ({8, 9, 13, 15} : Finset Nat), ({9, 10, 13, 15} : Finset Nat), ({1, 11, 13, 15} : Finset Nat), ({3, 11, 13, 15} : Finset Nat), ({5, 11, 13, 15} : Finset Nat), ({8, 11, 13, 15} : Finset Nat), ({10, 11, 13, 15} : Finset Nat), ({4, 12, 13, 15} : Finset Nat), ({6, 12, 13, 15} : Finset Nat), ({7, 12, 13, 15} : Finset Nat), ({8, 12, 13, 15} : Finset Nat), ({10, 12, 13, 15} : Finset Nat), ({11, 12, 13, 15} : Finset Nat), ({2, 6, 14, 15} : Finset Nat), ({3, 6, 14, 15} : Finset Nat), ({4, 6, 14, 15} : Finset Nat), ({5, 6, 14, 15} : Finset Nat), ({2, 7, 14, 15} : Finset Nat), ({3, 7, 14, 15} : Finset Nat), ({4, 7, 14, 15} : Finset Nat), ({5, 7, 14, 15} : Finset Nat), ({2, 10, 14, 15} : Finset Nat), ({3, 10, 14, 15} : Finset Nat), ({7, 10, 14, 15} : Finset Nat), ({8, 10, 14, 15} : Finset Nat), ({9, 10, 14, 15} : Finset Nat), ({2, 11, 14, 15} : Finset Nat), ({3, 11, 14, 15} : Finset Nat), ({6, 11, 14, 15} : Finset Nat), ({8, 11, 14, 15} : Finset Nat), ({9, 11, 14, 15} : Finset Nat), ({4, 12, 14, 15} : Finset Nat), ({5, 12, 14, 15} : Finset Nat), ({7, 12, 14, 15} : Finset Nat), ({8, 12, 14, 15} : Finset Nat), ({9, 12, 14, 15} : Finset Nat), ({11, 12, 14, 15} : Finset Nat), ({4, 13, 14, 15} : Finset Nat), ({5, 13, 14, 15} : Finset Nat), ({6, 13, 14, 15} : Finset Nat), ({8, 13, 14, 15} : Finset Nat), ({9, 13, 14, 15} : Finset Nat), ({10, 13, 14, 15} : Finset Nat)}
  | 5 => {({0, 1, 2, 3, 4} : Finset Nat), ({0, 1, 2, 3, 5} : Finset Nat), ({0, 1, 2, 4, 5} : Finset Nat), ({0, 1, 3, 4, 5} : Finset Nat), ({0, 1, 2, 3, 6} : Finset Nat), ({0, 1, 2, 4, 6} : Finset Nat), ({0, 2, 3, 4, 6} : Finset Nat), ({0, 1, 3, 5, 6} : Finset Nat), ({0, 2, 3, 5, 6} : Finset Nat), ({0, 1, 4, 5, 6} : Finset Nat), ({0, 2, 4, 5, 6} : Finset Nat), ({0, 3, 4, 5, 6} : Finset Nat), ({0, 1, 2, 3, 7} : Finset Nat), ({0, 1, 2, 4, 7} : Finset Nat), ({1, 2, 3, 4, 7} : Finset Nat), ({0, 1, 3, 5, 7} : Finset Nat), ({1, 2, 3, 5, 7} : Finset Nat), ({0, 1, 4, 5, 7} : Finset Nat), ({1, 2, 4, 5, 7} : Finset Nat), ({1, 3, 4, 5, 7} : Finset Nat), ({0, 2, 3, 6, 7} : Finset Nat), ({1, 2, 3, 6, 7} : Finset Nat), ({0, 2, 4, 6, 7} : Finset Nat), ({1, 2, 4, 6, 7} : Finset Nat), ({2, 3, 4, 6, 7} : Finset Nat), ({0, 3, 5, 6, 7} : Finset Nat), ({1, 3, 5, 6, 7} : Finset Nat), ({2, 3, 5, 6, 7} : Finset Nat), ({0, 4, 5, 6, 7} : Finset Nat), ({1, 4, 5, 6, 7} : Finset Nat), ({2, 4, 5, 6, 7} : Finset Nat), ({3, 4, 5, 6, 7} : Finset Nat), ({0, 1, 2, 3, 8} : Finset Nat), ({0, 1, 4, 5, 8} : Finset Nat), ({0, 2, 4, 6, 8} : Finset Nat), ({1, 2, 4, 7, 8} : Finset Nat), ({0, 1, 2, 3, 9} : Finset Nat), ({0, 1, 4, 5, 9} : Finset Nat), ({0, 3, 5, 6, 9} : Finset Nat), ({1, 3, 5, 7, 9} : Finset Nat), ({0, 1, 2, 8, 9} : Finset Nat), ({0, 1, 3, 8, 9} : Finset Nat), ({0, 1, 4, 8, 9} : Finset Nat), ({0, 1, 5, 8, 9} : Finset Nat), ({0, 1, 2, 3, 10} : Finset Nat), ({0, 2, 4, 6, 10} : Finset Nat), ({0, 3, 5, 6, 10} : Finset Nat), ({2, 3, 6, 7, 10} : Finset Nat), ({0, 1, 2, 8, 10} : Finset Nat), ({0, 2, 3, 8, 10} : Finset Nat), ({0, 2, 4, 8, 10} : Finset Nat), ({0, 2, 6, 8, 10} : Finset Nat), ({0, 1, 3, 9, 10} : Finset Nat), ({0, 2, 3, 9, 10} : Finset Nat), ({0, 3, 5, 9, 10} : Finset Nat), ({0, 3, 6, 9, 10} : Finset Nat), ({0, 1, 8, 9, 10} : Finset Nat), ({0, 2, 8, 9, 10} : Finset Nat), ({0, 3, 8, 9, 10} : Finset Nat), ({0, 1, 2, 3, 11} : Finset Nat), ({1, 2, 4, 7, 11} : Finset Nat), ({1, 3, 5, 7, 11} : Finset Nat), ({2, 3, 6, 7, 11} : Finset Nat), ({0, 1, 2, 8, 11} : Finset Nat), ({1, 2, 3, 8, 11} : Finset Nat), ({1, 2, 4, 8, 11} : Finset Nat), ({1, 2, 7, 8, 11} : Finset Nat), ({0, 1, 3, 9, 11} : Finset Nat), ({1, 2, 3, 9, 11} : Finset Nat), ({1, 3, 5, 9, 11} : Finset Nat), ({1, 3, 7, 9, 11} : Finset Nat), ({0, 1, 8, 9, 11} : Finset Nat), ({1, 2, 8, 9, 11} : Finset Nat), ({1, 3, 8, 9, 11} : Finset Nat), ({0, 2, 3, 10, 11} : Finset Nat), ({1, 2, 3, 10, 11} : Finset Nat), ({2, 3, 6, 10, 11} : Finset Nat), ({2, 3, 7, 10, 11} : Finset Nat), ({0, 2, 8, 10, 11} : Finset Nat), ({1, 2, 8, 10, 11} : Finset Nat), ({2, 3, 8, 10, 11} : Finset Nat), ({0, 3, 9, 10, 11} : Finset Nat), ({1, 3, 9, 10, 11} : Finset Nat), ({2, 3, 9, 10, 11} : Finset Nat), ({0, 8, 9, 10, 11} : Finset Nat), ({1, 8, 9, 10, 11} : Finset Nat), ({2, 8, 9, 10, 11} : Finset Nat), ({3, 8, 9, 10, 11} : Finset Nat), ({0, 1, 4, 5, 12} : Finset Nat), ({0, 2, 4, 6, 12} : Finset Nat), ({0, 3, 5, 6, 12} : Finset Nat), ({4, 5, 6, 7, 12} : Finset Nat), ({0, 1, 4, 8, 12} : Finset Nat), ({0, 2, 4, 8, 12} : Finset Nat), ({0, 4, 5, 8, 12} : Finset Nat), ({0, 4, 6, 8, 12} : Finset Nat), ({0, 1, 5, 9, 12} : Finset Nat), ({0, 3, 5, 9, 12} : Finset Nat), ({0, 4, 5, 9, 12} : Finset Nat), ({0, 5, 6, 9, 12} : Finset Nat), ({0, 1, 8, 9, 12} : Finset Nat), ({0, 4, 8, 9, 12} : Finset Nat), ({0, 5, 8, 9, 12} : Finset Nat), ({0, 2, 6, 10, 12} : Finset Nat), ({0, 3, 6, 10, 12} : Finset Nat), ({0, 4, 6, 10, 12} : Finset Nat), ({0, 5, 6, 10, 12} : Finset Nat), ({0, 2, 8, 10, 12} : Finset Nat), ({0, 4, 8, 10, 12} : Finset Nat), ({0, 6, 8, 10, 12} : Finset Nat), ({0, 3, 9, 10, 12} : Finset Nat), ({0, 5, 9, 10, 12} : Finset Nat), ({0, 6, 9, 10, 12} : Finset Nat), ({8, 9, 10, 11, 12} : Finset Nat), ({0, 1, 4, 5, 13} : Finset Nat), ({1, 2, 4, 7, 13} : Finset Nat), ({1, 3, 5, 7, 13} : Finset Nat), ({4, 5, 6, 7, 13} : Finset Nat), ({0, 1, 4, 8, 13} : Finset Nat), ({1, 2, 4, 8, 13} : Finset Nat), ({1, 4, 5, 8, 13} : Finset Nat), ({1, 4, 7, 8, 13} : Finset Nat), ({0, 1, 5, 9, 13} : Finset Nat), ({1, 3, 5, 9, 13} : Finset Nat), ({1, 4, 5, 9, 13} : Finset Nat), ({1, 5, 7, 9, 13} : Finset Nat), ({0, 1, 8, 9, 13} : Finset Nat), ({1, 4, 8, 9, 13} : Finset Nat), ({1, 5, 8, 9, 13} : Finset Nat), ({1, 2, 7, 11, 13} : Finset Nat), ({1, 3, 7, 11, 13} : Finset Nat), ({1, 4, 7, 11, 13} : Finset Nat), ({1, 5, 7, 11, 13} : Finset Nat), ({1, 2, 8, 11, 13} : Finset Nat), ({1, 4, 8, 11, 13} : Finset Nat), ({1, 7, 8, 11, 13} : Finset Nat), ({1, 3, 9, 11, 13} : Finset Nat), ({1, 5, 9, 11, 13} : Finset Nat), ({1, 7, 9, 11, 13} : Finset Nat), ({8, 9, 10, 11, 13} : Finset Nat), ({0, 4, 5, 12, 13} : Finset Nat), ({1, 4, 5, 12, 13} : Finset Nat), ({4, 5, 6, 12, 13} : Finset Nat), ({4, 5, 7, 12, 13} : Finset Nat), ({0, 4, 8, 12, 13} : Finset Nat), ({1, 4, 8, 12, 13} : Finset Nat), ({4, 5, 8, 12, 13} : Finset Nat), ({0, 5, 9, 12, 13} : Finset Nat), ({1, 5, 9, 12, 13} : Finset Nat), ({4, 5, 9, 12, 13} : Finset Nat), ({0, 8, 9, 12, 13} : Finset Nat), ({1, 8, 9, 12, 13} : Finset Nat), ({4, 8, 9, 12, 13} : Finset Nat), ({5, 8, 9, 12, 13} : Finset Nat), ({8, 9, 10, 12, 13} : Finset Nat), ({8, 9, 11, 12, 13} : Finset Nat), ({0, 2, 4, 6, 14} : Finset Nat), ({1, 2, 4, 7, 14} : Finset Nat), ({2, 3, 6, 7, 14} : Finset Nat), ({4, 5, 6, 7, 14} : Finset Nat), ({0, 2, 4, 8, 14} : Finset Nat), ({1, 2, 4, 8, 14} : Finset Nat), ({2, 4, 6, 8, 14} : Finset Nat), ({2, 4, 7, 8, 14} : Finset Nat), ({0, 2, 6, 10, 14} : Finset Nat), ({2, 3, 6, 10, 14} : Finset Nat), ({2, 4, 6, 10, 14} : Finset Nat), ({2, 6, 7, 10, 14} : Finset Nat), ({0, 2, 8, 10, 14} : Finset Nat), ({2, 4, 8, 10, 14} : Finset Nat), ({2, 6, 8, 10, 14} : Finset Nat), ({1, 2, 7, 11, 14} : Finset Nat), ({2, 3, 7, 11, 14} : Finset Nat), ({2, 4, 7, 11, 14} : Finset Nat), ({2, 6, 7, 11, 14} : Finset Nat), ({1, 2, 8, 11, 14} : Finset Nat), ({2, 4, 8, 11, 14} : Finset Nat), ({2, 7, 8, 11, 14} : Finset Nat), ({2, 3, 10, 11, 14} : Finset Nat), ({2, 6, 10, 11, 14} : Finset Nat), ({2, 7, 10, 11, 14} : Finset Nat), ({8, 9, 10, 11, 14} : Finset Nat), ({0, 4, 6, 12, 14} : Finset Nat), ({2, 4, 6, 12, 14} : Finset Nat), ({4, 5, 6, 12, 14} : Finset Nat), ({4, 6, 7, 12, 14} : Finset Nat), ({0, 4, 8, 12, 14} : Finset Nat), ({2, 4, 8, 12, 14} : Finset Nat), ({4, 6, 8, 12, 14} : Finset Nat), ({0, 6, 10, 12, 14} : Finset Nat), ({2, 6, 10, 12, 14} : Finset Nat), ({4, 6, 10, 12, 14} : Finset Nat), ({0, 8, 10, 12, 14} : Finset Nat), ({2, 8, 10, 12, 14} : Finset Nat), ({4, 8, 10, 12, 14} : Finset Nat), ({6, 8, 10, 12, 14} : Finset Nat), ({8, 9, 10, 12, 14} : Finset Nat), ({8, 10, 11, 12, 14} : Finset Nat), ({1, 4, 7, 13, 14} : Finset Nat), ({2, 4, 7, 13, 14} : Finset Nat), ({4, 5, 7, 13, 14} : Finset Nat), ({4, 6, 7, 13, 14} : Finset Nat), ({1, 4, 8, 13, 14} : Finset Nat), ({2, 4, 8, 13, 14} : Finset Nat), ({4, 7, 8, 13, 14} : Finset Nat), ({1, 7, 11, 13, 14} : Finset Nat), ({2, 7, 11, 13, 14} : Finset Nat), ({4, 7, 11, 13, 14} : Finset Nat), ({1, 8, 11, 13, 14} : Finset Nat), ({2, 8, 11, 13, 14} : Finset Nat), ({4, 8, 11, 13, 14} : Finset Nat), ({7, 8, 11, 13, 14} : Finset Nat), ({8, 9, 11, 13, 14} : Finset Nat), ({8, 10, 11, 13, 14} : Finset Nat), ({4, 5, 12, 13, 14} : Finset Nat), ({4, 6, 12, 13, 14} : Finset Nat), ({4, 7, 12, 13, 14} : Finset Nat), ({8, 9, 12, 13, 14} : Finset Nat), ({8, 10, 12, 13, 14} : Finset Nat), ({8, 11, 12, 13, 14} : Finset Nat), ({0, 3, 5, 6, 15} : Finset Nat), ({1, 3, 5, 7, 15} : Finset Nat), ({2, 3, 6, 7, 15} : Finset Nat), ({4, 5, 6, 7, 15} : Finset Nat), ({0, 3, 5, 9, 15} : Finset Nat), ({1, 3, 5, 9, 15} : Finset Nat), ({3, 5, 6, 9, 15} : Finset Nat), ({3, 5, 7, 9, 15} : Finset Nat), ({0, 3, 6, 10, 15} : Finset Nat), ({2, 3, 6, 10, 15} : Finset Nat), ({3, 5, 6, 10, 15} : Finset Nat), ({3, 6, 7, 10, 15} : Finset Nat), ({0, 3, 9, 10, 15} : Finset Nat), ({3, 5, 9, 10, 15} : Finset Nat), ({3, 6, 9, 10, 15} : Finset Nat), ({1, 3, 7, 11, 15} : Finset Nat), ({2, 3, 7, 11, 15} : Finset Nat), ({3, 5, 7, 11, 15} : Finset Nat), ({3, 6, 7, 11, 15} : Finset Nat), ({1, 3, 9, 11, 15} : Finset Nat), ({3, 5, 9, 11, 15} : Finset Nat), ({3, 7, 9, 11, 15} : Finset Nat), ({2, 3, 10, 11, 15} : Finset Nat), ({3, 6, 10, 11, 15} : Finset Nat), ({3, 7, 10, 11, 15} : Finset Nat), ({8, 9, 10, 11, 15} : Finset Nat), ({0, 5, 6, 12, 15} : Finset Nat), ({3, 5, 6, 12, 15} : Finset Nat), ({4, 5, 6, 12, 15} : Finset Nat), ({5, 6, 7, 12, 15} : Finset Nat), ({0, 5, 9, 12, 15} : Finset Nat), ({3, 5, 9, 12, 15} : Finset Nat), ({5, 6, 9, 12, 15} : Finset Nat), ({0, 6, 10, 12, 15} : Finset Nat), ({3, 6, 10, 12, 15} : Finset Nat), ({5, 6, 10, 12, 15} : Finset Nat), ({0, 9, 10, 12, 15} : Finset Nat), ({3, 9, 10, 12, 15} : Finset Nat), ({5, 9, 10, 12, 15} : Finset Nat), ({6, 9, 10, 12, 15} : Finset Nat), ({8, 9, 10, 12, 15} : Finset Nat), ({9, 10, 11, 12, 15} : Finset Nat), ({1, 5, 7, 13, 15} : Finset Nat), ({3, 5, 7, 13, 15} : Finset Nat), ({4, 5, 7, 13, 15} : Finset Nat), ({5, 6, 7, 13, 15} : Finset Nat), ({1, 5, 9, 13, 15} : Finset Nat), ({3, 5, 9, 13, 15} : Finset Nat), ({5, 7, 9, 13, 15} : Finset Nat), ({1, 7, 11, 13, 15} : Finset Nat), ({3, 7, 11, 13, 15} : Finset Nat), ({5, 7, 11, 13, 15} : Finset Nat), ({1, 9, 11, 13, 15} : Finset Nat), ({3, 9, 11, 13, 15} : Finset Nat), ({5, 9, 11, 13, 15} : Finset Nat), ({7, 9, 11, 13, 15} : Finset Nat), ({8, 9, 11, 13, 15} : Finset Nat), ({9, 10, 11, 13, 15} : Finset Nat), ({4, 5, 12, 13, 15} : Finset Nat), ({5, 6, 12, 13, 15} : Finset Nat), ({5, 7, 12, 13, 15} : Finset Nat), ({8, 9, 12, 13, 15} : Finset Nat), ({9, 10, 12, 13, 15} : Finset Nat), ({9, 11, 12, 13, 15} : Finset Nat), ({2, 6, 7, 14, 15} : Finset Nat), ({3, 6, 7, 14, 15} : Finset Nat), ({4, 6, 7, 14, 15} : Finset Nat), ({5, 6, 7, 14, 15} : Finset Nat), ({2, 6, 10, 14, 15} : Finset Nat), ({3, 6, 10, 14, 15} : Finset Nat), ({6, 7, 10, 14, 15} : Finset Nat), ({2, 7, 11, 14, 15} : Finset Nat), ({3, 7, 11, 14, 15} : Finset Nat), ({6, 7, 11, 14, 15} : Finset Nat), ({2, 10, 11, 14, 15} : Finset Nat), ({3, 10, 11, 14, 15} : Finset Nat), ({6, 10, 11, 14, 15} : Finset Nat), ({7, 10, 11, 14, 15} : Finset Nat), ({8, 10, 11, 14, 15} : Finset Nat), ({9, 10, 11, 14, 15} : Finset Nat), ({4, 6, 12, 14, 15} : Finset Nat), ({5, 6, 12, 14, 15} : Finset Nat), ({6, 7, 12, 14, 15} : Finset Nat), ({8, 10, 12, 14, 15} : Finset Nat), ({9, 10, 12, 14, 15} : Finset Nat), ({10, 11, 12, 14, 15} : Finset Nat), ({4, 7, 13, 14, 15} : Finset Nat), ({5, 7, 13, 14, 15} : Finset Nat), ({6, 7, 13, 14, 15} : Finset Nat), ({8, 11, 13, 14, 15} : Finset Nat), ({9, 11, 13, 14, 15} : Finset Nat), ({10, 11, 13, 14, 15} : Finset Nat), ({4, 12, 13, 14, 15} : Finset Nat), ({5, 12, 13, 14, 15} : Finset Nat), ({6, 12, 13, 14, 15} : Finset Nat), ({7, 12, 13, 14, 15} : Finset Nat), ({8, 12, 13, 14, 15} : Finset Nat), ({9, 12, 13, 14, 15} : Finset Nat), ({10, 12, 13, 14, 15} : Finset Nat), ({11, 12, 13, 14, 15} : Finset Nat)}
  | 7 => {({0, 1, 2, 3, 4, 5, 8} : Finset Nat), ({0, 1, 2, 3, 4, 6, 8} : Finset Nat), ({0, 1, 2, 4, 5, 6, 8} : Finset Nat), ({0, 1, 2, 3, 4, 7, 8} : Finset Nat), ({0, 1, 2, 4, 5, 7, 8} : Finset Nat), ({0, 1, 2, 4, 6, 7, 8} : Finset Nat), ({0, 1, 2, 3, 4, 5, 9} : Finset Nat), ({0, 1, 2, 3, 5, 6, 9} : Finset Nat), ({0, 1, 3, 4, 5, 6, 9} : Finset Nat), ({0, 1, 2, 3, 5, 7, 9} : Finset Nat), ({0, 1, 3, 4, 5, 7, 9} : Finset Nat), ({0, 1, 3, 5, 6, 7, 9} : Finset Nat), ({0, 1, 2, 3, 4, 8, 9} : Finset Nat), ({0, 1, 2, 3, 5, 8, 9} : Finset Nat), ({0, 1, 2, 4, 5, 8, 9} : Finset Nat), ({0, 1, 3, 4, 5, 8, 9} : Finset Nat), ({0, 1, 2, 3, 4, 6, 10} : Finset Nat), ({0, 1, 2, 3, 5, 6, 10} : Finset Nat), ({0, 2, 3, 4, 5, 6, 10} : Finset Nat), ({0, 1, 2, 3, 6, 7, 10} : Finset Nat), ({0, 2, 3, 4, 6, 7, 10} : Finset Nat), ({0, 2, 3, 5, 6, 7, 10} : Finset Nat), ({0, 1, 2, 3, 4, 8, 10} : Finset Nat), ({0, 1, 2, 3, 6, 8, 10} : Finset Nat), ({0, 1, 2, 4, 6, 8, 10} : Finset Nat), ({0, 2, 3, 4, 6, 8, 10} : Finset Nat), ({0, 1, 2, 3, 5, 9, 10} : Finset Nat), ({0, 1, 2, 3, 6, 9, 10} : Finset Nat), ({0, 1, 3, 5, 6, 9, 10} : Finset Nat), ({0, 2, 3, 5, 6, 9, 10} : Finset Nat), ({0, 1, 2, 4, 8, 9, 10} : Finset Nat), ({0, 1, 3, 5, 8, 9, 10} : Finset Nat), ({0, 2, 3, 6, 8, 9, 10} : Finset Nat), ({0, 1, 2, 3, 4, 7, 11} : Finset Nat), ({0, 1, 2, 3, 5, 7, 11} : Finset Nat), ({1, 2, 3, 4, 5, 7, 11} : Finset Nat), ({0, 1, 2, 3, 6, 7, 11} : Finset Nat), ({1, 2, 3, 4, 6, 7, 11} : Finset Nat), ({1, 2, 3, 5, 6, 7, 11} : Finset Nat), ({0, 1, 2, 3, 4, 8, 11} : Finset Nat), ({0, 1, 2, 3, 7, 8, 11} : Finset Nat), ({0, 1, 2, 4, 7, 8, 11} : Finset Nat), ({1, 2, 3, 4, 7, 8, 11} : Finset Nat), ({0, 1, 2, 3, 5, 9, 11} : Finset Nat), ({0, 1, 2, 3, 7, 9, 11} : Finset Nat), ({0, 1, 3, 5, 7, 9, 11} : Finset Nat), ({1, 2, 3, 5, 7, 9, 11} : Finset Nat), ({0, 1, 2, 4, 8, 9, 11} : Finset Nat), ({0, 1, 3, 5, 8, 9, 11} : Finset Nat), ({1, 2, 3, 7, 8, 9, 11} : Finset Nat), ({0, 1, 2, 3, 6, 10, 11} : Finset Nat), ({0, 1, 2, 3, 7, 10, 11} : Finset Nat), ({0, 2, 3, 6, 7, 10, 11} : Finset Nat), ({1, 2, 3, 6, 7, 10, 11} : Finset Nat), ({0, 1, 2, 4, 8, 10, 11} : Finset Nat), ({0, 2, 3, 6, 8, 10, 11} : Finset Nat), ({1, 2, 3, 7, 8, 10, 11} : Finset Nat), ({0, 1, 3, 5, 9, 10, 11} : Finset Nat), ({0, 2, 3, 6, 9, 10, 11} : Finset Nat), ({1, 2, 3, 7, 9, 10, 11} : Finset Nat), ({0, 1, 2, 4, 5, 6, 12} : Finset Nat), ({0, 1, 3, 4, 5, 6, 12} : Finset Nat), ({0, 2, 3, 4, 5, 6, 12} : Finset Nat), ({0, 1, 4, 5, 6, 7, 12} : Finset Nat), ({0, 2, 4, 5, 6, 7, 12} : Finset Nat), ({0, 3, 4, 5, 6, 7, 12} : Finset Nat), ({0, 1, 2, 4, 5, 8, 12} : Finset Nat), ({0, 1, 2, 4, 6, 8, 12} : Finset Nat), ({0, 1, 4, 5, 6, 8, 12} : Finset Nat), ({0, 2, 4, 5, 6, 8, 12} : Finset Nat), ({0, 1, 3, 4, 5, 9, 12} : Finset Nat), ({0, 1, 3, 5, 6, 9, 12} : Finset Nat), ({0, 1, 4, 5, 6, 9, 12} : Finset Nat), ({0, 3, 4, 5, 6, 9, 12} : Finset Nat), ({0, 1, 2, 4, 8, 9, 12} : Finset Nat), ({0, 1, 3, 5, 8, 9, 12} : Finset Nat), ({0, 4, 5, 6, 8, 9, 12} : Finset Nat), ({0, 2, 3, 4, 6, 10, 12} : Finset Nat), ({0, 2, 3, 5, 6, 10, 12} : Finset Nat), ({0, 2, 4, 5, 6, 10, 12} : Finset Nat), ({0, 3, 4, 5, 6, 10, 12} : Finset Nat), ({0, 1, 2, 4, 8, 10, 12} : Finset Nat), ({0, 2, 3, 6, 8, 10, 12} : Finset Nat), ({0, 4, 5, 6, 8, 10, 12} : Finset Nat), ({0, 1, 3, 5, 9, 10, 12} : Finset Nat), ({0, 2, 3, 6, 9, 10, 12} : Finset Nat), ({0, 4, 5, 6, 9, 10, 12} : Finset Nat), ({0, 1, 2, 8, 9, 10, 12} : Finset Nat), ({0, 1, 3, 8, 9, 10, 12} : Finset Nat), ({0, 2, 3, 8, 9, 10, 12} : Finset Nat), ({0, 1, 4, 8, 9, 10, 12} : Finset Nat), ({0, 2, 4, 8, 9, 10, 12} : Finset Nat), ({0, 1, 5, 8, 9, 10, 12} : Finset Nat), ({0, 3, 5, 8, 9, 10, 12} : Finset Nat), ({0, 4, 5, 8, 9, 10, 12} : Finset Nat), ({0, 2, 6, 8, 9, 10, 12} : Finset Nat), ({0, 3, 6, 8, 9, 10, 12} : Finset Nat), ({0, 4, 6, 8, 9, 10, 12} : Finset Nat), ({0, 5, 6, 8, 9, 10, 12} : Finset Nat), ({0, 1, 8, 9, 10, 11, 12} : Finset Nat), ({0, 2, 8, 9, 10, 11, 12} : Finset Nat), ({0, 3, 8, 9, 10, 11, 12} : Finset Nat), ({0, 1, 2, 4, 5, 7, 13} : Finset Nat), ({0, 1, 3, 4, 5, 7, 13} : Finset Nat), ({1, 2, 3, 4, 5, 7, 13} : Finset Nat), ({0, 1, 4, 5, 6, 7, 13} : Finset Nat), ({1, 2, 4, 5, 6, 7, 13} : Finset Nat), ({1, 3, 4, 5, 6, 7, 13} : Finset Nat), ({0, 1, 2, 4, 5, 8, 13} : Finset Nat), ({0, 1, 2, 4, 7, 8, 13} : Finset Nat), ({0, 1, 4, 5, 7, 8, 13} : Finset Nat), ({1, 2, 4, 5, 7, 8, 13} : Finset Nat), ({0, 1, 3, 4, 5, 9, 13} : Finset Nat), ({0, 1, 3, 5, 7, 9, 13} : Finset Nat), ({0, 1, 4, 5, 7, 9, 13} : Finset Nat), ({1, 3, 4, 5, 7, 9, 13} : Finset Nat), ({0, 1, 2, 4, 8, 9, 13} : Finset Nat), ({0, 1, 3, 5, 8, 9, 13} : Finset Nat), ({1, 4, 5, 7, 8, 9, 13} : Finset Nat), ({1, 2, 3, 4, 7, 11, 13} : Finset Nat), ({1, 2, 3, 5, 7, 11, 13} : Finset Nat), ({1, 2, 4, 5, 7, 11, 13} : Finset Nat), ({1, 3, 4, 5, 7, 11, 13} : Finset Nat), ({0, 1, 2, 4, 8, 11, 13} : Finset Nat), ({1, 2, 3, 7, 8, 11, 13} : Finset Nat), ({1, 4, 5, 7, 8, 11, 13} : Finset Nat), ({0, 1, 3, 5, 9, 11, 13} : Finset Nat), ({1, 2, 3, 7, 9, 11, 13} : Finset Nat), ({1, 4, 5, 7, 9, 11, 13} : Finset Nat), ({0, 1, 2, 8, 9, 11, 13} : Finset Nat), ({0, 1, 3, 8, 9, 11, 13} : Finset Nat), ({1, 2, 3, 8, 9, 11, 13} : Finset Nat), ({0, 1, 4, 8, 9, 11, 13} : Finset Nat), ({1, 2, 4, 8, 9, 11, 13} : Finset Nat), ({0, 1, 5, 8, 9, 11, 13} : Finset Nat), ({1, 3, 5, 8, 9, 11, 13} : Finset Nat), ({1, 4, 5, 8, 9, 11, 13} : Finset Nat), ({1, 2, 7, 8, 9, 11, 13} : Finset Nat), ({1, 3, 7, 8, 9, 11, 13} : Finset Nat), ({1, 4, 7, 8, 9, 11, 13} : Finset Nat), ({1, 5, 7, 8, 9, 11, 13} : Finset Nat), ({0, 1, 8, 9, 10, 11, 13} : Finset Nat), ({1, 2, 8, 9, 10, 11, 13} : Finset Nat), ({1, 3, 8, 9, 10, 11, 13} : Finset Nat), ({0, 1, 4, 5, 6, 12, 13} : Finset Nat), ({0, 1, 4, 5, 7, 12, 13} : Finset Nat), ({0, 4, 5, 6, 7, 12, 13} : Finset Nat), ({1, 4, 5, 6, 7, 12, 13} : Finset Nat), ({0, 1, 2, 4, 8, 12, 13} : Finset Nat), ({0, 4, 5, 6, 8, 12, 13} : Finset Nat), ({1, 4, 5, 7, 8, 12, 13} : Finset Nat), ({0, 1, 3, 5, 9, 12, 13} : Finset Nat), ({0, 4, 5, 6, 9, 12, 13} : Finset Nat), ({1, 4, 5, 7, 9, 12, 13} : Finset Nat), ({0, 1, 8, 9, 10, 12, 13} : Finset Nat), ({0, 4, 8, 9, 10, 12, 13} : Finset Nat), ({0, 5, 8, 9, 10, 12, 13} : Finset Nat), ({0, 1, 8, 9, 11, 12, 13} : Finset Nat), ({1, 4, 8, 9, 11, 12, 13} : Finset Nat), ({1, 5, 8, 9, 11, 12, 13} : Finset Nat), ({0, 8, 9, 10, 11, 12, 13} : Finset Nat), ({1, 8, 9, 10, 11, 12, 13} : Finset Nat), ({0, 1, 2, 4, 6, 7, 14} : Finset Nat), ({0, 2, 3, 4, 6, 7, 14} : Finset Nat), ({1, 2, 3, 4, 6, 7, 14} : Finset Nat), ({0, 2, 4, 5, 6, 7, 14} : Finset Nat), ({1, 2, 4, 5, 6, 7, 14} : Finset Nat), ({2, 3, 4, 5, 6, 7, 14} : Finset Nat), ({0, 1, 2, 4, 6, 8, 14} : Finset Nat), ({0, 1, 2, 4, 7, 8, 14} : Finset Nat), ({0, 2, 4, 6, 7, 8, 14} : Finset Nat), ({1, 2, 4, 6, 7, 8, 14} : Finset Nat), ({0, 2, 3, 4, 6, 10, 14} : Finset Nat), ({0, 2, 3, 6, 7, 10, 14} : Finset Nat), ({0, 2, 4, 6, 7, 10, 14} : Finset Nat), ({2, 3, 4, 6, 7, 10, 14} : Finset Nat), ({0, 1, 2, 4, 8, 10, 14} : Finset Nat), ({0, 2, 3, 6, 8, 10, 14} : Finset Nat), ({2, 4, 6, 7, 8, 10, 14} : Finset Nat), ({1, 2, 3, 4, 7, 11, 14} : Finset Nat), ({1, 2, 3, 6, 7, 11, 14} : Finset Nat), ({1, 2, 4, 6, 7, 11, 14} : Finset Nat), ({2, 3, 4, 6, 7, 11, 14} : Finset Nat), ({0, 1, 2, 4, 8, 11, 14} : Finset Nat), ({1, 2, 3, 7, 8, 11, 14} : Finset Nat), ({2, 4, 6, 7, 8, 11, 14} : Finset Nat), ({0, 2, 3, 6, 10, 11, 14} : Finset Nat), ({1, 2, 3, 7, 10, 11, 14} : Finset Nat), ({2, 4, 6, 7, 10, 11, 14} : Finset Nat), ({0, 1, 2, 8, 10, 11, 14} : Finset Nat), ({0, 2, 3, 8, 10, 11, 14} : Finset Nat), ({1, 2, 3, 8, 10, 11, 14} : Finset Nat), ({0, 2, 4, 8, 10, 11, 14} : Finset Nat), ({1, 2, 4, 8, 10, 11, 14} : Finset Nat), ({0, 2, 6, 8, 10, 11, 14} : Finset Nat), ({2, 3, 6, 8, 10, 11, 14} : Finset Nat), ({2, 4, 6, 8, 10, 11, 14} : Finset Nat), ({1, 2, 7, 8, 10, 11, 14} : Finset Nat), ({2, 3, 7, 8, 10, 11, 14} : Finset Nat), ({2, 4, 7, 8, 10, 11, 14} : Finset Nat), ({2, 6, 7, 8, 10, 11, 14} : Finset Nat), ({0, 2, 8, 9, 10, 11, 14} : Finset Nat), ({1, 2, 8, 9, 10, 11, 14} : Finset Nat), ({2, 3, 8, 9, 10, 11, 14} : Finset Nat), ({0, 2, 4, 5, 6, 12, 14} : Finset Nat), ({0, 2, 4, 6, 7, 12, 14} : Finset Nat), ({0, 4, 5, 6, 7, 12, 14} : Finset Nat), ({2, 4, 5, 6, 7, 12, 14} : Finset Nat), ({0, 1, 2, 4, 8, 12, 14} : Finset Nat), ({0, 4, 5, 6, 8, 12, 14} : Finset Nat), ({2, 4, 6, 7, 8, 12, 14} : Finset Nat), ({0, 2, 3, 6, 10, 12, 14} : Finset Nat), ({0, 4, 5, 6, 10, 12, 14} : Finset Nat), ({2, 4, 6, 7, 10, 12, 14} : Finset Nat), ({0, 2, 8, 9, 10, 12, 14} : Finset Nat), ({0, 4, 8, 9, 10, 12, 14} : Finset Nat), ({0, 6, 8, 9, 10, 12, 14} : Finset Nat), ({0, 2, 8, 10, 11, 12, 14} : Finset Nat), ({2, 4, 8, 10, 11, 12, 14} : Finset Nat), ({2, 6, 8, 10, 11, 12, 14} : Finset Nat), ({0, 8, 9, 10, 11, 12, 14} : Finset Nat), ({2, 8, 9, 10, 11, 12, 14} : Finset Nat), ({1, 2, 4, 5, 7, 13, 14} : Finset Nat), ({1, 2, 4, 6, 7, 13, 14} : Finset Nat), ({1, 4, 5, 6, 7, 13, 14} : Finset Nat), ({2, 4, 5, 6, 7, 13, 14} : Finset Nat), ({0, 1, 2, 4, 8, 13, 14} : Finset Nat), ({1, 4, 5, 7, 8, 13, 14} : Finset Nat), ({2, 4, 6, 7, 8, 13, 14} : Finset Nat), ({1, 2, 3, 7, 11, 13, 14} : Finset Nat), ({1, 4, 5, 7, 11, 13, 14} : Finset Nat), ({2, 4, 6, 7, 11, 13, 14} : Finset Nat), ({1, 2, 8, 9, 11, 13, 14} : Finset Nat), ({1, 4, 8, 9, 11, 13, 14} : Finset Nat), ({1, 7, 8, 9, 11, 13, 14} : Finset Nat), ({1, 2, 8, 10, 11, 13, 14} : Finset Nat), ({2, 4, 8, 10, 11, 13, 14} : Finset Nat), ({2, 7, 8, 10, 11, 13, 14} : Finset Nat), ({1, 8, 9, 10, 11, 13, 14} : Finset Nat), ({2, 8, 9, 10, 11, 13, 14} : Finset Nat), ({0, 4, 5, 6, 12, 13, 14} : Finset Nat), ({1, 4, 5, 7, 12, 13, 14} : Finset Nat), ({2, 4, 6, 7, 12, 13, 14} : Finset Nat), ({0, 1, 4, 8, 12, 13, 14} : Finset Nat), ({0, 2, 4, 8, 12, 13, 14} : Finset Nat), ({1, 2, 4, 8, 12, 13, 14} : Finset Nat), ({0, 4, 5, 8, 12, 13, 14} : Finset Nat), ({1, 4, 5, 8, 12, 13, 14} : Finset Nat), ({0, 4, 6, 8, 12, 13, 14} : Finset Nat), ({2, 4, 6, 8, 12, 13, 14} : Finset Nat), ({4, 5, 6, 8, 12, 13, 14} : Finset Nat), ({1, 4, 7, 8, 12, 13, 14} : Finset Nat), ({2, 4, 7, 8, 12, 13, 14} : Finset Nat), ({4, 5, 7, 8, 12, 13, 14} : Finset Nat), ({4, 6, 7, 8, 12, 13, 14} : Finset Nat), ({0, 4, 8, 9, 12, 13, 14} : Finset Nat), ({1, 4, 8, 9, 12, 13, 14} : Finset Nat), ({4, 5, 8, 9, 12, 13, 14} : Finset Nat), ({0, 4, 8, 10, 12, 13, 14} : Finset Nat), ({2, 4, 8, 10, 12, 13, 14} : Finset Nat), ({4, 6, 8, 10, 12, 13, 14} : Finset Nat), ({0, 8, 9, 10, 12, 13, 14} : Finset Nat), ({4, 8, 9, 10, 12, 13, 14} : Finset Nat), ({1, 4, 8, 11, 12, 13, 14} : Finset Nat), ({2, 4, 8, 11, 12, 13, 14} : Finset Nat), ({4, 7, 8, 11, 12, 13, 14} : Finset Nat), ({1, 8, 9, 11, 12, 13, 14} : Finset Nat), ({4, 8, 9, 11, 12, 13, 14} : Finset Nat), ({2, 8, 10, 11, 12, 13, 14} : Finset Nat), ({4, 8, 10, 11, 12, 13, 14} : Finset Nat), ({0, 1, 3, 5, 6, 7, 15} : Finset Nat), ({0, 2, 3, 5, 6, 7, 15} : Finset Nat), ({1, 2, 3, 5, 6, 7, 15} : Finset Nat), ({0, 3, 4, 5, 6, 7, 15} : Finset Nat), ({1, 3, 4, 5, 6, 7, 15} : Finset Nat), ({2, 3, 4, 5, 6, 7, 15} : Finset Nat), ({0, 1, 3, 5, 6, 9, 15} : Finset Nat), ({0, 1, 3, 5, 7, 9, 15} : Finset Nat), ({0, 3, 5, 6, 7, 9, 15} : Finset Nat), ({1, 3, 5, 6, 7, 9, 15} : Finset Nat), ({0, 2, 3, 5, 6, 10, 15} : Finset Nat), ({0, 2, 3, 6, 7, 10, 15} : Finset Nat), ({0, 3, 5, 6, 7, 10, 15} : Finset Nat), ({2, 3, 5, 6, 7, 10, 15} : Finset Nat), ({0, 1, 3, 5, 9, 10, 15} : Finset Nat), ({0, 2, 3, 6, 9, 10, 15} : Finset Nat), ({3, 5, 6, 7, 9, 10, 15} : Finset Nat), ({1, 2, 3, 5, 7, 11, 15} : Finset Nat), ({1, 2, 3, 6, 7, 11, 15} : Finset Nat), ({1, 3, 5, 6, 7, 11, 15} : Finset Nat), ({2, 3, 5, 6, 7, 11, 15} : Finset Nat), ({0, 1, 3, 5, 9, 11, 15} : Finset Nat), ({1, 2, 3, 7, 9, 11, 15} : Finset Nat), ({3, 5, 6, 7, 9, 11, 15} : Finset Nat), ({0, 2, 3, 6, 10, 11, 15} : Finset Nat), ({1, 2, 3, 7, 10, 11, 15} : Finset Nat), ({3, 5, 6, 7, 10, 11, 15} : Finset Nat), ({0, 1, 3, 9, 10, 11, 15} : Finset Nat), ({0, 2, 3, 9, 10, 11, 15} : Finset Nat), ({1, 2, 3, 9, 10, 11, 15} : Finset Nat), ({0, 3, 5, 9, 10, 11, 15} : Finset Nat), ({1, 3, 5, 9, 10, 11, 15} : Finset Nat), ({0, 3, 6, 9, 10, 11, 15} : Finset Nat), ({2, 3, 6, 9, 10, 11, 15} : Finset Nat), ({3, 5, 6, 9, 10, 11, 15} : Finset Nat), ({1, 3, 7, 9, 10, 11, 15} : Finset Nat), ({2, 3, 7, 9, 10, 11, 15} : Finset Nat), ({3, 5, 7, 9, 10, 11, 15} : Finset Nat), ({3, 6, 7, 9, 10, 11, 15} : Finset Nat), ({0, 3, 8, 9, 10, 11, 15} : Finset Nat), ({1, 3, 8, 9, 10, 11, 15} : Finset Nat), ({2, 3, 8, 9, 10, 11, 15} : Finset Nat), ({0, 3, 4, 5, 6, 12, 15} : Finset Nat), ({0, 3, 5, 6, 7, 12, 15} : Finset Nat), ({0, 4, 5, 6, 7, 12, 15} : Finset Nat), ({3, 4, 5, 6, 7, 12, 15} : Finset Nat), ({0, 1, 3, 5, 9, 12, 15} : Finset Nat), ({0, 4, 5, 6, 9, 12, 15} : Finset Nat), ({3, 5, 6, 7, 9, 12, 15} : Finset Nat), ({0, 2, 3, 6, 10, 12, 15} : Finset Nat), ({0, 4, 5, 6, 10, 12, 15} : Finset Nat), ({3, 5, 6, 7, 10, 12, 15} : Finset Nat), ({0, 3, 8, 9, 10, 12, 15} : Finset Nat), ({0, 5, 8, 9, 10, 12, 15} : Finset Nat), ({0, 6, 8, 9, 10, 12, 15} : Finset Nat), ({0, 3, 9, 10, 11, 12, 15} : Finset Nat), ({3, 5, 9, 10, 11, 12, 15} : Finset Nat), ({3, 6, 9, 10, 11, 12, 15} : Finset Nat), ({0, 8, 9, 10, 11, 12, 15} : Finset Nat), ({3, 8, 9, 10, 11, 12, 15} : Finset Nat), ({1, 3, 4, 5, 7, 13, 15} : Finset Nat), ({1, 3, 5, 6, 7, 13, 15} : Finset Nat), ({1, 4, 5, 6, 7, 13, 15} : Finset Nat), ({3, 4, 5, 6, 7, 13, 15} : Finset Nat), ({0, 1, 3, 5, 9, 13, 15} : Finset Nat), ({1, 4, 5, 7, 9, 13, 15} : Finset Nat), ({3, 5, 6, 7, 9, 13, 15} : Finset Nat), ({1, 2, 3, 7, 11, 13, 15} : Finset Nat), ({1, 4, 5, 7, 11, 13, 15} : Finset Nat), ({3, 5, 6, 7, 11, 13, 15} : Finset Nat), ({1, 3, 8, 9, 11, 13, 15} : Finset Nat), ({1, 5, 8, 9, 11, 13, 15} : Finset Nat), ({1, 7, 8, 9, 11, 13, 15} : Finset Nat), ({1, 3, 9, 10, 11, 13, 15} : Finset Nat), ({3, 5, 9, 10, 11, 13, 15} : Finset Nat), ({3, 7, 9, 10, 11, 13, 15} : Finset Nat), ({1, 8, 9, 10, 11, 13, 15} : Finset Nat), ({3, 8, 9, 10, 11, 13, 15} : Finset Nat), ({0, 4, 5, 6, 12, 13, 15} : Finset Nat), ({1, 4, 5, 7, 12, 13, 15} : Finset Nat), ({3, 5, 6, 7, 12, 13, 15} : Finset Nat), ({0, 1, 5, 9, 12, 13, 15} : Finset Nat), ({0, 3, 5, 9, 12, 13, 15} : Finset Nat), ({1, 3, 5, 9, 12, 13, 15} : Finset Nat), ({0, 4, 5, 9, 12, 13, 15} : Finset Nat), ({1, 4, 5, 9, 12, 13, 15} : Finset Nat), ({0, 5, 6, 9, 12, 13, 15} : Finset Nat), ({3, 5, 6, 9, 12, 13, 15} : Finset Nat), ({4, 5, 6, 9, 12, 13, 15} : Finset Nat), ({1, 5, 7, 9, 12, 13, 15} : Finset Nat), ({3, 5, 7, 9, 12, 13, 15} : Finset Nat), ({4, 5, 7, 9, 12, 13, 15} : Finset Nat), ({5, 6, 7, 9, 12, 13, 15} : Finset Nat), ({0, 5, 8, 9, 12, 13, 15} : Finset Nat), ({1, 5, 8, 9, 12, 13, 15} : Finset Nat), ({4, 5, 8, 9, 12, 13, 15} : Finset Nat), ({0, 5, 9, 10, 12, 13, 15} : Finset Nat), ({3, 5, 9, 10, 12, 13, 15} : Finset Nat), ({5, 6, 9, 10, 12, 13, 15} : Finset Nat), ({0, 8, 9, 10, 12, 13, 15} : Finset Nat), ({5, 8, 9, 10, 12, 13, 15} : Finset Nat), ({1, 5, 9, 11, 12, 13, 15} : Finset Nat), ({3, 5, 9, 11, 12, 13, 15} : Finset Nat), ({5, 7, 9, 11, 12, 13, 15} : Finset Nat), ({1, 8, 9, 11, 12, 13, 15} : Finset Nat), ({5, 8, 9, 11, 12, 13, 15} : Finset Nat), ({3, 9, 10, 11, 12, 13, 15} : Finset Nat), ({5, 9, 10, 11, 12, 13, 15} : Finset Nat), ({2, 3, 4, 6, 7, 14, 15} : Finset Nat), ({2, 3, 5, 6, 7, 14, 15} : Finset Nat), ({2, 4, 5, 6, 7, 14, 15} : Finset Nat), ({3, 4, 5, 6, 7, 14, 15} : Finset Nat), ({0, 2, 3, 6, 10, 14, 15} : Finset Nat), ({2, 4, 6, 7, 10, 14, 15} : Finset Nat), ({3, 5, 6, 7, 10, 14, 15} : Finset Nat), ({1, 2, 3, 7, 11, 14, 15} : Finset Nat), ({2, 4, 6, 7, 11, 14, 15} : Finset Nat), ({3, 5, 6, 7, 11, 14, 15} : Finset Nat), ({2, 3, 8, 10, 11, 14, 15} : Finset Nat), ({2, 6, 8, 10, 11, 14, 15} : Finset Nat), ({2, 7, 8, 10, 11, 14, 15} : Finset Nat), ({2, 3, 9, 10, 11, 14, 15} : Finset Nat), ({3, 6, 9, 10, 11, 14, 15} : Finset Nat), ({3, 7, 9, 10, 11, 14, 15} : Finset Nat), ({2, 8, 9, 10, 11, 14, 15} : Finset Nat), ({3, 8, 9, 10, 11, 14, 15} : Finset Nat), ({0, 4, 5, 6, 12, 14, 15} : Finset Nat), ({2, 4, 6, 7, 12, 14, 15} : Finset Nat), ({3, 5, 6, 7, 12, 14, 15} : Finset Nat), ({0, 2, 6, 10, 12, 14, 15} : Finset Nat), ({0, 3, 6, 10, 12, 14, 15} : Finset Nat), ({2, 3, 6, 10, 12, 14, 15} : Finset Nat), ({0, 4, 6, 10, 12, 14, 15} : Finset Nat), ({2, 4, 6, 10, 12, 14, 15} : Finset Nat), ({0, 5, 6, 10, 12, 14, 15} : Finset Nat), ({3, 5, 6, 10, 12, 14, 15} : Finset Nat), ({4, 5, 6, 10, 12, 14, 15} : Finset Nat), ({2, 6, 7, 10, 12, 14, 15} : Finset Nat), ({3, 6, 7, 10, 12, 14, 15} : Finset Nat), ({4, 6, 7, 10, 12, 14, 15} : Finset Nat), ({5, 6, 7, 10, 12, 14, 15} : Finset Nat), ({0, 6, 8, 10, 12, 14, 15} : Finset Nat), ({2, 6, 8, 10, 12, 14, 15} : Finset Nat), ({4, 6, 8, 10, 12, 14, 15} : Finset Nat), ({0, 6, 9, 10, 12, 14, 15} : Finset Nat), ({3, 6, 9, 10, 12, 14, 15} : Finset Nat), ({5, 6, 9, 10, 12, 14, 15} : Finset Nat), ({0, 8, 9, 10, 12, 14, 15} : Finset Nat), ({6, 8, 9, 10, 12, 14, 15} : Finset Nat), ({2, 6, 10, 11, 12, 14, 15} : Finset Nat), ({3, 6, 10, 11, 12, 14, 15} : Finset Nat), ({6, 7, 10, 11, 12, 14, 15} : Finset Nat), ({2, 8, 10, 11, 12, 14, 15} : Finset Nat), ({6, 8, 10, 11, 12, 14, 15} : Finset Nat), ({3, 9, 10, 11, 12, 14, 15} : Finset Nat), ({6, 9, 10, 11, 12, 14, 15} : Finset Nat), ({1, 4, 5, 7, 13, 14, 15} : Finset Nat), ({2, 4, 6, 7, 13, 14, 15} : Finset Nat), ({3, 5, 6, 7, 13, 14, 15} : Finset Nat), ({1, 2, 7, 11, 13, 14, 15} : Finset Nat), ({1, 3, 7, 11, 13, 14, 15} : Finset Nat), ({2, 3, 7, 11, 13, 14, 15} : Finset Nat), ({1, 4, 7, 11, 13, 14, 15} : Finset Nat), ({2, 4, 7, 11, 13, 14, 15} : Finset Nat), ({1, 5, 7, 11, 13, 14, 15} : Finset Nat), ({3, 5, 7, 11, 13, 14, 15} : Finset Nat), ({4, 5, 7, 11, 13, 14, 15} : Finset Nat), ({2, 6, 7, 11, 13, 14, 15} : Finset Nat), ({3, 6, 7, 11, 13, 14, 15} : Finset Nat), ({4, 6, 7, 11, 13, 14, 15} : Finset Nat), ({5, 6, 7, 11, 13, 14, 15} : Finset Nat), ({1, 7, 8, 11, 13, 14, 15} : Finset Nat), ({2, 7, 8, 11, 13, 14, 15} : Finset Nat), ({4, 7, 8, 11, 13, 14, 15} : Finset Nat), ({1, 7, 9, 11, 13, 14, 15} : Finset Nat), ({3, 7, 9, 11, 13, 14, 15} : Finset Nat), ({5, 7, 9, 11, 13, 14, 15} : Finset Nat), ({1, 8, 9, 11, 13, 14, 15} : Finset Nat), ({7, 8, 9, 11, 13, 14, 15} : Finset Nat), ({2, 7, 10, 11, 13, 14, 15} : Finset Nat), ({3, 7, 10, 11, 13, 14, 15} : Finset Nat), ({6, 7, 10, 11, 13, 14, 15} : Finset Nat), ({2, 8, 10, 11, 13, 14, 15} : Finset Nat), ({7, 8, 10, 11, 13, 14, 15} : Finset Nat), ({3, 9, 10, 11, 13, 14, 15} : Finset Nat), ({7, 9, 10, 11, 13, 14, 15} : Finset Nat), ({4, 5, 8, 12, 13, 14, 15} : Finset Nat), ({4, 6, 8, 12, 13, 14, 15} : Finset Nat), ({4, 7, 8, 12, 13, 14, 15} : Finset Nat), ({4, 5, 9, 12, 13, 14, 15} : Finset Nat), ({5, 6, 9, 12, 13, 14, 15} : Finset Nat), ({5, 7, 9, 12, 13, 14, 15} : Finset Nat), ({4, 8, 9, 12, 13, 14, 15} : Finset Nat), ({5, 8, 9, 12, 13, 14, 15} : Finset Nat), ({4, 6, 10, 12, 13, 14, 15} : Finset Nat), ({5, 6, 10, 12, 13, 14, 15} : Finset Nat), ({6, 7, 10, 12, 13, 14, 15} : Finset Nat), ({4, 8, 10, 12, 13, 14, 15} : Finset Nat), ({6, 8, 10, 12, 13, 14, 15} : Finset Nat), ({5, 9, 10, 12, 13, 14, 15} : Finset Nat), ({6, 9, 10, 12, 13, 14, 15} : Finset Nat), ({4, 7, 11, 12, 13, 14, 15} : Finset Nat), ({5, 7, 11, 12, 13, 14, 15} : Finset Nat), ({6, 7, 11, 12, 13, 14, 15} : Finset Nat), ({4, 8, 11, 12, 13, 14, 15} : Finset Nat), ({7, 8, 11, 12, 13, 14, 15} : Finset Nat), ({5, 9, 11, 12, 13, 14, 15} : Finset Nat), ({7, 9, 11, 12, 13, 14, 15} : Finset Nat), ({6, 10, 11, 12, 13, 14, 15} : Finset Nat), ({7, 10, 11, 12, 13, 14, 15} : Finset Nat)}
  | _ => ∅

def Wtab : List Nat := [1, 2, 4, 5, 4, 4, 2, 4, 6, 7, 8, 8, 4, 6, 12, 11, 16, 16, 5, 7, 11, 13, 17, 17, 4, 8, 16, 17, 25, 28, 4, 8, 16, 17, 28, 32]
def Wdtab : List Nat := [0, 0, 0, 0, 0, 0, 1, 2, 4, 5, 7, 8, 3, 6, 10, 11, 15, 16, 4, 7, 13, 13, 19, 20, 5, 9, 15, 17, 23, 25, 0, 0, 0, 0, 0, 0]
def Wrtab : List Nat := [0, 1, 3, 4, 5, 0, 0, 2, 6, 7, 9, 0, 0, 4, 10, 13, 15, 0, 0, 5, 11, 13, 17, 0, 0, 7, 15, 19, 23, 0, 0, 8, 16, 20, 25, 0]
def Dmtab : List Nat := [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 4, 4, 4, 4, 1, 2, 4, 5, 4, 4, 1, 2, 4, 4, 7, 7, 1, 2, 4, 4, 7, 8]
def Dmdtab : List Nat := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 2, 3, 3, 4, 4, 1, 2, 4, 4, 5, 5, 1, 2, 4, 5, 6, 6, 0, 0, 0, 0, 0, 0]
def Dmdrtab : List Nat := [0, 1, 1, 1, 1, 0, 0, 1, 2, 2, 2, 0, 0, 1, 3, 4, 4, 0, 0, 1, 3, 4, 5, 0, 0, 2, 4, 5, 6, 0, 0, 2, 4, 5, 6, 0]


/-! ## 2 查找与类 -/

/-- `SIZES = {1,2,4,5,7,8}` 的下标。 -/
def szIdx (p : Nat) : Nat :=
  if p = 1 then 0 else if p = 2 then 1 else if p = 4 then 2
    else if p = 5 then 3 else if p = 7 then 4 else if p = 8 then 5 else 6

/-- `(E,E)` 类表：`p` 点 E 类集 × `q` 点 E 类集上 `u4` 的最大值。 -/
def wtab (p q : Nat) : Nat := Wtab.getD (szIdx p * 6 + szIdx q) 0
/-- `(D,E)` 类表。 -/
def dtab (p q : Nat) : Nat := Wdtab.getD (szIdx p * 6 + szIdx q) 0
/-- `(E,D)` 类表。 -/
def rtab (p q : Nat) : Nat := Wrtab.getD (szIdx p * 6 + szIdx q) 0

/-- 集合的类：`0` = 取到 `f4` 极值（在 `ES`），`1` = 第二层（在 `DS`），`2` = 其余。 -/
def cls (S : Finset Nat) : Nat :=
  if S ∈ ES S.card then 0 else if S ∈ DS S.card then 1 else 2

/-- 块大小候选集 `{1,2,4,5,7,8}`。 -/
def isSize (p : Nat) : Bool :=
  p = 1 || p = 2 || p = 4 || p = 5 || p = 7 || p = 8

/-- 可达的 `(大小, 类)` 组合（可计算判定版）。 -/
def allowedB (p e : Nat) : Bool :=
  (e ≤ 2) && (p != 1 || e == 0) && (p != 2 || e != 2) && (p != 8 || e != 1)

/-- 同块项（`gd` 双和；转移后就是 `ppord`）。 -/
def sms (S : Finset Nat) : Nat := ∑ x ∈ S, ∑ y ∈ S, gd x y

/-- 相邻块对项（`gl1` 双和 = 「低 4 位距离 ≤ 1」的有序对数）。 -/
def u4s (A B : Finset Nat) : Nat := ∑ x ∈ A, ∑ y ∈ B, gl1 x y

/-- 同块类的上界（可达类上恰好等于该类真实最大值）。 -/
def tS (p e : Nat) : Nat := 2 * f4tab p - 2 * e

/-- 相邻块对的上界：按类查表，其余退回 `U4tab`。 -/
def tU (p e q f : Nat) : Nat :=
  if e = 0 then (if f = 0 then wtab p q else if f = 1 then rtab p q else U4tab p q)
    else if e = 1 then (if f = 0 then dtab p q else U4tab p q)
    else U4tab p q

/-- 细化后的总界（同块 tS + 相邻 tU + 对角 min）。 -/
def boundF (p0 p1 p2 p3 e0 e1 e2 e3 : Nat) : Nat :=
  tS p0 e0 + tS p1 e1 + tS p2 e2 + tS p3 e3
    + tU p0 e0 p1 e1 + tU p1 e1 p0 e0 + tU p0 e0 p2 e2 + tU p2 e2 p0 e0
    + tU p1 e1 p3 e3 + tU p3 e3 p1 e1 + tU p2 e2 p3 e3 + tU p3 e3 p2 e2
    + min p0 p3 + min p3 p0 + min p1 p2 + min p2 p1

/-- 粗界（与 `Width3Capacity7Assembly.arithF` 相同的算术式）。 -/
def arithF (p0 p1 p2 p3 : Nat) : Nat :=
  2 * f4tab p0 + 2 * f4tab p1 + 2 * f4tab p2 + 2 * f4tab p3
    + U4tab p0 p1 + U4tab p1 p0 + U4tab p0 p2 + U4tab p2 p0
    + U4tab p1 p3 + U4tab p3 p1 + U4tab p2 p3 + U4tab p3 p2
    + min p0 p3 + min p3 p0 + min p1 p2 + min p2 p1

lemma arithF_expand (p0 p1 p2 p3 : Nat) :
    arithF p0 p1 p2 p3
      = 2 * f4tab p0 + 2 * f4tab p1 + 2 * f4tab p2 + 2 * f4tab p3
        + U4tab p0 p1 + U4tab p1 p0 + U4tab p0 p2 + U4tab p2 p0
        + U4tab p1 p3 + U4tab p3 p1 + U4tab p2 p3 + U4tab p3 p2
        + min p0 p3 + min p3 p0 + min p1 p2 + min p2 p1 := rfl

/-! ## 3 枚举事实 -/

/-- `d6` 与 `pc16` 的桥（`a,b < 64`）。 -/
lemma d6_eq : ∀ a ∈ Finset.range 64, ∀ b ∈ Finset.range 64, d6 a b = pc16 (a ^^^ b) := by
  native_decide

/-- 同块：按类的三层 `ppord` 上界（65536 个 16 点子集全枚举）。 -/
lemma cls_bound : ∀ S ∈ (Finset.range 16).powerset, isSize S.card = true →
    sms S ≤ 2 * f4tab S.card - 2 * cls S := by
  native_decide

/-- 可及性：`cls` 只在允许的类里取值。 -/
lemma cls_allowed : ∀ S ∈ (Finset.range 16).powerset, isSize S.card = true →
    allowedB S.card (cls S) = true := by
  native_decide

/-- `(E,E)` 类表正确。 -/
lemma u4_EE : ∀ p ∈ Finset.range 17, ∀ A ∈ ES p, ∀ q ∈ Finset.range 17, ∀ B ∈ ES q,
    u4s A B ≤ wtab p q := by
  native_decide

/-- `(D,E)` 类表正确。 -/
lemma u4_DE : ∀ p ∈ Finset.range 17, ∀ A ∈ DS p, ∀ q ∈ Finset.range 17, ∀ B ∈ ES q,
    u4s A B ≤ dtab p q := by
  native_decide

/-- `(E,D)` 类表正确。 -/
lemma u4_ED : ∀ p ∈ Finset.range 17, ∀ A ∈ ES p, ∀ q ∈ Finset.range 17, ∀ B ∈ DS q,
    u4s A B ≤ rtab p q := by
  native_decide

/-- 任意两个 16 点子集的 `u4` ≤ 按类查表值。 -/
lemma tU_spec (A B : Finset Nat) (hA : A ⊆ Finset.range 16) (hB : B ⊆ Finset.range 16) :
    u4s A B ≤ tU A.card (cls A) B.card (cls B) := by
  have hpA : A.card ∈ Finset.range 17 :=
    Finset.mem_range.mpr (by have h := Finset.card_le_card hA; simp at h; omega)
  have hpB : B.card ∈ Finset.range 17 :=
    Finset.mem_range.mpr (by have h := Finset.card_le_card hB; simp at h; omega)
  by_cases h1 : A ∈ ES A.card
  · have hcA : cls A = 0 := by simp [cls, h1]
    by_cases h2 : B ∈ ES B.card
    · have hcB : cls B = 0 := by simp [cls, h2]
      rw [show tU A.card (cls A) B.card (cls B) = wtab A.card B.card by simp [tU, hcA, hcB]]
      exact u4_EE A.card hpA A h1 B.card hpB B h2
    · by_cases h3 : B ∈ DS B.card
      · have hcB : cls B = 1 := by simp [cls, h2, h3]
        rw [show tU A.card (cls A) B.card (cls B) = rtab A.card B.card by simp [tU, hcA, hcB]]
        exact u4_ED A.card hpA A h1 B.card hpB B h3
      · have hcB : cls B = 2 := by simp [cls, h2, h3]
        rw [show tU A.card (cls A) B.card (cls B) = U4tab A.card B.card by simp [tU, hcA, hcB]]
        exact bound_cross16 A B hA hB
  · by_cases h3 : A ∈ DS A.card
    · have hcA : cls A = 1 := by simp [cls, h1, h3]
      by_cases h2 : B ∈ ES B.card
      · have hcB : cls B = 0 := by simp [cls, h2]
        rw [show tU A.card (cls A) B.card (cls B) = dtab A.card B.card by simp [tU, hcA, hcB]]
        exact u4_DE A.card hpA A h3 B.card hpB B h2
      · by_cases h4 : B ∈ DS B.card
        · have hcB : cls B = 1 := by simp [cls, h2, h4]
          rw [show tU A.card (cls A) B.card (cls B) = U4tab A.card B.card by simp [tU, hcA, hcB]]
          exact bound_cross16 A B hA hB
        · have hcB : cls B = 2 := by simp [cls, h2, h4]
          rw [show tU A.card (cls A) B.card (cls B) = U4tab A.card B.card by simp [tU, hcA, hcB]]
          exact bound_cross16 A B hA hB
    · have hcA : cls A = 2 := by simp [cls, h1, h3]
      rw [show tU A.card (cls A) B.card (cls B) = U4tab A.card B.card by simp [tU, hcA]]
      exact bound_cross16 A B hA hB

/-! ## 4 纯算术 -/

/-- 二分：`arithF` 要么 ≤ 306，要么 ≥ 308（没有 307 那样的中间值）。 -/
lemma arith_dichotomy :
    ∀ p0 ∈ Finset.range 17, ∀ p1 ∈ Finset.range 17, ∀ p2 ∈ Finset.range 17,
      ∀ p3 ∈ Finset.range 17, p0 + p1 + p2 + p3 = 25 →
        arithF p0 p1 p2 p3 ≤ 306 ∨ 308 ≤ arithF p0 p1 p2 p3 := by
  native_decide

/-- `arithF ≥ 308` 时四块大小全在 `{1,2,4,5,7,8}`。 -/
lemma size_mem :
    ∀ p0 ∈ Finset.range 17, ∀ p1 ∈ Finset.range 17, ∀ p2 ∈ Finset.range 17,
      ∀ p3 ∈ Finset.range 17, p0 + p1 + p2 + p3 = 25 → 308 ≤ arithF p0 p1 p2 p3 →
        isSize p0 = true ∧ isSize p1 = true ∧ isSize p2 = true ∧ isSize p3 = true := by
  native_decide

/-- 细化界：所有可达 `(大小, 类)` 组合上 ≤ 306（Python 复核 worst=306、bad=0）。 -/
lemma boundF_le_306 :
    ∀ p0 ∈ Finset.range 9, ∀ p1 ∈ Finset.range 9, ∀ p2 ∈ Finset.range 9,
      ∀ p3 ∈ Finset.range 9, isSize p0 = true → isSize p1 = true → isSize p2 = true →
      isSize p3 = true → p0 + p1 + p2 + p3 = 25 →
        ∀ e0 ∈ Finset.range 3, ∀ e1 ∈ Finset.range 3, ∀ e2 ∈ Finset.range 3,
          ∀ e3 ∈ Finset.range 3, allowedB p0 e0 = true → allowedB p1 e1 = true →
            allowedB p2 e2 = true → allowedB p3 e3 = true →
              boundF p0 p1 p2 p3 e0 e1 e2 e3 ≤ 306 := by
  native_decide

/-! ## 5 细化后的分块界 -/

/-- 同块：按类上界（需要块大小属于 `{1,2,4,5,7,8}`）。 -/
lemma same_ref (T : Finset Nat) (hT : T ⊆ Finset.range 64) (b4 b5 : Nat)
    (hsz : isSize (blk T b4 b5).card = true) :
    (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4 b5, good x y)
      ≤ tS (blk T b4 b5).card (cls ((blk T b4 b5).image lo)) := by
  have hpt : ∀ x ∈ blk T b4 b5, ∀ y ∈ blk T b4 b5, good x y = gd (lo x) (lo y) := by
    intro x hx y hy
    have hd := arith_same x (hT (mem_blk.mp hx).1) y (hT (mem_blk.mp hy).1)
      (by rw [blk_bt4 T b4 b5 x hx, blk_bt4 T b4 b5 y hy])
      (by rw [blk_bt5 T b4 b5 x hx, blk_bt5 T b4 b5 y hy])
    unfold good gd
    rw [hd]
  have h1 : (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4 b5, good x y)
      = sms ((blk T b4 b5).image lo) := by
    rw [show (sms ((blk T b4 b5).image lo))
        = ∑ u ∈ (blk T b4 b5).image lo, ∑ v ∈ (blk T b4 b5).image lo, gd u v from rfl]
    rw [← transfer2 (blk T b4 b5) (blk T b4 b5) gd
      (blk_lo_inj T hT b4 b5) (blk_lo_inj T hT b4 b5)]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    exact hpt x hx y hy
  rw [h1]
  have hcard : ((blk T b4 b5).image lo).card = (blk T b4 b5).card :=
    Finset.card_image_of_injOn (blk_lo_inj T hT b4 b5)
  have hmem : (blk T b4 b5).image lo ∈ (Finset.range 16).powerset :=
    Finset.mem_powerset.mpr (image_lo_sub _ (blk_sub T hT b4 b5))
  have hb := cls_bound ((blk T b4 b5).image lo) hmem (by rw [hcard]; exact hsz)
  rw [hcard] at hb
  exact hb

/-- 相邻块（bit4 同、bit5 异）：按类查表上界。 -/
lemma cross_ref5 (T : Finset Nat) (hT : T ⊆ Finset.range 64)
    (b4 b5 b5' : Nat) (hne : b5 ≠ b5') :
    (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4 b5', good x y)
      ≤ tU (blk T b4 b5).card (cls ((blk T b4 b5).image lo))
          (blk T b4 b5').card (cls ((blk T b4 b5').image lo)) := by
  have hpt : ∀ x ∈ blk T b4 b5, ∀ y ∈ blk T b4 b5', good x y = gl1 (lo x) (lo y) := by
    intro x hx y hy
    have hd := arith_adj x (hT (mem_blk.mp hx).1) y (hT (mem_blk.mp hy).1)
      (by rw [blk_bt4 T b4 b5 x hx, blk_bt4 T b4 b5' y hy])
      (by rw [blk_bt5 T b4 b5 x hx, blk_bt5 T b4 b5' y hy]; exact hne)
    unfold good gl1
    rw [hd]
    by_cases h : pc16 (lo x ^^^ lo y) ≤ 1
    · have hk : 1 ≤ 1 + pc16 (lo x ^^^ lo y) ∧ 1 + pc16 (lo x ^^^ lo y) ≤ 2 := by omega
      simp only [ite_eq_left hk, ite_eq_left h]
    · have hk : ¬ (1 ≤ 1 + pc16 (lo x ^^^ lo y) ∧ 1 + pc16 (lo x ^^^ lo y) ≤ 2) := by omega
      simp only [ite_eq_right hk, ite_eq_right h]
  have h1 : (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4 b5', good x y)
      = u4s ((blk T b4 b5).image lo) ((blk T b4 b5').image lo) := by
    rw [show u4s ((blk T b4 b5).image lo) ((blk T b4 b5').image lo)
        = ∑ u ∈ (blk T b4 b5).image lo, ∑ v ∈ (blk T b4 b5').image lo, gl1 u v from rfl]
    rw [← transfer2 (blk T b4 b5) (blk T b4 b5') gl1
      (blk_lo_inj T hT b4 b5) (blk_lo_inj T hT b4 b5')]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    exact hpt x hx y hy
  rw [h1]
  have hc1 : ((blk T b4 b5).image lo).card = (blk T b4 b5).card :=
    Finset.card_image_of_injOn (blk_lo_inj T hT b4 b5)
  have hc2 : ((blk T b4 b5').image lo).card = (blk T b4 b5').card :=
    Finset.card_image_of_injOn (blk_lo_inj T hT b4 b5')
  have hs := tU_spec ((blk T b4 b5).image lo) ((blk T b4 b5').image lo)
    (image_lo_sub _ (blk_sub T hT b4 b5)) (image_lo_sub _ (blk_sub T hT b4 b5'))
  rw [hc1, hc2] at hs
  exact hs

/-- 相邻块（bit5 同、bit4 异）：按类查表上界。 -/
lemma cross_ref4 (T : Finset Nat) (hT : T ⊆ Finset.range 64)
    (b5 b4 b4' : Nat) (hne : b4 ≠ b4') :
    (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4' b5, good x y)
      ≤ tU (blk T b4 b5).card (cls ((blk T b4 b5).image lo))
          (blk T b4' b5).card (cls ((blk T b4' b5).image lo)) := by
  have hpt : ∀ x ∈ blk T b4 b5, ∀ y ∈ blk T b4' b5, good x y = gl1 (lo x) (lo y) := by
    intro x hx y hy
    have hd := arith_adj5 x (hT (mem_blk.mp hx).1) y (hT (mem_blk.mp hy).1)
      (by rw [blk_bt4 T b4 b5 x hx, blk_bt4 T b4' b5 y hy]; exact hne)
      (by rw [blk_bt5 T b4 b5 x hx, blk_bt5 T b4' b5 y hy])
    unfold good gl1
    rw [hd]
    by_cases h : pc16 (lo x ^^^ lo y) ≤ 1
    · have hk : 1 ≤ 1 + pc16 (lo x ^^^ lo y) ∧ 1 + pc16 (lo x ^^^ lo y) ≤ 2 := by omega
      simp only [ite_eq_left hk, ite_eq_left h]
    · have hk : ¬ (1 ≤ 1 + pc16 (lo x ^^^ lo y) ∧ 1 + pc16 (lo x ^^^ lo y) ≤ 2) := by omega
      simp only [ite_eq_right hk, ite_eq_right h]
  have h1 : (∑ x ∈ blk T b4 b5, ∑ y ∈ blk T b4' b5, good x y)
      = u4s ((blk T b4 b5).image lo) ((blk T b4' b5).image lo) := by
    rw [show u4s ((blk T b4 b5).image lo) ((blk T b4' b5).image lo)
        = ∑ u ∈ (blk T b4 b5).image lo, ∑ v ∈ (blk T b4' b5).image lo, gl1 u v from rfl]
    rw [← transfer2 (blk T b4 b5) (blk T b4' b5) gl1
      (blk_lo_inj T hT b4 b5) (blk_lo_inj T hT b4' b5)]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    exact hpt x hx y hy
  rw [h1]
  have hc1 : ((blk T b4 b5).image lo).card = (blk T b4 b5).card :=
    Finset.card_image_of_injOn (blk_lo_inj T hT b4 b5)
  have hc2 : ((blk T b4' b5).image lo).card = (blk T b4' b5).card :=
    Finset.card_image_of_injOn (blk_lo_inj T hT b4' b5)
  have hs := tU_spec ((blk T b4 b5).image lo) ((blk T b4' b5).image lo)
    (image_lo_sub _ (blk_sub T hT b4 b5)) (image_lo_sub _ (blk_sub T hT b4' b5))
  rw [hc1, hc2] at hs
  exact hs

/-! ## 6 装配：25 点 ⇒ 有序点数 ≤ 306 -/

theorem assembly_25_le_306 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) :
    ((T.product T).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card ≤ 306 := by
  have hN : ((T.product T).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card
      = ∑ x ∈ T, ∑ y ∈ T, good x y := by
    simpa [good] using pair_sum T T (fun x y => 1 ≤ d6 x y ∧ d6 x y ≤ 2)
  rw [hN]
  have s1 : (∑ x ∈ T, ∑ y ∈ T, good x y)
      = (((∑ x ∈ blk T 0 0, ∑ y ∈ T, good x y) + (∑ x ∈ blk T 0 1, ∑ y ∈ T, good x y))
         + (∑ x ∈ blk T 1 0, ∑ y ∈ T, good x y)) + (∑ x ∈ blk T 1 1, ∑ y ∈ T, good x y) :=
    sum_blk4 T (fun x => ∑ y ∈ T, good x y)
  have eA : (∑ x ∈ blk T 0 0, ∑ y ∈ T, good x y)
      = (((∑ x ∈ blk T 0 0, ∑ y ∈ blk T 0 0, good x y)
          + (∑ x ∈ blk T 0 0, ∑ y ∈ blk T 0 1, good x y))
         + (∑ x ∈ blk T 0 0, ∑ y ∈ blk T 1 0, good x y))
        + (∑ x ∈ blk T 0 0, ∑ y ∈ blk T 1 1, good x y) :=
    sum_blk4_pull T (blk T 0 0) good
  have eB : (∑ x ∈ blk T 0 1, ∑ y ∈ T, good x y)
      = (((∑ x ∈ blk T 0 1, ∑ y ∈ blk T 0 0, good x y)
          + (∑ x ∈ blk T 0 1, ∑ y ∈ blk T 0 1, good x y))
         + (∑ x ∈ blk T 0 1, ∑ y ∈ blk T 1 0, good x y))
        + (∑ x ∈ blk T 0 1, ∑ y ∈ blk T 1 1, good x y) :=
    sum_blk4_pull T (blk T 0 1) good
  have eC : (∑ x ∈ blk T 1 0, ∑ y ∈ T, good x y)
      = (((∑ x ∈ blk T 1 0, ∑ y ∈ blk T 0 0, good x y)
          + (∑ x ∈ blk T 1 0, ∑ y ∈ blk T 0 1, good x y))
         + (∑ x ∈ blk T 1 0, ∑ y ∈ blk T 1 0, good x y))
        + (∑ x ∈ blk T 1 0, ∑ y ∈ blk T 1 1, good x y) :=
    sum_blk4_pull T (blk T 1 0) good
  have eD : (∑ x ∈ blk T 1 1, ∑ y ∈ T, good x y)
      = (((∑ x ∈ blk T 1 1, ∑ y ∈ blk T 0 0, good x y)
          + (∑ x ∈ blk T 1 1, ∑ y ∈ blk T 0 1, good x y))
         + (∑ x ∈ blk T 1 1, ∑ y ∈ blk T 1 0, good x y))
        + (∑ x ∈ blk T 1 1, ∑ y ∈ blk T 1 1, good x y) :=
    sum_blk4_pull T (blk T 1 1) good
  rw [s1, eA, eB, eC, eD]
  have h0 : (blk T 0 0).card ∈ Finset.range 17 :=
    Finset.mem_range.mpr (by have := blk_card_le T hT 0 0; omega)
  have h1 : (blk T 0 1).card ∈ Finset.range 17 :=
    Finset.mem_range.mpr (by have := blk_card_le T hT 0 1; omega)
  have h2 : (blk T 1 0).card ∈ Finset.range 17 :=
    Finset.mem_range.mpr (by have := blk_card_le T hT 1 0; omega)
  have h3 : (blk T 1 1).card ∈ Finset.range 17 :=
    Finset.mem_range.mpr (by have := blk_card_le T hT 1 1; omega)
  have hs : (blk T 0 0).card + (blk T 0 1).card + (blk T 1 0).card + (blk T 1 1).card = 25 := by
    have ht := hc
    rw [blk_part T] at ht
    rw [Finset.card_union_of_disjoint (blk_disj_row T),
        Finset.card_union_of_disjoint (blk_disj_00_01 T),
        Finset.card_union_of_disjoint (blk_disj_10_11 T)] at ht
    omega
  by_cases hlow : arithF (blk T 0 0).card (blk T 0 1).card (blk T 1 0).card
      (blk T 1 1).card ≤ 306
  · -- 粗界已够
    have harith : arithF (blk T 0 0).card (blk T 0 1).card (blk T 1 0).card
        (blk T 1 1).card ≤ 306 := hlow
    rw [arithF_expand] at harith
    have b00 := same_blk T hT 0 0
    have b01 := cross_adj5 T hT 0 0 1 (by norm_num)
    have b02 := cross_adj4 T hT 0 0 1 (by norm_num)
    have b03 := cross_diag T hT 0 0 1 1 (by norm_num) (by norm_num)
    have b10 := cross_adj5 T hT 0 1 0 (by norm_num)
    have b11 := same_blk T hT 0 1
    have b12 := cross_diag T hT 0 1 1 0 (by norm_num) (by norm_num)
    have b13 := cross_adj4 T hT 1 0 1 (by norm_num)
    have b20 := cross_adj4 T hT 0 1 0 (by norm_num)
    have b21 := cross_diag T hT 1 0 0 1 (by norm_num) (by norm_num)
    have b22 := same_blk T hT 1 0
    have b23 := cross_adj5 T hT 1 0 1 (by norm_num)
    have b30 := cross_diag T hT 1 1 0 0 (by norm_num) (by norm_num)
    have b31 := cross_adj4 T hT 1 1 0 (by norm_num)
    have b32 := cross_adj5 T hT 1 1 0 (by norm_num)
    have b33 := same_blk T hT 1 1
    omega
  · -- 细化
    have hdich : 308 ≤ arithF (blk T 0 0).card (blk T 0 1).card (blk T 1 0).card
        (blk T 1 1).card := by
      rcases arith_dichotomy (blk T 0 0).card h0 (blk T 0 1).card h1
        (blk T 1 0).card h2 (blk T 1 1).card h3 hs with h | h
      · omega
      · exact h
    obtain ⟨hs0, hs1, hs2, hs3⟩ :=
      size_mem (blk T 0 0).card h0 (blk T 0 1).card h1 (blk T 1 0).card h2
        (blk T 1 1).card h3 hs hdich
    -- 类与可及性
    have hm0 : (blk T 0 0).image lo ∈ (Finset.range 16).powerset :=
      Finset.mem_powerset.mpr (image_lo_sub _ (blk_sub T hT 0 0))
    have hm1 : (blk T 0 1).image lo ∈ (Finset.range 16).powerset :=
      Finset.mem_powerset.mpr (image_lo_sub _ (blk_sub T hT 0 1))
    have hm2 : (blk T 1 0).image lo ∈ (Finset.range 16).powerset :=
      Finset.mem_powerset.mpr (image_lo_sub _ (blk_sub T hT 1 0))
    have hm3 : (blk T 1 1).image lo ∈ (Finset.range 16).powerset :=
      Finset.mem_powerset.mpr (image_lo_sub _ (blk_sub T hT 1 1))
    have hk0 : isSize ((blk T 0 0).image lo).card = true := by
      rw [Finset.card_image_of_injOn (blk_lo_inj T hT 0 0)]; exact hs0
    have hk1 : isSize ((blk T 0 1).image lo).card = true := by
      rw [Finset.card_image_of_injOn (blk_lo_inj T hT 0 1)]; exact hs1
    have hk2 : isSize ((blk T 1 0).image lo).card = true := by
      rw [Finset.card_image_of_injOn (blk_lo_inj T hT 1 0)]; exact hs2
    have hk3 : isSize ((blk T 1 1).image lo).card = true := by
      rw [Finset.card_image_of_injOn (blk_lo_inj T hT 1 1)]; exact hs3
    have a0 : allowedB (blk T 0 0).card (cls ((blk T 0 0).image lo)) = true := by
      have h := cls_allowed _ hm0 hk0
      rwa [Finset.card_image_of_injOn (blk_lo_inj T hT 0 0)] at h
    have a1 : allowedB (blk T 0 1).card (cls ((blk T 0 1).image lo)) = true := by
      have h := cls_allowed _ hm1 hk1
      rwa [Finset.card_image_of_injOn (blk_lo_inj T hT 0 1)] at h
    have a2 : allowedB (blk T 1 0).card (cls ((blk T 1 0).image lo)) = true := by
      have h := cls_allowed _ hm2 hk2
      rwa [Finset.card_image_of_injOn (blk_lo_inj T hT 1 0)] at h
    have a3 : allowedB (blk T 1 1).card (cls ((blk T 1 1).image lo)) = true := by
      have h := cls_allowed _ hm3 hk3
      rwa [Finset.card_image_of_injOn (blk_lo_inj T hT 1 1)] at h
    have e0le : cls ((blk T 0 0).image lo) ≤ 2 := by
      have h := a0; unfold allowedB at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
        bne_iff_ne] at h
      omega
    have e1le : cls ((blk T 0 1).image lo) ≤ 2 := by
      have h := a1; unfold allowedB at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
        bne_iff_ne] at h
      omega
    have e2le : cls ((blk T 1 0).image lo) ≤ 2 := by
      have h := a2; unfold allowedB at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
        bne_iff_ne] at h
      omega
    have e3le : cls ((blk T 1 1).image lo) ≤ 2 := by
      have h := a3; unfold allowedB at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
        bne_iff_ne] at h
      omega
    have r0 : cls ((blk T 0 0).image lo) ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
    have r1 : cls ((blk T 0 1).image lo) ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
    have r2 : cls ((blk T 1 0).image lo) ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
    have r3 : cls ((blk T 1 1).image lo) ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
    -- 逐块界
    have c00 := same_ref T hT 0 0 hs0
    have c01 := cross_ref5 T hT 0 0 1 (by norm_num)
    have c02 := cross_ref4 T hT 0 0 1 (by norm_num)
    have c03 := cross_diag T hT 0 0 1 1 (by norm_num) (by norm_num)
    have c10 := cross_ref5 T hT 0 1 0 (by norm_num)
    have c11 := same_ref T hT 0 1 hs1
    have c12 := cross_diag T hT 0 1 1 0 (by norm_num) (by norm_num)
    have c13 := cross_ref4 T hT 1 0 1 (by norm_num)
    have c20 := cross_ref4 T hT 0 1 0 (by norm_num)
    have c21 := cross_diag T hT 1 0 0 1 (by norm_num) (by norm_num)
    have c22 := same_ref T hT 1 0 hs2
    have c23 := cross_ref5 T hT 1 0 1 (by norm_num)
    have c30 := cross_diag T hT 1 1 0 0 (by norm_num) (by norm_num)
    have c31 := cross_ref4 T hT 1 1 0 (by norm_num)
    have c32 := cross_ref5 T hT 1 1 0 (by norm_num)
    have c33 := same_ref T hT 1 1 hs3
    have q0 : (blk T 0 0).card ∈ Finset.range 9 :=
      Finset.mem_range.mpr (by have := blk_card_le T hT 0 0; have h := hs0; simp [isSize] at h; omega)
    have q1 : (blk T 0 1).card ∈ Finset.range 9 :=
      Finset.mem_range.mpr (by have := blk_card_le T hT 0 1; have h := hs1; simp [isSize] at h; omega)
    have q2 : (blk T 1 0).card ∈ Finset.range 9 :=
      Finset.mem_range.mpr (by have := blk_card_le T hT 1 0; have h := hs2; simp [isSize] at h; omega)
    have q3 : (blk T 1 1).card ∈ Finset.range 9 :=
      Finset.mem_range.mpr (by have := blk_card_le T hT 1 1; have h := hs3; simp [isSize] at h; omega)
    have hBF := boundF_le_306 (blk T 0 0).card q0 (blk T 0 1).card q1 (blk T 1 0).card q2
      (blk T 1 1).card q3 hs0 hs1 hs2 hs3 hs
      (cls ((blk T 0 0).image lo)) r0 (cls ((blk T 0 1).image lo)) r1
      (cls ((blk T 1 0).image lo)) r2 (cls ((blk T 1 1).image lo)) r3 a0 a1 a2 a3
    unfold boundF at hBF
    omega

/-! ## 7 精确最大值 = 306 -/

/-- 见证点集上（`d6` 口径）的有序点数 = 306。 -/
theorem witness306 :
    ((T306.product T306).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card = 306 := by
  have hf : ((T306.product T306).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2))
      = ((T306.product T306).filter
          (fun p => 1 ≤ pc16 (p.1 ^^^ p.2) ∧ pc16 (p.1 ^^^ p.2) ≤ 2)) := by
    apply Finset.filter_congr
    intro p hp
    have hp' := Finset.mem_product.mp hp
    have h1 : p.1 < 64 := by simpa using PvsNP.Width3Capacity7Witness310.T306_subset hp'.1
    have h2 : p.2 < 64 := by simpa using PvsNP.Width3Capacity7Witness310.T306_subset hp'.2
    have hd := d6_eq p.1 (Finset.mem_range.mpr h1) p.2 (Finset.mem_range.mpr h2)
    rw [hd]
  rw [hf]
  exact PvsNP.Width3Capacity7Witness310.T306_count

/-- **精确最大值 306**：上界 + 见证。 -/
theorem exact_max_306 :
    (∀ T ⊆ Finset.range 64, T.card = 25 →
        ((T.product T).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card ≤ 306)
      ∧ (∃ T ⊆ Finset.range 64, T.card = 25 ∧
        ((T.product T).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p.2 ≤ 2)).card = 306) := by
  refine ⟨fun T hT hc => assembly_25_le_306 T hT hc, ?_⟩
  exact ⟨T306, PvsNP.Width3Capacity7Witness310.T306_subset,
    PvsNP.Width3Capacity7Witness310.T306_card, witness306⟩

end PvsNP.Width3Capacity7Exact
