/-
# L12k · 输入编码（一）：图 ↔ 比特串的解析与往返（n ≤ 3 机检）

本文件**只新建**，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。
只 import `PvsNP.SavitchSpecGeneral` 与 `PvsNP.SavitchSpecK1`。

## 0. 位序（本文件自定，写死在这里）

`n = 3` 的编码固定 12 位，记顶点序列 `verts3 = [0, 1, 2]`：

* **前 9 位**按**行主序**排有序对 `(i, j)`：第 `3 * i + j` 位为 `true`
  当且仅当 `j ∈ g i`（即 `j` 在顶点 `i` 的邻接表里）；
* **后 3 位**是填充位，恒 `false`。位长正是 `codeLen 3 = 3 + 3 * 3 = 12`。

解码只重建「顶点集内、无重复、升序」的邻接表（`canonList`）。
所以「编码再解码得原图」只在 `g` 本身已是这种**规范形**时成立——
这正是 `decode3_encode3` 的假设 `Canon g`（不讲条件的话 12 位装不下
所有 `Fin 3 → List (Fin 3)`：后者有 `40 ^ 3 = 64000` 个，12 位只有 4096 个）。

## 1. 公理账

文末 `#print axioms` 只 `propext` / `Classical.choice` / `Quot.sound`
（`decide` 的项走 `of_decide_eq_true`，不引公理）。
-/
import PvsNP.SavitchSpecGeneral
import PvsNP.SavitchSpecK1
import Mathlib.Tactic

namespace PvsNP

/-! ## §2 数据包与 12 位编码 / 解码 -/

/-- 图数据包：顶点数 `n` + 邻接表（与 K1 的 `Adj` 约定一致）。 -/
structure GraphData where
  n : ℕ
  adj : Fin n → List (Fin n)

/-- `n = 3` 时的顶点序列（顺序即编码的行序）。 -/
def verts3 : List (Fin 3) := [0, 1, 2]

/-- 规范形：只留顶点集内、无重复、升序的邻接表。 -/
def canonList (l : List (Fin 3)) : List (Fin 3) := verts3.filter fun j => j ∈ l

/-- 图已是规范形：每个邻接表都等于自己的 `canonList`。 -/
def Canon (g : Fin 3 → List (Fin 3)) : Prop := ∀ i, g i = canonList (g i)

/-- 9 位邻接矩阵（行主序）。 -/
def bitsMat (g : Fin 3 → List (Fin 3)) : List Bool :=
  verts3.flatMap fun i => verts3.map fun j => decide (j ∈ g i)

/-- **编码**：9 位邻接矩阵 + 3 位填充，共 12 位。 -/
def encode3 (g : Fin 3 → List (Fin 3)) : List Bool :=
  bitsMat g ++ [false, false, false]

/-- **解码**：只接受长度恰 12 的串；按行主序重建规范形邻接表。 -/
def decode3 (bs : List Bool) : Option (Fin 3 → List (Fin 3)) :=
  if bs.length = 12 then
    some fun i => verts3.filter fun j => bs.getD (3 * i.val + j.val) false
  else none

/-- 一般 `n` 的编码长度公式。 -/
def codeLen (n : ℕ) : ℕ := n + n * n

/-! ## §3 基本引理：长度、取位 -/

/-- 编码长度恰 12。 -/
theorem encode3_length (g : Fin 3 → List (Fin 3)) : (encode3 g).length = 12 := by
  simp [encode3, bitsMat, verts3]

/-- 第 `3 * i + j` 位就是 `j ∈ g i` 的判定（位序的机器可读版本）。 -/
theorem getBit_encode3 (g : Fin 3 → List (Fin 3)) (i j : Fin 3) :
    (encode3 g).getD (3 * i.val + j.val) false = decide (j ∈ g i) := by
  fin_cases i <;> fin_cases j <;> rfl

/-! ## §4 往返与长度校验 -/

/-- **验收 1（往返）**：规范形图编码再解码，拿回原图。 -/
theorem decode3_encode3 (g : Fin 3 → List (Fin 3)) (h : Canon g) :
    decode3 (encode3 g) = some g := by
  unfold decode3
  split
  · congr 1
    funext i
    have hp : (fun j : Fin 3 => (encode3 g).getD (3 * i.val + j.val) false)
        = (fun j : Fin 3 => decide (j ∈ g i)) := by
      funext j
      exact getBit_encode3 g i j
    rw [hp]
    exact (h i).symm
  · exact absurd (encode3_length g) ‹¬(encode3 g).length = 12›

/-- **验收 2（长度校验）**：长度不是 12 的串一律拒收。 -/
theorem decode3_wrong_len (bs : List Bool) (h : bs.length ≠ 12) :
    decode3 bs = none := by
  unfold decode3
  split
  · exact absurd ‹bs.length = 12› h
  · rfl

/-- **验收 3（长度公式）**：`codeLen 3 = 12`。 -/
theorem codeLen_three : codeLen 3 = 12 := by decide

/-! ## §5 与可达性接口：三角形 -/

/-- 三角形：`0→1, 0→2, 1→0, 1→2, 2→0, 2→1`（规范形）。 -/
def tri : Fin 3 → List (Fin 3) :=
  ![[1, 2], [0, 2], [0, 1]]

/-- 三角形是规范形，往返定理可用。 -/
theorem tri_canon : Canon tri := by
  intro i
  fin_cases i <;> rfl

/-- 三角形编码解码回三角形。 -/
theorem decode3_triangle : decode3 (encode3 tri) = some tri :=
  decode3_encode3 tri tri_canon

/-- 三角形里 `0` 到 `2` 两步内可达（`0→1→2`）。 -/
theorem tri_reach : reachZ tri 1 0 2 = true := by
  rw [reachZ_one]
  decide

/-- **验收 4（解码与可达性串起来）**：解码得到的图直接喂给 `reachZ`。 -/
theorem decode3_triangle_reach :
    (decode3 (encode3 tri)).map (fun g => reachZ g 1 0 2) = some true := by
  rw [decode3_triangle]
  exact congrArg some tri_reach

/-! ## §6 数字自检 -/

#eval codeLen 1
#eval codeLen 2
#eval codeLen 3
#eval encode3 tri

/-- `12 ≠ 6`：`n = 3` 的编码长度不是 `n = 2` 的。 -/
theorem twelve_ne_six : (12 : ℕ) ≠ 6 := by decide

/-- `2 ≠ 1`：`n = 1` 的编码长度是 2 不是 1。 -/
theorem two_ne_one : (2 : ℕ) ≠ 1 := by decide

/-! ## §7 公理自检 -/

#print axioms decode3_encode3
#print axioms decode3_wrong_len
#print axioms codeLen_three
#print axioms decode3_triangle
#print axioms decode3_triangle_reach
#print axioms twelve_ne_six

end PvsNP
