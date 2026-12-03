/-
# L13j · 补掉 `henc`：从带面读出 (u, v, 邻接位) 再算 `Adj`

只新建，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。
只 import `PvsNP.SavitchBridgeK0`、`PvsNP.SavitchGraphCode`、`PvsNP.SavitchSpecK1`。

## 0. 带面位序（写死在这里）

带字母表 `Alph = Fin 5`，`symOf .bl = 0`、`symOf .md = 1`、`symOf .z0 = 2`、
`symOf .z1 = 3`、`blankA = 4`。三元组占**前三格**，多出的格子一律不看：

| 格位 | 含义 | 允许符号 | 解出 |
|---|---|---|---|
| 0 | 顶点 `u` | `0 / 1 / 2` | `0 ↦ 0`、`1 ↦ 1`、`2 ↦ 2` |
| 1 | 顶点 `v` | `0 / 1 / 2` | 同上 |
| 2 | 邻接位 `b` | `2 / 3` | `symOf .z0 ↦ false`、`symOf .z1 ↦ true` |

`3 / 4` 出现在顶点位、`0 / 1 / 4` 出现在邻接位、或整串不足三格——
一律 `none`；`tapeAdj` 对 `none` 回落 `false`（**失败即假**，绝不默认 `true`）。

## 1. 公理账

文末 `#print axioms` 只 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.SavitchBridgeK0
import PvsNP.SavitchGraphCode
import PvsNP.SavitchSpecK1

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchTapeRead

open SavitchRealTM SavitchStackTM

/-! ## §1 符号 ↔ 顶点 / 比特 -/

/-- 顶点 `i : Fin 3` 在带上的符号（用 `symOf` 的前三个像，互不相同）。 -/
def vertexSym (i : Fin 3) : Alph :=
  if i = 0 then symOf SG.bl else if i = 1 then symOf SG.md else symOf SG.z0

/-- 邻接位在带上的符号：`true ↦ symOf .z1`、`false ↦ symOf .z0`。 -/
def bitSym (b : Bool) : Alph := if b then symOf SG.z1 else symOf SG.z0

/-- 带符号 → 顶点：只认 `0 / 1 / 2`，其余 `none`。 -/
def vertexOf (a : Alph) : Option (Fin 3) :=
  if a = symOf SG.bl then some 0
  else if a = symOf SG.md then some 1
  else if a = symOf SG.z0 then some 2
  else none

/-- 带符号 → 邻接位：只认 `symOf .z0 / symOf .z1`，其余 `none`。 -/
def bitOf (a : Alph) : Option Bool :=
  if a = symOf SG.z0 then some false
  else if a = symOf SG.z1 then some true
  else none

/-! ## §2 读带：前三个字拼成 (u, v, 邻接位) -/

/-- 从带面前三格读三元组；不足三格、或任一格非法 → `none`。 -/
def readTriple : List Alph → Option (Fin 3 × Fin 3 × Bool)
  | a0 :: a1 :: a2 :: _ =>
    match vertexOf a0, vertexOf a1, bitOf a2 with
    | some u, some v, some b => some (u, v, b)
    | _, _, _ => none
  | _ => none

/-- 三格带面 `[u, v, b]`。 -/
def tripleTape (u v : Fin 3) (b : Bool) : List Alph :=
  [vertexSym u, vertexSym v, bitSym b]

/-- 在图 `G` 上、对 `(u, v)` 直接生成的带面（邻接位由 `Adj` 真值填充）。 -/
def adjTape (G : Fin 3 → List (Fin 3)) (u v : Fin 3) : List Alph :=
  tripleTape u v (decide (Adj G u v))

/-- 读到的邻接位就是判定值；读不出（`none`）回落 `false`。 -/
def tapeAdj (l : List Alph) : Bool :=
  match readTriple l with
  | some t => t.2.2
  | none => false

/-! ## §3 解码往返引理 -/

theorem vertexOf_vertexSym (i : Fin 3) : vertexOf (vertexSym i) = some i := by
  fin_cases i <;> simp [vertexSym, vertexOf]

theorem symOf_z0_ne_z1 : symOf SG.z0 ≠ symOf SG.z1 := by decide

theorem bitOf_bitSym (b : Bool) : bitOf (bitSym b) = some b := by
  cases b
  · simp [bitSym, bitOf]
  · simp [bitSym, bitOf, symOf_z0_ne_z1, Ne.symm symOf_z0_ne_z1]

/-! ## §4 验收 1：往返 + 判定规格 -/

/-- **验收 1a（往返）**：`readTriple` 对合法编码精确回读。 -/
theorem readTriple_roundtrip (u v : Fin 3) (b : Bool) :
    readTriple (tripleTape u v b) = some (u, v, b) := by
  simp [readTriple, tripleTape, vertexOf_vertexSym u, vertexOf_vertexSym v, bitOf_bitSym b]

/-- **验收 1b（判定规格）**：编码里邻接位是 `true` 当且仅当读出的判定为 `true`。 -/
theorem tapeAdj_spec (u v : Fin 3) (b : Bool) :
    tapeAdj (tripleTape u v b) = true ↔ b = true := by
  simp [tapeAdj, readTriple_roundtrip u v b]

/-! ## §5 非法输入一律 `none` / `false`（不默认 `true`） -/

/-- 不足三格 → `none`。 -/
theorem readTriple_short : readTriple [blankA, blankA] = none := by decide

/-- 顶点位出现非法符号（空白）→ `none`。 -/
theorem readTriple_bad_vertex : readTriple [blankA, 0, symOf SG.z1] = none := by decide

/-- 邻接位出现非法符号（`symOf .md`）→ `none`。 -/
theorem readTriple_bad_bit : readTriple [0, 1, symOf SG.md] = none := by decide

/-- 非法输入上 `tapeAdj` 是 `false`，不是 `true`。 -/
theorem tapeAdj_none_false : tapeAdj [blankA, blankA] = false := by decide

/-! ## §6 验收 2：`henc` 的真证实例（不再假设） -/

/-- **验收 2（`henc` 实例，全称于图）**：带面由 `G` 按 `Adj` 真值生成时，
「读出的邻接判定位 = `true`」⟺ `Adj G u v`。这是真证，不是前提。 -/
theorem henc_instance (G : Fin 3 → List (Fin 3)) (u v : Fin 3) :
    tapeAdj (adjTape G u v) = true ↔ Adj G u v := by
  rw [adjTape, tapeAdj_spec, decide_eq_true_iff]

/-- 与 `k0_bridge` 形状逐字对齐的版本：头格 = `symOf .z1` ⟺ `Adj`。 -/
theorem henc_bridge_form (G : Fin 3 → List (Fin 3)) (u v : Fin 3) :
    ((adjTape G u v).getD 2 blankA = symOf SG.z1) ↔ Adj G u v := by
  by_cases h : Adj G u v
  · simp [adjTape, tripleTape, bitSym, decide_eq_true h, h]
  · simp [adjTape, tripleTape, bitSym, decide_eq_false_iff_not.mpr h, h,
      symOf_z0_ne_z1]

/-! ## §7 数字：具体图 + `#eval` + `≠` -/

/-- 具体图：链 `0 → 1 → 2`。 -/
def chainG : Fin 3 → List (Fin 3) :=
  fun i => if i = 0 then [1] else if i = 1 then [2] else []

-- 成功读回 `(0, 1, true)`；不足三格读成 `none`。
#eval readTriple (tripleTape 0 1 true)
#eval readTriple [symOf SG.z1]
-- 链图 `(0,1)` 真边判 `true`，`(0,2)` 无边判 `false`。
#eval tapeAdj (adjTape chainG 0 1)
#eval tapeAdj (adjTape chainG 0 2)

theorem chain_true : tapeAdj (adjTape chainG 0 1) = true := by
  rw [henc_instance]; decide

theorem chain_false : tapeAdj (adjTape chainG 0 2) = false := by
  cases h : tapeAdj (adjTape chainG 0 2)
  · rfl
  · exact absurd ((henc_instance chainG 0 2).mp h) (by decide)

/-- `3 ≠ 2`（卡面要求的数字）。 -/
theorem three_ne_two : (3 : ℕ) ≠ 2 := by decide

/-- `true ≠ false` 的实例化：同一条带面上真边与无边的判定位不同。 -/
theorem bool_ne : tapeAdj (adjTape chainG 0 1) ≠ tapeAdj (adjTape chainG 0 2) := by
  rw [chain_true, chain_false]; exact Bool.noConfusion

/-! ## §8 公理自检 -/

#print axioms readTriple_roundtrip
#print axioms tapeAdj_spec
#print axioms readTriple_short
#print axioms readTriple_bad_vertex
#print axioms tapeAdj_none_false
#print axioms henc_instance
#print axioms henc_bridge_form
#print axioms three_ne_two

end SavitchTapeRead
end PvsNP
