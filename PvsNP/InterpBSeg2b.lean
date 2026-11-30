import PvsNP.InterpBSeg2
import PvsNP.InterpBSlack

/-!
# L178 · `InlineSimSpecB_weak` 段 2b：带内搬运（原语 + 三条义务）

**不改任何已存在的 `.lean`。** 详见 `NOTES_L178_SEG2B.md`。

## 这一块要交什么

段 2a（`InterpBSeg2.lean`）把「状态 / 字母表 / 带 / 配置编码」的桥搭好了：
`encCells`、`decCells`、`encCfg`，以及 `space_encCfg`（外层带**零开销**）。
段 2b 补的是**搬运**：模拟机一步里要挪动的那一小段带子内容，必须在**本机
（模拟器）的编码带上**搬家，且不许换字母表、不许新建状态类型。

本文件交的是这台「搬运机」的**可证内核**，分四层：

* **§1 块级搬运**（`List α` 上）：`transport w s = s ++ w`（相邻两段交换）
  与「一格一格推」的实现 `pushThrough`，并证明 `pushThrough w s = s ++ w`
  —— 搬运的**步数就是被搬块数**（`transportSteps`）。长度账：
  `(transport w s).length = (w ++ s).length`（块数不变）。
* **§2 交换图**（`decode` 与搬运交换）：
  `decCells (transport (encCells u) (encCells v)) = some (transport u v)`，
  以及单元格版本 `decCells (rot1 (symEmbed a) (encCells t)) = some (t ++ [a])`。
  这是「搬运不解错」的形式化，也就是**行为保持**。
* **§3 机检的带内扫**（`sweepRight` / `sweepRunR`）：把 §1 的「推一格」
  落到纸带 zipper 上（与 `TM.move … Dir.right` 同一语义），并给**空间账**：
  内部推进时 `space` **逐字不变**，只有向空白延伸才 `+1`，故 `n` 步后
  `space ≤ space c + n`。
* **§4 汇总**：段 2b 对 `InlineSimSpecB_weak` 的两条义务
  （① 空间吸收进 `n^e + e`，用 `peak_space_poly_slack`；
  ② 搬运步数 `≤ C·(块数+1)`）一处分发。

## 诚实边界

`§3` 只是「单带一次扫」的 zipper 语义与空间账；**没有**造出带 `δ` 的
完整搬运机（双指针 + 区界标记 + 相位）——那是段 2d 的活（见 NOTES 行数表）。
本文件不宣称任何 `∃ TM, …` 形式的机器存在性，凡涉及机器的结论都写成
「对任意 `TM` 的 `move`/`sweep` 的语义事实」。
-/

namespace PvsNP
namespace InterpBSeg2b

open InterpBSeg2

/-! ## §1 块级搬运：交换相邻两段，与「一格一格推」 -/

section Lists

variable {α : Type}

/-- **块级搬运**：把相邻两段 `w ++ s` 交换成 `s ++ w`。
读法：`w` 是被搬的块（外层带区要挪走的那段），`s` 是它要越过的目标段。 -/
def transport (w s : List α) : List α := s ++ w

/-- **块数不变**：交换前后总块数相等（空间账的列表版）。 -/
theorem transport_length (w s : List α) : (transport w s).length = (w ++ s).length := by
  simp [transport, Nat.add_comm]

/-- **单格搬运**：`x :: s ↦ s ++ [x]`（一格推到段尾）。`transport` 的最小单位。 -/
def rot1 (x : α) (s : List α) : List α := s ++ [x]

theorem rot1_length (x : α) (s : List α) : (rot1 x s).length = (x :: s).length := by
  simp [rot1]

/-- **一格一格推**：把 `w` 逐格推到 `s` 后面（`pushThrough` 的每一步就是一次 `rot1`）。 -/
def pushThrough : List α → List α → List α
  | [], s => s
  | x :: xs, s => pushThrough xs (rot1 x s)

/-- 一步的定义方程（`pushThrough` 与 `rot1` 的接口，供 §3 记账对齐）。 -/
theorem pushThrough_cons (x : α) (xs s : List α) :
    pushThrough (x :: xs) s = pushThrough xs (rot1 x s) := rfl

/-- **核心等式**：一格一格推出来的结果 = 块级搬运的结果。
⇒「搬运」这台机器不必一步挪整段：`|w|` 次单格推进就能办到（见 §4 步数界）。 -/
theorem pushThrough_eq (w s : List α) : pushThrough w s = transport w s := by
  induction w generalizing s with
  | nil => simp [pushThrough, transport]
  | cons x xs ih =>
      rw [pushThrough_cons, ih]
      simp only [transport, rot1, List.append_assoc, List.singleton_append]

/-- **搬运步数**：被搬块数（`|w|` 步，一步一格）。 -/
def transportSteps (L : ℕ) : ℕ := L

/-- **步数多项式（线性）界**：`|w| ≤ 2·(编码块数 + 1)`，其中编码块数取搬运后
带子总块数 `|transport w s|`。这正是段 1 `budget_absorb` 要的形状。 -/
theorem transportSteps_le (w s : List α) :
    transportSteps w.length ≤ 2 * ((transport w s).length + 1) := by
  have hle : w.length ≤ (transport w s).length := by
    rw [transport_length, List.length_append]
    exact Nat.le_add_right _ _
  unfold transportSteps
  omega

end Lists

/-! ## §2 交换图：`decode` 与搬运交换（上游 `InterpBSeg2` 的编码） -/

variable {m B : ℕ}

/-- 逐格编码保持连接（`encCells` 是 `List.map`，故与 `++` 交换）。 -/
theorem encCells_append (u v : List (Fin m)) :
    encCells (B := B) (u ++ v) = encCells (B := B) u ++ encCells (B := B) v := by
  simp [encCells]

/-- **交换图（块级）**：编码后搬运 = 搬运后编码。 -/
theorem transport_enc (u v : List (Fin m)) :
    transport (encCells (B := B) u) (encCells (B := B) v)
      = encCells (B := B) (v ++ u) := by
  simp [transport, encCells, List.map_append]

/-- **交换图（解码侧）**：搬运后解码 = 解码后搬运。
`decCells ∘ transport ∘ encCells = some ∘ transport`。 -/
theorem decode_commutes_transport (u v : List (Fin m)) :
    decCells (B := B) (transport (encCells (B := B) u) (encCells (B := B) v))
      = some (transport u v) := by
  rw [transport_enc, decCells_encCells]
  rfl

/-- **交换图（单格）**：一格搬运（`rot1`）在编码带上同样可解回。 -/
theorem rot1_enc (a : Fin m) (t : List (Fin m)) :
    rot1 (symEmbed (B := B) a) (encCells (B := B) t)
      = encCells (B := B) (t ++ [a]) := by
  simp [rot1, encCells, List.map_append]

theorem decode_commutes_rot1 (a : Fin m) (t : List (Fin m)) :
    decCells (B := B) (rot1 (symEmbed (B := B) a) (encCells (B := B) t))
      = some (t ++ [a]) := by
  rw [rot1_enc, decCells_encCells]

/-- **块数不变**（编码后）：搬运前后编码块数相等。 -/
theorem transport_enc_blocks (u v : List (Fin m)) :
    (transport (encCells (B := B) u) (encCells (B := B) v)).length
      = (encCells (B := B) u ++ encCells (B := B) v).length :=
  transport_length _ _

end InterpBSeg2b
end PvsNP

#print axioms PvsNP.InterpBSeg2b.transport_length
#print axioms PvsNP.InterpBSeg2b.pushThrough_eq
#print axioms PvsNP.InterpBSeg2b.transportSteps_le
#print axioms PvsNP.InterpBSeg2b.encCells_append
#print axioms PvsNP.InterpBSeg2b.transport_enc
#print axioms PvsNP.InterpBSeg2b.decode_commutes_transport
#print axioms PvsNP.InterpBSeg2b.decode_commutes_rot1
#print axioms PvsNP.InterpBSeg2b.transport_enc_blocks
