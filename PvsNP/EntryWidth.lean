import PvsNP.SkipEntryTM
import PvsNP.TapeV3

/-!
# L6y · 表宽定案：`5k+1`（表语法） vs `5(k+1)`（带上五项格宽）

交接卡：`CARD_L6y_表宽定案.md`。

## 事实（源码直读，不猜）

* `TableV3.encodeEntry3 k x = sep :: (b₁ ++ b₂ ++ b₃ ++ b₄ ++ b₅)`，每块 `stateBlock k _`
  长恰 `k`、块间**无**记号（`readEnt3` 靠定长 `k` 切分）⇒ 宽 **`5k+1`**（一表项一枚前置 `sep`）。
* `TapeV3.cell k n = blk k n ++ [sep]` ⇒ 一格宽 `k+1`；五项 = 五格 ⇒ 宽 **`5(k+1) = 5k+5`**。
* `SkipEntryTM.skipN k = 5*(k+1)`，与「五项五格」的带面步长一致。

## 定案

**带面（`skipEntryTM` 走的那个东西）的宽度是 `5(k+1)`，`skipN` 是对的。**
`5k+1` 不是错的算术，它是**表语法**的宽度：`encodeEntry3` 把一项写成「一枚前置 `sep` + 五块连排」，
而带面上的同一项是「五格，每格自带尾 `sep`」。同一项两种取景，差恰好 4 枚：
去掉 1 枚前置 `sep`、补上 5 枚尾 `sep` ⇒ 净 `+4`。谁把 `encodeEntry3_length` 当带面步长用，
每项就少走 4 格（反向：`skipN` 用在表语法串上会多走 4 格、越界/串项）。

修法（只写建议，本文件不改任何既有文件）：**表上带前必须按 `TapeV3.cell` 重切**（五块各自成格），
步长用 `skipN`；或新增桥接定理 `encodeEntry3 k x` ↦ `cells k [五字段]`（长度 +4），
并禁止任何机器把 `5*k+1` 当 stride。
-/

namespace PvsNP
namespace EntryWidth

open TableV3 TapeV3 SkipEntryTM

/-! ## 1. 两侧宽度各自成立 -/

/-- 表语法单项宽：`5k+1`（一枚前置 `sep` + 五块）。 -/
theorem table_entry_width (k : ℕ) (x : TableLookup.TableEntry) :
    (TableV3.encodeEntry3 k x).length = 5 * k + 1 :=
  TableV3.encodeEntry3_length k x

/-- 带面一格宽：`k+1`（`k` 位 + 尾 `sep`）。 -/
theorem cell_width (k n : ℕ) : (TapeV3.cell k n).length = k + 1 :=
  TapeV3.cell_length k n

/-- 带面五项（五格）宽：`5(k+1)`，与取值无关。 -/
theorem tape_entry_width (k : ℕ) (x : TableLookup.TableEntry) :
    (TapeV3.cells k [x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]).length = 5 * (k + 1) := by
  simp [TapeV3.cells_length]

/-- 五项格数 ≡ `skipN`：跳项机的步长正是带面一项的宽度。 -/
theorem skipN_eq_five_cells (k : ℕ) :
    SkipEntryTM.skipN k = (TapeV3.cells k [0, 0, 0, 0, 0]).length := by
  simp [SkipEntryTM.skipN, TapeV3.cells_length]

/-- `skipN` 的显式形。 -/
theorem skipN_eq (k : ℕ) : SkipEntryTM.skipN k = 5 * k + 5 := by
  simp [SkipEntryTM.skipN]; ring

/-! ## 2. 两种取景差恰 4 -/

/-- 同一项：带面比表语法宽 4（丢 1 前置 `sep`、加 5 枚尾 `sep`）。 -/
theorem encoding_gap (k : ℕ) (x : TableLookup.TableEntry) :
    (TapeV3.cells k [x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]).length
      = (TableV3.encodeEntry3 k x).length + 4 := by
  rw [tape_entry_width, table_entry_width]; ring

/-- 取景变换：`-1` 前置 `sep`，`+5` 尾 `sep`。 -/
theorem framing_shift (k : ℕ) :
    5 * (k + 1) = (5 * k + 1) - 1 + 5 := by
  have : 1 ≤ 5 * k + 1 := by omega
  omega

/-- 差值恒为 4（任意 `k`）。 -/
theorem width_delta (k : ℕ) : 5 * (k + 1) = (5 * k + 1) + 4 := by ring

/-! ## 3. 真错：`5k+1` 绝不能当带面步长 -/

/-- 对任意 `k`、任意项：`skipN` 都不等于表语法宽。 -/
theorem skipN_ne_table_width (k : ℕ) (x : TableLookup.TableEntry) :
    SkipEntryTM.skipN k ≠ (TableV3.encodeEntry3 k x).length := by
  have h1 := skipN_eq k
  have h2 := table_entry_width k x
  omega

/-- 若硬把 `skipN` 套在表语法串上，每项多走 4 格（越界/串到下一项中段）。 -/
theorem skip_overshoot (k : ℕ) (x : TableLookup.TableEntry) :
    SkipEntryTM.skipN k = (TableV3.encodeEntry3 k x).length + 4 := by
  have h1 := skipN_eq k
  have h2 := table_entry_width k x
  omega

/-! ## 4. `decide` 小测：`k = 1` 时实际项宽 -/

/-- `k=1` 表语法：一枚 `sep` + 五个 1 位块 = 6。 -/
theorem k1_table_width :
    (TableV3.encodeEntry3 1 (0, 0, 0, 0, 0)).length = 6 := by decide

/-- `k=1` 带面：五格 × 2 = 10。 -/
theorem k1_tape_width :
    (TapeV3.cells 1 [0, 0, 0, 0, 0]).length = 10 := by decide

/-- `k=1` 实打实的错位：6 ≠ 10。 -/
theorem width_mismatch_k1 :
    (TableV3.encodeEntry3 1 (0, 0, 0, 0, 0)).length
      ≠ (TapeV3.cells 1 [0, 0, 0, 0, 0]).length := by decide

/-- `k=1` 时 `skipN = 10`（带面五项宽），不是 6。 -/
theorem k1_skipN : SkipEntryTM.skipN 1 = 10 := by decide

/-- 收束：`k=1` 时带面步长比表语法宽恰 4 格（6 → 10）。 -/
theorem k1_verdict :
    SkipEntryTM.skipN 1 = (TableV3.encodeEntry3 1 (0, 0, 0, 0, 0)).length + 4 := by
  have h1 := k1_skipN
  have h2 := k1_table_width
  omega

end EntryWidth
end PvsNP
