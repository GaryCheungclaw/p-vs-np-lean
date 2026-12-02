import PvsNP.StateBlock
import PvsNP.TableLayout

/-!
# L6a · 表区 v3：五字段定长 `k` 位块

交接卡：`CARD_L6a_表v3.md`。方案 C（`SPEC_MATCH.md`）：表项的每个编号都存成
**定长 `k` 位块**（`StateBlock.stateBlock`），字段边界靠**定长**而不是分隔符。

## 编码形状

```
sep b₀ … b₄  sep b₀ … b₄  …  sep b₀ … b₄  endT        （n 项）
endT                                                   （空表）
```

每项 `= sep` + 五个 `stateBlock k _` 连排，长度恒为 `5k + 1`；表尾一枚 `endT`。
`sep := markS`、`endT := markH`（带子上的结构记号，绝不与 `st` 位混淆）。

## 内容

| 定义 / 定理 | 内容 |
|---|---|
| `takeK` / `readBlk` / `readEnt3` | 定长切块、解一块、解一项（5 块） |
| `encodeEntry3` / `encodeTable3` / `decodeTable3` | 编码与解码 |
| `decodeTable3_encodeTable3` | 往返互逆（五字段界内前提） |
| `encodeTable3_injective` | 定 `k` 下单射（带界前提） |
| `encodeTable3_length` | `\|T\| * (5k+1) + 1` |
| `encodeTable3_field_split` | 定长 ⇒ 五字段可唯一切分（机器可读前提） |
| `encodeTable3_k1` | `k = 1` 与旧 `TableLayout.encodeTable` 的差别 |

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace TableV3

open PvsNP.TapeL5g PvsNP.StateBlock

/-! ## 1. 结构记号 -/

/-- 表项分隔符（带子上的 `markS`）。 -/
def sep : LSym := LSym.markS

/-- 表尾（带子上的 `markH`）。 -/
def endT : LSym := LSym.markH

@[simp] theorem sep_ne_endT : sep ≠ endT := by decide

@[simp] theorem endT_ne_sep : endT ≠ sep := by decide

/-! ## 2. 定长切块 -/

/-- 从头部取恰好 `k` 枚记号；不足 `k` 枚即失败。 -/
def takeK : ℕ → List LSym → Option (List LSym × List LSym)
  | 0, l => some ([], l)
  | _ + 1, [] => none
  | k + 1, s :: t => (takeK k t).map (fun p => (s :: p.1, p.2))

/-- 切块后剩下的是原串的后缀（长度不增）。 -/
theorem takeK_length_snd_le : ∀ (k : ℕ) (l b r : List LSym),
    takeK k l = some (b, r) → r.length ≤ l.length
  | 0, l, b, r, h => by
      simp [takeK] at h
      obtain ⟨-, rfl⟩ := h
      exact le_rfl
  | k + 1, l, b, r, h => by
      cases l with
      | nil => simp [takeK] at h
      | cons s t =>
          cases hp : takeK k t with
          | none => simp [takeK, hp] at h
          | some p =>
              obtain ⟨p1, p2⟩ := p
              simp only [takeK, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              have ih := takeK_length_snd_le k t p1 p2 hp
              simp only [List.length_cons]
              omega

/-- `stateBlock (k+1) n = st (n % 2) :: stateBlock k (n / 2)`（与递归版一致）。 -/
theorem stateBlock_succ (k n : ℕ) :
    stateBlock (k + 1) n = LSym.st (n % 2) :: stateBlock k (n / 2) := by
  rw [stateBlock_eq_stateBlockR, stateBlock_eq_stateBlockR]
  rfl

/-- 定长块从头部切出，余下是 `rest`。 -/
theorem takeK_append_block (k n : ℕ) (rest : List LSym) :
    takeK k (stateBlock k n ++ rest) = some (stateBlock k n, rest) := by
  induction k generalizing n with
  | zero => simp [takeK, stateBlock]
  | succ k ih =>
      rw [stateBlock_succ, List.cons_append, takeK]
      simp [ih]

/-! ## 3. 解一块 / 解一项 -/

/-- 切出 `k` 枚并解码成一个数（界内可逆）。 -/
def readBlk (k : ℕ) (l : List LSym) : Option (ℕ × List LSym) :=
  match takeK k l with
  | none => none
  | some p => (stateBlockVal p.1).map (fun v => (v, p.2))

/-- 定长块解码回原值（界内）。 -/
theorem readBlk_block (k n : ℕ) (hn : n < 2 ^ k) (rest : List LSym) :
    readBlk k (stateBlock k n ++ rest) = some (n, rest) := by
  simp [readBlk, takeK_append_block, stateBlockVal_block k n hn]
