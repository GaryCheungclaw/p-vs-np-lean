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

open PvsNP.TapeL5g PvsNP.StateBlock PvsNP.TableLookup

/-! ## 1. 结构记号 -/

/-- 表项分隔符（带子上的 `markS`）。 -/
def sep : LSym := LSym.markS

/-- 表尾（带子上的 `markH`）。 -/
def endT : LSym := LSym.markH

@[simp] theorem sep_eq : sep = LSym.markS := rfl

@[simp] theorem endT_eq : endT = LSym.markH := rfl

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

/-! ## 4. 解一项（五个定长块连排） -/

/-- 一项 = 五块，块间无记号，靠定长 `k` 切分。 -/
def readEnt3 (k : ℕ) (l : List LSym) : Option (TableEntry × List LSym) :=
  match readBlk k l with
  | none => none
  | some p1 =>
      match readBlk k p1.2 with
      | none => none
      | some p2 =>
          match readBlk k p2.2 with
          | none => none
          | some p3 =>
              match readBlk k p3.2 with
              | none => none
              | some p4 =>
                  match readBlk k p4.2 with
                  | none => none
                  | some p5 => some ((p1.1, p2.1, p3.1, p4.1, p5.1), p5.2)

/-! ## 5. 编码 -/

/-- 单项编码：`sep` + 五块连排。 -/
def encodeEntry3 (k : ℕ) (x : TableEntry) : List LSym :=
  sep :: (stateBlock k x.1 ++ stateBlock k x.2.1 ++ stateBlock k x.2.2.1 ++
          stateBlock k x.2.2.2.1 ++ stateBlock k x.2.2.2.2)

/-- 整张表：逐项 `sep`-起头，末尾一枚 `endT`；空表只有 `endT`。 -/
def encodeTable3 (k : ℕ) : List TableEntry → List LSym
  | [] => [endT]
  | x :: rest => encodeEntry3 k x ++ encodeTable3 k rest

/-- 五字段都界内的谓词。 -/
def InBound (k : ℕ) (x : TableEntry) : Prop :=
  x.1 < 2 ^ k ∧ x.2.1 < 2 ^ k ∧ x.2.2.1 < 2 ^ k ∧ x.2.2.2.1 < 2 ^ k ∧ x.2.2.2.2 < 2 ^ k

/-- **五项连排可解**：五字段都界内时，`readEnt3` 唯一地读回 `x`，余下不变。 -/
theorem readEnt3_encode (k : ℕ) (x : TableEntry) (rest : List TableEntry)
    (hx : InBound k x) :
    readEnt3 k (stateBlock k x.1 ++ stateBlock k x.2.1 ++ stateBlock k x.2.2.1 ++
        stateBlock k x.2.2.2.1 ++ stateBlock k x.2.2.2.2 ++ encodeTable3 k rest)
      = some (x, encodeTable3 k rest) := by
  obtain ⟨a, b, c, d, e⟩ := x
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  simp [readEnt3, readBlk_block, h1, h2, h3, h4, h5]

/-! ## 6. 长度 -/

theorem encodeEntry3_length (k : ℕ) (x : TableEntry) :
    (encodeEntry3 k x).length = 5 * k + 1 := by
  simp [encodeEntry3, stateBlock_length]
  ring

/-- **`encodeTable3_length`**：`|T| * (5k + 1) + 1`（每项 `5k + 1` 枚 + 表尾 1 枚）。 -/
theorem encodeTable3_length (k : ℕ) (T : List TableEntry) :
    (encodeTable3 k T).length = T.length * (5 * k + 1) + 1 := by
  induction T with
  | nil => simp [encodeTable3]
  | cons x rest ih =>
      simp [encodeTable3, encodeEntry3_length, ih]
      ring

@[simp] theorem encodeTable3_cons (k : ℕ) (x : TableEntry) (rest : List TableEntry) :
    encodeTable3 k (x :: rest) = encodeEntry3 k x ++ encodeTable3 k rest := rfl

/-- 编码至少比表项数多一枚（每项至少贡献 1 枚）。 -/
theorem encodeTable3_length_ge (k : ℕ) (T : List TableEntry) :
    T.length + 1 ≤ (encodeTable3 k T).length := by
  rw [encodeTable3_length]
  have h1 : 1 ≤ 5 * k + 1 := by omega
  have h2 : T.length * 1 ≤ T.length * (5 * k + 1) := Nat.mul_le_mul_left _ h1
  simpa using Nat.add_le_add_right h2 1

/-! ## 7. 解码 -/

/-- 带燃料的表解码：每读一项耗一枚燃料。燃料耗尽即 `none`（输入不完整或未收尾）。

直接在记号上分支（`sep = markS`、`endT = markH`，定义上就是那两个构造子）：

* `markS`：读五块后解余下；
* `markH`：必须恰是整段最后一枚（空表）；
* 其它：`none`。 -/
def decodeTable3Go (k : ℕ) : ℕ → List LSym → Option (List TableEntry)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, s :: rest =>
      match s with
      | LSym.markS =>
          (match readEnt3 k rest with
           | none => none
           | some (x, rest') => (decodeTable3Go k fuel rest').map (fun l => x :: l))
      | LSym.markH =>
          (match rest with
           | [] => some []
           | _ :: _ => none)
      | _ => none

/-- 解码入口：燃料取整段长度（每项至少 1 枚，够用）。 -/
def decodeTable3 (k : ℕ) (l : List LSym) : Option (List TableEntry) :=
  decodeTable3Go k l.length l

theorem decodeTable3Go_markS (k fuel : ℕ) (rest : List LSym) :
    decodeTable3Go k (fuel + 1) (LSym.markS :: rest) =
      (match readEnt3 k rest with
       | none => none
       | some (x, rest') => (decodeTable3Go k fuel rest').map (fun l => x :: l)) := rfl

theorem decodeTable3Go_markH_nil (k fuel : ℕ) :
    decodeTable3Go k (fuel + 1) [LSym.markH] = some [] := rfl

theorem decodeTable3Go_markH_cons (k fuel : ℕ) (t : LSym) (ts : List LSym) :
    decodeTable3Go k (fuel + 1) (LSym.markH :: t :: ts) = none := rfl

/-- 燃料只会帮忙：成功一次，加燃料仍成功、结果不变。 -/
theorem decodeTable3Go_succ (k : ℕ) :
    ∀ (n : ℕ) (l : List LSym) (r : List TableEntry),
      decodeTable3Go k n l = some r → decodeTable3Go k (n + 1) l = some r
  | 0, l, r, h => by simp [decodeTable3Go] at h
  | n + 1, l, r, h => by
      cases l with
      | nil => simp [decodeTable3Go] at h
      | cons s rest =>
          cases s with
          | markS =>
              cases hr : readEnt3 k rest with
              | none => simp [decodeTable3Go, hr] at h
              | some p =>
                  obtain ⟨x, rest'⟩ := p
                  cases hq : decodeTable3Go k n rest' with
                  | none => simp [decodeTable3Go, hr, hq] at h
                  | some q =>
                      simp only [decodeTable3Go, hr, hq, Option.map_some,
                        Option.some.injEq] at h
                      subst h
                      simp [decodeTable3Go, hr, decodeTable3Go_succ k n rest' q hq]
          | markH =>
              cases rest with
              | nil => exact h
              | cons t ts => simp [decodeTable3Go] at h
          | data m => simp [decodeTable3Go] at h
          | markL => simp [decodeTable3Go] at h
          | markR => simp [decodeTable3Go] at h
          | st m => simp [decodeTable3Go] at h

/-- 燃料单调：多给燃料不会改变已成功的结果。 -/
theorem decodeTable3Go_mono (k : ℕ) {n : ℕ} {l : List LSym} {r : List TableEntry}
    (h : decodeTable3Go k n l = some r) (m : ℕ) :
    decodeTable3Go k (n + m) l = some r := by
  induction m with
  | zero => rw [Nat.add_zero]; exact h
  | succ m ih =>
      rw [Nat.add_succ]
      exact decodeTable3Go_succ k (n + m) l r ih

/-! ## 8. 往返互逆 -/

/-- **编码-解码往返**（带燃料版）：五字段都界内 ⇒ 解回原表。 -/
theorem decodeTable3Go_encode (k : ℕ) :
    ∀ (T : List TableEntry), (∀ e ∈ T, InBound k e) →
      decodeTable3Go k (T.length + 1) (encodeTable3 k T) = some T
  | [], _ => rfl
  | x :: rest, h => by
      have hx : InBound k x := h x (by simp)
      have hrest : ∀ e ∈ rest, InBound k e := fun e he => h e (by simp [he])
      have ih := decodeTable3Go_encode k rest hrest
      have hent := readEnt3_encode k x rest hx
      rw [encodeTable3_cons]
      simp only [encodeEntry3, sep_eq, List.cons_append]
      rw [decodeTable3Go_markS]
      simp only [List.length_cons]
      simp only [hent, ih]
      rfl

/-- **`decodeTable3_encodeTable3`**：`decodeTable3 (encodeTable3 T) = some T`（界内）。 -/
theorem decodeTable3_encodeTable3 (k : ℕ) (T : List TableEntry)
    (h : ∀ e ∈ T, InBound k e) :
    decodeTable3 k (encodeTable3 k T) = some T := by
  have h0 := decodeTable3Go_encode k T h
  have hge := encodeTable3_length_ge k T
  have hm := decodeTable3Go_mono k h0 ((encodeTable3 k T).length - (T.length + 1))
  have heq : T.length + 1 + ((encodeTable3 k T).length - (T.length + 1))
      = (encodeTable3 k T).length := Nat.add_sub_of_le hge
  rw [decodeTable3, ← heq]
  exact hm

/-- **单射**：定 `k` 下（各自界内）两张表编码相同 ⇒ 表相同。 -/
theorem encodeTable3_injective (k : ℕ) {T T' : List TableEntry}
    (hT : ∀ e ∈ T, InBound k e) (hT' : ∀ e ∈ T', InBound k e)
    (h : encodeTable3 k T = encodeTable3 k T') : T = T' := by
  have h1 := decodeTable3_encodeTable3 k T hT
  have h2 := decodeTable3_encodeTable3 k T' hT'
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-! ## 9. 定长 ⇒ 五字段可唯一切分 -/

/-- **`encodeTable3_field_split`**：一段表项区的五个字段**只靠定长 `k` 切分**
（机器逐格读 `5k` 枚即可还原五个编号），且切出的五段各自恰为 `k` 枚。 -/
theorem encodeTable3_field_split (k : ℕ) (x : TableEntry) (rest : List TableEntry)
    (hx : InBound k x) :
    readEnt3 k (stateBlock k x.1 ++ stateBlock k x.2.1 ++ stateBlock k x.2.2.1 ++
        stateBlock k x.2.2.2.1 ++ stateBlock k x.2.2.2.2 ++ encodeTable3 k rest)
        = some (x, encodeTable3 k rest) ∧
      (stateBlock k x.1).length = k ∧ (stateBlock k x.2.1).length = k ∧
      (stateBlock k x.2.2.1).length = k ∧ (stateBlock k x.2.2.2.1).length = k ∧
      (stateBlock k x.2.2.2.2).length = k := by
  refine ⟨readEnt3_encode k x rest hx, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [stateBlock_length]

/-! ## 10. `k = 1` 与旧 `TableLayout.encodeTable` 的差别 -/

/-- `k = 1` 时一块就是一个 `st` 位。 -/
theorem stateBlock_k1 (n : ℕ) (hn : n < 2) : stateBlock 1 n = [LSym.st n] := by
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> decide

/-- `k = 1` 时编码长度 = `6|T| + 1`。

**与旧版 `TableLayout.encodeTable` 的区别**（写清）：

* 旧版：一项是**一个** `TSym.e` 节点（五个 ℕ 载荷不进带子），形如
  `e sep e … endT`，非空表长度 `2|T|`（每项 1 枚 + 项间 `sep` + 尾 `endT`）；
* 本版：一项是 `sep` + **五枚** `st` 位（每个编号单独占格，`k = 1` 时只能存 `0/1`），
  形如 `sep st st st st st sep … endT`，长度 `6|T| + 1`。

即：旧版把「字段值」留在记号载荷里（抽象、不能上带子），本版把它**摊平成定长格**，
换来「目录表整体可被只看有限符号的机器逐格读写」。 -/
theorem encodeTable3_k1 (T : List TableEntry) :
    (encodeTable3 1 T).length = 6 * T.length + 1 := by
  rw [encodeTable3_length]
  ring

/-! ## 11. 小测 -/

example : decodeTable3 2 (encodeTable3 2 ([] : List TableEntry)) = some [] := by decide

example : decodeTable3 2 (encodeTable3 2 [(0, 0, 0, 0, 0)]) = some [(0, 0, 0, 0, 0)] := by
  decide

example : decodeTable3 3 (encodeTable3 3 [(1, 2, 3, 4, 5), (6, 7, 0, 1, 2)])
    = some [(1, 2, 3, 4, 5), (6, 7, 0, 1, 2)] := by decide

/-- `k = 2`：每个字段取满 `0..3`。 -/
example : decodeTable3 2 (encodeTable3 2 [(3, 2, 1, 0, 3)]) = some [(3, 2, 1, 0, 3)] := by
  decide

example : (encodeTable3 2 [(0, 0, 0, 0, 0), (1, 1, 1, 1, 1)]).length = 2 * (5 * 2 + 1) + 1 := by
  decide

example : (encodeTable3 1 [(0, 0, 0, 0, 0), (1, 0, 1, 0, 1)]).length = 13 := by decide

/-! ## 12. 公理表 -/

#print axioms decodeTable3_encodeTable3
#print axioms encodeTable3_injective
#print axioms encodeTable3_length
#print axioms encodeTable3_field_split
#print axioms encodeTable3_k1
