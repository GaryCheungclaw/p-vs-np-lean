import PvsNP.TableLookup

/-!
# L5n · 转移表的**带布局**：`encodeTable` / `decodeTable` 往返互逆

交接卡：`CARD_L5n_表布局.md`。

## 0. 为什么要另起一套记号

`SplitTable.tabU5` 把一项写成「五段一元、段间 `z`」，那是给**写格阶段**用的
（要能从带子上直接抠出某一段）。但那张带子是「表 + 配置」混在一起的，段边界
只靠 `z`，表尾和配置开头分不开。

所以这里给**整张表**一层独立的壳：一个专门的记号类型 `TSym`，

```
e q a q' a' d        -- 一项（五个载荷各自是 ℕ，不进带子，只是编码的记号）
sep                  -- 表项之间的分隔
endT                 -- 表尾（收尾）
```

布局形如

```
e₁ | sep | e₂ | sep | … | sep | eₙ | endT        （n ≥ 1）
endT                                              （n = 0，空表）
```

`sep` 只出现在两项之间（**不**在 `endT` 前留尾巴），`endT` 只出现在最末。
这样整段表在带子上是可以**双向**定位的：从头扫到 `endT` 就是表；反过来
给一段 `TSym`，`decodeTable` 有唯一答案（不合法形状返回 `none`）。

## 1. 内容

| 定义 / 定理 | 内容 |
|---|---|
| `TSym` | 表记号：`e`（五个ℕ载荷）/ `sep` / `endT` |
| `entTS` | 单个表项 `(q,a,q',a',d)` 的记号 |
| `encodeTable` | 整张表的记号串（递归：空表 `[endT]`，单项，多项 `e :: sep :: 余下`） |
| `decodeEnts` | 解「至少一项」的记号串（`sep` 后必须紧跟 `e`，否则 `none`） |
| `decodeTable` | 解整段：`[endT]` 是空表，其余交给 `decodeEnts` |
| `decodeTable_encode` | `decodeTable (encodeTable T) = some T`（往返互逆） |
| `encodeTable_injective` | 编码单射 |
| `encodeTable_length` | 非空表长度公式 `= 2 * T.length`（每项 1 格 + 项间 1 格 `sep` + 尾巴 1 格 `endT`） |
| `encodeTable_filterMap` / `encodeTable_keys_nodup` | 键段（`e` 的第一、二载荷）按原顺序原样保留；表键无重复 ⇒ 编码里键段无重复 |

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace TableLayout

open PvsNP.TableLookup

set_option autoImplicit false
set_option maxHeartbeats 400000

/-! ## 2. 记号类型与编码 -/

/-- 表记号：一项带五个载荷 `(q, a, q', a', d)`，外加两个结构记号。 -/
inductive TSym : Type
  | e (q a q' a' d : ℕ)
  | sep
  | endT
  deriving DecidableEq, Repr

/-- 单个表项的记号。 -/
def entTS (x : TableEntry) : TSym :=
  TSym.e x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

/-- 整张表的记号串。

* 空表 → 只有 `endT`（唯一能表示「表在第一个格子就结束」的形状）；
* 单项 → `e, endT`；
* 多项 → `e, sep, 余下`（`sep` 只在项与项之间，末尾不留）。 -/
def encodeTable : List TableEntry → List TSym
  | [] => [TSym.endT]
  | [x] => [entTS x, TSym.endT]
  | x :: y :: rest => entTS x :: TSym.sep :: encodeTable (y :: rest)

@[simp] theorem encodeTable_nil : encodeTable ([] : List TableEntry) = [TSym.endT] := rfl

theorem encodeTable_single (x : TableEntry) :
    encodeTable [x] = [entTS x, TSym.endT] := rfl

theorem encodeTable_cons_cons (x y : TableEntry) (rest : List TableEntry) :
    encodeTable (x :: y :: rest) = entTS x :: TSym.sep :: encodeTable (y :: rest) := rfl

/-! ## 3. 解码 -/

/-- 解一段**至少一项**的表记号。

* `e … :: [endT]` → 最后一项；
* `e … :: sep :: 余下` → 这一项 + 解余下（余下必须仍以 `e` 开头，
  由递归保证）；
* 其它一律 `none`（包括 `e, sep, endT` 这种**尾随 `sep`**、
  `e, e` 缺 `sep`、`e, endT, endT` 多余的收尾）。 -/
def decodeEnts : List TSym → Option (List TableEntry)
  | TSym.e q a q' a' d :: rest =>
      match rest with
      | [TSym.endT] => some [(q, a, q', a', d)]
      | TSym.sep :: rest' => (decodeEnts rest').map (fun l => (q, a, q', a', d) :: l)
      | _ => none
  | _ => none

/-- 解整段表记号：单项形状 `[endT]` 是**空表**，其余交给 `decodeEnts`。

（`[endT]` 必须单独判：在 `decodeEnts` 里同样的串表示「`sep` 后面没有项」，
是非法尾巴。） -/
def decodeTable : List TSym → Option (List TableEntry)
  | [TSym.endT] => some []
  | l => decodeEnts l

/-! ## 4. 解码的具体形状（`decodeEnts` 的消去引理） -/

@[simp] theorem decodeEnts_nil : decodeEnts ([] : List TSym) = none := rfl

@[simp] theorem decodeEnts_endT : decodeEnts [TSym.endT] = none := rfl

@[simp] theorem decodeEnts_sep_alone : decodeEnts [TSym.sep] = none := rfl

@[simp] theorem decodeEnts_e_endT (q a q' a' d : ℕ) :
    decodeEnts [TSym.e q a q' a' d, TSym.endT] = some [(q, a, q', a', d)] := rfl

@[simp] theorem decodeEnts_e_sep (q a q' a' d : ℕ) (rest : List TSym) :
    decodeEnts (TSym.e q a q' a' d :: TSym.sep :: rest) =
      (decodeEnts rest).map (fun l => (q, a, q', a', d) :: l) := rfl

@[simp] theorem decodeEnts_e_e (q a q' a' d q₂ a₂ q₂' a₂' d₂ : ℕ) (rest : List TSym) :
    decodeEnts (TSym.e q a q' a' d :: TSym.e q₂ a₂ q₂' a₂' d₂ :: rest) = none := rfl

/-- 不是 `[endT]` 的串，`decodeTable` 就走 `decodeEnts`。 -/
theorem decodeTable_of_ne {l : List TSym} (h : l ≠ [TSym.endT]) :
    decodeTable l = decodeEnts l := by
  cases l with
  | nil => rfl
  | cons a as =>
    cases as with
    | nil =>
      cases a with
      | e q a q' a' d => rfl
      | sep => rfl
      | endT => exact absurd rfl h
    | cons b bs =>
      cases a with
      | e q₁ a₁ q₁' a₁' d₁ => rfl
      | sep => rfl
      | endT => rfl

/-! ## 5. 往返互逆 -/

/-- `decodeEnts` 是 `encodeTable` 在非空表上的左逆。 -/
theorem decodeEnts_encodeTable :
    ∀ T : List TableEntry, T ≠ [] → decodeEnts (encodeTable T) = some T
  | [], h => absurd rfl h
  | [x], _ => by
      simp [encodeTable_single, entTS]
  | x :: y :: rest, _ => by
      have ih := decodeEnts_encodeTable (y :: rest) (by simp)
      simp [encodeTable_cons_cons, entTS, ih]

/-- **往返互逆**：编码 → 解码回到原表（空表也成立）。 -/
theorem decodeTable_encode (T : List TableEntry) :
    decodeTable (encodeTable T) = some T := by
  cases T with
  | nil => rfl
  | cons x xs =>
    have hne : encodeTable (x :: xs) ≠ [TSym.endT] := by
      cases xs with
      | nil => simp [encodeTable_single]
      | cons y rest => simp [encodeTable_cons_cons]
    rw [decodeTable_of_ne hne]
    exact decodeEnts_encodeTable (x :: xs) (by simp)

/-- **编码单射**：`decodeTable` 是它的左逆，故两张不同的表编码不同。 -/
theorem encodeTable_injective {T T' : List TableEntry}
    (h : encodeTable T = encodeTable T') : T = T' := by
  have h2 : some T = some T' := by
    simpa [decodeTable_encode] using congrArg decodeTable h
  exact Option.some.inj h2

/-! ## 6. 长度 -/

/-- 单项表编码 2 格（`e` + `endT`）。 -/
theorem encodeTable_length_single (x : TableEntry) :
    (encodeTable [x]).length = 2 := rfl

/-- 多项表编码比「去掉第一项后」多 2 格（`e` + `sep`）。 -/
theorem encodeTable_length_cons_cons (x y : TableEntry) (rest : List TableEntry) :
    (encodeTable (x :: y :: rest)).length = (encodeTable (y :: rest)).length + 2 := by
  rw [encodeTable_cons_cons]
  simp

/-- **长度公式**（非空表）：`n` 项 ⇒ `2n` 格
（`n` 个 `e` + `n-1` 个 `sep` + 1 个 `endT`）。 -/
theorem encodeTable_length :
    ∀ T : List TableEntry, T ≠ [] → (encodeTable T).length = 2 * T.length
  | [], h => absurd rfl h
  | [x], _ => by
      rw [encodeTable_length_single]
      rfl
  | x :: y :: rest, _ => by
      rw [encodeTable_length_cons_cons]
      have ih := encodeTable_length (y :: rest) (by simp)
      rw [ih]
      simp [Nat.mul_add]

/-- 空表特例：只有 `endT` 一格。 -/
theorem encodeTable_length_nil :
    (encodeTable ([] : List TableEntry)).length = 1 := rfl

/-! ## 7. 键段保持（可选节）

表项的**键**是 `(q, a)`（第一、二个载荷）。解码时键原样回来，所以编码里
「带键的记号」按顺序恰好是原表的键序列；表键无重复 ⇒ 编码键段无重复。 -/

/-- 表项的键。 -/
def keyOf (x : TableEntry) : ℕ × ℕ := (x.1, x.2.1)

/-- 从记号里抠键（只有 `e` 带键）。 -/
def keyOfTSym : TSym → Option (ℕ × ℕ)
  | TSym.e q a _ _ _ => some (q, a)
  | _ => none

@[simp] theorem keyOfTSym_entTS (x : TableEntry) :
    keyOfTSym (entTS x) = some (keyOf x) := rfl

@[simp] theorem keyOfTSym_sep : keyOfTSym TSym.sep = none := rfl

@[simp] theorem keyOfTSym_endT : keyOfTSym TSym.endT = none := rfl

/-- 单项 + `sep` 之后，`filterMap` 只吐这一项的键。 -/
theorem filterMap_entTS_cons (x : TableEntry) (rest : List TSym) :
    (entTS x :: TSym.sep :: rest).filterMap keyOfTSym
      = keyOf x :: rest.filterMap keyOfTSym := by
  simp [entTS, keyOfTSym, keyOf, List.filterMap_cons]

/-- 编码里抠出来的键序列，就是原表的键序列（同序、同重数）。 -/
theorem encodeTable_filterMap (T : List TableEntry) :
    (encodeTable T).filterMap keyOfTSym = T.map keyOf := by
  cases T with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => simp [encodeTable_single, entTS, keyOfTSym, keyOf, List.filterMap_cons]
    | cons y rest =>
      have ih := encodeTable_filterMap (y :: rest)
      rw [encodeTable_cons_cons, filterMap_entTS_cons, ih]
      rfl

/-- **键段无重复**：表键无重复 ⇒ 编码的键段无重复。 -/
theorem encodeTable_keys_nodup (T : List TableEntry)
    (h : (T.map keyOf).Nodup) :
    ((encodeTable T).filterMap keyOfTSym).Nodup := by
  rw [encodeTable_filterMap]
  exact h

/-! ## 8. 边界小测（`decide`，不用 `native_decide`） -/

/-- 空表：编码就是 `[endT]`，解码回 `some []`。 -/
example : encodeTable ([] : List TableEntry) = [TSym.endT] := rfl
example : decodeTable (encodeTable ([] : List TableEntry)) = some [] := by decide

/-- 空串 / 非法形状：一律 `none`。 -/
example : decodeTable ([] : List TSym) = none := by decide
example : decodeTable [TSym.sep] = none := by decide
example : decodeTable [TSym.sep, TSym.endT] = none := by decide
example : decodeTable [TSym.e 1 2 3 4 5, TSym.sep, TSym.endT] = none := by decide
example : decodeTable [TSym.e 1 2 3 4 5, TSym.endT, TSym.endT] = none := by decide
example : decodeTable [TSym.e 1 2 3 4 5, TSym.e 1 2 3 4 5, TSym.endT] = none := by decide

/-- 单项 + 键极端：`q = 0`、`a = 0`、全零。 -/
example : decodeTable (encodeTable [(0, 0, 0, 0, 0)]) = some [(0, 0, 0, 0, 0)] := by decide
example : decodeTable (encodeTable [(0, 7, 3, 0, 2)]) = some [(0, 7, 3, 0, 2)] := by decide
example : decodeTable (encodeTable [(7, 0, 0, 5, 1)]) = some [(7, 0, 0, 5, 1)] := by decide

/-- 方向码三种取值 `d = 0 / 1 / 2` 都原样回来。 -/
example : decodeTable (encodeTable [(0, 0, 1, 1, 0)]) = some [(0, 0, 1, 1, 0)] := by decide
example : decodeTable (encodeTable [(0, 0, 1, 1, 1)]) = some [(0, 0, 1, 1, 1)] := by decide
example : decodeTable (encodeTable [(0, 0, 1, 1, 2)]) = some [(0, 0, 1, 1, 2)] := by decide

/-- 两项 / 三项（真 `sep` 连接）。 -/
example : decodeTable (encodeTable [(0, 0, 1, 1, 0), (1, 1, 0, 0, 2)]) =
    some [(0, 0, 1, 1, 0), (1, 1, 0, 0, 2)] := by decide
example : decodeTable (encodeTable [(0, 0, 1, 1, 0), (1, 1, 0, 0, 1), (2, 2, 0, 0, 2)]) =
    some [(0, 0, 1, 1, 0), (1, 1, 0, 0, 1), (2, 2, 0, 0, 2)] := by decide

/-- 长度：空表 1 格；单项 2 格；三项 6 格。 -/
example : (encodeTable ([] : List TableEntry)).length = 1 := by decide
example : (encodeTable [(0, 0, 0, 0, 0)]).length = 2 := by decide
example : (encodeTable [(0, 0, 1, 1, 0), (1, 1, 0, 0, 1), (2, 2, 0, 0, 2)]).length = 6 := by
  decide

/-- 编码单射的具体对偶：不同表的编码不同。 -/
example : encodeTable [(0, 0, 0, 0, 0)] ≠ encodeTable [(0, 0, 0, 0, 1)] := by decide

/-! ## 9. 公理账 -/

#print axioms decodeTable_encode
#print axioms encodeTable_injective
#print axioms encodeTable_length
#print axioms encodeTable_filterMap

end TableLayout
end PvsNP
