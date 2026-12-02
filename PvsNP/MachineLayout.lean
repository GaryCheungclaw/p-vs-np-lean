import PvsNP.TapeL5g
import PvsNP.TableLayout

/-!
# L5p · 整机带布局：表区 + 配置区放在同一条带子上

交接卡：`CARD_L5p_整机布局.md`。

L5n（`TableLayout`）给了**表**的带布局（`TSym` / `encodeTable`），L5g（`TapeL5g`）
给了**配置**的带布局（`LSym` / `encode`）。这一层把两者焊到**同一条带子**上，
并保证两边的记号永远不可能串味。

## 1. 统一字母表 `USym`

```
t (s : TSym)   -- 表区的记号（原样包一层）
c (s : TapeL5g.LSym)   -- 配置区的记号（原样包一层）
edge           -- 区段分隔
```

`t` / `c` / `edge` 是三个**构造子**，`DecidableEq` 由 `deriving` 给出，且互不
相等（§2 逐条列出）。因此「一个记号属于表区还是配置区」在类型层面就定了，
解码器不需要猜。

## 2. 布局顺序（写死在这里，实现与证明都按它来）

```
edge · (encodeTable T).map t · edge · (encode c).map c
```

也就是

```
edge | t e₁  t sep  …  t eₙ  t endT | edge | c markL … c (st s)
```

三个要点：

1. **表区自带终止符**：`encodeTable` 永远以唯一的 `endT` 收尾（L5n §2），
   所以第一个 `t endT` 就是表区的右端，不需要长度前缀。
2. **配置区吃到底**：`encode`（L5g）天然以 `st` 收尾，放在带子最右端；
   解码时「剩下的全是 `c`」就是配置区，`stripC` 遇非 `c` 整段拒绝。
3. **两个 `edge`**：开头锚定表区，中间作界桩；表区/配置区都吐不出 `edge`，
   所以界桩唯一。

## 3. 内容

| 定义 / 定理 | 内容 |
|---|---|
| `USym` | 统一记号 `t` / `c` / `edge` |
| `encodeUniv` | `(T, c)` → 整条带子（顺序见 §2） |
| `takeT` | 从 `USym` 串头部抠出表区记号（到第一个 `t endT` 为止，其后原样返回） |
| `stripC` | 抠出配置区记号（要求这段**全是** `c`） |
| `decodeTail` / `decodePair` / `decodeUniv` | 三段式解码 |
| `decodeUniv_encodeUniv` | `decodeUniv (encodeUniv T c) = some (T, c)` |
| `encodeUniv_injective` / `encodeUniv_inj_pair` | 整机编码单射 |
| `encodeUniv_length_append` | `= (encodeTable T).length + (encode c).length + 2` |
| `encodeUniv_length` / `encodeUniv_length_nil` | 非空表 / 空表的闭式长度 |
| §2 | `t s ≠ c l`、`≠ edge`、`c l ≠ edge` 等记号分离 |
| §10 | 空表 + 空带配置、缺界桩、配置区混入 `t`、尾随 `edge` 全部 `decide` |

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace MachineLayout

open PvsNP.TableLookup
open PvsNP.SimStepExact
open PvsNP.TableLayout

set_option autoImplicit false
set_option maxHeartbeats 400000

/-! ## 1. 统一记号 -/

/-- 整机带子上的记号：表区 / 配置区 / 区段分隔，三者构造子不同。 -/
inductive USym : Type
  | t (s : TSym)
  | c (s : TapeL5g.LSym)
  | edge
  deriving DecidableEq, Repr

/-! ## 2. 记号分离（`DecidableEq` 之外的显式小引理）

`deriving DecidableEq` 足够让 `decide` 干活，但显式的不等式让「解码分支不可能
被伪装的记号骗到」这件事在证明里直接可用。 -/

theorem t_ne_c (s : TSym) (l : TapeL5g.LSym) : (USym.t s : USym) ≠ .c l := by
  intro h; cases h

theorem t_ne_edge (s : TSym) : (USym.t s : USym) ≠ .edge := by
  intro h; cases h

theorem c_ne_t (l : TapeL5g.LSym) (s : TSym) : (USym.c l : USym) ≠ .t s := by
  intro h; cases h

theorem c_ne_edge (l : TapeL5g.LSym) : (USym.c l : USym) ≠ .edge := by
  intro h; cases h

theorem edge_ne_t (s : TSym) : (USym.edge : USym) ≠ .t s := by
  intro h; cases h

theorem edge_ne_c (l : TapeL5g.LSym) : (USym.edge : USym) ≠ .c l := by
  intro h; cases h

/-- 表区里不会出现表尾以外的 `endT`（`takeT` 正确性要用）。 -/
theorem entTS_ne_endT (x : TableEntry) : entTS x ≠ TSym.endT := by
  intro h; cases h

theorem sep_ne_endT : (TSym.sep : TSym) ≠ TSym.endT := by
  intro h; cases h

/-! ## 3. 编码 -/

/-- 整机编码：`edge · 表区 · edge · 配置区`（§2 的顺序）。 -/
def encodeUniv (T : List TableEntry) (c : XCfg) : List USym :=
  .edge :: ((encodeTable T).map .t ++ (.edge :: (TapeL5g.encode c).map .c))

@[simp] theorem encodeUniv_def (T : List TableEntry) (c : XCfg) :
    encodeUniv T c
      = .edge :: ((encodeTable T).map .t ++ (.edge :: (TapeL5g.encode c).map .c)) := rfl

/-! ## 4. 抠表区与配置区 -/

/-- 从 `USym` 串头部抠出表区记号（含终止符 `endT`），剩下的原样返回。

* `t endT :: rest` → 到此为止，交回 `[endT]` 与 `rest`；
* `t e …` / `t sep` → 吃掉一格，继续抠余下；
* 碰到 `c _` / `edge`（表区里不该有）或空串 → `none`。 -/
def takeT : List USym → Option (List TSym × List USym)
  | [] => none
  | USym.t TSym.endT :: rest => some ([TSym.endT], rest)
  | USym.t (TSym.e q a q' a' d) :: rest =>
      (takeT rest).map (fun p => (TSym.e q a q' a' d :: p.1, p.2))
  | USym.t TSym.sep :: rest =>
      (takeT rest).map (fun p => (TSym.sep :: p.1, p.2))
  | USym.c _ :: _ => none
  | USym.edge :: _ => none

/-- 抠配置区：要求这段**全是** `c`，否则 `none`（配置区必须吃到底）。 -/
def stripC : List USym → Option (List TapeL5g.LSym)
  | [] => some []
  | USym.c s :: rest => (stripC rest).map (fun l => s :: l)
  | _ => none

@[simp] theorem takeT_nil : takeT ([] : List USym) = none := rfl

@[simp] theorem takeT_endT (rest : List USym) :
    takeT (USym.t TSym.endT :: rest) = some ([TSym.endT], rest) := rfl

@[simp] theorem takeT_e (q a q' a' d : ℕ) (rest : List USym) :
    takeT (USym.t (TSym.e q a q' a' d) :: rest)
      = (takeT rest).map (fun p => (TSym.e q a q' a' d :: p.1, p.2)) := rfl

@[simp] theorem takeT_sep (rest : List USym) :
    takeT (USym.t TSym.sep :: rest)
      = (takeT rest).map (fun p => (TSym.sep :: p.1, p.2)) := rfl

@[simp] theorem takeT_c (l : TapeL5g.LSym) (rest : List USym) :
    takeT (USym.c l :: rest) = none := rfl

@[simp] theorem takeT_edge (rest : List USym) :
    takeT (USym.edge :: rest) = none := rfl

@[simp] theorem stripC_nil : stripC ([] : List USym) = some [] := rfl

@[simp] theorem stripC_c (s : TapeL5g.LSym) (rest : List USym) :
    stripC (USym.c s :: rest) = (stripC rest).map (fun l => s :: l) := rfl

@[simp] theorem stripC_t (s : TSym) (rest : List USym) :
    stripC (USym.t s :: rest) = none := rfl

@[simp] theorem stripC_edge (rest : List USym) :
    stripC (USym.edge :: rest) = none := rfl

/-! ## 5. 抠出来的东西要原样对得上 -/

/-- 表区编码包上 `t` 之后，`takeT` 恰好把表区记号原样交回，剩下的不动。 -/
theorem takeT_map_encodeTable (T : List TableEntry) (rest : List USym) :
    takeT ((encodeTable T).map USym.t ++ rest) = some (encodeTable T, rest) := by
  induction T with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [encodeTable_single, entTS]
    | cons y rest' => simp [encodeTable_cons_cons, entTS, ih]

/-- 配置区编码包上 `c` 之后，`stripC` 恰好原样交回。 -/
theorem stripC_map_c (l : List TapeL5g.LSym) : stripC (l.map USym.c) = some l := by
  induction l with
  | nil => rfl
  | cons s rest ih => simp [ih]

/-- 配置区后面再拖一个 `edge`，`stripC` 整段拒绝（配置区必须吃到底）。 -/
theorem stripC_map_c_append_edge (l : List TapeL5g.LSym) (rest : List USym) :
    stripC (l.map USym.c ++ USym.edge :: rest) = none := by
  induction l with
  | nil => simp
  | cons a rest' ih => simp [ih]

/-! ## 6. 解码（三段式，便于逐段证明）

`decodeUniv` 拆成三层：

* `decodeUniv`：只认开头的 `edge`，把余下交给 `takeT`；
* `decodePair`：要求表区之后紧跟 `edge`（界桩）；
* `decodeTail`：表区解成 `T`、配置区解成 `c`，拼成 `some (T, c)`。 -/

/-- 配置区 + 拼接：表已经解出来了，剩下解配置区。 -/
def decodeTail (T : List TableEntry) (rest2 : List USym) :
    Option (List TableEntry × XCfg) :=
  (stripC rest2).bind (fun ls => (TapeL5g.decode ls).map (fun cfg => (T, cfg)))

/-- 表区之后必须紧跟界桩 `edge`。 -/
def decodePair (ts : List TSym) : List USym → Option (List TableEntry × XCfg)
  | USym.edge :: rest2 =>
      match decodeTable ts with
      | some T => decodeTail T rest2
      | none => none
  | _ => none

/-- 整机解码：`edge · 表区 · edge · 配置区`，三段全对上才返回 `some (T, c)`。 -/
def decodeUniv : List USym → Option (List TableEntry × XCfg)
  | USym.edge :: rest => (takeT rest).bind (fun p => decodePair p.1 p.2)
  | _ => none

@[simp] theorem decodeUniv_nil : decodeUniv ([] : List USym) = none := rfl

@[simp] theorem decodeUniv_c (s : TapeL5g.LSym) (rest : List USym) :
    decodeUniv (USym.c s :: rest) = none := rfl

@[simp] theorem decodeUniv_t (s : TSym) (rest : List USym) :
    decodeUniv (USym.t s :: rest) = none := rfl

theorem decodeUniv_cons (rest : List USym) :
    decodeUniv (USym.edge :: rest) = (takeT rest).bind (fun p => decodePair p.1 p.2) := rfl

@[simp] theorem decodePair_edge (ts : List TSym) (rest2 : List USym) :
    decodePair ts (USym.edge :: rest2) = (match decodeTable ts with
      | some T => decodeTail T rest2
      | none => none) := rfl

theorem decodePair_t (ts : List TSym) (s : TSym) (rest : List USym) :
    decodePair ts (USym.t s :: rest) = none := rfl

theorem decodePair_c (ts : List TSym) (s : TapeL5g.LSym) (rest : List USym) :
    decodePair ts (USym.c s :: rest) = none := rfl

theorem decodePair_nil (ts : List TSym) : decodePair ts [] = none := rfl

/-- `decodeTail` 在表已解出时的展开。 -/
theorem decodeTail_of (T : List TableEntry) (rest2 : List USym) :
    decodeTail T rest2
      = (stripC rest2).bind (fun ls => (TapeL5g.decode ls).map (fun cfg => (T, cfg))) := rfl

/-! ## 7. 往返互逆 -/

/-- **主定理**：编码 → 解码回到原 `(T, c)`。 -/
theorem decodeUniv_encodeUniv (T : List TableEntry) (c : XCfg) :
    decodeUniv (encodeUniv T c) = some (T, c) := by
  unfold encodeUniv
  rw [decodeUniv_cons, takeT_map_encodeTable]
  show ((some (encodeTable T, USym.edge :: (TapeL5g.encode c).map USym.c)).bind
      (fun p => decodePair p.1 p.2)) = some (T, c)
  show decodePair (encodeTable T) (USym.edge :: (TapeL5g.encode c).map USym.c) = some (T, c)
  rw [decodePair_edge]
  show (match decodeTable (encodeTable T) with
      | some T => decodeTail T ((TapeL5g.encode c).map USym.c)
      | none => none) = some (T, c)
  rw [decodeTable_encode]
  show decodeTail T ((TapeL5g.encode c).map USym.c) = some (T, c)
  rw [decodeTail_of]
  rw [stripC_map_c]
  show ((some (TapeL5g.encode c)).bind
      (fun ls => (TapeL5g.decode ls).map (fun cfg => (T, cfg)))) = some (T, c)
  show ((TapeL5g.decode (TapeL5g.encode c)).map (fun cfg => (T, cfg))) = some (T, c)
  rw [TapeL5g.decode_encode]
  rfl

/-- 表区之后缺界桩（直接是配置区）：拒绝。 -/
theorem decodeUniv_no_edge (T : List TableEntry) (c : XCfg) :
    decodeUniv (USym.edge :: ((encodeTable T).map USym.t ++ (TapeL5g.encode c).map USym.c))
      = none := by
  rw [decodeUniv_cons, takeT_map_encodeTable]
  show ((some (encodeTable T, (TapeL5g.encode c).map USym.c)).bind
      (fun p => decodePair p.1 p.2)) = none
  show decodePair (encodeTable T) ((TapeL5g.encode c).map USym.c) = none
  cases hl : TapeL5g.encode c with
  | nil => rfl
  | cons s rest => rfl

/-! ## 8. 单射 -/

/-- 整机编码单射（成对形式，最常用）。 -/
theorem encodeUniv_inj_pair {T T' : List TableEntry} {c c' : XCfg}
    (h : encodeUniv T c = encodeUniv T' c') : T = T' ∧ c = c' := by
  have h2 := congrArg decodeUniv h
  rw [decodeUniv_encodeUniv, decodeUniv_encodeUniv] at h2
  exact Prod.ext_iff.mp (Option.some.inj h2)

/-- 整机编码单射（`Function.Injective` 形式）。 -/
theorem encodeUniv_injective :
    Function.Injective (fun p : List TableEntry × XCfg => encodeUniv p.1 p.2) := by
  intro a b h
  obtain ⟨T, c⟩ := a
  obtain ⟨T', c'⟩ := b
  obtain ⟨h1, h2⟩ := encodeUniv_inj_pair h
  exact Prod.ext_iff.mpr ⟨h1, h2⟩

/-! ## 9. 长度 -/

/-- 长度分解：表区长度 + 配置区长度 + 两枚 `edge`。 -/
theorem encodeUniv_length_append (T : List TableEntry) (c : XCfg) :
    (encodeUniv T c).length = (encodeTable T).length + (TapeL5g.encode c).length + 2 := by
  unfold encodeUniv
  simp only [List.length_cons, List.length_append, List.length_map]
  omega

/-- **非空表**闭式。

拆开算：表区 `2|T|`（`|T|` 个 `e` + `|T|-1` 个 `sep` + 1 个 `endT`），
配置区 `|left| + |right| + 6`，加两枚 `edge`，合计
`2|T| + |left| + |right| + 8`。 -/
theorem encodeUniv_length (T : List TableEntry) (hT : T ≠ []) (c : XCfg) :
    (encodeUniv T c).length = 2 * T.length + c.left.length + c.right.length + 8 := by
  rw [encodeUniv_length_append, encodeTable_length T hT, TapeL5g.encode_length]
  omega

/-- **空表**闭式：`[endT]` 一格 + 配置区 + 两枚 `edge` = `|left| + |right| + 9`。 -/
theorem encodeUniv_length_nil (c : XCfg) :
    (encodeUniv [] c).length = c.left.length + c.right.length + 9 := by
  rw [encodeUniv_length_append, encodeTable_length_nil, TapeL5g.encode_length]
  omega

/-- 空表 + 空带：布局恰好 9 格。实际形状（`c = ⟨[], h, [], s⟩`）：

```
edge, t endT, edge, c markL, c markH, c (data h), c markR, c markS, c (st s)
``` -/
theorem encodeUniv_nil_nil_length (h s : ℕ) :
    (encodeUniv ([] : List TableEntry) ⟨[], h, [], s⟩).length = 9 := by
  rw [encodeUniv_length_nil]
  simp

/-! ## 10. 极端小测

两个层次：

* `Nat` / `List USym` 上的闭式等式、不等式 → `decide`（`DecidableEq` 齐备）；
* 结果类型含 `TableEntry`（`Ent5` 的缩写）时，实例搜索不会穿过这层缩写，
  `decide` 找不到 `DecidableEq`；改用 `rfl`——两侧都是闭项，内核必须完整归约
  才判等，比对 `decide` 的执行检查只强不弱。文件里两处都用，各自注明。 -/

/-- 空表 + 空带配置：往返（`rfl`：内核把两侧都归约成同一闭项）。 -/
theorem decodeUniv_encodeUniv_nil_nil :
    decodeUniv (encodeUniv [] ⟨[], 0, [], 0⟩) = some ([], ⟨[], 0, [], 0⟩) := by
  rfl

/-- 空表 + 空带配置：长度 9。 -/
theorem encodeUniv_nil_nil_length_decide :
    (encodeUniv ([] : List TableEntry) ⟨[], 0, [], 0⟩).length = 9 := by
  decide

/-- 单项表 + 单格带：往返（载荷全 0 的退化表项）。 -/
theorem decodeUniv_encodeUniv_single :
    decodeUniv (encodeUniv [(0, 0, 0, 0, 0)] ⟨[0], 1, [0], 2⟩)
      = some ([(0, 0, 0, 0, 0)], ⟨[0], 1, [0], 2⟩) := by
  rfl

/-- 缺右界桩：`edge · t endT · c markL` 直接被拒。 -/
theorem decodeUniv_missing_edge :
    decodeUniv [USym.edge, USym.t TSym.endT, USym.c TapeL5g.LSym.markL] = none := by
  rfl

/-- 配置区里混进一个 `t`：整段被拒（记号不串味）。 -/
theorem decodeUniv_t_in_cfg :
    decodeUniv [USym.edge, USym.t TSym.endT, USym.edge, USym.t TSym.endT] = none := by
  rfl

/-- 配置区尾随一个 `edge`：被拒（配置区必须吃到底）。 -/
theorem decodeUniv_trailing_edge :
    decodeUniv [USym.edge, USym.t TSym.endT, USym.edge, USym.edge] = none := by
  rfl

/-- 表区里 `sep` 后缺项（`t sep, t endT`）：被拒。 -/
theorem decodeUniv_sep_no_item :
    decodeUniv [USym.edge, USym.t TSym.sep, USym.t TSym.endT, USym.edge] = none := by
  rfl

/-- 配置区整段缺失（表区解出后 `edge` 也没了）：被拒。 -/
theorem decodeUniv_cfg_missing :
    decodeUniv [USym.edge, USym.t TSym.endT] = none := by
  rfl

/-- 两张不同的表在同一配置下编码不同（单射的具体小实例）。 -/
theorem encodeUniv_distinct_tables :
    encodeUniv [] ⟨[], 0, [], 0⟩ ≠ encodeUniv [(0, 0, 0, 0, 0)] ⟨[], 0, [], 0⟩ := by
  decide

end MachineLayout
end PvsNP
