import PvsNP.SimStepExact

/-!
# L5g · 带布局：配置 ↔ 一条真带子（往返互逆）

交接卡：`CARD_L5g_带布局.md`。本文件只做**静态布局**：把编码层配置 `XCfg`
（`SimStepExact`：`left / head / right / st`，符号都是 `ℕ` 编号，`left`、`right`
为近→远）摊平成一条 `List LSym`，并证明 `decode ∘ encode = some`
与 `encode` 单射。不造机器、不证「机器维护布局」。

## 与卡的差异（必须写清）

1. **文件名**：卡要求新文件 `PvsNP/TapeLayout.lean`，但该路径**已存在**（S2-N81 卡
   的可逆反序布局，已入 git）。红线「不改已存在文件」优先，故本文件用
   `PvsNP/TapeL5g.lean`，模块名 `PvsNP.TapeL5g`（lakefile 的 glob `PvsNP.+` 自动收录）。
2. **符号载荷**：卡写 `data (b : Bool)`。`XCfg` 的格子与读头符号是**任意 `ℕ` 编号**
   （例如 `encSym M.blank` 不一定是 0/1），若载荷只收 `Bool`，`decode_encode` 在
   一般 `XCfg` 上必假。故 `data` 载 `ℕ`：卡上的 `data false / data true` 就是
   `data 0 / data 1` 的特例（下面有具体实例）。
3. **blank 的编码**：本布局**不需要**专用 blank 记号。`XCfg` 的带子只存有限段
   `left / right`，读头格符号单独用 `data head` 显式写出；带外隐含 blank，
   不占布局位置。若要把某格写成 blank，就是 `data <blank 编号>`（`data 0` 记 blank、
   `data 1` 记 1）。`mark*` 四枚记号与任何载荷因此彻底分离，解码无歧义。

## 布局（卡 §1.2）

`[markL] ++ 左带.map data（`XCfg.left` 原序） ++ [markH, data head, markR]
  ++ 右带.map data ++ [markS, st 状态]`

`head` 夹在 `markH … markR` 之间**恒占一格**，这正是「左右带为空仍可唯一解码」的原因：
左端 `markL` 后紧跟 `markH`，右端 `markR` 后紧跟 `markS`。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace TapeL5g

open PvsNP.SimStepExact

set_option autoImplicit false

/-! ## 1. 带子字母表 -/

/-- 单带字母表：四枚结构记号 + 两类载荷。

* `data n`：被模拟机带格上的符号编号（`0/1` 即卡的 `false/true`；blank 也是某个编号）；
* `st n`：状态区（记录 `XCfg.st`），与 `data` 分离保证无歧义；
* `markL / markH / markR / markS`：左端 / 读头 / 右端 / 状态区 四个分隔。 -/
inductive LSym : Type
  | data (n : ℕ)
  | markL
  | markH
  | markR
  | markS
  | st (n : ℕ)
  deriving DecidableEq, Repr

/-! ## 2. 记号互不相等（卡 §1.4「记号不冲突」）

`DecidableEq` 由 `deriving` 给出；下面把「载荷 vs 记号」的具体不等式显式列出，
保证任何解码分支都不会被结构记号伪装。 -/

theorem data_ne_markL (n : ℕ) : (LSym.data n : LSym) ≠ .markL := by
  intro h; cases h

theorem data_ne_markH (n : ℕ) : (LSym.data n : LSym) ≠ .markH := by
  intro h; cases h

theorem data_ne_markR (n : ℕ) : (LSym.data n : LSym) ≠ .markR := by
  intro h; cases h

theorem data_ne_markS (n : ℕ) : (LSym.data n : LSym) ≠ .markS := by
  intro h; cases h

theorem data_ne_st (n m : ℕ) : (LSym.data n : LSym) ≠ .st m := by
  intro h; cases h

theorem st_ne_markL (n : ℕ) : (LSym.st n : LSym) ≠ .markL := by
  intro h; cases h

theorem st_ne_markH (n : ℕ) : (LSym.st n : LSym) ≠ .markH := by
  intro h; cases h

theorem st_ne_markR (n : ℕ) : (LSym.st n : LSym) ≠ .markR := by
  intro h; cases h

theorem st_ne_markS (n : ℕ) : (LSym.st n : LSym) ≠ .markS := by
  intro h; cases h

/-! ## 3. 编码 -/

/-- 配置 → 一条带子。顺序即卡 §1.2：
左端、左带（`XCfg.left` 原序）、读头标记 + 头符号 + 右端、右带、状态区标记 + 状态。 -/
def encode (c : XCfg) : List LSym :=
  .markL :: (c.left.map .data ++ (.markH :: .data c.head :: .markR
    :: (c.right.map .data ++ [.markS, .st c.st])))

@[simp] theorem encode_def (c : XCfg) :
    encode c = .markL :: (c.left.map .data ++ (.markH :: .data c.head :: .markR
      :: (c.right.map .data ++ [.markS, .st c.st]))) := rfl

/-! ## 4. 解码（结构递归，便于归纳证明）

`parseL` 从左往右吃掉左带 `data` 段，撞到 `markH · data · markR` 后交给 `parseR`；
`parseR` 吃右带 `data` 段，要求以 `markS · st` 收尾。任何形状不符返回 `none`。 -/

mutual

/-- 左段扫描：`acc` 累积已读到的左带格（近→远顺序见下）。 -/
def parseL (acc : List ℕ) : List LSym → Option XCfg
  | .data n :: rest => parseL (acc ++ [n]) rest
  | .markH :: .data h :: .markR :: rest => parseR acc h [] rest
  | _ => none

/-- 右段扫描：`acc` 累积右带格，`[markS, st s]` 收尾。 -/
def parseR (L : List ℕ) (h : ℕ) (acc : List ℕ) : List LSym → Option XCfg
  | .data n :: rest => parseR L h (acc ++ [n]) rest
  | [.markS, .st s] => some ⟨L, h, acc, s⟩
  | _ => none

end

/-- 解码：只接受 `markL` 开头；其余形状一律 `none`。 -/
def decode : List LSym → Option XCfg
  | .markL :: rest => parseL [] rest
  | _ => none

/-! ### 4.1 扫描段的规格：`data` 段原样吃回（归纳证明，无 match 改写） -/

theorem parseL_map_data (acc : List ℕ) (L : List ℕ) (rest : List LSym) :
    parseL acc (L.map LSym.data ++ rest) = parseL (acc ++ L) rest := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.cons_append]
    rw [show parseL acc (LSym.data a :: (L.map LSym.data ++ rest))
        = parseL (acc ++ [a]) (L.map LSym.data ++ rest) from rfl]
    rw [ih]
    simp

theorem parseR_map_data (L : List ℕ) (h : ℕ) (acc : List ℕ) (R : List ℕ)
    (rest : List LSym) :
    parseR L h acc (R.map LSym.data ++ rest) = parseR L h (acc ++ R) rest := by
  induction R generalizing acc with
  | nil => simp
  | cons a R ih =>
    simp only [List.map_cons, List.cons_append]
    rw [show parseR L h acc (LSym.data a :: (R.map LSym.data ++ rest))
        = parseR L h (acc ++ [a]) (R.map LSym.data ++ rest) from rfl]
    rw [ih]
    simp

/-! ## 5. 往返互逆（主定理） -/

/-- `decode` 的 `markL` 分支。 -/
theorem decode_cons (rest : List LSym) : decode (.markL :: rest) = parseL [] rest := by
  simp [decode]

/-- 具体展开形式：把布局按顺序摆好，一步解码回原配置。 -/
theorem decode_encode_core (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) :
    decode (.markL :: (L.map LSym.data ++ (.markH :: .data h :: .markR
      :: (R.map LSym.data ++ [.markS, .st s])))) = some ⟨L, h, R, s⟩ := by
  rw [decode_cons, parseL_map_data]
  change parseR L h [] (R.map LSym.data ++ [.markS, .st s]) = some ⟨L, h, R, s⟩
  rw [parseR_map_data]
  rfl

theorem decode_encode (c : XCfg) : decode (encode c) = some c := by
  obtain ⟨L, h, R, s⟩ := c
  exact decode_encode_core L h R s

theorem encode_injective : Function.Injective encode := by
  intro a b hab
  have h := congrArg decode hab
  rw [decode_encode, decode_encode] at h
  exact Option.some.inj h

theorem decode_encode_iff (c c' : XCfg) : decode (encode c) = some c' ↔ c' = c := by
  constructor
  · intro h
    rw [decode_encode] at h
    exact (Option.some.inj h).symm
  · intro h
    rw [h]
    exact decode_encode c

/-! ## 6. 结构性质小引理 -/

/-- 布局长度：左带 + 右带 + 6 枚固定记号
（markL / markH / data head / markR / markS / st）。 -/
theorem encode_length (c : XCfg) :
    (encode c).length = c.left.length + c.right.length + 6 := by
  obtain ⟨L, h, R, s⟩ := c
  simp only [encode, List.length_append, List.length_cons, List.length_nil,
    List.length_map]
  omega

/-- 空带（左右都为 `[]`）时布局恰好 6 个记号。 -/
theorem encode_nil_nil_length (h s : ℕ) :
    (encode ⟨[], h, [], s⟩).length = 6 := by
  rw [encode_length]
  simp

/-- 解码只接受非空输入。 -/
theorem decode_nil : decode [] = none := rfl

/-- 非 `markL` 开头：直接拒绝。 -/
theorem decode_data_head (n : ℕ) (rest : List LSym) :
    decode (.data n :: rest) = none := rfl

/-- 缺状态区的畸形输入被拒绝。 -/
theorem decode_no_state (L : List ℕ) (h : ℕ) :
    decode (.markL :: (L.map .data ++ (.markH :: .data h :: .markR :: .markS :: [])))
      = none := by
  rw [decode_cons, parseL_map_data]
  rfl

/-- 缺读头格的畸形输入被拒绝。 -/
theorem decode_no_head (L : List ℕ) (s : ℕ) :
    decode (.markL :: (L.map .data ++ (.markH :: .markR :: .markS :: .st s :: [])))
      = none := by
  rw [decode_cons, parseL_map_data]
  rfl

/-- 状态区非 `st` 收尾：拒绝。 -/
theorem decode_bad_state (L : List ℕ) (h : ℕ) (n : ℕ) :
    decode (.markL :: (L.map .data ++ (.markH :: .data h :: .markR :: .markS :: .data n :: [])))
      = none := by
  rw [decode_cons, parseL_map_data]
  rfl

/-- 单射的 iff 形式（与 §5 配套）。 -/
theorem encode_eq_iff (a b : XCfg) : encode a = encode b ↔ a = b := by
  constructor
  · intro h; exact encode_injective h
  · intro h; rw [h]

/-- 编码的像上 `decode` 必然成功（`isSome` 版）。 -/
theorem decode_encode_isSome (c : XCfg) : (decode (encode c)).isSome := by
  rw [decode_encode]
  rfl

/-- 只有 `markL` 没有别的东西：拒绝。 -/
theorem decode_markL_nil : decode [.markL] = none := rfl

/-- `markL markH` 就断掉（缺头符号与 `markR`）：拒绝。 -/
theorem decode_markL_markH : decode [.markL, .markH] = none := rfl

/-! ## 7. 边界：左右带为空的两极端（卡 §1.4） -/

/-- 极端一：左带为空。 -/
theorem decode_encode_left_nil (h : ℕ) (R : List ℕ) (s : ℕ) :
    decode (encode ⟨[], h, R, s⟩) = some ⟨[], h, R, s⟩ :=
  decode_encode _

/-- 极端二：右带为空。 -/
theorem decode_encode_right_nil (L : List ℕ) (h : ℕ) (s : ℕ) :
    decode (encode ⟨L, h, [], s⟩) = some ⟨L, h, [], s⟩ :=
  decode_encode _

/-- 极端三：左右都空（单读头格）。 -/
theorem decode_encode_both_nil (h : ℕ) (s : ℕ) :
    decode (encode ⟨[], h, [], s⟩) = some ⟨[], h, [], s⟩ :=
  decode_encode _

/-! ## 8. 具体实例小测（`decide` / `rfl`，不用 `native_decide`）

`data 0` 记 blank、`data 1` 记 1（即卡上的 `data false / data true`）。 -/

/-- 空带布局的逐记号形状（`rfl`，定义层展开）。 -/
example : encode ⟨[], 0, [], 2⟩ =
    [.markL, .markH, .data 0, .markR, .markS, .st 2] := rfl

/-- 左空右 `[1]`：读头格之后紧跟右带一格。 -/
example : encode ⟨[], 0, [1], 2⟩ =
    [.markL, .markH, .data 0, .markR, .data 1, .markS, .st 2] := rfl

/-- 左 `[1]` 右空：左带在 `markH` 之前。 -/
example : encode ⟨[1], 0, [], 2⟩ =
    [.markL, .data 1, .markH, .data 0, .markR, .markS, .st 2] := rfl

/-- 空带往返（`decide`）。 -/
example : decode (encode ⟨[], 0, [], 7⟩) = some ⟨[], 0, [], 7⟩ := by decide

/-- 单格往返（左空，`decide`）。 -/
example : decode (encode ⟨[], 1, [], 0⟩) = some ⟨[], 1, [], 0⟩ := by decide

/-- 单格往返（右空，`decide`）。 -/
example : decode (encode ⟨[0, 1], 1, [], 3⟩) = some ⟨[0, 1], 1, [], 3⟩ := by decide

/-- 两边都有格子的往返（`decide`）。 -/
example : decode (encode ⟨[1, 0], 1, [0], 2⟩) = some ⟨[1, 0], 1, [0], 2⟩ := by decide

/-- 畸形输入被拒（`decide`）。 -/
example : decode [.markL, .markH, .data 0, .markR] = none := by decide

/-- 记号载荷分离（`decide`）。 -/
example : (LSym.data 0 : LSym) ≠ .markL := by decide

end TapeL5g
end PvsNP
