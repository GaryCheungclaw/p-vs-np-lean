import PvsNP.StateBlock

/-!
# L6l · 布局 v3：`hd` / 数据格的载荷摊成 `k` 位块

交接卡：`CARD_L6l_布局v3.md`。依赖 `PvsNP.StateBlock`（`stateBlock` / `stateBlock_length` /
`stateBlock_eq_map_code`）与 `PvsNP.TapeL5g`（`LSym`）/ `PvsNP.SimStepExact`（`XCfg`）。

## 为什么选「扁平设计」而不是 `blk (List LSym)`

卡给了两条路：(A) `blk (List LSym)` 把整块塞进**一个**符号；(B) 扁平设计把块
**摊成 `k` 个单格符号**。选 **(B)**，理由是 L6i 实测结论：机器的 δ 一次只看一格，
`V2Sym.hd (n : ℕ)` 那种「一格载一个裸数」的载荷**读不到也写不进**。若做成
`blk (List LSym)`，同样的病换了件衣服：一格仍载一个列表，逐格机器依旧无法处理。
只有摊平（每格一个位）才能让「块比对 / 块拷贝」这类机器真正逐格跑起来。

## 布局（扁平，左带反序）

```
start · cell*  (左带，远→近)  · hd · cell (头) · cell* (右带，近→远) · endCfg · cell (状态) · endSt
cell k n = [b b₀, b b₁, …, b b_{k-1}, sep]      （bᵢ = n / 2^i % 2，低位在前，`k` 位 + 1 个定界符）
```

- 每格恰好 `k+1` 枚符号（`k` 位 + `sep`），**与载荷无关** ⇒ 换头时块等宽、不搬带子；
- `sep` 让「恰好 `k` 位」可判定，解码无歧义；`k = 0` 时块为 `[sep]`（空载荷只能为 0）。

## 判据

零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

namespace PvsNP
namespace TapeV3

open PvsNP.SimStepExact
open PvsNP.TapeL5g
open PvsNP.StateBlock (stateBlock stateBlock_length stateBlock_eq_map_code)

set_option autoImplicit false

/-! ## 1. 带子字母表（一格一个符号，位是位，界是界） -/

/-- 单格字母表（v3）：

* `b x` ：一个**位**格（`x` 取 0/1；块 = `k` 个 `b` + 一个 `sep`）；
* `sep` ：块结束定界符（每格恰一个，宽度固定 ⇒ 换头是等宽互换）；
* `hd`  ：**读头所在格**的块**之前**的位置标记（无载荷，位置即标记）；
* `start` / `endCfg` / `endSt`：左端桩 / 配置区结束 / 状态区结束。 -/
inductive V3Sym : Type
  | b (x : ℕ)
  | sep
  | hd
  | start
  | endCfg
  | endSt
  deriving DecidableEq, Repr

theorem b_ne_sep (x : ℕ) : (V3Sym.b x : V3Sym) ≠ .sep := by intro h; cases h
theorem b_ne_hd (x : ℕ) : (V3Sym.b x : V3Sym) ≠ .hd := by intro h; cases h
theorem sep_ne_hd : (V3Sym.sep : V3Sym) ≠ .hd := by intro h; cases h

/-! ## 2. 位块：`bits` / `blk`（与 `stateBlock` 逐位同形） -/

/-- `n` 的 `k` 位二进制（低位在前），与 `Code.code` 的位序完全一致。 -/
def bits (k n : ℕ) : List ℕ := (List.range k).map (fun i => n / 2 ^ i % 2)

theorem bits_length (k n : ℕ) : (bits k n).length = k := by
  simp [bits]

theorem bits_eq_map_symVal (k n : ℕ) : bits k n = (Code.code k n).map Code.symVal := by
  simp [bits, Code.code, Code.symVal]

/-- 把 `LSym` 的状态位换壳成 v3 的位符号（只为对齐 `stateBlock`）。 -/
def liftB : LSym → V3Sym
  | LSym.st x => .b x
  | _ => .b 0

/-- **`k` 位块**：`k` 个位符号，低位在前。 -/
def blk (k n : ℕ) : List V3Sym := (bits k n).map V3Sym.b

theorem blk_eq_range (k n : ℕ) :
    blk k n = (List.range k).map (fun i => V3Sym.b (n / 2 ^ i % 2)) := by
  simp [blk, bits]

/-- **与 `stateBlock` 逐位同形**：`blk` 就是 `stateBlock` 换壳，故长度直接由
`stateBlock_length` 给出。 -/
theorem blk_eq_stateBlock (k n : ℕ) : blk k n = (stateBlock k n).map liftB := by
  rw [blk_eq_range, stateBlock, List.map_map]
  exact List.map_congr_left (fun i _ => rfl)

/-- **块长恒为 `k`**（用 `stateBlock_length`）。 -/
theorem blk_length (k n : ℕ) : (blk k n).length = k := by
  rw [blk_eq_stateBlock, List.length_map, stateBlock_length]

/-! ## 2b. 位串求值（复用 `Code.codeVal` 的折叠形状） -/

/-- 位串的值：`[b₀,…,b_{k-1}] ↦ Σ bᵢ·2^i`。 -/
def bitsVal (bs : List ℕ) : ℕ := Code.codeVal (bs.map LSym.data)

theorem codeVal_map_symVal_data (l : List LSym) :
    Code.codeVal (l.map (fun s => LSym.data (Code.symVal s))) = Code.codeVal l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, Code.codeVal, ih]
      rfl

theorem bitsVal_bits (k n : ℕ) (hn : n < 2 ^ k) : bitsVal (bits k n) = n := by
  simp only [bitsVal, bits_eq_map_symVal, List.map_map, Function.comp_def]
  rw [codeVal_map_symVal_data, Code.codeVal_code k n hn]

/-! ## 3. 格与格串 -/

/-- 一格：`k` 位 + 一个 `sep`，长度恒 `k+1`。 -/
def cell (k n : ℕ) : List V3Sym := blk k n ++ [.sep]

theorem cell_eq (k n : ℕ) : cell k n = (bits k n).map V3Sym.b ++ [V3Sym.sep] := rfl

theorem cell_length (k n : ℕ) : (cell k n).length = k + 1 := by
  simp [cell, blk_length]

theorem cell_cons_append (k n : ℕ) (t : List V3Sym) :
    cell k n ++ t = (bits k n).map V3Sym.b ++ (V3Sym.sep :: t) := by
  simp [cell, blk, List.append_assoc]

/-- 格串（格依次拼接）。 -/
def cells (k : ℕ) (vs : List ℕ) : List V3Sym := vs.flatMap (cell k)

theorem cells_nil (k : ℕ) : cells k ([] : List ℕ) = [] := rfl

theorem cells_cons (k : ℕ) (v : ℕ) (vs : List ℕ) :
    cells k (v :: vs) = cell k v ++ cells k vs := rfl

theorem cells_length (k : ℕ) : ∀ vs : List ℕ, (cells k vs).length = vs.length * (k + 1)
  | [] => by simp [cells]
  | v :: vs => by
      rw [cells_cons, List.length_append, cell_length, cells_length k vs, List.length_cons,
        Nat.succ_mul]
      omega

theorem cells_append (k : ℕ) (vs ws : List ℕ) :
    cells k (vs ++ ws) = cells k vs ++ cells k ws := by
  simp [cells, List.flatMap_append]

theorem cells_singleton (k : ℕ) (n : ℕ) : cells k [n] = cell k n := by
  simp [cells]

/-! ## 4. 编码 -/

/-- 配置 → 带子：左带**反序**（远→近），头格带 `hd` 标记，状态区是末格。 -/
def encodeV3 (k : ℕ) (c : XCfg) : List V3Sym :=
  .start :: (cells k c.left.reverse ++
    (.hd :: (cell k c.head ++
      (cells k c.right ++ (.endCfg :: (cell k c.st ++ [.endSt]))))))

@[simp] theorem encodeV3_def (k : ℕ) (c : XCfg) :
    encodeV3 k c = .start :: (cells k c.left.reverse ++
      (.hd :: (cell k c.head ++
        (cells k c.right ++ (.endCfg :: (cell k c.st ++ [.endSt])))))) := rfl

/-- 展开版（结构字面量直接摄平，避免投影残留）。 -/
theorem encodeV3_mk (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) :
    encodeV3 k ⟨L, h, R, s⟩ = .start :: (cells k L.reverse ++
      (.hd :: (cell k h ++ (cells k R ++ (.endCfg :: (cell k s ++ [.endSt])))))) := rfl

/-- **长度公式**：4 枚固定桩 + 每格 `k+1`，格数 = `|left| + |right| + 2`。 -/
theorem encodeV3_length (k : ℕ) (c : XCfg) :
    (encodeV3 k c).length = 4 + (c.left.length + c.right.length + 2) * (k + 1) := by
  obtain ⟨L, h, R, s⟩ := c
  simp only [encodeV3, List.length_cons, List.length_append, cell_length,
    cells_length, List.length_reverse, List.length_nil]
  ring

theorem encodeV3_nil_nil_length (k h s : ℕ) :
    (encodeV3 k ⟨[], h, [], s⟩).length = 4 + 2 * (k + 1) := by
  rw [encodeV3_length]; simp

/-! ## 5. 解码（结构递归，逐格吃；块长由 `sep` + 计数钉死） -/

/-- 读**一格**：攒位，见 `sep` 时要求恰好 `k` 位。`cur` 位正序。 -/
def readBits (k : ℕ) (cur : List ℕ) : List V3Sym → Option (ℕ × List V3Sym)
  | [] => none
  | .b x :: rest => readBits k (cur ++ [x]) rest
  | .sep :: rest => if cur.length = k then some (bitsVal cur, rest) else none
  | _ => none

/-- 读**若干格**：直到遇到非格符号（`hd` / `endCfg` / `endSt`）为止。 -/
def readCells (k : ℕ) (cur : List ℕ) (acc : List ℕ) : List V3Sym → Option (List ℕ × List V3Sym)
  | [] => none
  | .b x :: rest => readCells k (cur ++ [x]) acc rest
  | .sep :: rest =>
      if cur.length = k then readCells k [] (acc ++ [bitsVal cur]) rest else none
  | l => if cur.isEmpty then some (acc, l) else none

/-- 解码：只认 `start` 开头；依次吃「左带格串 / `hd` / 头格 / 右带格串 / `endCfg` / 状态格 / `endSt`」。 -/
def decodeV3 (k : ℕ) : List V3Sym → Option XCfg
  | .start :: rest =>
      (readCells k [] [] rest).bind fun p =>
        match p.2 with
        | .hd :: r1 =>
            (readBits k [] r1).bind fun q =>
              (readCells k [] [] q.2).bind fun p2 =>
                match p2.2 with
                | .endCfg :: r3 =>
                    (readBits k [] r3).bind fun q2 =>
                      match q2.2 with
                      | [.endSt] => some ⟨p.1.reverse, q.1, p2.1, q2.1⟩
                      | _ => none
                | _ => none
        | _ => none
  | _ => none

/-! ## 6. 扫描规格（读格串吃回原值） -/

theorem readBits_bits (k : ℕ) (cur bs : List ℕ) (rest : List V3Sym)
    (h : (cur ++ bs).length = k) :
    readBits k cur (bs.map V3Sym.b ++ (V3Sym.sep :: rest))
      = some (bitsVal (cur ++ bs), rest) := by
  induction bs generalizing cur with
  | nil =>
      simp only [List.map_nil, List.nil_append, List.append_nil] at h ⊢
      simp only [readBits]
      simp [h]
  | cons x bs ih =>
      simp only [List.map_cons, List.cons_append]
      simp only [readBits]
      have h' : ((cur ++ [x]) ++ bs).length = k := by
        rw [List.append_assoc, List.singleton_append]; exact h
      rw [ih (cur ++ [x]) h']
      simp only [List.append_assoc, List.singleton_append]

theorem readCells_cell (k : ℕ) (cur acc bs : List ℕ) (rest : List V3Sym)
    (h : (cur ++ bs).length = k) :
    readCells k cur acc (bs.map V3Sym.b ++ (V3Sym.sep :: rest))
      = readCells k [] (acc ++ [bitsVal (cur ++ bs)]) rest := by
  induction bs generalizing cur with
  | nil =>
      simp only [List.map_nil, List.nil_append, List.append_nil] at h ⊢
      simp only [readCells]
      simp [h]
  | cons x bs ih =>
      simp only [List.map_cons, List.cons_append]
      simp only [readCells]
      have h' : ((cur ++ [x]) ++ bs).length = k := by
        rw [List.append_assoc, List.singleton_append]; exact h
      rw [ih (cur ++ [x]) h']
      simp only [List.append_assoc, List.singleton_append]

/-- 吃一串格：值按顺序堆进 `acc`（不反序；左带的反序由解码端 `.reverse` 负责）。 -/
theorem readCells_cells (k : ℕ) (vs : List ℕ) (hb : ∀ v ∈ vs, v < 2 ^ k)
    (acc : List ℕ) (rest : List V3Sym) :
    readCells k [] acc (cells k vs ++ rest) = readCells k [] (acc ++ vs) rest := by
  induction vs generalizing acc with
  | nil => simp [cells]
  | cons v vs ih =>
      rw [cells_cons, List.append_assoc, cell_cons_append]
      rw [readCells_cell k [] acc (bits k v) (cells k vs ++ rest) (by simp [bits_length])]
      rw [show ([] : List ℕ) ++ bits k v = bits k v from List.nil_append _,
        bitsVal_bits k v (hb v (by simp))]
      rw [ih (fun w hw => hb w (by simp [hw])) (acc ++ [v])]
      simp only [List.append_assoc, List.singleton_append]

/-! ## 7. 往返互逆 -/

theorem decodeV3_encodeV3_core (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (hL : ∀ v ∈ L, v < 2 ^ k) (hh : h < 2 ^ k) (hR : ∀ v ∈ R, v < 2 ^ k) (hs : s < 2 ^ k) :
    decodeV3 k (encodeV3 k ⟨L, h, R, s⟩) = some ⟨L, h, R, s⟩ := by
  have d1 : readCells k [] [] (cells k L.reverse ++
      (V3Sym.hd :: (cell k h ++ (cells k R ++
        (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt]))))))
      = some (L.reverse, (V3Sym.hd :: (cell k h ++ (cells k R ++
        (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt])))))) := by
    rw [readCells_cells k L.reverse (fun v hv => hL v (List.mem_reverse.mp hv)) [] _]
    simp [readCells]
  have d2 : readBits k [] (cell k h ++ (cells k R ++
      (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt]))))
      = some (h, (cells k R ++ (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt])))) := by
    rw [cell_cons_append,
      readBits_bits k [] (bits k h) _ (by simp [bits_length])]
    simp [bitsVal_bits k h hh]
  have d3 : readCells k [] [] (cells k R ++
      (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt])))
      = some (R, (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt]))) := by
    rw [readCells_cells k R hR [] _]
    simp [readCells]
  have d4 : readBits k [] (cell k s ++ [V3Sym.endSt]) = some (s, [V3Sym.endSt]) := by
    rw [cell_cons_append,
      readBits_bits k [] (bits k s) _ (by simp [bits_length])]
    simp [bitsVal_bits k s hs]
  simp only [encodeV3, decodeV3, d1, d2, d3, d4, Option.bind, List.reverse_reverse]

theorem decodeV3_encodeV3 (k : ℕ) (c : XCfg)
    (hb : ∀ v ∈ c.left ++ c.head :: c.right ++ [c.st], v < 2 ^ k) :
    decodeV3 k (encodeV3 k c) = some c := by
  obtain ⟨L, h, R, s⟩ := c
  refine decodeV3_encodeV3_core k L h R s ?_ ?_ ?_ ?_
  · intro v hv; exact hb v (by simp [hv])
  · exact hb h (by simp)
  · intro v hv; exact hb v (by simp [hv])
  · exact hb s (by simp)

theorem encodeV3_injective (k : ℕ) {c₁ c₂ : XCfg}
    (hb₁ : ∀ v ∈ c₁.left ++ c₁.head :: c₁.right ++ [c₁.st], v < 2 ^ k)
    (hb₂ : ∀ v ∈ c₂.left ++ c₂.head :: c₂.right ++ [c₂.st], v < 2 ^ k)
    (h : encodeV3 k c₁ = encodeV3 k c₂) : c₁ = c₂ := by
  have h1 := decodeV3_encodeV3 k c₁ hb₁
  have h2 := decodeV3_encodeV3 k c₂ hb₂
  rw [h] at h1
  rw [h2] at h1
  exact (Option.some.inj h1).symm

/-! ## 8. 良形判定 -/

/-- 带子良形：`decodeV3` 成功。 -/
def WFV3 (k : ℕ) (l : List V3Sym) : Prop := (decodeV3 k l).isSome = true

instance instDecidableWFV3 (k : ℕ) (l : List V3Sym) : Decidable (WFV3 k l) := by
  unfold WFV3; infer_instance

theorem wfV3_iff_isSome (k : ℕ) (l : List V3Sym) :
    WFV3 k l ↔ (decodeV3 k l).isSome = true := Iff.rfl

theorem wfV3_encode (k : ℕ) (c : XCfg)
    (hb : ∀ v ∈ c.left ++ c.head :: c.right ++ [c.st], v < 2 ^ k) :
    WFV3 k (encodeV3 k c) := by
  unfold WFV3
  rw [decodeV3_encodeV3 k c hb]
  rfl

/-! ## 9. 挪头 = 等宽块换位（块宽恒为 `k+1` ⇒ 不搬带子）

`hd` 是**位置标记**，落在「最后一个左格」与「头格」之间。挪头只是把 `hd`
同它旁边**一整格**（`k` 位 + `sep`，宽度固定）交换：左移把 `hd` 换到前格之前，
右移把后格换到 `hd` 之前。两格等宽 ⇒ **总长不变，其余格逐字不动**。
因为载荷已摊平，「头格内容随头移动」也不再需要搬带子写裸数。 -/

/-- 串是否以「格」开头（位或 `sep`）；用来拒绝 `endCfg` / `endSt` 这类非格。 -/
def startsCell : List V3Sym → Bool
  | .b _ :: _ => true
  | .sep :: _ => true
  | _ => false

theorem startsCell_cell (k n : ℕ) (t : List V3Sym) : startsCell (cell k n ++ t) = true := by
  cases h : bits k n with
  | nil => simp [cell, blk, h, startsCell]
  | cons b bs => simp [cell, blk, h, startsCell]

/-- 在 `.hd` 处切开：`l = pre ++ .hd :: post`。 -/
def breakHd : List V3Sym → Option (List V3Sym × List V3Sym)
  | [] => none
  | .hd :: rest => some ([], rest)
  | s :: rest => (breakHd rest).map fun p => (s :: p.1, p.2)

theorem blk_no_hd (k n : ℕ) : ∀ s ∈ blk k n, s ≠ V3Sym.hd := by
  intro s hs
  simp only [blk, List.mem_map] at hs
  obtain ⟨a, -, rfl⟩ := hs
  simp

theorem cell_no_hd (k n : ℕ) : ∀ s ∈ cell k n, s ≠ V3Sym.hd := by
  intro s hs
  simp only [cell, List.mem_append, List.mem_singleton] at hs
  rcases hs with h1 | rfl
  · exact blk_no_hd k n s h1
  · simp

theorem cells_no_hd (k : ℕ) (vs : List ℕ) : ∀ s ∈ cells k vs, s ≠ V3Sym.hd := by
  induction vs with
  | nil => simp [cells]
  | cons v vs ih =>
      intro s hs
      rw [cells_cons, List.mem_append] at hs
      rcases hs with h1 | h2
      · exact cell_no_hd k v s h1
      · exact ih s h2

theorem breakHd_append (A : List V3Sym) (rest : List V3Sym)
    (h : ∀ s ∈ A, s ≠ V3Sym.hd) :
    breakHd (A ++ (V3Sym.hd :: rest)) = some (A, rest) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
      have ha : a ≠ V3Sym.hd := h a (by simp)
      have ih' := ih (fun s hs => h s (by simp [hs]))
      cases a with
      | hd => exact absurd rfl ha
      | b x => simp [breakHd, ih']
      | sep => simp [breakHd, ih']
      | start => simp [breakHd, ih']
      | endCfg => simp [breakHd, ih']
      | endSt => simp [breakHd, ih']

theorem breakHd_cells (k : ℕ) (vs : List ℕ) (rest : List V3Sym) :
    breakHd (cells k vs ++ (V3Sym.hd :: rest)) = some (cells k vs, rest) :=
  breakHd_append (cells k vs) rest (cells_no_hd k vs)

/-- 头左移：把 `hd` 同它前面**一整格**（含 `sep`）交换。 -/
def shiftLeftV3 (k : ℕ) : List V3Sym → Option (List V3Sym)
  | .start :: rest =>
      match breakHd rest with
      | some (pre, post) =>
          if k + 1 ≤ pre.length then
            some (.start :: (pre.take (pre.length - (k + 1)) ++
              (.hd :: (pre.drop (pre.length - (k + 1)) ++ post))))
          else none
      | none => none
  | _ => none

/-- 头右移：把 `hd` 后面**一整格**换到 `hd` 之前；后面不是格（如已是 `endCfg`）则拒绝。 -/
def shiftRightV3 (k : ℕ) : List V3Sym → Option (List V3Sym)
  | .start :: rest =>
      match breakHd rest with
      | some (pre, post) =>
          if k + 1 ≤ post.length then
            if startsCell (post.drop (k + 1)) then
              some (.start :: (pre ++ (post.take (k + 1) ++
                (.hd :: post.drop (k + 1)))))
            else none
          else none
      | none => none
  | _ => none

/-! ### 9.1 块串的拆分（等宽所以 take/drop 干净） -/

theorem cells_cell_split (k : ℕ) (vs : List ℕ) (x : ℕ) :
    (cells k vs ++ cell k x).take ((cells k vs ++ cell k x).length - (k + 1)) = cells k vs ∧
    (cells k vs ++ cell k x).drop ((cells k vs ++ cell k x).length - (k + 1)) = cell k x := by
  have hlen : (cells k vs ++ cell k x).length = (cells k vs).length + (k + 1) := by
    rw [List.length_append, cell_length]
  constructor
  · rw [hlen, Nat.add_sub_cancel]; exact List.take_left
  · rw [hlen, Nat.add_sub_cancel]; exact List.drop_left

theorem cell_take (k n : ℕ) (rest : List V3Sym) :
    (cell k n ++ rest).take (k + 1) = cell k n := by
  rw [← cell_length k n]; exact List.take_left

theorem cell_drop (k n : ℕ) (rest : List V3Sym) :
    (cell k n ++ rest).drop (k + 1) = rest := by
  rw [← cell_length k n]; exact List.drop_left

/-! ### 9.2 编码上的块换位（只动 `hd` 与相邻一格） -/

theorem shiftLeftV3_cells_spec (k : ℕ) (vs : List ℕ) (post : List V3Sym)
    (hlen : k + 1 ≤ (cells k vs).length) :
    shiftLeftV3 k (.start :: (cells k vs ++ (.hd :: post)))
      = some (.start :: ((cells k vs).take ((cells k vs).length - (k + 1)) ++
          (.hd :: ((cells k vs).drop ((cells k vs).length - (k + 1)) ++ post)))) := by
  simp [shiftLeftV3, breakHd_cells, hlen]

theorem shiftRightV3_cells_spec (k : ℕ) (vs : List ℕ) (post : List V3Sym)
    (hlen : k + 1 ≤ post.length) (hs : startsCell (post.drop (k + 1)) = true) :
    shiftRightV3 k (.start :: (cells k vs ++ (.hd :: post)))
      = some (.start :: (cells k vs ++ (post.take (k + 1) ++ (.hd :: post.drop (k + 1))))) := by
  simp [shiftRightV3, breakHd_cells, hlen, hs]

theorem shiftLeftV3_encode (k : ℕ) (A : List ℕ) (x h : ℕ) (R : List ℕ) (s : ℕ) :
    shiftLeftV3 k (encodeV3 k ⟨x :: A, h, R, s⟩) =
      some (encodeV3 k ⟨A, x, h :: R, s⟩) := by
  have hsplit := cells_cell_split k A.reverse x
  have hlen : k + 1 ≤ (cells k (A.reverse ++ [x])).length := by
    rw [cells_append, cells_singleton, List.length_append, cells_length, cell_length]
    omega
  rw [encodeV3_mk, List.reverse_cons]
  rw [shiftLeftV3_cells_spec k (A.reverse ++ [x]) _ hlen]
  rw [cells_append, cells_singleton, hsplit.1, hsplit.2]
  rw [encodeV3_mk, cells_cons]
  simp [List.append_assoc]

theorem shiftRightV3_encode (k : ℕ) (L : List ℕ) (h y : ℕ) (R : List ℕ) (s : ℕ) :
    shiftRightV3 k (encodeV3 k ⟨L, h, y :: R, s⟩) =
      some (encodeV3 k ⟨h :: L, y, R, s⟩) := by
  have hlen : k + 1 ≤ (cell k h ++ (cells k (y :: R) ++
      (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt])))).length := by
    rw [List.length_append, cell_length]; omega
  have hs : startsCell ((cell k h ++ (cells k (y :: R) ++
      (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt])))).drop (k + 1)) = true := by
    rw [cell_drop, cells_cons, List.append_assoc]
    exact startsCell_cell k y _
  rw [encodeV3_mk]
  rw [shiftRightV3_cells_spec k L.reverse _ hlen hs]
  rw [cell_take, cell_drop, encodeV3_mk, List.reverse_cons, cells_append, cells_singleton,
    cells_cons]
  simp [List.append_assoc]

/-! ### 9.3 长度不变（块等宽，互换不改变总长） -/

theorem shiftLeftV3_encode_length (k : ℕ) (A : List ℕ) (x h : ℕ) (R : List ℕ) (s : ℕ) :
    ∀ l', shiftLeftV3 k (encodeV3 k ⟨x :: A, h, R, s⟩) = some l' →
      l'.length = (encodeV3 k ⟨x :: A, h, R, s⟩).length := by
  intro l' hl
  rw [shiftLeftV3_encode] at hl
  have he : encodeV3 k ⟨A, x, h :: R, s⟩ = l' := Option.some.inj hl
  rw [← he, encodeV3_length, encodeV3_length]
  simp only [List.length_cons]
  ring

theorem shiftRightV3_encode_length (k : ℕ) (L : List ℕ) (h y : ℕ) (R : List ℕ) (s : ℕ) :
    ∀ l', shiftRightV3 k (encodeV3 k ⟨L, h, y :: R, s⟩) = some l' →
      l'.length = (encodeV3 k ⟨L, h, y :: R, s⟩).length := by
  intro l' hl
  rw [shiftRightV3_encode] at hl
  have he : encodeV3 k ⟨h :: L, y, R, s⟩ = l' := Option.some.inj hl
  rw [← he, encodeV3_length, encodeV3_length]
  simp only [List.length_cons]
  ring


/-! ### 9.4 小测（k = 2，`decide`） -/

/-- k=2 小带子往返。 -/
example : decodeV3 2 (encodeV3 2 ⟨[3], 1, [2], 0⟩) = some ⟨[3], 1, [2], 0⟩ := by decide

/-- k=2 左移一格：`⟨[1],2,[3],0⟩ ↦ ⟨[],1,[2,3],0⟩`。 -/
example : shiftLeftV3 2 (encodeV3 2 ⟨[1], 2, [3], 0⟩) =
    some (encodeV3 2 ⟨[], 1, [2, 3], 0⟩) := by decide

/-- k=2 右移一格：`⟨[],1,[3,2],0⟩ ↦ ⟨[1],3,[2],0⟩`。 -/
example : shiftRightV3 2 (encodeV3 2 ⟨[], 1, [3, 2], 0⟩) =
    some (encodeV3 2 ⟨[1], 3, [2], 0⟩) := by decide

/-- 左带为空：左移失败（已在最左）。 -/
example : shiftLeftV3 2 (encodeV3 2 ⟨[], 1, [], 0⟩) = none := by decide

/-- 右带为空：右移失败。 -/
example : shiftRightV3 2 (encodeV3 2 ⟨[1], 0, [], 0⟩) = none := by decide

/-- 长度公式小测：`4 + (2 + 1 + 2) * 3 = 19`。 -/
example : (encodeV3 2 ⟨[1, 2], 0, [3], 1⟩).length = 19 := by decide

end TapeV3
end PvsNP

#print axioms PvsNP.TapeV3.decodeV3_encodeV3
#print axioms PvsNP.TapeV3.encodeV3_injective
#print axioms PvsNP.TapeV3.encodeV3_length
#print axioms PvsNP.TapeV3.wfV3_encode
#print axioms PvsNP.TapeV3.shiftLeftV3_encode
#print axioms PvsNP.TapeV3.shiftRightV3_encode
#print axioms PvsNP.TapeV3.shiftLeftV3_encode_length
#print axioms PvsNP.TapeV3.shiftRightV3_encode_length
