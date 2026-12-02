import PvsNP.TableV3
import PvsNP.TapeV3
import PvsNP.SkipEntryTM

/-!
# L7b · 表的带面布局定稿 `TableOnTape`（纯函数）

交接卡：`CARD_L7b_表带面布局.md`。

L6y 定案：表**语法**宽度 `5k+1`（`TableV3.encodeEntry3`：1 枚前置 `sep` + 五块连排），
带**面**宽度 `5(k+1)`（`TapeV3.cell`：每格自带尾 `sep`）。本文件把「表项摊到带上到底
长什么样」定死为纯函数：一项 = 5 个 `cell` 连排，顺序与 `TableV3` 的五个字段一致。

`TableEntry` 的真实类型名是 `SplitTable.Ent5 = ℕ × ℕ × ℕ × ℕ × ℕ`
（`TableV3` 里以 `TableEntry` 的名字使用；字段顺序 `.1, .2.1, .2.2.1, .2.2.2.1, .2.2.2.2`）。

| 定义 / 定理 | 内容 |
|---|---|
| `entCell` / `entTape` / `tableTape` | 带面形态：一格 / 一项（5 格）/ 整表 |
| `entTape_length` | `5*(k+1)` |
| `tableTape_length` | `\|T\| * 5*(k+1)` |
| `entTape_inj` / `tableTape_inj` | 项 / 表 → 带面串单射（界内） |
| `cell_decomp` | 逐格拆出 5 个 `cell`，顺序同 `TableV3` 字段 |
| `skipN_eq_entTape_length` | `SkipEntryTM.skipN k = (entTape k e).length` |
-/

set_option autoImplicit false

namespace PvsNP.TableOnTape

open PvsNP TapeL5g TableLookup TableV3 TapeV3 StateBlock SkipEntryTM

/-! ## 1. 带面形态 -/

/-- 一格的带面形态：`k` 位 + 尾 `sep`（即 `TapeV3.cell`）。 -/
def entCell (k n : ℕ) : List V3Sym := cell k n

/-- **一项在带上的样子**：5 格连排，顺序 = `TableV3` 的五个字段。 -/
def entTape (k : ℕ) (e : TableEntry) : List V3Sym :=
  entCell k e.1 ++ (entCell k e.2.1 ++ (entCell k e.2.2.1 ++
    (entCell k e.2.2.2.1 ++ entCell k e.2.2.2.2)))

/-- 整张表：逐项连排（无表尾记号；表尾是 `TableV3` 语法层的事）。 -/
def tableTape (k : ℕ) : List TableEntry → List V3Sym
  | [] => []
  | x :: rest => entTape k x ++ tableTape k rest

@[simp] theorem tableTape_nil (k : ℕ) : tableTape k [] = [] := rfl

@[simp] theorem tableTape_cons (k : ℕ) (x : TableEntry) (rest : List TableEntry) :
    tableTape k (x :: rest) = entTape k x ++ tableTape k rest := rfl

/-- 与语法层对齐：一格的位串正是该字段 `stateBlock` 的 `liftB` 像。 -/
theorem entCell_eq_stateBlock_lift (k n : ℕ) :
    entCell k n = (stateBlock k n).map liftB ++ [V3Sym.sep] := by
  simp [entCell, cell, blk_eq_stateBlock]

theorem entCell_length (k n : ℕ) : (entCell k n).length = k + 1 :=
  cell_length k n

theorem entTape_length (k : ℕ) (e : TableEntry) :
    (entTape k e).length = 5 * (k + 1) := by
  simp [entTape, entCell_length]
  ring

theorem tableTape_length (k : ℕ) (T : List TableEntry) :
    (tableTape k T).length = T.length * (5 * (k + 1)) := by
  induction T with
  | nil => simp [tableTape]
  | cons x xs ih =>
      simp [tableTape, entTape_length, ih]
      ring

/-! ## 2. 拆分（等宽 ⇒ take/drop 干净） -/

theorem entTape_take (k : ℕ) (x : TableEntry) (t : List V3Sym) :
    (entTape k x ++ t).take (5 * (k + 1)) = entTape k x := by
  rw [← entTape_length k x]
  exact List.take_left

theorem entTape_drop (k : ℕ) (x : TableEntry) (t : List V3Sym) :
    (entTape k x ++ t).drop (5 * (k + 1)) = t := by
  rw [← entTape_length k x]
  exact List.drop_left

theorem entCell_take (k n : ℕ) : (entCell k n).take k = blk k n := by
  simp [entCell, cell, blk_length]

/-- 从 `V3Sym` 收回裸位（`sep`/`hd` 落到 0；块里只有 `b _`，故够用）。 -/
def symVal3 : V3Sym → ℕ
  | .b x => x
  | _ => 0

@[simp] theorem symVal3_b (x : ℕ) : symVal3 (.b x) = x := rfl

theorem blk_inj_bits (k a b : ℕ) (h : blk k a = blk k b) : bits k a = bits k b := by
  have h' := congrArg (List.map symVal3) h
  simpa [blk, List.map_map, Function.comp_def] using h'

/-- **一格单射**（界内）：`cell` 相同 ⇒ 载荷相同。 -/
theorem entCell_inj (k a b : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : entCell k a = entCell k b) : a = b := by
  have hblk : blk k a = blk k b := by
    have := congrArg (List.take k) h
    simpa [entCell_take] using this
  have hbits : bits k a = bits k b := blk_inj_bits k a b hblk
  have := congrArg bitsVal hbits
  rwa [bitsVal_bits k a ha, bitsVal_bits k b hb] at this

/-- **一格 + 余串单射**：前缀一格等宽 ⇒ 载荷与余串各自相等。 -/
theorem entCell_cons_inj (k a b : ℕ) (t t' : List V3Sym)
    (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : entCell k a ++ t = entCell k b ++ t') : a = b ∧ t = t' := by
  have h1 : entCell k a = entCell k b := by
    have := congrArg (List.take (k + 1)) h
    simpa [entCell, cell_take] using this
  have h2 : t = t' := by
    have := congrArg (List.drop (k + 1)) h
    simpa [entCell, cell_drop] using this
  exact ⟨entCell_inj k a b ha hb h1, h2⟩

/-! ## 3. 单射 -/

/-- **项 → 带面串单射**（五字段都界内）。 -/
theorem entTape_inj (k : ℕ) {e e' : TableEntry}
    (he : InBound k e) (he' : InBound k e')
    (h : entTape k e = entTape k e') : e = e' := by
  obtain ⟨a, b, c, d, f⟩ := e
  obtain ⟨a', b', c', d', f'⟩ := e'
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  obtain ⟨h1', h2', h3', h4', h5'⟩ := he'
  simp only [entTape] at h
  -- 逐格 take/drop 拆
  have p1 : entCell k a = entCell k a' := by
    have := congrArg (List.take (k + 1)) h
    simpa [entCell, cell_take] using this
  have r1 : entCell k b ++ (entCell k c ++ (entCell k d ++ entCell k f))
      = entCell k b' ++ (entCell k c' ++ (entCell k d' ++ entCell k f')) := by
    have := congrArg (List.drop (k + 1)) h
    simpa [entCell, cell_drop] using this
  have ea : a = a' := entCell_inj k a a' h1 h1' p1
  subst ea
  have p2 : entCell k b = entCell k b' := by
    have := congrArg (List.take (k + 1)) r1
    simpa [entCell, cell_take] using this
  have r2 : entCell k c ++ (entCell k d ++ entCell k f)
      = entCell k c' ++ (entCell k d' ++ entCell k f') := by
    have := congrArg (List.drop (k + 1)) r1
    simpa [entCell, cell_drop] using this
  have eb : b = b' := entCell_inj k b b' h2 h2' p2
  subst eb
  have p3 : entCell k c = entCell k c' := by
    have := congrArg (List.take (k + 1)) r2
    simpa [entCell, cell_take] using this
  have r3 : entCell k d ++ entCell k f = entCell k d' ++ entCell k f' := by
    have := congrArg (List.drop (k + 1)) r2
    simpa [entCell, cell_drop] using this
  have ec : c = c' := entCell_inj k c c' h3 h3' p3
  subst ec
  have p4 : entCell k d = entCell k d' := by
    have := congrArg (List.take (k + 1)) r3
    simpa [entCell, cell_take] using this
  have p5 : entCell k f = entCell k f' := by
    have := congrArg (List.drop (k + 1)) r3
    simpa [entCell, cell_drop] using this
  have ed : d = d' := entCell_inj k d d' h4 h4' p4
  subst ed
  have ef : f = f' := entCell_inj k f f' h5 h5' p5
  subst ef
  rfl

/-- **表 → 带面串单射**（全表界内）。 -/
theorem tableTape_inj (k : ℕ) (T : List TableEntry) :
    ∀ T' : List TableEntry, (∀ e ∈ T, InBound k e) → (∀ e ∈ T', InBound k e) →
      tableTape k T = tableTape k T' → T = T' := by
  induction T with
  | nil =>
      intro T' _ _ h
      cases T' with
      | nil => rfl
      | cons y ys =>
          have hlen := congrArg List.length h
          simp [tableTape_nil, tableTape_cons, entTape_length] at hlen
          omega
  | cons x xs ih =>
      intro T' hT hT' h
      cases T' with
      | nil =>
          have hlen := congrArg List.length h
          simp [tableTape_nil, tableTape_cons, entTape_length] at hlen
      | cons y ys =>
          have hx : InBound k x := hT x (by simp)
          have hy : InBound k y := hT' y (by simp)
          have hTx : ∀ e ∈ xs, InBound k e := fun e he => hT e (by simp [he])
          have hTy : ∀ e ∈ ys, InBound k e := fun e he => hT' e (by simp [he])
          have h1 : entTape k x = entTape k y := by
            have := congrArg (List.take (5 * (k + 1))) h
            simpa [tableTape_cons, entTape_take] using this
          have h2 : tableTape k xs = tableTape k ys := by
            have := congrArg (List.drop (5 * (k + 1))) h
            simpa [tableTape_cons, entTape_drop] using this
          rw [entTape_inj k hx hy h1, ih ys hTx hTy h2]

/-! ## 4. 逐格拆解与 `skipN` 对齐 -/

/-- **逐格拆**：一项 = 5 个 `cell`，顺序 = `TableV3` 字段顺序。 -/
theorem cell_decomp (k : ℕ) (e : TableEntry) :
    entTape k e = cell k e.1 ++ (cell k e.2.1 ++ (cell k e.2.2.1 ++
      (cell k e.2.2.2.1 ++ cell k e.2.2.2.2))) := rfl

/-- **与跳项机对齐**：`skipN k` 恰是一格一项在带上的格宽。 -/
theorem skipN_eq_entTape_length (k : ℕ) (e : TableEntry) :
    SkipEntryTM.skipN k = (entTape k e).length := by
  simp [SkipEntryTM.skipN, entTape_length]

/-! ## 5. 小测（decide） -/

example : (entTape 1 ((0, 0, 0, 0, 0) : TableEntry)).length = 10 := by decide

example : (entTape 2 ((1, 1, 1, 1, 1) : TableEntry)).length = 15 := by decide

example : entTape 1 ((0, 1, 0, 0, 0) : TableEntry) ≠
    entTape 1 ((1, 0, 0, 0, 0) : TableEntry) := by decide

example : (tableTape 1 ([(0, 0, 0, 0, 0), (1, 1, 1, 1, 1)] : List TableEntry)).length
    = 20 := by decide

/-! ## 6. 公理表 -/

#print axioms entTape_length
#print axioms tableTape_length
#print axioms entTape_inj
#print axioms tableTape_inj
#print axioms cell_decomp
#print axioms skipN_eq_entTape_length

end PvsNP.TableOnTape
