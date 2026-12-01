import PvsNP.UniversalSpaceSim

/-!
# S2-N81 · 解释器第二块砖：把整个配置摆到一条带上 + 位置记账

详见 `CARD_S2-N81_单带布局.md`。第一块砖（`TapeDecoder`，读编码）已绿。本文件只做两件事：

1. **§1 静态布局**（纯数据）：`layout` / `parse` + **`parse_layout`**（互逆）。
   编码：`tick^state · sep · (左带反序) · 头标 · (当前符号) · (右带)`。
   卡里只写了 `[左带反序] 头标 [当前符号] 右带`，**没写状态**；而 `SimCfg` 有 `state`
   字段，`parse (layout cfg) = some cfg` 要把状态读回来，所以布局里必须带状态块
   （这里用一元 `tick^state` + 分隔符 `sep`）。这是一处**必须的**修订，不是偷懒。
2. **§2 位置记账 + 局部移动**（本卡核心）：`headPos` + 若干 `step_local` 定理。

## 本卡要正面回答的问题（结论先行）

> **「局部移动」到底要不要额外空位？要多少？会不会把空间账推到 `certPeak` 之外？**

**反序布局（卡里 §1 写的那个）每一格都要整体搬家，常数步做不到。** 证：一格右移后，
左侧 `n` 格全部右移一格（`rev_layout_stepRight_shifts`：整块落在 `drop 1` 之后）。
这正是 `NOTES_L269` 的 `aⁿbⁿ` 坑：每次移位 `Θ(|left|)` 格改写。

**正序布局（左带正序）移位是常数格改写。** 证：右移只是把 `[头标, 当前]` 换序
（`tapeFwd_stepRight_local`：除 2 格窗外整条带子逐字不变）；左移是 `[d, 头标, 当前]`
→ `[头标, d, 新符]` 的 3 格窗改写（`tapeFwd_stepLeft_local`）。**长度不变，不需额外格**。

**额外空位账（唯一要的）**：`O(1)`，与 `|cfg|` 无关 ——
- 头标本身占 **1 格**：`(tapeFwd cfg).length = cfg.cellsUsed + 1`（`tapeFwd_length`）；
- 右端接缝走进空白时带子涨 **1 格**（`tapeFwd_stepRightBlank`，TM 里「走进原本就是空白的格」零写）；
- 左端接缝同理涨 1 格（`tapeFwd_stepLeftBlank`），**但前提是状态块与磁带区之间至少隔 1 格**，
  否则往左一步就踩到状态块 ⇒ 必须留 1 格空位（或把状态放控制里）。
所以**最多 `certPeak + O(1)`，不改多项式阶、不越界**。真正贵的是「改状态要走到状态块」的
`O(space)` 往返（那是解释器的 `δ` 设计，不是「一格移动」——本卡不追）。

零 `sorry`；公理只有 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。
-/

namespace PvsNP
namespace TapeLayout

open PvsNP.UniversalSpaceSim

set_option autoImplicit false

/-! ## §1 静态布局：`[tick^state] sep [左带反序] 头标 [当前] [右带]` -/

/-- 带子字母表：数据符（自然数）、头标、状态块/磁带区分隔符、状态一元计数符。 -/
inductive Sym where
  | data (n : ℕ)
  | mark
  | sep
  | tick
  deriving DecidableEq, Repr

/-- 数据符判别（解析元组时用）。 -/
def Sym.isData : Sym → Bool
  | .data _ => true
  | _ => false

/-- 数据符取值（非数据符给 0；只在「全数据」分支里用）。 -/
def Sym.toNat : Sym → ℕ
  | .data n => n
  | _ => 0

/-- **整条带子的布局**：状态块 + 分隔符 + 左带反序 + 头标 + 当前符号 + 右带。 -/
def layout (cfg : SimCfg) : List Sym :=
  List.replicate cfg.state Sym.tick ++ Sym.sep ::
    (cfg.left.reverse.map Sym.data ++ [Sym.mark, Sym.data cfg.head] ++ cfg.right.map Sym.data)

/-- 吃掉一元状态块（`tick^k` 后跟 `sep`）。 -/
def parseState : List Sym → Option (ℕ × List Sym)
  | Sym.tick :: r => (parseState r).map (fun p => (p.1 + 1, p.2))
  | Sym.sep :: r => some (0, r)
  | _ => none

/-- 解析磁带区：往 `acc` 里攒左带（正序），撞头标后收尾。 -/
def parseTape : List ℕ → List Sym → Option (List ℕ × ℕ × List ℕ)
  | acc, Sym.data a :: r => parseTape (a :: acc) r
  | acc, Sym.mark :: Sym.data h :: r =>
      (if (r.all Sym.isData) = true then some (acc, h, r.map Sym.toNat) else none)
  | _, _ => none

/-- 整条带子解析回配置。 -/
def parse (w : List Sym) : Option SimCfg :=
  match parseState w with
  | none => none
  | some (st, r) => (parseTape [] r).map (fun t => SimCfg.mk st t.1 t.2.1 t.2.2)

@[simp] theorem parseTape_data (acc : List ℕ) (a : ℕ) (r : List Sym) :
    parseTape acc (Sym.data a :: r) = parseTape (a :: acc) r := rfl

@[simp] theorem parseTape_mark_data (acc : List ℕ) (h : ℕ) (r : List Sym) :
    parseTape acc (Sym.mark :: Sym.data h :: r)
      = (if (r.all Sym.isData) = true then some (acc, h, r.map Sym.toNat) else none) := rfl
@[simp] theorem parseTape_nil (acc : List ℕ) : parseTape acc [] = none := rfl
@[simp] theorem parseTape_mark_nil (acc : List ℕ) : parseTape acc [Sym.mark] = none := rfl
@[simp] theorem all_isData_map_data (xs : List ℕ) :
    (xs.map Sym.data).all Sym.isData = true := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [Sym.isData, ih]
theorem map_toNat_map_data (xs : List ℕ) : (xs.map Sym.data).map Sym.toNat = xs := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [Sym.toNat, ih]
/-- 状态块读回。 -/
theorem parseState_replicate (s : ℕ) (r : List Sym) :
    parseState (List.replicate s Sym.tick ++ Sym.sep :: r) = some (s, r) := by
  induction s with
  | zero => simp [parseState]
  | succ s ih =>
      simp only [List.replicate_succ, List.cons_append]
      rw [show parseState (Sym.tick :: (List.replicate s Sym.tick ++ Sym.sep :: r))
            = (parseState (List.replicate s Sym.tick ++ Sym.sep :: r)).map
                (fun p => (p.1 + 1, p.2)) from rfl,
        ih]
      rfl
/-- 左带逐格吞入 `acc`（正序），余下的照旧解析。 -/
theorem parseTape_map_data (xs : List ℕ) (acc : List ℕ) (rest : List Sym) :
    parseTape acc (xs.map Sym.data ++ rest) = parseTape (xs.reverse ++ acc) rest := by
  induction xs generalizing acc with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.cons_append, parseTape_data, ih, List.reverse_cons,
        List.append_assoc, List.nil_append]

/-- **§1 承重定理：布局-解析互逆。** -/
theorem parse_layout (cfg : SimCfg) : parse (layout cfg) = some cfg := by
  obtain ⟨st, l, hd, r⟩ := cfg
  have hl : layout ⟨st, l, hd, r⟩
      = List.replicate st Sym.tick ++ Sym.sep ::
          (l.reverse.map Sym.data ++ [Sym.mark, Sym.data hd] ++ r.map Sym.data) := rfl
  rw [hl]
  unfold parse
  rw [parseState_replicate]
  dsimp only
  have h1 : l.reverse.map Sym.data ++ [Sym.mark, Sym.data hd] ++ r.map Sym.data
      = l.reverse.map Sym.data ++ (Sym.mark :: Sym.data hd :: r.map Sym.data) := by simp
  rw [h1, parseTape_map_data]
  simp [Sym.isData, Function.comp_def, Sym.toNat, map_toNat_map_data]
/-! ### §1b 反方向的半边：`parse` 只对 `layout` 的像返回 `some`

`parse_layout` 只说 `parse (layout cfg) = some cfg`；反方向（成功即来自像）缺着。
审计（AUDIT5 §A）已判定它是真的（`parse` 只接受 `tick^* sep` 前缀 + 合法磁带区），
这里补上，`parse` 就变成 `layout` 的完整左逆 ⇒ `layout` 单射。 -/

/-- 一元状态块的**成功**解析一定是 `tick^st · sep · r` 形状（反方向）。 -/
theorem parseState_shape :
    ∀ (w : List Sym) (st : ℕ) (r : List Sym),
      parseState w = some (st, r) → w = List.replicate st Sym.tick ++ Sym.sep :: r
  | [], st, r, h => by simp [parseState] at h
  | Sym.tick :: t, st, r, h => by
      obtain ⟨y, hy, hfy⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨s', r'⟩ := y
      simp only [Prod.mk.injEq] at hfy
      obtain ⟨hst, hr⟩ := hfy
      subst hst
      subst hr
      rw [parseState_shape t s' r' hy]
      simp [List.replicate_succ, List.cons_append]
  | Sym.sep :: t, st, r, h => by
      simp only [parseState, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hst, hr⟩ := h
      subst hst
      subst hr
      simp
  | Sym.data n :: t, st, r, h => by simp [parseState] at h
  | Sym.mark :: t, st, r, h => by simp [parseState] at h

/-- 全数据串上 `toNat`/`data` 互为逆（`parseTape` 反方向重建磁带用）。 -/
theorem map_data_toNat_of_all (w : List Sym) (h : w.all Sym.isData = true) :
    (w.map Sym.toNat).map Sym.data = w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
      have ht : t.all Sym.isData = true := by
        have := h
        simp only [List.all_cons, Bool.and_eq_true] at this
        exact this.2
      cases a with
      | data n => simp [Sym.toNat, ih ht]
      | mark => simp [Sym.isData] at h
      | sep => simp [Sym.isData] at h
      | tick => simp [Sym.isData] at h

/-- 磁带区的**成功**解析：原串恰是「左带正序 · 头标 · 当前 · 右带」（反方向）。 -/
theorem parseTape_shape :
    ∀ (w : List Sym) (acc l : List ℕ) (h : ℕ) (r : List ℕ),
      parseTape acc w = some (l, h, r) →
      ∃ xs ys : List ℕ, l = xs.reverse ++ acc ∧ r = ys ∧
        w = xs.map Sym.data ++ Sym.mark :: Sym.data h :: ys.map Sym.data
  | [], acc, l, h, r, hst => by simp [parseTape] at hst
  | Sym.data a :: t, acc, l, h, r, hst => by
      have hst' : parseTape (a :: acc) t = some (l, h, r) := hst
      obtain ⟨xs, ys, hl, hr, hw⟩ := parseTape_shape t (a :: acc) l h r hst'
      refine ⟨a :: xs, ys, ?_, hr, ?_⟩
      · simp [hl, List.reverse_cons, List.append_assoc]
      · simp [hw, List.map_cons]
  | Sym.mark :: t, acc, l, h, r, hst => by
      cases t with
      | nil => simp [parseTape] at hst
      | cons b t' =>
          cases b with
          | data h' =>
              by_cases hall : (t'.all Sym.isData) = true
              · simp only [parseTape, hall, ite_true, Option.some.injEq, Prod.mk.injEq] at hst
                obtain ⟨hl, hh, hr⟩ := hst
                refine ⟨[], r, by simp [hl], rfl, ?_⟩
                simp [hh, ← hr, map_data_toNat_of_all t' hall]
              · simp [parseTape, hall] at hst
          | mark => simp [parseTape] at hst
          | sep => simp [parseTape] at hst
          | tick => simp [parseTape] at hst
  | Sym.sep :: t, acc, l, h, r, hst => by simp [parseTape] at hst
  | Sym.tick :: t, acc, l, h, r, hst => by simp [parseTape] at hst

/-- **§1 另一半：`parse` 只对 `layout` 的像返回 `some`。** -/
theorem parse_some_layout {w : List Sym} {cfg : SimCfg} (h : parse w = some cfg) :
    w = layout cfg := by
  obtain ⟨st, l, hd, r⟩ := cfg
  cases hs : parseState w with
  | none => simp [parse, hs] at h
  | some p =>
      obtain ⟨st', r'⟩ := p
      cases hpt : parseTape [] r' with
      | none => simp [parse, hs, hpt] at h
      | some y =>
          obtain ⟨y1, y2, y3⟩ := y
          simp only [parse, hs, hpt, Option.map_some, Option.some.injEq] at h
          injection h with h1 h2 h3 h4
          rw [h1] at hs
          rw [h2, h3, h4] at hpt
          obtain ⟨xs, ys, hl, hr, hw⟩ := parseTape_shape r' [] l hd r hpt
          have hs' := parseState_shape w st r' hs
          rw [hs']
          simp only [hw, hl, hr, layout, List.append_nil, List.reverse_reverse]
          simp [List.append_assoc]

/-- **§1 收口：`layout` 单射**（`parse` 是它的左逆）。 -/
theorem layout_injective : Function.Injective layout := by
  intro c1 c2 h
  have h2 : parse (layout c2) = some c1 := h ▸ parse_layout c1
  rw [parse_layout c2] at h2
  exact (Option.some.inj h2).symm

/-! ## §2 位置记账与局部移动
正序磁带区 `tapeFwd`：`[左带正序] 头标 [当前] 右带`。与 §1 的反序相对——正序才让
「一格移动」变成常数格改写。`headPos` 数头标（第一个 `mark`）的绝对位置。 -/

/-- 磁带区（不含状态块），左带取正序。 -/
def tapeFwd (cfg : SimCfg) : List Sym :=
  cfg.left.map Sym.data ++ [Sym.mark, Sym.data cfg.head] ++ cfg.right.map Sym.data

/-- 右移一格（右带非空：旧当前符并入左带，新当前 = 右带首）。 -/
def moveRightCons (cfg : SimCfg) (r1 : ℕ) (rs : List ℕ) : SimCfg :=
  { state := cfg.state, left := cfg.left ++ [cfg.head], head := r1, right := rs }

/-- 右移一格（右带空：走进一格空白 `b`）。 -/
def moveRightBlank (cfg : SimCfg) (b : ℕ) : SimCfg :=
  { state := cfg.state, left := cfg.left ++ [cfg.head], head := b, right := [] }

/-- 左移一格（左带 = `pre ++ [d]`：新头标在 `d`，新当前 = `d` 的原符）。 -/
def moveLeftCons (cfg : SimCfg) (pre : List ℕ) (d a' : ℕ) : SimCfg :=
  { state := cfg.state, left := pre, head := d, right := a' :: cfg.right }

/-- 左移一格（左带空：走进一格空白 `b`）。 -/
def moveLeftBlank (cfg : SimCfg) (b a' : ℕ) : SimCfg :=
  { state := cfg.state, left := [], head := b, right := a' :: cfg.right }

/-- 头标在带子上的位置（自最左数，找不到头标给 `none`）。 -/
def headPos : List Sym → Option ℕ
  | [] => none
  | Sym.mark :: _ => some 0
  | _ :: r => (headPos r).map (· + 1)

@[simp] theorem headPos_data (n : ℕ) (r : List Sym) :
    headPos (Sym.data n :: r) = (headPos r).map (· + 1) := rfl
@[simp] theorem headPos_tick (r : List Sym) :
    headPos (Sym.tick :: r) = (headPos r).map (· + 1) := rfl
@[simp] theorem headPos_sep (r : List Sym) :
    headPos (Sym.sep :: r) = (headPos r).map (· + 1) := rfl
@[simp] theorem headPos_mark (r : List Sym) : headPos (Sym.mark :: r) = some 0 := rfl

/-- 头标前没有别的头标 ⇒ 位置 = 前段长度。 -/
theorem headPos_append_mark_of_no_mark (pre suf : List Sym)
    (h : ∀ x ∈ pre, x ≠ Sym.mark) :
    headPos (pre ++ Sym.mark :: suf) = some pre.length := by
  induction pre with
  | nil => simp [headPos]
  | cons a t ih =>
      have ha : a ≠ Sym.mark := h a (by simp)
      have ht : ∀ x ∈ t, x ≠ Sym.mark := fun x hx => h x (by simp [hx])
      cases a with
      | mark => exact absurd rfl ha
      | data n => simp [ih ht]
      | sep => simp [ih ht]
      | tick => simp [ih ht]

/-- 纯数据前段 + 头标：位置 = 数据个数。 -/
theorem headPos_data_map_mark (xs : List ℕ) (suf : List Sym) :
    headPos (xs.map Sym.data ++ Sym.mark :: suf) = some xs.length := by
  induction xs with
  | nil => simp [headPos]
  | cons a t ih => simp [List.map_cons, List.cons_append, ih]

/-- 纯数据前段 + 一格数据 + 头标：位置 = 数据个数 + 1。 -/
theorem headPos_data_map_data_mark (xs : List ℕ) (c : ℕ) (suf : List Sym) :
    headPos (xs.map Sym.data ++ Sym.data c :: Sym.mark :: suf) = some (xs.length + 1) := by
  induction xs with
  | nil => simp [headPos]
  | cons a t ih => simp [List.map_cons, List.cons_append, ih, Nat.add_assoc]

/-- **§2a 右移一格：两格相邻交换，整条带子别的格逐字不变。** -/
theorem tapeFwd_stepRight_local (cfg : SimCfg) (r1 : ℕ) (rs : List ℕ)
    (hr : cfg.right = r1 :: rs) :
    tapeFwd cfg
      = cfg.left.map Sym.data ++ [Sym.mark, Sym.data cfg.head, Sym.data r1] ++ rs.map Sym.data
    ∧ tapeFwd (moveRightCons cfg r1 rs)
      = cfg.left.map Sym.data ++ [Sym.data cfg.head, Sym.mark, Sym.data r1] ++ rs.map Sym.data := by
  constructor <;> simp [tapeFwd, moveRightCons, hr, List.map_append]

/-- **§2b 左移一格：三格窗改写（`[d,头标,当前] → [头标,d,新符]`），别处逐字不变。** -/
theorem tapeFwd_stepLeft_local (cfg : SimCfg) (pre : List ℕ) (d a' : ℕ)
    (hl : cfg.left = pre ++ [d]) :
    tapeFwd cfg
      = pre.map Sym.data ++ [Sym.data d, Sym.mark, Sym.data cfg.head] ++ cfg.right.map Sym.data
    ∧ tapeFwd (moveLeftCons cfg pre d a')
      = pre.map Sym.data ++ [Sym.mark, Sym.data d, Sym.data a'] ++ cfg.right.map Sym.data := by
  constructor <;> simp [tapeFwd, moveLeftCons, hl, List.map_append]

/-- 头标位置 = 左带长度（正序布局）。 -/
theorem headPos_tapeFwd (cfg : SimCfg) :
    headPos (tapeFwd cfg) = some cfg.left.length := by
  have h : tapeFwd cfg
      = cfg.left.map Sym.data ++ Sym.mark :: (Sym.data cfg.head :: cfg.right.map Sym.data) := by
    simp [tapeFwd]
  rw [h]
  exact headPos_data_map_mark cfg.left _

/-- **§2c 卡上主定理形状：`∃ k ≤ 6, ∃ w'`，且长度不变（不要额外格）。**

⚠️ **`∃ k ≤ 6` 一项不承重，纯装饰**：`k` 在后面四个合取项里一次都不出现，
所以 `∃ k, k ≤ 6 ∧ P` 逻辑上就等于 `P`（取 `k := 0` 即可），证明体里的 `2` 是硬写的，
没有任何定理把「改了几格」和它接起来。真内容是第 4 项
`w' = pre ++ c :: Sym.mark :: suf`——输入 `pre ++ mark :: c :: suf` 只差 **2 格相邻交换**；
第 5 项 `w'.length = 输入.length` 由换序自动成立，也是冗余。 -/
theorem step_local (pre suf : List Sym) (c : Sym)
    (hpre : ∀ x ∈ pre, x ≠ Sym.mark) (hc : c ≠ Sym.mark) :
    ∃ (k : ℕ) (w' : List Sym), k ≤ 6
      ∧ headPos (pre ++ Sym.mark :: c :: suf) = some pre.length
      ∧ headPos w' = some (pre.length + 1)
      ∧ w' = pre ++ c :: Sym.mark :: suf
      ∧ w'.length = (pre ++ Sym.mark :: c :: suf).length := by
  refine ⟨2, pre ++ c :: Sym.mark :: suf, by norm_num, ?_, ?_, rfl, by simp⟩
  · exact headPos_append_mark_of_no_mark pre (c :: suf) hpre
  · have h : ∀ x ∈ pre ++ [c], x ≠ Sym.mark := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hpre x hx
      · rw [List.mem_singleton] at hx
        exact hx ▸ hc
    have := headPos_append_mark_of_no_mark (pre ++ [c]) suf h
    simpa [List.append_assoc, List.length_append] using this

/-- 右移后的头标位置（配置级）。 -/
theorem headPos_tapeFwd_right (cfg : SimCfg) (r1 : ℕ) (rs : List ℕ)
    (hr : cfg.right = r1 :: rs) :
    headPos (tapeFwd (moveRightCons cfg r1 rs)) = some (cfg.left.length + 1) := by
  have h : tapeFwd (moveRightCons cfg r1 rs)
      = cfg.left.map Sym.data ++ Sym.data cfg.head :: Sym.mark ::
          (Sym.data r1 :: rs.map Sym.data) := by
    simp [tapeFwd, moveRightCons, hr, List.map_append]
  rw [h]
  rw [headPos_data_map_data_mark]

/-- 左移后的头标位置（配置级）。 -/
theorem headPos_tapeFwd_left (cfg : SimCfg) (pre : List ℕ) (d a' : ℕ)
    (hl : cfg.left = pre ++ [d]) :
    headPos (tapeFwd (moveLeftCons cfg pre d a')) = some pre.length := by
  have h : tapeFwd (moveLeftCons cfg pre d a')
      = pre.map Sym.data ++ Sym.mark :: Sym.data d :: (Sym.data a' :: cfg.right.map Sym.data) := by
    simp [tapeFwd, moveLeftCons, List.map_append]
  rw [h, headPos_data_map_mark]

/-! ### §2d 接缝：走进空白只涨 1 格（TM 里零写，因为那格本来就是空白） -/

/-- 右端接缝：右带空时右移，带子恰涨 1 格空白，别处逐字不变。 -/
theorem tapeFwd_stepRightBlank (cfg : SimCfg) (b : ℕ) (hr : cfg.right = []) :
    tapeFwd (moveRightBlank cfg b)
      = cfg.left.map Sym.data ++ [Sym.data cfg.head, Sym.mark, Sym.data b] := by
  simp [tapeFwd, moveRightBlank, hr, List.map_append]

/-- 左端接缝：左带空时左移，带子恰涨 1 格（新头标左格），别的带子不动。 -/
theorem tapeFwd_stepLeftBlank (cfg : SimCfg) (b a' : ℕ) (hl : cfg.left = []) :
    tapeFwd (moveLeftBlank cfg b a')
      = Sym.mark :: Sym.data b :: Sym.data a' :: cfg.right.map Sym.data := by
  simp [tapeFwd, moveLeftBlank, hl]

/-- **空间账：头标恰占 1 格额外空间。** -/
theorem tapeFwd_length (cfg : SimCfg) : (tapeFwd cfg).length = cfg.cellsUsed + 1 := by
  simp [tapeFwd, SimCfg.cellsUsed]
  omega

/-! ### §2e 反序布局的负结果：每一格都要搬家（`aⁿbⁿ` 坑的机器检查版）

`layout`（§1，反序）右移一格后，左侧整块 `n` 格全部右移一格：老块落在 `drop 1` 之后。
与正序的 `tapeFwd_stepRight_local`（除 2 格窗外逐字不变）形成对照。 -/

/-- **反序布局：右移一格 = 左侧整块 `n` 格右移一格（不是常数改写）。** -/
theorem rev_layout_stepRight_shifts (cfg : SimCfg) (r1 : ℕ) (rs : List ℕ)
    (hr : cfg.right = r1 :: rs) :
    ∃ rest rest' : List Sym,
      layout cfg = (List.replicate cfg.state Sym.tick ++ [Sym.sep]) ++ rest
      ∧ layout (moveRightCons cfg r1 rs)
          = (List.replicate cfg.state Sym.tick ++ [Sym.sep]) ++ rest'
      ∧ (rest'.drop 1).take cfg.left.length = rest.take cfg.left.length := by
  refine ⟨cfg.left.reverse.map Sym.data ++ [Sym.mark, Sym.data cfg.head] ++ cfg.right.map Sym.data,
    Sym.data cfg.head :: (cfg.left.reverse.map Sym.data ++ [Sym.mark, Sym.data r1] ++ rs.map Sym.data),
    ?_, ?_, ?_⟩
  · simp [layout, List.append_assoc]
  · simp [layout, moveRightCons, hr, List.reverse_append, List.map_append, List.append_assoc]
  · have hn : cfg.left.length = (cfg.left.reverse.map Sym.data).length := by simp
    rw [show List.drop 1 (Sym.data cfg.head :: (cfg.left.reverse.map Sym.data
        ++ [Sym.mark, Sym.data r1] ++ rs.map Sym.data))
      = cfg.left.reverse.map Sym.data ++ [Sym.mark, Sym.data r1] ++ rs.map Sym.data from rfl]
    simp only [hn, List.append_assoc, List.take_left]

/-- 对照：正序布局右移后左侧整块**原地不动**（前缀逐字相同）。 -/
theorem fwd_layout_stepRight_leftblock_fixed (cfg : SimCfg) (r1 : ℕ) (rs : List ℕ)
    (hr : cfg.right = r1 :: rs) :
    (tapeFwd (moveRightCons cfg r1 rs)).take cfg.left.length
      = (tapeFwd cfg).take cfg.left.length := by
  have h2 : tapeFwd (moveRightCons cfg r1 rs)
      = cfg.left.map Sym.data ++
          ([Sym.data cfg.head, Sym.mark, Sym.data r1] ++ rs.map Sym.data) := by
    simp [tapeFwd, moveRightCons, hr, List.map_append]
  have h3 : tapeFwd cfg
      = cfg.left.map Sym.data ++
          ([Sym.mark, Sym.data cfg.head] ++ (r1 :: rs).map Sym.data) := by
    simp [tapeFwd, hr, List.map_append]
  have hn : cfg.left.length = (cfg.left.map Sym.data).length := by simp
  rw [h2, h3, hn, List.take_left, List.take_left]

/-! ## 公理自检 -/

#print axioms parse_layout
#print axioms parse_some_layout
#print axioms layout_injective
#print axioms step_local
#print axioms tapeFwd_stepRight_local
#print axioms tapeFwd_stepLeft_local
#print axioms headPos_tapeFwd
#print axioms headPos_tapeFwd_right
#print axioms headPos_tapeFwd_left
#print axioms tapeFwd_length
#print axioms tapeFwd_stepRightBlank
#print axioms tapeFwd_stepLeftBlank
#print axioms rev_layout_stepRight_shifts
#print axioms fwd_layout_stepRight_leftblock_fixed

end TapeLayout
end PvsNP
