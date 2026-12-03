import PvsNP.ScannerStep
import PvsNP.BlockEncode

/-!
# N36 窗口桥：块串 ↔ 5 格窗（双向逐字往返）+ 6 格窗 + 定位机

`ScannerStep.lean`（N35）给的是**纯窗口**的一步核：`winCfg` 直接摆 5 格，
9 步算出 `outWin`。`BlockEncode.lean`（N32）给的是**块串**：`markOf c` 是
`Blk (Fin k) (Fin m) = Option (Fin k) × Fin m` 的一串，头块 `(some q, a)`。

本文件把两边接起来，三件事：

1. **翻译（块 ↔ 窗口）**。窗口 `[st q, sy b, sy a, sy c, sep]` 对应**三块**
   `[(none,b), (some q,a), (none,c)]`。证明双向逐字往返：
   `blkOfWin (winOfBlk bw) = some bw`（无条件）与
   `blkOfWin w = some bw → winOfBlk bw = w`（即「合法窗」上反向也成立），
   并给出 `winOfBlk` 单射、`blkOfWin` 在像上唯一。块串层同样：
   `bwOfBlks (blksOfBw bw) = some bw` 及反向。

2. **6 格窗**。5 格窗的硬伤（N35 文件头已点名）：`d = right` 时新右邻在窗外，
   只能填 `M.blank`。把窗加一格的**真实右邻** `d`（即 `[st q, sy b, sy a, sy c, sy d, sep]`），
   `d = right` 时新窗的 `o2/o3` 就是真的 `c/d`，只有第 4 格才落到窗外。
   闭式步数 **`run 11`**（`11 = 2*6 - 1`，字面常数），并证 10 步未停机（紧）。

3. **定位机**。`LocM` 在块串上从左往右扫，遇到头块 `(some q, _)` 就停在那一块上。
   闭式步数：**头块左边有 `n` 块 ⇒ 恰好 `n + 1` 步**（每块 1 步 + 末块停下那 1 步），
   即「字面常数 1 × 块数 + 1」。并在真实 `markOf c` 上给出推论：
   从 `markOf c` 出发 `c.left.length + 1` 步停在 `c` 的头块上。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件，未改任何既有文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

variable {k m : ℕ}

/-! ## §1 块 ↔ 窗口：三块一段与 5 格窗的双向翻译 -/

/-- 窗口对应的三块：左邻（无状态）、头块（带状态 `q`）、右邻（无状态）。
字母表是 `Fin m`，状态集是 `Fin k`（与 `Cell`/`Win5` 同一套参数）。 -/
structure BlkWin (k m : ℕ) where
  /-- 左邻符号 -/
  b : Fin m
  /-- 头块状态 -/
  q : Fin k
  /-- 头块符号 -/
  a : Fin m
  /-- 右邻符号 -/
  c : Fin m
  deriving DecidableEq, Repr

/-- 三块 → 5 格窗：`[st q, sy b, sy a, sy c, sep]`。 -/
def winOfBlk (bw : BlkWin k m) : Win5 k m :=
  { o0 := Cell.st bw.q
    o1 := Cell.sy bw.b
    o2 := Cell.sy bw.a
    o3 := Cell.sy bw.c
    o4 := Cell.sep }

/-- 单格读数：状态格读到 `q`。 -/
def asSt : Cell k m → Option (Fin k)
  | .st q => some q
  | _ => none

/-- 单格读数：数据格读到 `a`。 -/
def asSy : Cell k m → Option (Fin m)
  | .sy a => some a
  | _ => none

/-- 单格读数：分隔格读到 `()`。 -/
def asSep : Cell k m → Option Unit
  | .sep => some ()
  | _ => none

/-- 5 格窗 → 三块（形状不对就 `none`）。逐格按 `asSt / asSy / asSy / asSy / asSep` 解析。 -/
def blkOfWin (w : Win5 k m) : Option (BlkWin k m) :=
  Option.bind (asSt w.o0) fun q =>
    Option.bind (asSy w.o1) fun b =>
      Option.bind (asSy w.o2) fun a =>
        Option.bind (asSy w.o3) fun c =>
          Option.map (fun _ => ⟨b, q, a, c⟩) (asSep w.o4)

@[simp] theorem asSt_st (q : Fin k) : asSt (Cell.st q : Cell k m) = some q := rfl
@[simp] theorem asSy_sy (a : Fin m) : asSy (Cell.sy a : Cell k m) = some a := rfl
@[simp] theorem asSep_sep : asSep (Cell.sep : Cell k m) = some () := rfl

/-- 读数反过来定住格子：读到状态 `q` 的格子**就是** `st q`。 -/
theorem asSt_eq_some {c : Cell k m} {q : Fin k} (h : asSt c = some q) : c = .st q := by
  cases c <;> simp_all [asSt]

theorem asSy_eq_some {c : Cell k m} {a : Fin m} (h : asSy c = some a) : c = .sy a := by
  cases c <;> simp_all [asSy]

theorem asSep_eq_some {c : Cell k m} {u : Unit} (h : asSep c = some u) : c = .sep := by
  cases c <;> simp_all [asSep]

/-- **往返（正向，无条件）**：`blkOfWin (winOfBlk bw) = some bw`。 -/
theorem blkOfWin_winOfBlk (bw : BlkWin k m) : blkOfWin (winOfBlk bw) = some bw := by
  obtain ⟨b, q, a, c⟩ := bw
  simp [blkOfWin, winOfBlk, asSt, asSy, asSep]

/-- **往返（反向，在合法窗上）**：能解析成 `bw` 的窗**就是** `winOfBlk bw`。 -/
theorem winOfBlk_of_blkOfWin {w : Win5 k m} {bw : BlkWin k m}
    (h : blkOfWin w = some bw) : winOfBlk bw = w := by
  obtain ⟨b, q, a, c⟩ := bw
  simp only [blkOfWin, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨q', hq, b', hb, a', ha, c', hc, u, hu, hs⟩ := h
  cases hs
  have e0 : w.o0 = Cell.st q := asSt_eq_some hq
  have e1 : w.o1 = Cell.sy b := asSy_eq_some hb
  have e2 : w.o2 = Cell.sy a := asSy_eq_some ha
  have e3 : w.o3 = Cell.sy c := asSy_eq_some hc
  have e4 : w.o4 = Cell.sep := asSep_eq_some hu
  cases w with
  | mk o0 o1 o2 o3 o4 =>
    simp only at e0 e1 e2 e3 e4
    subst e0; subst e1; subst e2; subst e3; subst e4
    simp [winOfBlk]

/-- 两个方向的等式形式（`iff`）：`w` 是 `bw` 的窗 ⟺ 窗解析回 `bw`。 -/
theorem blkOfWin_eq_some_iff {w : Win5 k m} {bw : BlkWin k m} :
    blkOfWin w = some bw ↔ winOfBlk bw = w :=
  ⟨winOfBlk_of_blkOfWin, fun h => h ▸ blkOfWin_winOfBlk bw⟩

/-- `winOfBlk` 单射（窗口格逐字决定三块）。 -/
theorem winOfBlk_injective : Function.Injective (winOfBlk (k := k) (m := m)) := by
  intro x y h
  have hx := blkOfWin_winOfBlk x
  have hy := blkOfWin_winOfBlk y
  rw [h] at hx
  rw [hy] at hx
  exact (Option.some.inj hx).symm

/-- 「合法窗」= 能解析回三块的窗。 -/
def IsWin (w : Win5 k m) : Prop := ∃ bw, blkOfWin w = some bw

/-- 合法窗的解析结果唯一。 -/
theorem blkOfWin_unique {w : Win5 k m} {bw bw' : BlkWin k m}
    (h : blkOfWin w = some bw) (h' : blkOfWin w = some bw') : bw = bw' := by
  rw [h] at h'; exact Option.some.inj h'

/-! ### §1b 块串层：三块一段 ↔ 三块结构的往返 -/

/-- 三块结构 → 块串（长度恰 3）。 -/
def blksOfBw (bw : BlkWin k m) : List (Blk (Fin k) (Fin m)) :=
  [((none : Option (Fin k)), bw.b), (some bw.q, bw.a), ((none : Option (Fin k)), bw.c)]

/-- 块串 → 三块结构（必须**恰好**是 `[(none,_),(some _,_),(none,_)]` 三块）。 -/
def bwOfBlks : List (Blk (Fin k) (Fin m)) → Option (BlkWin k m)
  | [((none : Option (Fin k)), b), (some q, a), ((none : Option (Fin k)), c)] =>
      some ⟨b, q, a, c⟩
  | _ => none

/-- **块串往返（正向）**：`bwOfBlks (blksOfBw bw) = some bw`。 -/
theorem bwOfBlks_blksOfBw (bw : BlkWin k m) : bwOfBlks (blksOfBw bw) = some bw := by
  obtain ⟨b, q, a, c⟩ := bw
  rfl

/-- **块串往返（反向）**：解析回 `bw` 的块串**就是** `blksOfBw bw`。 -/
theorem blksOfBw_of_bwOfBlks {l : List (Blk (Fin k) (Fin m))} {bw : BlkWin k m}
    (h : bwOfBlks l = some bw) : blksOfBw bw = l := by
  rcases l with _ | ⟨x1, l1⟩
  · simp [bwOfBlks] at h
  · rcases l1 with _ | ⟨x2, l2⟩
    · simp [bwOfBlks] at h
    · rcases l2 with _ | ⟨x3, l3⟩
      · simp [bwOfBlks] at h
      · rcases l3 with _ | ⟨x4, l4⟩
        · obtain ⟨o1, a1⟩ := x1
          obtain ⟨o2, a2⟩ := x2
          obtain ⟨o3, a3⟩ := x3
          cases o1 <;> cases o2 <;> cases o3 <;> simp [bwOfBlks, blksOfBw] at h ⊢
          all_goals (try subst h; simp)
        · simp [bwOfBlks] at h

/-! ### §1c 块串 ↔ 窗口字母表：`cellsOfBlks`（状态格**提到最前**）

窗口 `winCfg` 的布局是 `[st q, sy b, sy a, sy c, sep]`：**状态格在最前**，
而 `sy b` 是头块的**左邻**。所以块串到窗口字母表不是「顺次摊开」，而是
「状态格全部提到最前 + 符号按原序 + 末尾一个 `sep`」。把这条 reshape 写成
`cellsOfBlks = stCells ++ syCells ++ [sep]`，就能**逐字**证明三块段摊开就是 5 格窗。
-/

/-- 所有状态格（提到最前）。 -/
def stCells : List (Blk (Fin k) (Fin m)) → List (Cell k m)
  | [] => []
  | ((none : Option (Fin k)), _) :: t => stCells t
  | (some q, _) :: t => Cell.st q :: stCells t

/-- 所有符号格（保序）。 -/
def syCells : List (Blk (Fin k) (Fin m)) → List (Cell k m)
  | [] => []
  | (_, a) :: t => Cell.sy a :: syCells t

/-- 块串 → 窗口字母表：`stCells ++ syCells ++ [sep]`。 -/
def cellsOfBlks (l : List (Blk (Fin k) (Fin m))) : List (Cell k m) :=
  stCells l ++ syCells l ++ [Cell.sep]

/-- 三块段摊开**就是** 5 格窗（逐字，`st` 在最前）。 -/
theorem cellsOfBlks_blksOfBw (bw : BlkWin k m) :
    cellsOfBlks (blksOfBw bw) = [Cell.st bw.q, Cell.sy bw.b, Cell.sy bw.a, Cell.sy bw.c, Cell.sep] := by
  obtain ⟨b, q, a, c⟩ := bw
  rfl

/-- 全无状态块 ⇒ `stCells` 是空的。 -/
theorem stCells_eq_nil {l : List (Blk (Fin k) (Fin m))} (h : ∀ x ∈ l, x.1 = none) :
    stCells l = [] := by
  induction l with
  | nil => simp [stCells]
  | cons x xs ih =>
    obtain ⟨o, s⟩ := x
    have hx : o = none := by simpa using h (o, s) (by simp)
    subst hx
    simpa [stCells] using ih (fun y hy => h y (by simp [hy]))

/-- 恰一个状态块（`pre`、`post` 都无状态）⇒ `stCells` 恰一格 `st q`。 -/
theorem stCells_single (pre : List (Blk (Fin k) (Fin m)))
    (hpre : ∀ x ∈ pre, x.1 = none) (q : Fin k) (a : Fin m)
    (post : List (Blk (Fin k) (Fin m))) (hpost : ∀ x ∈ post, x.1 = none) :
    stCells (pre ++ (some q, a) :: post) = [Cell.st q] := by
  induction pre with
  | nil => simp [stCells, stCells_eq_nil hpost]
  | cons x xs ih =>
    obtain ⟨o, s⟩ := x
    have hx : o = none := by simpa using hpre (o, s) (by simp)
    subst hx
    simpa [stCells] using ih (fun y hy => hpre y (by simp [hy]))

/-- 符号格数 = 块数。 -/
@[simp] theorem syCells_length (l : List (Blk (Fin k) (Fin m))) :
    (syCells l).length = l.length := by
  induction l with
  | nil => simp [syCells]
  | cons x xs ih => obtain ⟨o, s⟩ := x; simp [syCells, ih]

/-- 全无状态块：`|cells| = |blocks| + 1`（只多末尾一个 `sep`）。 -/
theorem cellsOfBlks_length_none (l : List (Blk (Fin k) (Fin m)))
    (h : ∀ x ∈ l, x.1 = none) :
    (cellsOfBlks l).length = l.length + 1 := by
  simp [cellsOfBlks, stCells_eq_nil h]

/-- 恰一个状态块：`|cells| = |blocks| + 2`（状态格 + `sep`）。 -/
theorem cellsOfBlks_length (pre : List (Blk (Fin k) (Fin m)))
    (hpre : ∀ x ∈ pre, x.1 = none) (q : Fin k) (a : Fin m)
    (post : List (Blk (Fin k) (Fin m))) (hpost : ∀ x ∈ post, x.1 = none) :
    (cellsOfBlks (pre ++ (some q, a) :: post)).length = pre.length + post.length + 3 := by
  have h1 := stCells_single pre hpre q a post hpost
  rw [cellsOfBlks, h1]
  simp [List.length_append]
  omega

/-- **落在 `markOf` 上**：窗口字母表的格数 = 块串格数 + 2（状态格 + `sep`）。 -/
theorem cellsOfBlks_markOf_length (c : Cfg (Fin k) (Fin m)) :
    (cellsOfBlks (markOf c)).length = c.space + 2 := by
  have h : markOf c =
      c.left.reverse.map (fun a => ((none : Option (Fin k)), a)) ++
        (some c.state, c.head) :: c.right.map (fun a => ((none : Option (Fin k)), a)) := rfl
  rw [h, cellsOfBlks_length _ (by
        intro x hx
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
        rfl) c.state c.head _ (by
        intro x hx
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
        rfl)]
  simp [Cfg.space]
  omega


/-! ### §1d 窗口 = `markOf` 上「头块左右三块」的切片（`padBlk` 补右尾）

`markOf c` 的布局：`left.reverse.map none ++ (some c.state, c.head) :: right.map none`。
左端补一个空白哨兵块后，第 `c.left.length` 位（0 起）正好是**最近的左邻**，
接着是头块、再接着是第一块右边。右侧不够 3 块时 `padBlk` 用 `(none, fb)` 补。
于是「在第 `i` 位切 3 块」这个操作就等于 `winOfBlk`/`blkOfWin` 那一对翻译。
-/

/-- 一般切片事实：`x :: (l ++ m)` 从第 `|l|` 位起就是 `m`。 -/
theorem drop_cons_append_succ {α : Type} (x : α) :
    ∀ (l m : List α), (x :: (l ++ m)).drop (l.length + 1) = m
  | [], m => by simp
  | a :: as, m => by
      simp [List.cons_append, Nat.add_assoc, drop_cons_append_succ]

/-- 在块串第 `i` 位切 3 块（右侧不足时由 `padBlk` 用 `(none, fb)` 补到 `i+3`）。 -/
def winAt (fb : Fin m) (l : List (Blk (Fin k) (Fin m))) (i : ℕ) : Option (BlkWin k m) :=
  bwOfBlks ((padBlk fb (i + 3) l).drop i |>.take 3)

/-- 左端加一个空白哨兵块，使「头块左边至少有一块」。 -/
def tapeBlks (fb : Fin m) (c : Cfg (Fin k) (Fin m)) : List (Blk (Fin k) (Fin m)) :=
  ((none : Option (Fin k)), fb) :: markOf c

/-- 拆开写法：`tapeBlks` 的长度 = 左带长 + 右带长 + 2。 -/
theorem tapeBlks_len (fb : Fin m) (st : Fin k) (hd : Fin m) (L R : List (Fin m)) :
    (tapeBlks fb (⟨st, L, hd, R⟩ : Cfg (Fin k) (Fin m))).length =
      L.length + 2 + R.length := by
  unfold tapeBlks
  rw [List.length_cons]
  have hm : (markOf (⟨st, L, hd, R⟩ : Cfg (Fin k) (Fin m))).length =
      L.length + 1 + R.length := by
    rw [markOf_length]
    unfold Cfg.space
    simp
  rw [hm]
  omega

/-- 拆开写法：第 `|L|` 位起正好是 `左邻 :: 头块 :: 右边`。 -/
theorem drop_tapeBlks (fb : Fin m) (st : Fin k) (hd : Fin m) (R : List (Fin m)) :
    ∀ (L : List (Fin m)),
      (tapeBlks fb (⟨st, L, hd, R⟩ : Cfg (Fin k) (Fin m))).drop L.length =
        ((none : Option (Fin k)), L.headD fb) ::
          ((some st, hd) :: R.map (fun a => ((none : Option (Fin k)), a)))
  | [] => by simp [tapeBlks, markOf]
  | a :: as => by
      have h : tapeBlks fb (⟨st, a :: as, hd, R⟩ : Cfg (Fin k) (Fin m))
          = ((none : Option (Fin k)), fb) ::
              (as.reverse.map (fun x => ((none : Option (Fin k)), x)) ++
                (((none : Option (Fin k)), a) :: ((some st, hd) ::
                  R.map (fun x => ((none : Option (Fin k)), x))))) := by
        simp [tapeBlks, markOf, List.reverse_cons, List.map_append]
      rw [h]
      rw [show (a :: as).length = as.length + 1 from rfl]
      rw [show as.length =
          (as.reverse.map (fun x => ((none : Option (Fin k)), x))).length from by
        simp only [List.length_map, List.length_reverse]]
      rw [drop_cons_append_succ]
      simp [List.headD]

/-- **窗口 = 头块处三块切片**（拆开写法）：第 `|L|` 位切 3 块 = `(左邻, 头块, 右邻)`。 -/
theorem winAt_tapeBlks (fb : Fin m) (st : Fin k) (hd : Fin m) (L R : List (Fin m)) :
    winAt fb (tapeBlks fb (⟨st, L, hd, R⟩ : Cfg (Fin k) (Fin m))) L.length =
      some ⟨L.headD fb, st, hd, R.headD fb⟩ := by
  unfold winAt
  simp only [padBlk]
  rw [List.drop_append_of_le_length (by rw [tapeBlks_len]; omega)]
  rw [drop_tapeBlks fb st hd R L]
  cases R with
  | nil =>
      have hk : (L.length + 3) -
          (tapeBlks fb (⟨st, L, hd, []⟩ : Cfg (Fin k) (Fin m))).length = 1 := by
        rw [tapeBlks_len]
        simp only [List.length_nil, Nat.add_zero]
        omega
      rw [hk]
      simp [bwOfBlks, List.headD, List.take, List.replicate]
  | cons r rs =>
      have hk : (L.length + 3) -
          (tapeBlks fb (⟨st, L, hd, r :: rs⟩ : Cfg (Fin k) (Fin m))).length = 0 := by
        rw [tapeBlks_len]
        simp only [List.length_cons]
        omega
      rw [hk, List.replicate_zero, List.append_nil]
      simp [bwOfBlks, List.headD, List.take]

/-- **落在真实 `markOf` 上的窗口**：在第 `c.left.length` 位切 3 块，
就是 `(最近左邻, 头块, 第一块右边)`，越界用 `fb` 补。 -/
theorem winAt_markOf (fb : Fin m) (c : Cfg (Fin k) (Fin m)) :
    winAt fb (tapeBlks fb c) c.left.length =
      some ⟨c.left.headD fb, c.state, c.head, c.right.headD fb⟩ := by
  obtain ⟨st, L, hd, R⟩ := c
  exact winAt_tapeBlks fb st hd L R

/-! ### §1e 数值证据（`#eval`，`k = m = 2`） -/

/- 三块 → 窗 → 三块：往返一次原样回来；形状不对的窗解析为 `none`。 -/
#eval blkOfWin (winOfBlk (⟨1, 0, 1, 0⟩ : BlkWin 2 2))
#eval blkOfWin (⟨Cell.sep, Cell.sep, Cell.sep, Cell.sep, Cell.sep⟩ : Win5 2 2)
#eval blkOfWin (⟨Cell.st 1, Cell.sy 0, Cell.sy 1, Cell.sy 0, Cell.sep⟩ : Win5 2 2)
/- 块串层：3 块、摊开 5 格。 -/
#eval (blksOfBw (⟨0, 1, 0, 1⟩ : BlkWin 2 2)).length
#eval cellsOfBlks (blksOfBw (⟨0, 1, 0, 1⟩ : BlkWin 2 2))
#eval (cellsOfBlks (blksOfBw (⟨0, 1, 0, 1⟩ : BlkWin 2 2))).length
/- `markOf` 切片：`c = ⟨state 1, left [0], head 1, right []⟩`，在第 1 位切 3 块，
右邻越界由 `padBlk` 补 `(none, 0)` ⇒ `some ⟨0,1,1,0⟩`。 -/
#eval winAt (0 : Fin 2) (tapeBlks (0 : Fin 2) (⟨1, [0], 1, []⟩ : Cfg (Fin 2) (Fin 2))) 1
#eval (tapeBlks (0 : Fin 2) (⟨1, [0], 1, []⟩ : Cfg (Fin 2) (Fin 2))).length

/-- 数值钉死：`markOf` 切片给出 `⟨0, 1, 1, 0⟩`（右邻是 `padBlk` 补的空白 `0`）。 -/
theorem winAt_toy :
    winAt (0 : Fin 2) (tapeBlks (0 : Fin 2) (⟨1, [0], 1, []⟩ : Cfg (Fin 2) (Fin 2))) 1
      = some (⟨0, 1, 1, 0⟩ : BlkWin 2 2) := by
  decide

/-- 数值钉死：三块 → 窗 → 三块的往返（`k = m = 2` 具体值）。 -/
theorem blkWin_toy :
    blkOfWin (winOfBlk (⟨1, 0, 1, 0⟩ : BlkWin 2 2)) = some (⟨1, 0, 1, 0⟩ : BlkWin 2 2) := by
  decide


/-! ## §2 6 格窗：加一格**真实右邻**，仍是字面闭式 `run 11`

窗口 `[st q, sy b, sy a, sy c, sy d, sep]`：`b` 左邻、`a` 头、`c` 右邻、`d` 右邻的右邻。
Δ 右移时新窗的 `o1/o2/o3 = a', c, d`——`c` 和 `d` 都是**读到的真值**，
只有第 4 格（新右邻的右邻）落到窗外。这是对 N35「右移后右邻必填 blank」的一步改进，
代价是窗口多一格、多 2 步（9 → 11）。左移时新左邻仍在窗外（对称的同一硬伤，未消除）。
-/

/-- 6 格窗口的输出形状。 -/
structure Win6 (k m : ℕ) where
  o0 : Cell k m
  o1 : Cell k m
  o2 : Cell k m
  o3 : Cell k m
  o4 : Cell k m
  o5 : Cell k m
  deriving DecidableEq, Repr

/-- 6 格核的状态（读相携带已读的 `(q,b,a,c,d)`，写相携带整窗输出）。 -/
inductive SQ6 (k m : ℕ) where
  | read0 : SQ6 k m
  | readL (q : Fin k) : SQ6 k m
  | readH (q : Fin k) (b : Fin m) : SQ6 k m
  | readR (q : Fin k) (b a : Fin m) : SQ6 k m
  | readR2 (q : Fin k) (b a c : Fin m) : SQ6 k m
  | readS (q : Fin k) (b a c d : Fin m) : SQ6 k m
  | w5 (w : Win6 k m) : SQ6 k m
  | w4 (w : Win6 k m) : SQ6 k m
  | w3 (w : Win6 k m) : SQ6 k m
  | w2 (w : Win6 k m) : SQ6 k m
  | w1 (w : Win6 k m) : SQ6 k m
  | done : SQ6 k m
  | bad : SQ6 k m
  deriving DecidableEq, Repr

/-- 6 格输出窗：`d = right` 时 `o1..o3 = a', c, d`（`c/d` 是真值），`o4 = blank`。 -/
def outWin6 (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c d : Fin m) : Win6 k m :=
  match M.δ q a with
  | (q', a', dir) =>
      let t : Fin m × Fin m × Fin m × Fin m :=
        match dir with
        | .right => (a', c, d, M.blank)
        | .left => (M.blank, b, a', c)
        | .stay => (b, a', c, d)
      { o0 := Cell.st q', o1 := Cell.sy t.1, o2 := Cell.sy t.2.1,
        o3 := Cell.sy t.2.2.1, o4 := Cell.sy t.2.2.2, o5 := Cell.sep }

/-- 6 格一步核的转移表（5 条读 + 6 条写回 + 兜底）。 -/
def deltaStep6 (M : TM (Fin k) (Fin m)) : SQ6 k m → Cell k m → SQ6 k m × Cell k m × Dir
  | .read0, .st q => (.readL q, .st q, .right)
  | .readL q, .sy b => (.readH q b, .sy b, .right)
  | .readH q b, .sy a => (.readR q b a, .sy a, .right)
  | .readR q b a, .sy c => (.readR2 q b a c, .sy c, .right)
  | .readR2 q b a c, .sy d => (.readS q b a c d, .sy d, .right)
  | .readS q b a c d, .sep =>
      let w := outWin6 M q b a c d
      (.w5 w, .sep, .left)
  | .w5 w, _ => (.w4 w, w.o4, .left)
  | .w4 w, _ => (.w3 w, w.o3, .left)
  | .w3 w, _ => (.w2 w, w.o2, .left)
  | .w2 w, _ => (.w1 w, w.o1, .left)
  | .w1 w, _ => (.done, w.o0, .stay)
  | .done, a => (.done, a, .stay)
  | .bad, a => (.bad, a, .stay)
  | _, a => (.bad, a, .stay)

/-- 6 格一步核（`inp` 是占位，入口是 `winCfg6`）。 -/
def ScanStep6 (M : TM (Fin k) (Fin m)) : TM (SQ6 k m) (Cell k m) where
  start := .read0
  accept := .done
  reject := .bad
  blank := .blank
  inp := fun _ => .blank
  δ := deltaStep6 M

/-- 起始 6 格窗口：头在状态格，右侧是 `b a c d sep`。 -/
def winCfg6 (l : List (Cell k m)) (q : Fin k) (b a c d : Fin m) (rest : List (Cell k m)) :
    Cfg (SQ6 k m) (Cell k m) :=
  ⟨.read0, l, .st q, .sy b :: .sy a :: .sy c :: .sy d :: .sep :: rest⟩

/-- 终止 6 格窗口：头回到格 0，状态 `done`，窗已改写。 -/
def winOut6 (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c d : Fin m)
    (l rest : List (Cell k m)) : Cfg (SQ6 k m) (Cell k m) :=
  let w := outWin6 M q b a c d
  ⟨.done, l, w.o0, [w.o1, w.o2, w.o3, w.o4, w.o5] ++ rest⟩

/-- **6 格主定理（字面闭式 `11 = 2*6 - 1`）**。 -/
theorem scanStep6_run (M : TM (Fin k) (Fin m)) (l rest : List (Cell k m))
    (q : Fin k) (b a c d : Fin m) :
    (ScanStep6 M).run 11 (winCfg6 l q b a c d rest) = winOut6 M q b a c d l rest := by
  generalize hd : M.δ q a = r
  obtain ⟨q', a', dir⟩ := r
  cases dir <;>
    simp [ScanStep6, deltaStep6, outWin6, winCfg6, winOut6, hd, TM.run, TM.step, TM.halted,
      TM.move]

/-- 10 步时的精确格局：还差最后一步（头已回格 0，状态 `w1`，格 0 仍是旧状态格）。 -/
theorem scanStep6_run_ten (M : TM (Fin k) (Fin m)) (l rest : List (Cell k m))
    (q : Fin k) (b a c d : Fin m) :
    (ScanStep6 M).run 10 (winCfg6 l q b a c d rest) =
      let w := outWin6 M q b a c d
      ⟨SQ6.w1 w, l, Cell.st q, [w.o1, w.o2, w.o3, w.o4, w.o5] ++ rest⟩ := by
  generalize hd : M.δ q a = r
  obtain ⟨q', a', dir⟩ := r
  cases dir <;>
    simp [ScanStep6, deltaStep6, outWin6, winCfg6, hd, TM.run, TM.step, TM.halted, TM.move]

/-- `11` 是**紧的**：10 步时状态还是 `w1`，未停机。 -/
theorem scanStep6_tight (M : TM (Fin k) (Fin m)) (l rest : List (Cell k m))
    (q : Fin k) (b a c d : Fin m) :
    ¬ (ScanStep6 M).halted ((ScanStep6 M).run 10 (winCfg6 l q b a c d rest)) := by
  rw [scanStep6_run_ten]
  simp [TM.halted, ScanStep6]

/-- 11 步后确实停机。 -/
theorem scanStep6_halted (M : TM (Fin k) (Fin m)) (l rest : List (Cell k m))
    (q : Fin k) (b a c d : Fin m) :
    (ScanStep6 M).halted ((ScanStep6 M).run 11 (winCfg6 l q b a c d rest)) := by
  rw [scanStep6_run]
  exact Or.inl rfl

/- `#eval`：`k = m = 2`，玩具 `δ`（同 N35：`(0,0)↦(1,1,R)`，`(0,1)↦(0,0,L)`，其余 stay）。
实例 A（右移）窗 `[st 0, sy 1, sy 0, sy 1, sy 1, sep]`：输出应为
`[st 1, sy 1, sy 1, sy 1, sy 0, sep]`——`c=1, d=1` 都是真值，只有第 4 格是 blank `0`。
与 N35 的 5 格窗（输出 `[st 1, sy 1, sy 1, sy 0, sep]`，`d` 位置只能是 blank）对照。 -/
#eval ((ScanStep6 toyM).run 11 (winCfg6 [] 0 1 0 1 1 [])).state
#eval ((ScanStep6 toyM).run 11 (winCfg6 [] 0 1 0 1 1 [])).head
#eval ((ScanStep6 toyM).run 11 (winCfg6 [] 0 1 0 1 1 [])).right
#eval ((ScanStep6 toyM).run 10 (winCfg6 [] 0 1 0 1 1 [])).state
#eval decide ((ScanStep6 toyM).halted ((ScanStep6 toyM).run 10 (winCfg6 [] 0 1 0 1 1 [])))
-- 实例 B（左移）窗 `[st 0, sy 1, sy 1, sy 1, sy 1, sep]`：输出 `[st 0, sy 0, sy 1, sy 0, sy 1, sep]`
#eval ((ScanStep6 toyM).run 11 (winCfg6 [] 0 1 1 1 1 [])).head
#eval ((ScanStep6 toyM).run 11 (winCfg6 [] 0 1 1 1 1 [])).right
-- 对照：N35 的 5 格窗在同样的右移输入上，右邻只能填 blank
#eval ((ScanStep toyM).run 9 (winCfg [] 0 1 0 1 [])).head
#eval ((ScanStep toyM).run 9 (winCfg [] 0 1 0 1 [])).right

/-- 实例 A 的等式形式（数字由这条钉死）：`11` 步、6 格、真实 `c=1, d=1`。 -/
theorem scanStep6_toy_right :
    (ScanStep6 toyM).run 11 (winCfg6 [] 0 1 0 1 1 []) =
      ⟨SQ6.done, [], Cell.st 1, [Cell.sy 1, Cell.sy 1, Cell.sy 1, Cell.sy 0, Cell.sep]⟩ := by
  decide

/-- 实例 B 的等式形式。 -/
theorem scanStep6_toy_left :
    (ScanStep6 toyM).run 11 (winCfg6 [] 0 1 1 1 1 []) =
      ⟨SQ6.done, [], Cell.st 0, [Cell.sy 0, Cell.sy 1, Cell.sy 0, Cell.sy 1, Cell.sep]⟩ := by
  decide

/-! ## §3 定位机：从块串左边扫到「状态块」，`n` 块 ⇒ 恰好 `n + 1` 步

`LocM` 把 `Cfg` 的带子当块串：每读一块，若 `(none, _)` 就右移一格继续，
若 `(some q, _)`（头块）就地停机（`hit` 是接受态）。`D.L x` 的「定位」腿就是这条：
步数 = 头块左边的块数 + 1，字面常数 1，乘块数。
-/

/-- 定位机状态：`scan` 扫、`hit` 找到、`bad` 永不进入（占位拒绝态）。 -/
inductive LQ (k m : ℕ) where
  | scan | hit | bad
  deriving DecidableEq, Repr

/-- 定位机转移表。 -/
def locDelta (fb : Fin m) : LQ k m → Blk (Fin k) (Fin m) → LQ k m × Blk (Fin k) (Fin m) × Dir
  | .scan, ((none : Option (Fin k)), a) => (.scan, ((none : Option (Fin k)), a), .right)
  | .scan, (some q, a) => (.hit, (some q, a), .stay)
  | .hit, x => (.hit, x, .stay)
  | .bad, x => (.bad, x, .stay)

/-- 定位机（`fb` 只用于 `blank`；永不写入空白块）。 -/
def LocM (fb : Fin m) : TM (LQ k m) (Blk (Fin k) (Fin m)) where
  start := .scan
  accept := .hit
  reject := .bad
  blank := ((none : Option (Fin k)), fb)
  inp := fun _ => ((none : Option (Fin k)), fb)
  δ := locDelta fb

/-- 把带子列表装成格局（头在第一个块；空表用 `fb`）。 -/
def tapeCfg {Q Γ : Type} (fb : Γ) (st : Q) (acc : List Γ) : List Γ → Cfg Q Γ
  | [] => ⟨st, acc, fb, []⟩
  | x :: xs => ⟨st, acc, x, xs⟩

/-- `run` 的展开式（`rfl`，方向与 `AskHang.run_succ` 相反）：
`run (n+1) c = run n (step c)`。 -/
theorem TM.run_succ_step {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.run n (M.step c) := rfl

/-- 普通块上的一步（`tapeCfg` 形态）：右移一格。 -/
theorem locM_step_none (fb : Fin m) (acc : List (Blk (Fin k) (Fin m))) (a : Fin m) :
    ∀ t : List (Blk (Fin k) (Fin m)),
      (LocM fb).step (tapeCfg ((none : Option (Fin k)), fb) .scan acc
          (((none : Option (Fin k)), a) :: t))
        = tapeCfg ((none : Option (Fin k)), fb) .scan (((none : Option (Fin k)), a) :: acc) t := by
  intro t
  cases t <;> simp [LocM, locDelta, TM.step, TM.halted, TM.move, tapeCfg]

/-- 头块上的一步：就地停机（`hit`）。 -/
theorem locM_step_some (fb : Fin m) (acc : List (Blk (Fin k) (Fin m)))
    (q : Fin k) (a : Fin m) (t : List (Blk (Fin k) (Fin m))) :
    (LocM fb).step (tapeCfg ((none : Option (Fin k)), fb) .scan acc ((some q, a) :: t))
      = ⟨.hit, acc, (some q, a), t⟩ := by
  simp [LocM, locDelta, TM.step, TM.halted, TM.move, tapeCfg]

/-- **定位机闭式步数**：头块左边有 `pre.length` 块 ⇒ 恰好 `pre.length + 1` 步，
停在头块上，左边 `pre` 原样（反向）留在 `left`。 -/
theorem loc_run_aux (fb : Fin m) :
    ∀ (pre : List (Blk (Fin k) (Fin m))) (q : Fin k) (a : Fin m)
      (post acc : List (Blk (Fin k) (Fin m))),
      (∀ x ∈ pre, x.1 = none) →
      (LocM fb).run (pre.length + 1)
          (tapeCfg ((none : Option (Fin k)), fb) .scan acc (pre ++ (some q, a) :: post))
        = ⟨.hit, pre.reverse ++ acc, (some q, a), post⟩
  | [], q, a, post, acc, _ => by
      simp [TM.run, locM_step_some]
  | x :: xs, q, a, post, acc, hpre => by
      obtain ⟨o, s⟩ := x
      have hx : o = none := by simpa using hpre (o, s) (by simp)
      subst hx
      have hxs : ∀ y ∈ xs, y.1 = none := fun y hy => hpre y (by simp [hy])
      have ih := loc_run_aux fb xs q a post (((none : Option (Fin k)), s) :: acc) hxs
      have hlen : ((((none : Option (Fin k)), s) :: xs)).length + 1 = (xs.length + 1) + 1 := by
        simp
      rw [hlen]
      rw [TM.run_succ_step]
      rw [List.cons_append]
      rw [locM_step_none]
      rw [ih]
      simp [List.reverse_cons]

/-- **落在真实 `markOf` 上**：从 `markOf c` 出发，`c.left.length + 1` 步后停在 `c` 的头块
`(some c.state, c.head)` 上，左边是 `c.left` 的块（最近邻在前）。 -/
theorem loc_run_markOf (fb : Fin m) (c : Cfg (Fin k) (Fin m)) :
    (LocM fb).run (c.left.length + 1)
        (tapeCfg ((none : Option (Fin k)), fb) .scan [] (markOf c))
      = ⟨.hit, c.left.map (fun a => ((none : Option (Fin k)), a)), (some c.state, c.head),
          c.right.map (fun a => ((none : Option (Fin k)), a))⟩ := by
  have h := loc_run_aux fb (c.left.reverse.map (fun a => ((none : Option (Fin k)), a)))
      c.state c.head (c.right.map (fun a => ((none : Option (Fin k)), a))) []
      (by
        intro y hy
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
        rfl)
  simpa [markOf, List.map_reverse] using h

/-- `#eval`：4 块的玩具带串，头块在第 3 块 ⇒ 3 步。 -/
def toyBlks : List (Blk (Fin 2) (Fin 2)) :=
  [((none : Option (Fin 2)), 1), ((none : Option (Fin 2)), 0), (some 0, 1),
    ((none : Option (Fin 2)), 1)]

#eval (LocM (0 : Fin 2)).run 3 (tapeCfg ((none : Option (Fin 2)), (0 : Fin 2)) .scan [] toyBlks)
#eval ((LocM (0 : Fin 2)).run 3 (tapeCfg ((none : Option (Fin 2)), (0 : Fin 2)) .scan [] toyBlks)).state
#eval ((LocM (0 : Fin 2)).run 3 (tapeCfg ((none : Option (Fin 2)), (0 : Fin 2)) .scan [] toyBlks)).left
#eval ((LocM (0 : Fin 2)).run 3 (tapeCfg ((none : Option (Fin 2)), (0 : Fin 2)) .scan [] toyBlks)).head

/-- 玩具带串的等式形式（3 步、停在 `(some 0, 1)`）。 -/
theorem loc_toy :
    (LocM (0 : Fin 2)).run 3 (tapeCfg ((none : Option (Fin 2)), (0 : Fin 2)) .scan [] toyBlks)
      = ⟨LQ.hit, [((none : Option (Fin 2)), 0), ((none : Option (Fin 2)), 1)], (some 0, 1),
          [((none : Option (Fin 2)), 1)]⟩ := by
  decide

/-- 真实 `Cfg`：`⟨0, [1,0], 1, [1]⟩`，头块左边 2 块 ⇒ 3 步；`#eval` 走 `markOf`。 -/
def toyC : Cfg (Fin 2) (Fin 2) := ⟨0, [1, 0], 1, [1]⟩

#eval (LocM (0 : Fin 2)).run (toyC.left.length + 1)
  (tapeCfg ((none : Option (Fin 2)), (0 : Fin 2)) .scan [] (markOf toyC))
#eval ((LocM (0 : Fin 2)).run (toyC.left.length + 1)
  (tapeCfg ((none : Option (Fin 2)), (0 : Fin 2)) .scan [] (markOf toyC))).state
#eval ((LocM (0 : Fin 2)).run (toyC.left.length + 1)
  (tapeCfg ((none : Option (Fin 2)), (0 : Fin 2)) .scan [] (markOf toyC))).head
#eval ((LocM (0 : Fin 2)).run (toyC.left.length + 1)
  (tapeCfg ((none : Option (Fin 2)), (0 : Fin 2)) .scan [] (markOf toyC))).left
#eval toyC.left.length + 1

/-- `markOf` 上的等式形式（`3 = 2 + 1` 步）。 -/
theorem loc_toyC :
    (LocM (0 : Fin 2)).run (toyC.left.length + 1)
        (tapeCfg ((none : Option (Fin 2)), (0 : Fin 2)) .scan [] (markOf toyC))
      = ⟨LQ.hit, [((none : Option (Fin 2)), 1), ((none : Option (Fin 2)), 0)], (some 0, 1),
          [((none : Option (Fin 2)), 1)]⟩ := by
  decide
end PvsNP

/-! ## 公理检查（§1） -/
#print axioms PvsNP.blkOfWin_winOfBlk
#print axioms PvsNP.winOfBlk_of_blkOfWin
#print axioms PvsNP.winOfBlk_injective
#print axioms PvsNP.bwOfBlks_blksOfBw
#print axioms PvsNP.blksOfBw_of_bwOfBlks
#print axioms PvsNP.cellsOfBlks_length_none
#print axioms PvsNP.cellsOfBlks_length
#print axioms PvsNP.cellsOfBlks_markOf_length
#print axioms PvsNP.drop_tapeBlks
#print axioms PvsNP.winAt_tapeBlks
#print axioms PvsNP.winAt_markOf
#print axioms PvsNP.winAt_toy
#print axioms PvsNP.blkWin_toy
#print axioms PvsNP.scanStep6_run
#print axioms PvsNP.scanStep6_run_ten
#print axioms PvsNP.scanStep6_tight
#print axioms PvsNP.scanStep6_halted
#print axioms PvsNP.scanStep6_toy_right
#print axioms PvsNP.scanStep6_toy_left
#print axioms PvsNP.loc_run_aux
#print axioms PvsNP.loc_run_markOf
#print axioms PvsNP.loc_toy
#print axioms PvsNP.loc_toyC
