import PvsNP.ScannerStep

/-!
# N41 指针布局：状态与头位置都放在**固定格**，带面长度与趟数无关

N40（`SlideWindow.lean`）把 `st`/`sep` 随头滑，一趟 17 步带长严格不变，
但**每趟吃掉移动方向 1 格**（`right` 吃 `post` 头、`left` 吃 `pre` 尾）：跑 `T` 趟
要预垫 `T` 格，而 `T` 到指数级 ⇒ 空间爆。那是真 trade-off，不是补证明能解决的。

本文件换布局，把「头在哪」显式写进**固定格**，数据区位置不动：

```
格 0            : st q                       （状态，固定）
格 1            : sep                        （状态区/标记区分界）
格 2+2i         : 指针标记格  one（头在这）/ zero
格 3+2i         : 数据格      sy a_i          （i = 0..n-1，固定 n 格）
格 2n+2         : sep                        （右端界）
```

带长 = `2n + 3`，**只依赖数据长度 n，与跑了多少趟无关**（这是与 N40 的根本区别：
N40 的带长随趟数线性涨，这里不涨）。

一个「模拟步」（= 一趟）的物理相位（从格 0 出发、回格 0，全部位置固定）：

```
1 步  读 st q → 右行到 sep
1 步  过 sep 进标记区
2n 步 每对 (标记格, 数据格) 走 2 步；遇 one 就是指针所在对
9 步  在第 p 对做本步：读 a、算 δ、写 a'、把 one 搬到 p±1（三方向同一路线、等长）
       —— 沿路顺手把 T_{p-1}、T_p、T_{p+1} 三格按方向改写
2n-p-3 步 右行到右端 sep（`dn` 相：见 sep 即停，不再看标记）
1 步  掉头
2n+1 步 左行回格 0，落格 0 时写 st q'（`rt` 相：见 st 即停）
```

求和 = `4n + 11`（`n` 的闭式，与指针位置 `p` **无关** —— 每步都要把带面扫一遍，
所以 `a*n+b` 是这套布局的自然代价，不是上界）。

## 与 N40 的差别（一句话）

| | 带长 | 一趟步数 | 每趟消耗 |
|---|---|---|---|
| N40 滑窗 | `pre + 6 + post`，**每趟 ±1** | 17 | 移动方向 1 格 |
| N41 指针 | `2n + 3`，**恒定** | `4n + 11` | 0 格 |

## 诚实的边界（不是缺陷掩盖）

* **标记格用 `sy one` / `sy zero`，数据符号必须避开这两个值**（`hdat` 前提）。
  这是「一拍一数据」交错布局的必然要求；N40 用 `sep`/`st` 当界标也是同类做法。
* **两端的指针位置要垫格**：`0 < p` 且 `p + 1 < n`（否则搬 one 时会写到 sep 上 →
  掉 `bad`）。和 N40 §6「两端各垫 1 格」是同一件事，只是这里垫的是**数据格**、
  而且**不需要每趟新垫**。
* 「扫到指针位置」不需要临时格：标记格 `one`/`zero` 就是指针的物理位置，
  机器靠「遇到 one 就是它」定位，**不需要在状态里数到 p**（这是选交错布局的原因）。
  三条临时改写（`T_{p-1}/T_p/T_{p+1}`）都写在**已有的**标记格上，不占新格。
* 步数 `4n+11` 与 `p` 无关、与 `δ` 的方向无关（三方向同一条改写路线，只是写入值不同）。

口径：零 sorry / 零 admit / 零新增 axiom；`ptrM` 是真 `TM`（`δ` 逐条写死，不是 Prop 接口）；
只新建本文件；`#eval` 用 `k = m = 2` 的实体机器跑。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace PvsNP

noncomputable section

variable {k m : ℕ}

/-! ## §1 机器状态与转移表（具名，逐条写死） -/

/-- `ptrM` 的状态。

* `home`：趟首/趟末，头在格 0 的 `st q` 上（**不是**停机态，所以能连着跑趟）。
* `r0 q`：刚从格 0 右移一格，站在 sep 上。
* `sc q`：右行找标记，站在**标记格**上。
* `sk q`：右行找标记，站在**数据格**上（这一对不是指针）。
* `at q`：站在指针那一对的数据格上（要读符号、算 δ）。
* `fx q' d` / `g0..g7 q' d`：在指针那一对附近搬标记（三方向同一条路线，8 步）。
* `dn q'`：本步已做完，右行扫到右端 sep（不看标记）。
* `tn q'`：在右端 sep 上掉头。
* `rt q'`：左行回格 0，落格 0 时写 `st q'`。
* `bad`：布局不符（越界等）。
-/
inductive PtrQ (k m : ℕ) where
  | home : PtrQ k m
  | r0 (q : Fin k) : PtrQ k m
  | sc (q : Fin k) : PtrQ k m
  | sk (q : Fin k) : PtrQ k m
  | at (q : Fin k) : PtrQ k m
  | fx (q : Fin k) (d : Dir) : PtrQ k m
  | g0 (q : Fin k) (d : Dir) : PtrQ k m
  | g1 (q : Fin k) (d : Dir) : PtrQ k m
  | g2 (q : Fin k) (d : Dir) : PtrQ k m
  | g3 (q : Fin k) (d : Dir) : PtrQ k m
  | g4 (q : Fin k) (d : Dir) : PtrQ k m
  | g5 (q : Fin k) (d : Dir) : PtrQ k m
  | g6 (q : Fin k) (d : Dir) : PtrQ k m
  | g7 (q : Fin k) (d : Dir) : PtrQ k m
  | dn (q : Fin k) : PtrQ k m
  | rt (q : Fin k) : PtrQ k m
  | bad : PtrQ k m
  deriving DecidableEq, Repr

/-- 搬标记时写在 `T_p` 上的值：`stay` 保留 `one`，其余抹成 `zero`。 -/
def tAt (one zero : Fin m) (d : Dir) : Cell k m :=
  if d = Dir.stay then Cell.sy one else Cell.sy zero

/-- 搬标记时写在 `T_{p-1}` 上的值：`left` 时立 `one`，其余写 `zero`（无变化）。 -/
def tL (one zero : Fin m) (d : Dir) : Cell k m :=
  if d = Dir.left then Cell.sy one else Cell.sy zero

/-- 搬标记时写在 `T_{p+1}` 上的值：`right` 时立 `one`，其余写 `zero`（无变化）。 -/
def tR (one zero : Fin m) (d : Dir) : Cell k m :=
  if d = Dir.right then Cell.sy one else Cell.sy zero

/-- 三个搬标记写入值都是 `sy`。 -/
theorem tAt_sy (one zero : Fin m) (d : Dir) :
    tAt (k := k) one zero d = Cell.sy (if d = Dir.stay then one else zero) := by
  rw [tAt]; split <;> rfl

theorem tL_sy (one zero : Fin m) (d : Dir) :
    tL (k := k) one zero d = Cell.sy (if d = Dir.left then one else zero) := by
  rw [tL]; split <;> rfl

theorem tR_sy (one zero : Fin m) (d : Dir) :
    tR (k := k) one zero d = Cell.sy (if d = Dir.right then one else zero) := by
  rw [tR]; split <;> rfl

/-- 转移表。位置：格 0 = `st`，格 1 = `sep`，之后一拍一数据交错。
搬标记的 8 步（`fx → g0 → … → g7`）对三个方向**走同一条路**，只在写入值上分叉：
`D_p → T_p → D_{p-1} → T_{p-1} → D_{p-1} → T_p → D_p → T_{p+1} → D_{p+1}`。 -/
def ptrDelta (M : TM (Fin k) (Fin m)) (one zero : Fin m) :
    PtrQ k m → Cell k m → PtrQ k m × Cell k m × Dir
  | .home, .st q => (.r0 q, .st q, .right)
  | .r0 q, .sep => (.sc q, .sep, .right)
  | .sc q, .sy b => if b = one then (.at q, .sy b, .right) else (.sk q, .sy b, .right)
  | .sk q, c => (.sc q, c, .right)
  | .at q, .sy a =>
      match M.δ q a with
      | (q', a', d) => (.fx q' d, .sy a', .left)
  | .fx q' d, c => (.g0 q' d, tAt one zero d, .right)
  | .g0 q' d, c => (.g1 q' d, c, .left)
  | .g1 q' d, c => (.g2 q' d, c, .left)
  | .g2 q' d, c => (.g3 q' d, c, .left)
  | .g3 q' d, c => (.g4 q' d, tL one zero d, .right)
  | .g4 q' d, c => (.g5 q' d, c, .right)
  | .g5 q' d, c => (.g6 q' d, tAt one zero d, .right)
  | .g6 q' d, c => (.g7 q' d, c, .right)
  | .g7 q' d, c => (.dn q', tR one zero d, .right)
  | .dn q', c => if c = Cell.sep then (.rt q', c, .stay) else (.dn q', c, .right)
  | .rt q', c => if (∃ s, c = Cell.st s) then (.home, Cell.st q', .stay)
    else (.rt q', c, .left)
  | .bad, c => (.bad, c, .stay)
  | _, c => (.bad, c, .stay)

/-- 指针机本体：状态格固定格 0，标记格交错在数据格左侧，数据区长度不变。 -/
def ptrM (M : TM (Fin k) (Fin m)) (one zero : Fin m) : TM (PtrQ k m) (Cell k m) where
  start := .home
  accept := .bad
  reject := .bad
  blank := .blank
  inp := fun _ => .blank
  δ := ptrDelta M one zero

/-! ## §2 布局 -/

/-- 一拍一数据：`[zero, d0, zero, d1, …]`。 -/
def pairCells (zero : Fin m) (l : List (Fin m)) : List (Cell k m) :=
  l.flatMap (fun x => [Cell.sy zero, Cell.sy x])

/-- 带面（不含格 0）：
`sep :: pairCells pre ++ [one, a] ++ pairCells suf ++ [sep]`，
其中 `pre` 是头左边的数据、`a` 是头下的数据、`suf` 是头右边的数据。 -/
def ptrTape (zero one : Fin m) (pre : List (Fin m)) (a : Fin m) (suf : List (Fin m)) :
    List (Cell k m) :=
  Cell.sep :: (pairCells zero pre ++ Cell.sy one :: Cell.sy a
    :: (pairCells zero suf ++ [Cell.sep]))

/-- 趟首/趟末格局：头在格 0 的 `st q` 上，左带空，右带是 `ptrTape`。 -/
def ptrCfg (zero one : Fin m) (pre : List (Fin m)) (q : Fin k) (a : Fin m)
    (suf : List (Fin m)) : Cfg (PtrQ k m) (Cell k m) :=
  ⟨.home, [], Cell.st q, ptrTape zero one pre a suf⟩

/-- 带长（与 `Cfg.space` 同一定义，自带一份以免依赖别的文件）。 -/
def ptrLen {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + 1 + c.right.length

/-- **带长闭式**：`2n + 3`，`n = pre.length + 1 + suf.length`。只依赖 `n`。 -/
theorem ptrCfg_len (zero one : Fin m) (pre : List (Fin m)) (q : Fin k) (a : Fin m)
    (suf : List (Fin m)) :
    ptrLen (ptrCfg zero one pre q a suf) = 2 * (pre.length + 1 + suf.length) + 3 := by
  simp [ptrCfg, ptrTape, ptrLen, pairCells, List.length_flatMap, List.length_append,
    List.length_cons, List.length_nil]
  omega

/-! ## §3 相位引理（逐段 `run`，全部是字面常数 / 列表长度的闭式） -/

/-- `run` 的加法律。 -/
theorem ptr_run_add (M : TM (PtrQ k m) (Cell k m)) (n₁ n₂ : ℕ)
    (c : Cfg (PtrQ k m) (Cell k m)) :
    M.run (n₁ + n₂) c = M.run n₂ (M.run n₁ c) := by
  induction n₁ generalizing c with
  | zero => simp [TM.run]
  | succ n ih => rw [Nat.succ_add]; simp only [TM.run]; rw [ih]

/-- **起步 2 步**：`home` 读 `st q` 右移过 sep（`r0`），再右移一格站到头一格上。 -/
theorem ptr_start (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q : Fin k)
    (l : List (Cell k m)) (c0 : Cell k m) (rest : List (Cell k m)) :
    (ptrM M one zero).run 2 ⟨PtrQ.home, l, Cell.st q, Cell.sep :: c0 :: rest⟩
      = ⟨PtrQ.sc q, Cell.sep :: Cell.st q :: l, c0, rest⟩ := by
  simp [ptrM, ptrDelta, TM.run, TM.step, TM.halted, TM.move]

/-- **右行找标记**：站着头一格的标记格（`.sy zero`），把 `dl` 的每一对
（标记格 + 数据格）都走掉，共 `2·|dl|` 步，停在标记区的下一格 `s` 上。 -/
theorem ptr_scan (M : TM (Fin k) (Fin m)) (one zero : Fin m) (hzo : zero ≠ one)
    (q : Fin k) (l : List (Cell k m)) (dl : List (Fin m)) (hne : dl ≠ [])
    (s : Cell k m) (rest : List (Cell k m)) :
    (ptrM M one zero).run (2 * dl.length)
        ⟨PtrQ.sc q, l, Cell.sy zero, (pairCells zero dl).tail ++ s :: rest⟩
      = ⟨PtrQ.sc q, (pairCells zero dl).reverse ++ l, s, rest⟩ := by
  induction dl generalizing l with
  | nil => exact absurd rfl hne
  | cons d dl' ih =>
    cases dl' with
    | nil =>
      have hexp : (pairCells (k := k) zero [d]).tail = [Cell.sy (k := k) d] := by
        simp [pairCells]
      rw [hexp]
      simp [pairCells, ptrM, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hzo]
    | cons d1 ds =>
      have e : 2 * (d :: d1 :: ds).length = 2 + 2 * (d1 :: ds).length := by
        simp only [List.length_cons]; omega
      have hexp : (pairCells (k := k) zero (d :: d1 :: ds)).tail
          = (Cell.sy (k := k) d) :: pairCells (k := k) zero (d1 :: ds) := by
        simp [pairCells, List.flatMap_cons]
      have hpc : pairCells (k := k) zero (d1 :: ds)
          = (Cell.sy (k := k) zero) :: (pairCells (k := k) zero (d1 :: ds)).tail := by
        simp [pairCells, List.flatMap_cons]
      rw [e, ptr_run_add, hexp]
      have h2 : (ptrM M one zero).run 2
          ⟨PtrQ.sc q, l, Cell.sy zero, Cell.sy d :: pairCells zero (d1 :: ds) ++ s :: rest⟩
          = ⟨PtrQ.sc q, Cell.sy d :: Cell.sy zero :: l, Cell.sy zero,
            (pairCells zero (d1 :: ds)).tail ++ s :: rest⟩ := by
        rw [hpc]
        simp [ptrM, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hzo]
      have hrev : (pairCells (k := k) zero (d :: d1 :: ds)).reverse
          = (pairCells (k := k) zero (d1 :: ds)).reverse ++ [(Cell.sy (k := k) d),
              Cell.sy zero] := by
        simp [pairCells, List.flatMap_cons, List.append_assoc]
      rw [h2, ih (l := Cell.sy d :: Cell.sy zero :: l) (by simp), hrev]
      simp [List.append_assoc]

/-- **本步动作 11 步**（三个方向同一条路线）：读 `a`、算 `δ`、写 `a'`，
再沿 `T_p → D_{p-1} → T_{p-1} → D_{p-1} → T_p → D_p → T_{p+1} → D_{p+1}`
把标记搬一格（`stay` 不动、`right` 立到右、`left` 立到左）。 -/
theorem ptr_act (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q q' : Fin k)
    (a a' : Fin m) (dir : Dir) (z : Fin m) (c : Fin m) (l2 : List (Cell k m))
    (rest : List (Cell k m)) (hδ : M.δ q a = (q', a', dir)) :
    (ptrM M one zero).run 11
        ⟨PtrQ.sc q, Cell.sy z :: Cell.sy zero :: l2, Cell.sy one,
          Cell.sy a :: Cell.sy zero :: Cell.sy c :: rest⟩
      = ⟨PtrQ.dn q',
          tR one zero dir :: Cell.sy a' :: tAt one zero dir :: Cell.sy z
            :: tL one zero dir :: l2,
          Cell.sy c, rest⟩ := by
  cases dir <;>
    simp [ptrM, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hδ, tAt, tL, tR]

/-- **右行收尾**：`dn` 相不看标记，一路右行到右端 sep，再原地转成 `rt`（`stay`）。 -/
theorem ptr_dn (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q' : Fin k)
    (l : List (Cell k m)) (c : Cell k m) (more : List (Cell k m))
    (hc : c ≠ Cell.sep) (hmore : ∀ x ∈ more, x ≠ Cell.sep) (r : List (Cell k m)) :
    (ptrM M one zero).run (more.length + 2)
        ⟨PtrQ.dn q', l, c, more ++ Cell.sep :: r⟩
      = ⟨PtrQ.rt q', more.reverse ++ c :: l, Cell.sep, r⟩ := by
  induction more generalizing c l with
  | nil =>
    simp [ptrM, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hc]
  | cons x more ih =>
    have e : (x :: more).length + 2 = 1 + (more.length + 2) := by
      simp only [List.length_cons]; omega
    rw [e, ptr_run_add]
    have h1 : (ptrM M one zero).run 1
        ⟨PtrQ.dn q', l, c, x :: more ++ Cell.sep :: r⟩
        = ⟨PtrQ.dn q', c :: l, x, more ++ Cell.sep :: r⟩ := by
      simp [ptrM, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hc]
    rw [h1, ih (c := x) (l := c :: l)
      (hc := hmore x (by simp))
      (hmore := by intro y hy; exact hmore y (List.mem_cons_of_mem x hy))]
    simp

/-- **左行归位**：`rt` 相一路左行，落格 0 的 `st` 时写 `st q'` 并回到 `home`。 -/
theorem ptr_ret (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q' : Fin k) (s : Fin k)
    (X : List (Cell k m)) (b : Cell k m) (r : List (Cell k m))
    (hb : ∀ s', b ≠ Cell.st s') (hX : ∀ x ∈ X, ∀ s', x ≠ Cell.st s') :
    (ptrM M one zero).run (X.length + 2) ⟨PtrQ.rt q', X ++ [Cell.st s], b, r⟩
      = ⟨PtrQ.home, [], Cell.st q', X.reverse ++ b :: r⟩ := by
  induction X generalizing b r with
  | nil =>
    simp [ptrM, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hb]
  | cons x X ih =>
    have e : (x :: X).length + 2 = 1 + (X.length + 2) := by
      simp only [List.length_cons]; omega
    rw [e, ptr_run_add]
    have h1 : (ptrM M one zero).run 1 ⟨PtrQ.rt q', x :: X ++ [Cell.st s], b, r⟩
        = ⟨PtrQ.rt q', X ++ [Cell.st s], x, b :: r⟩ := by
      simp [ptrM, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hb]
    rw [h1, ih (b := x) (r := b :: r) (hb := hX x (by simp))
      (hX := by intro y hy; exact hX y (List.mem_cons_of_mem x hy))]
    simp


/-! ## §4 一趟 = `4n + 14` 步，带长严格不变 -/

/-- `pairCells` 非空时以标记格 `zero` 开头。 -/
theorem ptr_pairCells_cons (zero : Fin m) (dl : List (Fin m)) (hne : dl ≠ []) :
    pairCells (k := k) zero dl = Cell.sy zero :: (pairCells (k := k) zero dl).tail := by
  cases dl with
  | nil => exact absurd rfl hne
  | cons d ds => simp [pairCells, List.flatMap_cons]


/-- `pairCells` 的长度是 `2|dl|`。 -/
theorem ptr_pairCells_len (zero : Fin m) (dl : List (Fin m)) :
    (pairCells (k := k) zero dl).length = 2 * dl.length := by
  induction dl with
  | nil => simp [pairCells]
  | cons d ds ih =>
    have h : pairCells (k := k) zero (d :: ds)
        = (Cell.sy zero :: Cell.sy d :: ([] : List (Cell k m)))
          ++ pairCells (k := k) zero ds := rfl
    rw [h]
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- `pairCells` 里的格子全是 `sy`。 -/
theorem ptr_mem_pairCells (zero : Fin m) (dl : List (Fin m)) :
    ∀ x ∈ pairCells (k := k) zero dl, ∃ a, x = Cell.sy a := by
  induction dl with
  | nil => intro x hx; simp [pairCells] at hx
  | cons d ds ih =>
    intro x hx
    have hh : pairCells (k := k) zero (d :: ds)
        = (Cell.sy zero :: Cell.sy d :: ([] : List (Cell k m)))
          ++ pairCells (k := k) zero ds := rfl
    rw [hh, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with h1 | h2
      · subst h1; exact ⟨zero, rfl⟩
      · subst h2; exact ⟨d, rfl⟩
    · exact ih x hx

/-- `sy` 格不是 `st` 格。 -/
theorem ptr_sy_ne_st (a : Fin m) : ∀ s' : Fin k, Cell.sy a ≠ Cell.st s' := by
  intro s' h; simp at h

/-- `sy` 格不是 `sep` 格。 -/
theorem ptr_sy_ne_sep (a : Fin m) : (Cell.sy a : Cell k m) ≠ Cell.sep := by
  intro h; simp at h

/-- `sep` 格不是 `st` 格。 -/
theorem ptr_sep_ne_st : ∀ s' : Fin k, (Cell.sep : Cell k m) ≠ Cell.st s' := by
  intro s' h; simp at h

/-- `pairCells` 里没有 `st` 格。 -/
theorem ptr_noSt_pairCells (zero : Fin m) (dl : List (Fin m)) :
    ∀ x ∈ pairCells (k := k) zero dl, ∀ s', x ≠ Cell.st s' := by
  intro x hx s'
  obtain ⟨a, rfl⟩ := ptr_mem_pairCells zero dl x hx
  exact ptr_sy_ne_st a s'

/-- 「不是 `st` 格」对 `++` 封闭。 -/
theorem ptr_noSt_append {L₁ L₂ : List (Cell k m)}
    (h₁ : ∀ x ∈ L₁, ∀ s', x ≠ Cell.st s') (h₂ : ∀ x ∈ L₂, ∀ s', x ≠ Cell.st s') :
    ∀ x ∈ L₁ ++ L₂, ∀ s', x ≠ Cell.st s' := by
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with h | h
  · exact h₁ x h
  · exact h₂ x h

/-- 「不是 `st` 格」对 `reverse` 封闭。 -/
theorem ptr_noSt_reverse {L : List (Cell k m)}
    (h : ∀ x ∈ L, ∀ s', x ≠ Cell.st s') : ∀ x ∈ L.reverse, ∀ s', x ≠ Cell.st s' := by
  intro x hx
  rw [List.mem_reverse] at hx
  exact h x hx

/-- 起步 2 步（直接对接 `ptrTape` 的形状）。 -/
theorem ptr_start_tape (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q : Fin k)
    (dl : List (Fin m)) (hne : dl ≠ []) (rest' : List (Cell k m)) :
    (ptrM M one zero).run 2
        ⟨PtrQ.home, [], Cell.st q, Cell.sep :: (pairCells zero dl ++ rest')⟩
      = ⟨PtrQ.sc q, [Cell.sep, Cell.st q], Cell.sy zero,
          (pairCells zero dl).tail ++ rest'⟩ := by
  rw [ptr_pairCells_cons zero dl hne]
  simp [ptrM, ptrDelta, TM.run, TM.step, TM.halted, TM.move]


/-- 三个搬标记写入值都不是 `st` 格。 -/
theorem tAt_ne_st (one zero : Fin m) (d : Dir) :
    ∀ s' : Fin k, tAt (k := k) one zero d ≠ Cell.st s' := by
  intro s' h
  unfold tAt at h
  split at h <;> simp at h

theorem tL_ne_st (one zero : Fin m) (d : Dir) :
    ∀ s' : Fin k, tL (k := k) one zero d ≠ Cell.st s' := by
  intro s' h
  unfold tL at h
  split at h <;> simp at h

theorem tR_ne_st (one zero : Fin m) (d : Dir) :
    ∀ s' : Fin k, tR (k := k) one zero d ≠ Cell.st s' := by
  intro s' h
  unfold tR at h
  split at h <;> simp at h

/-- 归位后带面 = 新布局的带面（纯列表恒等式）。 -/
theorem ptr_xrev (zero one : Fin m) (preL : List (Fin m)) (z a' c : Fin m)
    (suf' : List (Fin m)) (dir : Dir) :
    (((pairCells zero suf').reverse ++ [Cell.sy c, tR one zero dir, Cell.sy a',
        tAt one zero dir, Cell.sy z, tL one zero dir] ++ (pairCells zero preL).reverse
          ++ [Cell.sep] : List (Cell k m))).reverse ++ [Cell.sep]
      = [Cell.sep] ++ pairCells zero preL
          ++ [tL one zero dir, Cell.sy z, tAt one zero dir, Cell.sy a',
              tR one zero dir, Cell.sy c] ++ pairCells zero suf' ++ [Cell.sep] := by
  simp [List.reverse_append, List.reverse_reverse, List.append_assoc]

/-- 一步后的新格局（三个方向统一入口）。 -/
def ptrNew (zero one : Fin m) (preL : List (Fin m)) (z a' c : Fin m)
    (suf' : List (Fin m)) (q' : Fin k) (dir : Dir) : Cfg (PtrQ k m) (Cell k m) :=
  match dir with
  | .stay => ptrCfg zero one (preL ++ [z]) q' a' (c :: suf')
  | .right => ptrCfg zero one (preL ++ [z] ++ [a']) q' c suf'
  | .left => ptrCfg zero one preL q' z (a' :: c :: suf')

/-- 三种方向各自的新格局（收尾用）。 -/
theorem ptr_final_eq (zero one : Fin m) (preL : List (Fin m)) (z a' c : Fin m)
    (suf' : List (Fin m)) (q' : Fin k) (dir : Dir) :
    (⟨PtrQ.home, [], Cell.st q',
        [Cell.sep] ++ pairCells zero preL
          ++ [tL one zero dir, Cell.sy z, tAt one zero dir, Cell.sy a',
              tR one zero dir, Cell.sy c] ++ pairCells zero suf' ++ [Cell.sep]⟩
      : Cfg (PtrQ k m) (Cell k m)) = ptrNew zero one preL z a' c suf' q' dir := by
  cases dir <;>
    simp [ptrNew, ptrCfg, ptrTape, pairCells, tAt, tL, tR, List.flatMap_append,
      List.append_assoc]

/-- **一个模拟步**：`4n+14` 步（`n = |preL| + 2 + |suf'|` 是数据格数），
带面长度为 `2n+3`（不随趟数变），指针标记随 `δ` 搬一格。 -/
theorem ptr_step (M : TM (Fin k) (Fin m)) (one zero : Fin m) (hzo : zero ≠ one)
    (preL : List (Fin m)) (z a c : Fin m) (suf' : List (Fin m)) (q q' : Fin k)
    (a' : Fin m) (dir : Dir) (hδ : M.δ q a = (q', a', dir)) :
    (ptrM M one zero).run (4 * (preL.length + suf'.length) + 26)
      (ptrCfg zero one (preL ++ [z]) q a (c :: suf'))
    = ptrNew zero one preL z a' c suf' q' dir := by
  set c1 := (⟨PtrQ.sc q, [Cell.sep, Cell.st q], Cell.sy zero,
      (pairCells zero (preL ++ [z])).tail
        ++ (Cell.sy one :: Cell.sy a :: (pairCells zero (c :: suf') ++ [Cell.sep]))⟩
      : Cfg (PtrQ k m) (Cell k m)) with hc1
  set c2 := (⟨PtrQ.sc q,
      (pairCells zero (preL ++ [z])).reverse ++ [Cell.sep, Cell.st q], Cell.sy one,
      Cell.sy a :: (pairCells zero (c :: suf') ++ [Cell.sep])⟩
      : Cfg (PtrQ k m) (Cell k m)) with hc2
  set c3 := (⟨PtrQ.dn q',
      tR one zero dir :: Cell.sy a' :: tAt one zero dir :: Cell.sy z
        :: tL one zero dir :: ((pairCells zero preL).reverse ++ [Cell.sep, Cell.st q]),
      Cell.sy c, (pairCells zero suf' ++ [Cell.sep])⟩
      : Cfg (PtrQ k m) (Cell k m)) with hc3
  set X := ((pairCells zero suf').reverse ++ [Cell.sy c, tR one zero dir, Cell.sy a',
      tAt one zero dir, Cell.sy z, tL one zero dir] ++ (pairCells zero preL).reverse
        ++ [Cell.sep] : List (Cell k m)) with hX
  set c4 := (⟨PtrQ.rt q', (pairCells zero suf').reverse ++ Cell.sy c
        :: (tR one zero dir :: Cell.sy a' :: tAt one zero dir :: Cell.sy z
            :: tL one zero dir :: ((pairCells zero preL).reverse ++ [Cell.sep, Cell.st q])),
      Cell.sep, ([] : List (Cell k m))⟩ : Cfg (PtrQ k m) (Cell k m)) with hc4
  set c5 := (⟨PtrQ.home, [], Cell.st q', X.reverse ++ Cell.sep :: ([] : List (Cell k m))⟩
    : Cfg (PtrQ k m) (Cell k m)) with hc5
  -- 相位 1：2 步
  have s1 : (ptrM M one zero).run 2
      (ptrCfg zero one (preL ++ [z]) q a (c :: suf')) = c1 := by
    rw [hc1]
    simpa [ptrCfg, ptrTape, List.append_assoc, List.nil_append, List.cons_append] using
      (ptr_start_tape M one zero q (preL ++ [z]) (by simp)
        (Cell.sy one :: Cell.sy a :: (pairCells zero (c :: suf') ++ [Cell.sep])))
  -- 相位 2：2|pre| 步
  have s2 : (ptrM M one zero).run (2 * (preL.length + 1)) c1 = c2 := by
    rw [hc1, hc2]
    simpa [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.singleton_append, List.cons_append] using
      (ptr_scan M one zero hzo q [Cell.sep, Cell.st q] (preL ++ [z]) (by simp)
        (Cell.sy one) (Cell.sy a :: (pairCells zero (c :: suf') ++ [Cell.sep])))
  -- 相位 3：11 步
  have s3 : (ptrM M one zero).run 11 c2 = c3 := by
    rw [hc2, hc3]
    simpa [pairCells, List.flatMap_append, List.flatMap_cons, List.append_assoc,
      List.reverse_append, List.nil_append, List.cons_append] using
      (ptr_act M one zero q q' a a' dir z c
        ((pairCells zero preL).reverse ++ [Cell.sep, Cell.st q])
        (pairCells zero suf' ++ [Cell.sep]) hδ)
  -- 相位 4：右行收尾
  have s4 : (ptrM M one zero).run (2 * suf'.length + 2) c3 = c4 := by
    rw [hc3, hc4, show 2 * suf'.length + 2 = suf'.length * 2 + 2 by omega]
    simpa [pairCells, List.length_flatMap, List.length_append, List.length_cons,
      List.length_nil, List.append_assoc, List.nil_append, List.cons_append] using
      (ptr_dn M one zero q'
        (tR one zero dir :: Cell.sy a' :: tAt one zero dir :: Cell.sy z
          :: tL one zero dir :: ((pairCells zero preL).reverse ++ [Cell.sep, Cell.st q]))
        (Cell.sy c) (pairCells zero suf') (by simp)
        (by
          intro x hx
          obtain ⟨a, rfl⟩ := ptr_mem_pairCells zero suf' x hx
          exact ptr_sy_ne_sep a) ([] : List (Cell k m)))
  -- 相位 5：左行归位
  have hX4 : ((pairCells zero suf').reverse ++ Cell.sy c
        :: (tR one zero dir :: Cell.sy a' :: tAt one zero dir :: Cell.sy z
            :: tL one zero dir :: ((pairCells zero preL).reverse ++ [Cell.sep, Cell.st q])))
      = X ++ [Cell.st q] := by
    rw [hX]; simp [List.append_assoc]
  have s5 : (ptrM M one zero).run (X.length + 2) c4 = c5 := by
    rw [hc4, hX4, hc5]
    have hXne : ∀ x ∈ X, ∀ s', x ≠ Cell.st s' := by
      intro x hx
      rw [hX] at hx
      refine ptr_noSt_append (ptr_noSt_append (ptr_noSt_append ?_ ?_) ?_) ?_ x hx
      · exact ptr_noSt_reverse (ptr_noSt_pairCells zero suf')
      · intro y hy s' h
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | exact tAt_ne_st one zero dir s' h
            | exact tL_ne_st one zero dir s' h
            | exact tR_ne_st one zero dir s' h
            | exact ptr_sy_ne_st _ s' h
      · exact ptr_noSt_reverse (ptr_noSt_pairCells zero preL)
      · intro y hy s' h
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        subst hy
        simp at h
    simpa [List.append_assoc, List.nil_append, List.cons_append] using
      (ptr_ret M one zero q' q X Cell.sep []
        (by intro s'; simp) hXne)
  -- 步数算术
  have hXlen : X.length = 2 * suf'.length + 2 * preL.length + 7 := by
    rw [hX]
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    rw [ptr_pairCells_len, ptr_pairCells_len]
    omega
  have hcount : 4 * (preL.length + suf'.length) + 26
      = 2 + (2 * (preL.length + 1) + (11 + (2 * suf'.length + 2 + (X.length + 2)))) := by
    rw [hXlen]; omega
  rw [hcount, ptr_run_add, s1, ptr_run_add, s2, ptr_run_add, s3, ptr_run_add, s4, s5]
  -- 收尾：把 `X.reverse` 化成新布局
  rw [hc5, hX, ptr_xrev]
  exact ptr_final_eq zero one preL z a' c suf' q' dir

/-- **带长不变（主结论）**：一趟前后带长逐字相等，且都等于 `2n+3`。 -/
theorem ptr_step_closed (M : TM (Fin k) (Fin m)) (one zero : Fin m) (hzo : zero ≠ one)
    (preL : List (Fin m)) (z a c : Fin m) (suf' : List (Fin m)) (q q' : Fin k)
    (a' : Fin m) (dir : Dir) (hδ : M.δ q a = (q', a', dir)) :
    ptrLen ((ptrM M one zero).run (4 * (preL.length + suf'.length) + 26)
        (ptrCfg zero one (preL ++ [z]) q a (c :: suf')))
      = ptrLen (ptrCfg zero one (preL ++ [z]) q a (c :: suf')) := by
  rw [ptr_step M one zero hzo preL z a c suf' q q' a' dir hδ]
  cases dir <;>
    simp only [ptrNew, ptrCfg_len, List.length_cons, List.length_append, List.length_nil]
  all_goals omega


/-! ## §5 `#eval` 实测（`k = m = 3`，符号 0 = `zero`、1 = `one`、数据只用 2）

`p` = 指针位置 = `|pre|`；`n` = 数据格数 = `|pre| + 1 + |suf|`；闭式 `f n = 4n + 14`。

* `n = 4`：`pre = [2]`（`p = 1`），`suf = [2,2]`，期望 `f = 30`。
* `n = 6`：`pre = [2,2,2]`（`p = 3`），`suf = [2,2,2]`，期望 `f = 38`。
-/

section Demo

/-- 实体模拟对象：写 `2`、右移。 -/
def demoM : TM (Fin 3) (Fin 3) where
  start := 0
  accept := 0
  reject := 0
  blank := 2
  inp := fun _ => 2
  δ := fun q _ => (q, 2, Dir.right)

/-- 指针机实例：`one = 1`、`zero = 0`。 -/
def dpm : TM (PtrQ 3 3) (Cell 3 3) := ptrM demoM 1 0

/-- `n = 4` 的趟首格局：`pre = [2]`、头下 `2`、`suf = [2,2]`。 -/
def cfg4 : Cfg (PtrQ 3 3) (Cell 3 3) :=
  ptrCfg (0 : Fin 3) (1 : Fin 3) ([2] : List (Fin 3)) (0 : Fin 3) (2 : Fin 3) ([2, 2] : List (Fin 3))

/-- `n = 6` 的趟首格局：`pre = [2,2]`、`suf = [2,2,2]`。 -/
def cfg6 : Cfg (PtrQ 3 3) (Cell 3 3) :=
  ptrCfg (0 : Fin 3) (1 : Fin 3) ([2, 2] : List (Fin 3)) (0 : Fin 3) (2 : Fin 3)
    ([2, 2, 2] : List (Fin 3))

/-- 站住不动的模拟对象：写 `2`、`stay`（用来测多趟叠加）。 -/
def demoMs : TM (Fin 3) (Fin 3) where
  start := 0
  accept := 0
  reject := 0
  blank := 2
  inp := fun _ => 2
  δ := fun q _ => (q, 2, Dir.stay)

def dps : TM (PtrQ 3 3) (Cell 3 3) := ptrM demoMs 1 0

/-- 左移的模拟对象：写 `2`、左移。 -/
def demoMl : TM (Fin 3) (Fin 3) where
  start := 0
  accept := 0
  reject := 0
  blank := 2
  inp := fun _ => 2
  δ := fun q _ => (q, 2, Dir.left)

def dpl : TM (PtrQ 3 3) (Cell 3 3) := ptrM demoMl 1 0

-- n = 4：跑满 30 步回到 `home`
#eval ("n=4 @30", (dpm.run 30 cfg4).state, ptrLen cfg4, ptrLen (dpm.run 30 cfg4))
-- n = 4：29 步还没回 `home`（说明 30 是**恰好**）
#eval ("n=4 @29", (dpm.run 29 cfg4).state)
-- n = 4：跑完后的带面（看标记格搬了一格、数据格写成了 2）
#eval ("n=4 tape", (dpm.run 30 cfg4).head, (dpm.run 30 cfg4).right)
-- n = 6：跑满 38 步回到 `home`
#eval ("n=6 @38", (dpm.run 38 cfg6).state, ptrLen cfg6, ptrLen (dpm.run 38 cfg6))
-- n = 6：37 步还没回 `home`
#eval ("n=6 @37", (dpm.run 37 cfg6).state)
-- 左移机：一趟 30 步回 `home`（与右移同一步数，验证「与方向无关」）
#eval ("left @30", (dpl.run 30 cfg4).state, ptrLen (dpl.run 30 cfg4))
-- 左移一趟后的带面：标记 `one` 从 p=1 搬到 p=0
#eval ("left tape", (dpl.run 30 cfg4).right)
-- 站住机：一趟 30 步回 `home`
#eval ("stay @30", (dps.run 30 cfg4).state)
-- 站住机：连跑三趟（3*30 步）仍是 `home`，带长恒 11（趟与趟可叠）
#eval ("stay x3", (dps.run 90 cfg4).state, ptrLen (dps.run 90 cfg4), ptrLen cfg4)

end Demo

end

end PvsNP

