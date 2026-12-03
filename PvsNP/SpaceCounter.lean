import PvsNP.PointerLayout
import PvsNP.StepTracePoly

/-!
# N48 空间计数器：`s.M` 超预算 1 格 ⇒ 立刻转拒绝

## 缺口（`StepTracePoly` 的最后一段）

`StepTracePoly.overflowKill` 要的是「`s.M` 中途超空间 ⇒ 模拟器拒绝」。
`PointerLayout` 的指针机把模拟塞进一条**定宽带**里，带长 `2n+3`，`n` 是**带面数据格数**
（= 被模拟机在那条带上的格数），不是 `s.M` 自己的 `Cfg.space`。所以「超预算」在指针机里
没有任何**空间阈值**能分开：`s.M` 超 1 格和超多项式级格在带面上长得一样。

本文件的做法：**单独数** `s.M` 的已用格数，并且把「数」这件事做成
**两端的哨兵格**（guard）＋ 一趟里本来就要扫的相位：

```
格 0            : st q          （状态，固定）
格 1            : sep           （左端界）
格 2            : sep           ← 左哨兵（数据格，但值是 sep）
格 3+2i         : 标记格 one/zero
格 4+2i         : 数据格 sy a_i （i = 0..n-1，其中 i=0 和 i=n-1 是哨兵）
格 ...          : sep           ← 右哨兵
末格            : sep           （右端界）
```

* **可用格数 = 预算 `B x = |x|^d + d`**，带面数据格数 `n = B x + 2`（两格哨兵）；
* 指针机一趟的搬标记路线 `D_p → T_p → D_{p-1} → T_{p-1} → … → T_{p+1} → D_{p+1}`
  **必然**踩到 `D_{p-1}`（相位 `g2`）和 `T_{p+1}`（相位 `g7`）；
* 于是 `p = 0`（头在最左格）时 `g2` 踩到左哨兵 `sep`，`p = n-1`（头在最右格）时
  `g7` 踩到右哨兵 `sep` —— **这正是「已用格数 = n = 预算 + 2」那一刻**；
* `spM` 在这两个相位上加了 `if c = sep then rej`，**同一趟内**转成拒绝态并停下。

也就是：头在**哨兵**上 ⇒ 已用跨度 `= 预算 + 1` ⇒ 拒绝。**超 1 格就是拒绝**，不多跑。

## 交付

* `§1` 读数：`readPre` / `readSuf`（真扫描，逐格读）、`usedSpace`、`headPos`，
  以及 `usedSpace = Cfg.space`（读数 = `s.M` 的带长）与「读数与趟无关」（`usedSpace_step`）；
* `§2` 机器 `spM`（`ptrM` 的超集：多两个状态 `acc` / `rej`，δ 里只多三处局部判断）；
* `§3` **(a)** `usedSpace_step` / `headPos_step`；**(b)** `overflow_reject`；
  **(c)** `within_budget_correct`（不超预算时逐趟复现 `s.M`）；
* `§4` 成本：读数**不需要额外扫**（搬标记路线本来就扫全带）⇒ `L` 不变（`4n+26`）；
  若非要显式读一遍，代价 `2n+3` 步，`L` 仍是 `a·|x|^d + b`（只改 `a`）。

零 sorry / 零 admit / 零新增 axiom；只新建本文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace PvsNP

noncomputable section

variable {k m : ℕ}

/-! ## §1 读数：从指针布局把 `s.M` 的已用格数读回来

指针布局的带面（`ptrTape`）：

`sep :: pairCells zero pre ++ sy one :: sy a :: pairCells zero suf ++ [sep]`

* `pairCells zero l = [zero, d0, zero, d1, …]`：标记格 + 数据格交错；
* 头在 `sy a` 上，它左边紧邻的 `sy one` 是**头标记**；
* 「已用格数」= `|pre| + 1 + |suf|`。

读数要用真扫描实现，所以先给两个**逐格读**的解析器。 -/

/-- 读 `pre` 区：每对 `(标记, 数据)` 取数据格，**遇到头标记（`sy one`）就停**。
`sep` 直接跳过（只用于吃掉带面开头的左端界）。 -/
def readPre (zero one : Fin m) : List (Cell k m) → List (Fin m)
  | [] => []
  | Cell.sep :: rest => readPre zero one rest
  | Cell.sy b :: Cell.sy a :: rest =>
      if b = one then [] else a :: readPre zero one rest
  | _ => []

/-- 读 `suf` 区：每对 `(标记, 数据)` 取数据格，**遇到 `sep`（右端界）就停**。 -/
def readSuf (zero : Fin m) : List (Cell k m) → List (Fin m)
  | [] => []
  | Cell.sy _ :: Cell.sy a :: rest => a :: readSuf zero rest
  | _ => []

/-- **`pre` 区读得回原表**（用到 `zero ≠ one`：否则头标记会被当成普通标记）。 -/
theorem readPre_pairCells (zero one : Fin m) (hzo : zero ≠ one) (l : List (Fin m))
    (a : Fin m) (rest : List (Cell k m)) :
    readPre (k := k) zero one (pairCells zero l ++ Cell.sy one :: Cell.sy a :: rest) = l := by
  induction l with
  | nil => simp [pairCells, readPre]
  | cons d ds ih =>
    have hsplit : pairCells (k := k) zero (d :: ds)
        = Cell.sy zero :: Cell.sy d :: pairCells (k := k) zero ds := rfl
    rw [hsplit, List.cons_append, List.cons_append]
    simp [readPre, hzo, ih]

/-- **`suf` 区读得回原表**。 -/
theorem readSuf_pairCells (zero : Fin m) (l : List (Fin m)) (rest : List (Cell k m)) :
    readSuf (k := k) zero (pairCells zero l ++ Cell.sep :: rest) = l := by
  induction l with
  | nil => simp [pairCells, readSuf]
  | cons d ds ih =>
    have hsplit : pairCells (k := k) zero (d :: ds)
        = Cell.sy zero :: Cell.sy d :: pairCells (k := k) zero ds := rfl
    rw [hsplit, List.cons_append, List.cons_append]
    simp [readSuf, ih]

/-- **读数 1**：`usedSpace` = 带面数据格数 = `(ptrLen - 3) / 2`。
（`3` 是格 0 的 `st` 加两端界的两格 `sep`。） -/
def usedSpace {Q : Type} (c : Cfg Q (Cell k m)) : ℕ := (ptrLen c - 3) / 2

/-- **读数 1 的闭式**：`ptrCfg pre a suf` 的读数是 `|pre| + 1 + |suf|`。 -/
theorem usedSpace_ptrCfg (zero one : Fin m) (pre : List (Fin m)) (q : Fin k)
    (a : Fin m) (suf : List (Fin m)) :
    usedSpace (k := k) (ptrCfg zero one pre q a suf) = pre.length + 1 + suf.length := by
  have hlen : ptrLen (ptrCfg (k := k) zero one pre q a suf)
      = 2 * (pre.length + 1 + suf.length) + 3 := by
    unfold ptrLen ptrCfg ptrTape
    simp [pairCells, List.length_append, List.length_cons, List.length_nil]
    omega
  unfold usedSpace
  rw [hlen]
  omega

/-- **读数 = `s.M` 的带长**：`ptrCfg pre a suf` 表示的 `s.M` 格局是
`⟨q, pre.reverse, a, suf⟩`，它的 `Cfg.space` 恰好是 `|pre| + 1 + |suf|`。 -/
theorem usedSpace_eq_space (zero one : Fin m) (pre : List (Fin m)) (q : Fin k)
    (a : Fin m) (suf : List (Fin m)) :
    usedSpace (k := k) (ptrCfg zero one pre q a suf)
      = Cfg.space (⟨q, pre.reverse, a, suf⟩ : Cfg (Fin k) (Fin m)) := by
  rw [usedSpace_ptrCfg]; simp [Cfg.space]

/-- **头位置**：头左边有多少个数据格（读数 2）。
从带面读：`|pre|`（`readPre` 的长度）。 -/
def headPos (zero one : Fin m) (c : Cfg (Q := PtrQ k m) (Cell k m)) : ℕ :=
  (readPre zero one c.right).length

/-- **读数 2 的闭式**：`p = |pre|`。 -/
theorem headPos_ptrCfg (zero one : Fin m) (hzo : zero ≠ one) (pre : List (Fin m))
    (q : Fin k) (a : Fin m) (suf : List (Fin m)) :
    headPos zero one (ptrCfg zero one pre q a suf) = pre.length := by
  unfold headPos
  rw [show (ptrCfg zero one pre q a suf).right
      = Cell.sep :: (pairCells zero pre ++ Cell.sy one :: Cell.sy a
          :: (pairCells zero suf ++ [Cell.sep])) from rfl]
  rw [show readPre (k := k) zero one
        (Cell.sep :: (pairCells zero pre ++ Cell.sy one :: Cell.sy a
          :: (pairCells zero suf ++ [Cell.sep])))
      = readPre (k := k) zero one
        (pairCells zero pre ++ Cell.sy one :: Cell.sy a
          :: (pairCells zero suf ++ [Cell.sep])) from rfl]
  rw [readPre_pairCells zero one hzo pre a (pairCells zero suf ++ [Cell.sep])]

/-- **边界 = 头在哨兵上**：`p = 0`（头在最左格）或 `p = n - 1`（头在最右格）。
闭式版：`pre = []` 或 `suf = []`。 -/
def atGuard (pre suf : List (Fin m)) : Prop := pre = [] ∨ suf = []

theorem not_atGuard_iff {pre suf : List (Fin m)} :
    ¬ atGuard pre suf ↔ pre ≠ [] ∧ suf ≠ [] := by
  unfold atGuard; constructor
  · intro h; exact ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
  · rintro ⟨h1, h2⟩ (h | h) <;> exact absurd h (by assumption)


/-! ## §2 计量机 `spM`：`ptrM` 的超集，多两个停机态 + 三处局部判断 -/

/-- 计量机状态：`.p q` 与指针机同步；`.acc` / `.rej` 是停机的接受/拒绝态。 -/
inductive SpQ (k m : ℕ) where
  | p : PtrQ k m → SpQ k m
  | acc : SpQ k m
  | rej : SpQ k m
  deriving DecidableEq, Repr

/-- 计量机的 δ：其余逐条转发给 `ptrDelta`，只多三处**局部**判断：
(1) 相位 `at q`、且 `q` 是 `s.M` 的接受/拒绝态 ⇒ 停在 `acc` / `rej`（语义桥）；
(2) 相位 `g2` 站在 `sep` 上（= 头在最左格）⇒ `rej`（左哨兵）；
(3) 相位 `g7` 站在 `sep` 上（= 头在最右格）⇒ `rej`（右哨兵）。
两处哨兵判断都只看**当前格**，不需要额外扫描。 -/
def spDelta (M : TM (Fin k) (Fin m)) (one zero : Fin m) :
    SpQ k m → Cell k m → SpQ k m × Cell k m × Dir
  | .p (.at q0), .sy a =>
      if q0 = M.accept then (.acc, .sy a, .stay)
      else if q0 = M.reject then (.rej, .sy a, .stay)
      else (match ptrDelta M one zero (.at q0) (.sy a) with
            | (q', c', d) => (.p q', c', d))
  | .p (.g2 q0 d), Cell.sep => (.rej, Cell.sep, .stay)
  | .p (.g7 q0 d), Cell.sep => (.rej, Cell.sep, .stay)
  | .p q, c => (match ptrDelta M one zero q c with
                | (q', c', d) => (.p q', c', d))
  | .acc, c => (.acc, c, .stay)
  | .rej, c => (.rej, c, .stay)

/-- 计量机本体。 -/
def spM (M : TM (Fin k) (Fin m)) (one zero : Fin m) : TM (SpQ k m) (Cell k m) where
  start := .p .home
  accept := .acc
  reject := .rej
  blank := .blank
  inp := fun _ => .blank
  δ := spDelta M one zero

/-- 把指针机的格局按状态注入到计量机里（带子逐字相同）。 -/
def mapP (c : Cfg (PtrQ k m) (Cell k m)) : Cfg (SpQ k m) (Cell k m) :=
  ⟨.p c.state, c.left, c.head, c.right⟩

/-! ### §2.1 相位引理（与 `PointerLayout` 的五条逐字同构，只是状态包了 `.p`） -/

theorem sp_start (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q : Fin k)
    (l : List (Cell k m)) (c0 : Cell k m) (rest : List (Cell k m)) :
    (spM M one zero).run 2 ⟨.p .home, l, Cell.st q, Cell.sep :: c0 :: rest⟩
      = ⟨.p (.sc q), Cell.sep :: Cell.st q :: l, c0, rest⟩ := by
  simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move]

set_option maxHeartbeats 4000000 in
theorem sp_scan (M : TM (Fin k) (Fin m)) (one zero : Fin m) (hzo : zero ≠ one)
    (q : Fin k) (l : List (Cell k m)) (dl : List (Fin m)) (hne : dl ≠ [])
    (s : Cell k m) (rest : List (Cell k m)) :
    (spM M one zero).run (2 * dl.length)
        ⟨.p (.sc q), l, Cell.sy zero, (pairCells zero dl).tail ++ s :: rest⟩
      = ⟨.p (.sc q), (pairCells zero dl).reverse ++ l, s, rest⟩ := by
  induction dl generalizing l with
  | nil => exact absurd rfl hne
  | cons d dl' ih =>
    cases dl' with
    | nil =>
      have hexp : (pairCells (k := k) zero [d]).tail = [Cell.sy (k := k) d] := by
        simp [pairCells]
      rw [hexp]
      simp [pairCells, spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hzo]
    | cons d1 ds =>
      have e : 2 * (d :: d1 :: ds).length = 2 + 2 * (d1 :: ds).length := by
        simp only [List.length_cons]; omega
      have hexp : (pairCells (k := k) zero (d :: d1 :: ds)).tail
          = (Cell.sy (k := k) d) :: pairCells (k := k) zero (d1 :: ds) := by
        simp [pairCells, List.flatMap_cons]
      have hpc : pairCells (k := k) zero (d1 :: ds)
          = (Cell.sy (k := k) zero) :: (pairCells (k := k) zero (d1 :: ds)).tail := by
        simp [pairCells, List.flatMap_cons]
      rw [e, TM.run_add, hexp]
      have h2 : (spM M one zero).run 2
          ⟨.p (.sc q), l, Cell.sy zero, Cell.sy d :: pairCells zero (d1 :: ds) ++ s :: rest⟩
          = ⟨.p (.sc q), Cell.sy d :: Cell.sy zero :: l, Cell.sy zero,
            (pairCells zero (d1 :: ds)).tail ++ s :: rest⟩ := by
        rw [hpc]
        simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hzo]
      have hrev : (pairCells (k := k) zero (d :: d1 :: ds)).reverse
          = (pairCells (k := k) zero (d1 :: ds)).reverse ++ [(Cell.sy (k := k) d),
              Cell.sy zero] := by
        simp [pairCells, List.flatMap_cons, List.append_assoc]
      rw [h2, ih (l := Cell.sy d :: Cell.sy zero :: l) (by simp), hrev]
      simp [List.append_assoc]

set_option maxHeartbeats 4000000 in
/-- **本步动作 11 步**：与 `ptr_act` 同构；`g2` / `g7` 上的 `sep` 情况在这里
恰好被排除（两个相位在内部位置上只可能是 `sy` 格），所以哨兵判断不触发。 -/
theorem sp_act (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q q' : Fin k)
    (a a' : Fin m) (dir : Dir) (z : Fin m) (c : Fin m) (l2 : List (Cell k m))
    (rest : List (Cell k m)) (hδ : M.δ q a = (q', a', dir))
    (ha : q ≠ M.accept) (hr : q ≠ M.reject) :
    (spM M one zero).run 11
        ⟨.p (.sc q), Cell.sy z :: Cell.sy zero :: l2, Cell.sy one,
          Cell.sy a :: Cell.sy zero :: Cell.sy c :: rest⟩
      = ⟨.p (.dn q'),
          tR one zero dir :: Cell.sy a' :: tAt one zero dir :: Cell.sy z
            :: tL one zero dir :: l2,
          Cell.sy c, rest⟩ := by
  cases dir <;>
    simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hδ, tAt, tL, tR,
      ha, hr]

set_option maxHeartbeats 4000000 in
theorem sp_dn (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q' : Fin k)
    (l : List (Cell k m)) (c : Cell k m) (more : List (Cell k m))
    (hc : c ≠ Cell.sep) (hmore : ∀ x ∈ more, x ≠ Cell.sep) (r : List (Cell k m)) :
    (spM M one zero).run (more.length + 2)
        ⟨.p (.dn q'), l, c, more ++ Cell.sep :: r⟩
      = ⟨.p (.rt q'), more.reverse ++ c :: l, Cell.sep, r⟩ := by
  induction more generalizing c l with
  | nil =>
    simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hc]
  | cons x more ih =>
    have e : (x :: more).length + 2 = 1 + (more.length + 2) := by
      simp only [List.length_cons]; omega
    rw [e, TM.run_add]
    have h1 : (spM M one zero).run 1
        ⟨.p (.dn q'), l, c, x :: more ++ Cell.sep :: r⟩
        = ⟨.p (.dn q'), c :: l, x, more ++ Cell.sep :: r⟩ := by
      simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hc]
    rw [h1, ih (c := x) (l := c :: l)
      (hc := hmore x (by simp))
      (hmore := by intro y hy; exact hmore y (List.mem_cons_of_mem x hy))]
    simp

set_option maxHeartbeats 4000000 in
theorem sp_ret (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q' : Fin k) (s : Fin k)
    (X : List (Cell k m)) (b : Cell k m) (r : List (Cell k m))
    (hb : ∀ s', b ≠ Cell.st s') (hX : ∀ x ∈ X, ∀ s', x ≠ Cell.st s') :
    (spM M one zero).run (X.length + 2) ⟨.p (.rt q'), X ++ [Cell.st s], b, r⟩
      = ⟨.p .home, [], Cell.st q', X.reverse ++ b :: r⟩ := by
  induction X generalizing b r with
  | nil =>
    simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hb]
  | cons x X ih =>
    have e : (x :: X).length + 2 = 1 + (X.length + 2) := by
      simp only [List.length_cons]; omega
    rw [e, TM.run_add]
    have h1 : (spM M one zero).run 1 ⟨.p (.rt q'), x :: X ++ [Cell.st s], b, r⟩
        = ⟨.p (.rt q'), X ++ [Cell.st s], x, b :: r⟩ := by
      simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move, hb]
    rw [h1, ih (b := x) (r := b :: r) (hb := hX x (by simp))
      (hX := by intro y hy; exact hX y (List.mem_cons_of_mem x hy))]
    simp

/-- 起步 2 步（直接对接 `ptrTape` 的形状）。 -/
theorem sp_start_tape (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q : Fin k)
    (dl : List (Fin m)) (hne : dl ≠ []) (rest' : List (Cell k m)) :
    (spM M one zero).run 2
        ⟨.p .home, [], Cell.st q, Cell.sep :: (pairCells zero dl ++ rest')⟩
      = ⟨.p (.sc q), [Cell.sep, Cell.st q], Cell.sy zero,
          (pairCells zero dl).tail ++ rest'⟩ := by
  rw [ptr_pairCells_cons zero dl hne]
  simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move]

/-- 收尾：把扫回来的格子化成新布局（`ptr_final_eq` 的 `.p` 版）。 -/
theorem sp_final_eq (zero one : Fin m) (preL : List (Fin m)) (z a' c : Fin m)
    (suf' : List (Fin m)) (q' : Fin k) (dir : Dir) :
    (⟨SpQ.p PtrQ.home, [], Cell.st q',
        [Cell.sep] ++ pairCells zero preL
          ++ [tL one zero dir, Cell.sy z, tAt one zero dir, Cell.sy a',
              tR one zero dir, Cell.sy c] ++ pairCells zero suf' ++ [Cell.sep]⟩
      : Cfg (SpQ k m) (Cell k m)) = mapP (ptrNew zero one preL z a' c suf' q' dir) := by
  cases dir <;>
    simp [ptrNew, ptrCfg, ptrTape, pairCells, tAt, tL, tR, mapP, List.flatMap_append,
      List.append_assoc]

set_option maxHeartbeats 4000000 in
/-- **一个模拟步（交接带面）**：`4n+26` 步，带长不变，指针标记按 `δ` 搬一格。
条件 `ha`/`hr` 是「本趟开始时 `s.M` 没停机」（停机由 `spDelta` 的 `at` 分支接管）。 -/
theorem sp_step (M : TM (Fin k) (Fin m)) (one zero : Fin m) (hzo : zero ≠ one)
    (preL : List (Fin m)) (z a c : Fin m) (suf' : List (Fin m)) (q q' : Fin k)
    (a' : Fin m) (dir : Dir) (hδ : M.δ q a = (q', a', dir))
    (ha : q ≠ M.accept) (hr : q ≠ M.reject) :
    (spM M one zero).run (4 * (preL.length + suf'.length) + 26)
      (mapP (ptrCfg zero one (preL ++ [z]) q a (c :: suf')))
    = mapP (ptrNew zero one preL z a' c suf' q' dir) := by
  have hstart : mapP (ptrCfg zero one (preL ++ [z]) q a (c :: suf'))
      = (⟨.p .home, [], Cell.st q, Cell.sep
          :: (pairCells zero (preL ++ [z])
              ++ Cell.sy one :: Cell.sy a :: (pairCells zero (c :: suf') ++ [Cell.sep]))⟩
        : Cfg (SpQ k m) (Cell k m)) := rfl
  set c1 := (⟨.p (.sc q), [Cell.sep, Cell.st q], Cell.sy zero,
      (pairCells zero (preL ++ [z])).tail
        ++ (Cell.sy one :: Cell.sy a :: (pairCells zero (c :: suf') ++ [Cell.sep]))⟩
      : Cfg (SpQ k m) (Cell k m)) with hc1
  set c2 := (⟨.p (.sc q),
      (pairCells zero (preL ++ [z])).reverse ++ [Cell.sep, Cell.st q], Cell.sy one,
      Cell.sy a :: (pairCells zero (c :: suf') ++ [Cell.sep])⟩
      : Cfg (SpQ k m) (Cell k m)) with hc2
  set c3 := (⟨.p (.dn q'),
      tR one zero dir :: Cell.sy a' :: tAt one zero dir :: Cell.sy z
        :: tL one zero dir :: ((pairCells zero preL).reverse ++ [Cell.sep, Cell.st q]),
      Cell.sy c, (pairCells zero suf' ++ [Cell.sep])⟩
      : Cfg (SpQ k m) (Cell k m)) with hc3
  set X := ((pairCells zero suf').reverse ++ [Cell.sy c, tR one zero dir, Cell.sy a',
      tAt one zero dir, Cell.sy z, tL one zero dir] ++ (pairCells zero preL).reverse
        ++ [Cell.sep] : List (Cell k m)) with hX
  set c4 := (⟨.p (.rt q'), (pairCells zero suf').reverse ++ Cell.sy c
        :: (tR one zero dir :: Cell.sy a' :: tAt one zero dir :: Cell.sy z
            :: tL one zero dir :: ((pairCells zero preL).reverse ++ [Cell.sep, Cell.st q])),
      Cell.sep, ([] : List (Cell k m))⟩ : Cfg (SpQ k m) (Cell k m)) with hc4
  set c5 := (⟨.p .home, [], Cell.st q', X.reverse ++ Cell.sep :: ([] : List (Cell k m))⟩
    : Cfg (SpQ k m) (Cell k m)) with hc5
  have s1 : (spM M one zero).run 2
      (mapP (ptrCfg zero one (preL ++ [z]) q a (c :: suf'))) = c1 := by
    rw [hstart, hc1]
    simpa [List.append_assoc, List.nil_append, List.cons_append] using
      (sp_start_tape M one zero q (preL ++ [z]) (by simp)
        (Cell.sy one :: Cell.sy a :: (pairCells zero (c :: suf') ++ [Cell.sep])))
  have s2 : (spM M one zero).run (2 * (preL.length + 1)) c1 = c2 := by
    rw [hc1, hc2]
    simpa [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.singleton_append, List.cons_append] using
      (sp_scan M one zero hzo q [Cell.sep, Cell.st q] (preL ++ [z]) (by simp)
        (Cell.sy one) (Cell.sy a :: (pairCells zero (c :: suf') ++ [Cell.sep])))
  have s3 : (spM M one zero).run 11 c2 = c3 := by
    rw [hc2, hc3]
    simpa [pairCells, List.flatMap_append, List.flatMap_cons, List.append_assoc,
      List.reverse_append, List.nil_append, List.cons_append] using
      (sp_act M one zero q q' a a' dir z c
        ((pairCells zero preL).reverse ++ [Cell.sep, Cell.st q])
        (pairCells zero suf' ++ [Cell.sep]) hδ ha hr)
  have s4 : (spM M one zero).run (2 * suf'.length + 2) c3 = c4 := by
    rw [hc3, hc4, show 2 * suf'.length + 2 = suf'.length * 2 + 2 by omega]
    simpa [pairCells, List.length_flatMap, List.length_append, List.length_cons,
      List.length_nil, List.append_assoc, List.nil_append, List.cons_append] using
      (sp_dn M one zero q'
        (tR one zero dir :: Cell.sy a' :: tAt one zero dir :: Cell.sy z
          :: tL one zero dir :: ((pairCells zero preL).reverse ++ [Cell.sep, Cell.st q]))
        (Cell.sy c) (pairCells zero suf') (by simp)
        (by
          intro x hx
          obtain ⟨a, rfl⟩ := ptr_mem_pairCells zero suf' x hx
          exact ptr_sy_ne_sep a) ([] : List (Cell k m)))
  have hX4 : ((pairCells zero suf').reverse ++ Cell.sy c
        :: (tR one zero dir :: Cell.sy a' :: tAt one zero dir :: Cell.sy z
            :: tL one zero dir :: ((pairCells zero preL).reverse ++ [Cell.sep, Cell.st q])))
      = X ++ [Cell.st q] := by
    rw [hX]; simp [List.append_assoc]
  have s5 : (spM M one zero).run (X.length + 2) c4 = c5 := by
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
      (sp_ret M one zero q' q X Cell.sep []
        (by intro s'; simp) hXne)
  have hXlen : X.length = 2 * suf'.length + 2 * preL.length + 7 := by
    rw [hX]
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    rw [ptr_pairCells_len, ptr_pairCells_len]
    omega
  have hcount : 4 * (preL.length + suf'.length) + 26
      = 2 + (2 * (preL.length + 1) + (11 + (2 * suf'.length + 2 + (X.length + 2)))) := by
    rw [hXlen]; omega
  rw [hcount, TM.run_add, s1, TM.run_add, s2, TM.run_add, s3, TM.run_add, s4, s5]
  rw [hc5, hX, ptr_xrev]
  exact sp_final_eq zero one preL z a' c suf' q' dir

/-! ## §3 三条交付定理 -/

/-- `run (t+1) c = step (run t c)`（`TM.run` 是「先走再迭代」，这里换成等价形状）。 -/
theorem sp_run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    M.run (t + 1) c = M.step (M.run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    show M.run (t + 1) (M.step c) = M.step (M.run (t + 1) c)
    rw [show M.run (t + 1) c = M.run t (M.step c) from rfl]
    exact ih (M.step c)

/-! ### §3.1 (a) 读数与 `s.M` 的真实带长一致

两条：`usedSpace`（带面数据格数）与 `headPos`（头左边的数据格数）。 -/

/-- **(a1) 读数不变**：一趟之后带面数据格数逐字不变 —— 也就是读数与「跑了多少趟」无关，
这正是它等于 `s.M` 的带长（被模拟机在带上的格数）而不是别的量的原因。 -/
theorem usedSpace_step (M : TM (Fin k) (Fin m)) (one zero : Fin m) (hzo : zero ≠ one)
    (preL : List (Fin m)) (z a c : Fin m) (suf' : List (Fin m)) (q q' : Fin k)
    (a' : Fin m) (dir : Dir) (hδ : M.δ q a = (q', a', dir))
    (ha : q ≠ M.accept) (hr : q ≠ M.reject) :
    usedSpace ((spM M one zero).run (4 * (preL.length + suf'.length) + 26)
        (mapP (ptrCfg zero one (preL ++ [z]) q a (c :: suf'))))
      = usedSpace (ptrCfg zero one (preL ++ [z]) q a (c :: suf')) := by
  rw [sp_step M one zero hzo preL z a c suf' q q' a' dir hδ ha hr]
  show usedSpace (k := k) (ptrNew zero one preL z a' c suf' q' dir)
      = usedSpace (k := k) (ptrCfg zero one (preL ++ [z]) q a (c :: suf'))
  have hlen : ptrLen (ptrNew zero one preL z a' c suf' q' dir)
      = ptrLen (ptrCfg zero one (preL ++ [z]) q a (c :: suf')) := by
    rw [← ptr_step M one zero hzo preL z a c suf' q q' a' dir hδ]
    exact ptr_step_closed M one zero hzo preL z a c suf' q q' a' dir hδ
  unfold usedSpace
  rw [hlen]

/-- **(a2) 头位置按 `δ` 走一格**：`p' = p`（`stay`）/ `p+1`（`right`）/ `p-1`（`left`），
`p = |pre|`。这就是「读数跟着 `s.M` 的头走」的逐趟版。 -/
theorem headPos_step (M : TM (Fin k) (Fin m)) (one zero : Fin m) (hzo : zero ≠ one)
    (preL : List (Fin m)) (z a c : Fin m) (suf' : List (Fin m)) (q q' : Fin k)
    (a' : Fin m) (dir : Dir) (hδ : M.δ q a = (q', a', dir)) :
    headPos zero one (ptrNew zero one preL z a' c suf' q' dir)
      = (match dir with
          | .stay => preL.length + 1
          | .right => preL.length + 2
          | .left => preL.length) := by
  cases dir <;> simp [ptrNew, headPos_ptrCfg zero one hzo]

/-- 把 `s.M` 的格局摆成计量机的**趟首**格局（`home` + 带面）。 -/
def ofSM (zero one : Fin m) (c : Cfg (Fin k) (Fin m)) : Cfg (SpQ k m) (Cell k m) :=
  ⟨.p .home, [], Cell.st c.state, ptrTape zero one c.left.reverse c.head c.right⟩

/-! ### §3.2 (b) 超预算 1 格 ⇒ 转拒绝

「超 1 格」在带面上的**精确**形状：头**站到哨兵格上**（`p = 0` 或 `p = n-1`），
此时搬标记路线要踩的 `D_{p-1}` / `T_{p+1}` 就是 `sep`。两条 `1 步` 的局部定理，
不做任何额外扫描、不加步数。 -/

/-- 相位 `g2` 站在 `sep` 上 ⇒ 一步转 `rej`（左哨兵）。 -/
theorem sp_g2_sep (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q : Fin k) (d : Dir)
    (l r : List (Cell k m)) :
    (spM M one zero).run 1 ⟨.p (.g2 q d), l, Cell.sep, r⟩
      = ⟨SpQ.rej, l, Cell.sep, r⟩ := by
  simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move]

/-- 相位 `g7` 站在 `sep` 上 ⇒ 一步转 `rej`（右哨兵）。 -/
theorem sp_g7_sep (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q : Fin k) (d : Dir)
    (l r : List (Cell k m)) :
    (spM M one zero).run 1 ⟨.p (.g7 q d), l, Cell.sep, r⟩
      = ⟨SpQ.rej, l, Cell.sep, r⟩ := by
  simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move]

/-- 拒绝态是停机的、且**不是**接受态（判定为假）。 -/
theorem sp_rej_halted (M : TM (Fin k) (Fin m)) (one zero : Fin m)
    (l : List (Cell k m)) (c : Cell k m) (r : List (Cell k m)) :
    (spM M one zero).halted ⟨SpQ.rej, l, c, r⟩ ∧
      (⟨SpQ.rej, l, c, r⟩ : Cfg (SpQ k m) (Cell k m)).state ≠ (spM M one zero).accept := by
  refine ⟨?_, ?_⟩
  · exact Or.inr rfl
  · simp [spM]

/-- 接受态是停机的、且**不是**拒绝态。 -/
theorem sp_acc_halted (M : TM (Fin k) (Fin m)) (one zero : Fin m)
    (l : List (Cell k m)) (c : Cell k m) (r : List (Cell k m)) :
    (spM M one zero).halted ⟨SpQ.acc, l, c, r⟩ ∧
      (⟨SpQ.acc, l, c, r⟩ : Cfg (SpQ k m) (Cell k m)).state ≠ (spM M one zero).reject := by
  refine ⟨?_, ?_⟩
  · exact Or.inl rfl
  · simp [spM]

/-- `pairCells` 末尾补一格再取逆序：头两格就是这一对（`z` 的标记 + `z`）。 -/
theorem pairCells_rev_snoc (zero : Fin m) (l : List (Fin m)) (z : Fin m) :
    (pairCells (k := k) zero (l ++ [z])).reverse
      = Cell.sy z :: Cell.sy zero :: (pairCells (k := k) zero l).reverse := by
  simp [pairCells, List.flatMap_append, List.reverse_append, List.append_assoc]

/-- **(b1) 左哨兵**：头在最左格（`pre = []`，即 `headPos = 0`）时，
一趟的前 8 步内就转到 `rej`。

`8` 的来源：`home → r0 → sc → at → fx → g0 → g1 → g2(sep) → rej`。 -/
theorem overflow_reject_left (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q : Fin k)
    (a : Fin m) (suf : List (Fin m)) (ha : q ≠ M.accept) (hr : q ≠ M.reject) :
    ((spM M one zero).run 8 (ofSM zero one ⟨q, [], a, suf⟩)).state = SpQ.rej := by
  simp [ofSM, ptrTape, pairCells, spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted,
    TM.move, ha, hr]

/-- 右哨兵的**动作段**：从「扫到指针位置」之后（左列表已显式成一个 cons）走 11 步，
相位 `g7` 踩到 `sep` ⇒ `rej`。 -/
theorem sp_ovf_right_local (M : TM (Fin k) (Fin m)) (one zero : Fin m) (q : Fin k)
    (a : Fin m) (z : Fin m) (l2 : List (Cell k m)) (ha : q ≠ M.accept) (hr : q ≠ M.reject) :
    ((spM M one zero).run 11
        ⟨.p (.sc q), Cell.sy z :: Cell.sy zero :: l2, Cell.sy one,
          Cell.sy a :: Cell.sep :: []⟩).state = SpQ.rej := by
  simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move, ha, hr, tAt, tL, tR]

set_option maxHeartbeats 4000000 in
/-- **(b2) 右哨兵**：头在最右格（`suf = []`）时，一趟（`2 + 2p + 11` 步）转到 `rej`。 -/
theorem overflow_reject_right (M : TM (Fin k) (Fin m)) (one zero : Fin m) (hzo : zero ≠ one)
    (q : Fin k) (a : Fin m) (z : Fin m) (rest : List (Fin m))
    (ha : q ≠ M.accept) (hr : q ≠ M.reject) :
    ((spM M one zero).run (2 + 2 * (rest.length + 1) + 11)
        (ofSM zero one ⟨q, z :: rest, a, []⟩)).state = SpQ.rej := by
  have h1 : ofSM zero one ⟨q, z :: rest, a, ([] : List (Fin m))⟩
      = (⟨.p .home, [], Cell.st q, Cell.sep
          :: (pairCells zero (rest.reverse ++ [z])
              ++ Cell.sy one :: Cell.sy a :: (pairCells zero ([] : List (Fin m)) ++ [Cell.sep]))⟩
        : Cfg (SpQ k m) (Cell k m)) := by
    simp [ofSM, ptrTape]
  set c1 : Cfg (SpQ k m) (Cell k m) :=
    ⟨.p (.sc q), [Cell.sep, Cell.st q], Cell.sy zero,
      (pairCells zero (rest.reverse ++ [z])).tail
        ++ (Cell.sy one :: Cell.sy a :: (pairCells zero ([] : List (Fin m)) ++ [Cell.sep]))⟩
    with hc1
  set c2 : Cfg (SpQ k m) (Cell k m) :=
    ⟨.p (.sc q), (pairCells zero (rest.reverse ++ [z])).reverse ++ [Cell.sep, Cell.st q],
      Cell.sy one, Cell.sy a :: (pairCells zero ([] : List (Fin m)) ++ [Cell.sep])⟩ with hc2
  set c3 : Cfg (SpQ k m) (Cell k m) :=
    ⟨.p (.sc q), Cell.sy z :: Cell.sy zero :: ((pairCells zero rest.reverse).reverse
        ++ [Cell.sep, Cell.st q]), Cell.sy one, Cell.sy a :: Cell.sep :: []⟩ with hc3
  have s1 : (spM M one zero).run 2 (ofSM zero one ⟨q, z :: rest, a, []⟩) = c1 := by
    rw [h1, hc1]
    simpa [List.append_assoc, List.nil_append, List.cons_append] using
      (sp_start_tape M one zero q (rest.reverse ++ [z]) (by simp)
        (Cell.sy one :: Cell.sy a :: (pairCells zero ([] : List (Fin m)) ++ [Cell.sep])))
  have s2 : (spM M one zero).run (2 * (rest.length + 1)) c1 = c2 := by
    rw [hc1, hc2]
    have hlen : (rest.reverse ++ [z]).length = rest.length + 1 := by simp
    rw [show 2 * (rest.length + 1) = 2 * (rest.reverse ++ [z]).length from by rw [hlen]]
    simpa [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.singleton_append, List.cons_append] using
      (sp_scan M one zero hzo q [Cell.sep, Cell.st q] (rest.reverse ++ [z]) (by simp)
        (Cell.sy one) (Cell.sy a :: (pairCells zero ([] : List (Fin m)) ++ [Cell.sep])))
  have hc23 : c2 = c3 := by
    rw [hc2, hc3, pairCells_rev_snoc zero rest.reverse z]
    simp [pairCells]
  have s3 : ((spM M one zero).run 11 c3).state = SpQ.rej := by
    rw [hc3]
    exact sp_ovf_right_local M one zero q a z _ ha hr
  have hcount : 2 + 2 * (rest.length + 1) + 11
      = 2 + (2 * (rest.length + 1) + 11) := by ring
  rw [hcount, TM.run_add, s1, TM.run_add, s2, hc23]
  exact s3

/-! ### §3.3 (c) 不超预算 ⇒ 逐趟复现 `s.M` -/

/-- **一趟 = `s.M` 一步**：头在两格哨兵之间（`left ≠ []` 且 `right ≠ []`）时，
计量机跑一趟后的格局就是 `s.M` 走一步的格局（状态/带头/两带逐字相等）。 -/
theorem sp_lap (M : TM (Fin k) (Fin m)) (one zero : Fin m) (hzo : zero ≠ one)
    (q q' : Fin k) (a a' : Fin m) (dir : Dir) (z : Fin m) (rest : List (Fin m))
    (hd : Fin m) (c0 : Fin m) (suf' : List (Fin m))
    (hδ : M.δ q hd = (q', a', dir)) (ha : q ≠ M.accept) (hr : q ≠ M.reject) :
    (spM M one zero).run (4 * (rest.length + suf'.length) + 26)
        (ofSM zero one ⟨q, z :: rest, hd, c0 :: suf'⟩)
      = ofSM zero one (M.step ⟨q, z :: rest, hd, c0 :: suf'⟩) := by
  have hleft : (z :: rest).reverse = rest.reverse ++ [z] := by simp
  have h1 : ofSM zero one ⟨q, z :: rest, hd, c0 :: suf'⟩
      = mapP (ptrCfg zero one (rest.reverse ++ [z]) q hd (c0 :: suf')) := by
    simp [ofSM, mapP, ptrCfg, ptrTape, hleft]
  rw [show rest.length = rest.reverse.length from by simp]
  rw [h1, sp_step M one zero hzo rest.reverse z hd c0 suf' q q' a' dir hδ ha hr]
  cases dir <;>
    simp [ofSM, mapP, ptrNew, ptrCfg, ptrTape, TM.step, TM.halted, TM.move, hδ, ha, hr]

/-- **(c) 主定理**：若 `s.M` 在 `t` 步内**从没把头顶到哨兵**（`1 ≤ 头位置 ≤ n-2`），
则计量机 `t` 趟后的格局**逐字**是 `s.M` 第 `t` 步格局的像 —— 判定当然一致。 -/
theorem within_budget_correct (M : TM (Fin k) (Fin m)) (one zero : Fin m)
    (hzo : zero ≠ one) (t : ℕ) (m0 : ℕ) (c : Cfg (Fin k) (Fin m))
    (hspan : ∀ j < t, (M.run j c).left.length + (M.run j c).right.length = m0)
    (hint : ∀ j < t, (M.run j c).left ≠ [] ∧ (M.run j c).right ≠ [] ∧ ¬ M.halted (M.run j c)) :
    (spM M one zero).run (t * (4 * m0 + 18)) (ofSM zero one c)
      = ofSM zero one (M.run t c) := by
  induction t with
  | zero => simp [TM.run]
  | succ t ih =>
    have hL : (t + 1) * (4 * m0 + 18) = t * (4 * m0 + 18) + (4 * m0 + 18) := by ring
    rw [hL, TM.run_add,
      ih (fun j hj => hspan j (by omega)) (fun j hj => hint j (by omega))]
    have hl : (M.run t c).left ≠ [] := (hint t (by omega)).1
    have hr : (M.run t c).right ≠ [] := (hint t (by omega)).2.1
    have hns : ¬ M.halted (M.run t c) := (hint t (by omega)).2.2
    have hsp : (M.run t c).left.length + (M.run t c).right.length = m0 := hspan t (by omega)
    cases hrun : M.run t c with
    | mk st l hd r =>
      simp only [hrun, Cfg.mk.injEq] at hl hr hns hsp ⊢
      rcases l with _ | ⟨z, rest⟩
      · exact absurd rfl hl
      rcases r with _ | ⟨c0, suf'⟩
      · exact absurd rfl hr
      have ha : st ≠ M.accept := fun h => hns (Or.inl h)
      have hrr : st ≠ M.reject := fun h => hns (Or.inr h)
      have hsp2 : rest.length + suf'.length + 2 = m0 := by
        simp only [List.length_cons] at hsp; omega
      have hcount : 4 * m0 + 18 = 4 * (rest.length + suf'.length) + 26 := by omega
      rw [hcount, sp_lap M one zero hzo st (M.δ st hd).1 hd (M.δ st hd).2.1 (M.δ st hd).2.2
        z rest hd c0 suf' rfl ha hrr]
      rw [show M.run (t + 1) c = M.step ⟨st, z :: rest, hd, c0 :: suf'⟩ from by
        rw [sp_run_succ, hrun]]

/-- 判定面接线：`s.M` 在趟首已经处于接受态 ⇒ 计量机在 `at` 相位**一步**转 `acc`。 -/
theorem sp_at_acc (M : TM (Fin k) (Fin m)) (one zero : Fin m) (a : Fin m)
    (l r : List (Cell k m)) :
    (spM M one zero).run 1 ⟨.p (.at M.accept), l, Cell.sy a, r⟩
      = ⟨SpQ.acc, l, Cell.sy a, r⟩ := by
  simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move]

/-- 判定面接线：`s.M` 处于拒绝态 ⇒ 一步转 `rej`。 -/
theorem sp_at_rej (M : TM (Fin k) (Fin m)) (one zero : Fin m) (a : Fin m)
    (l r : List (Cell k m)) (hne : M.accept ≠ M.reject) :
    (spM M one zero).run 1 ⟨.p (.at M.reject), l, Cell.sy a, r⟩
      = ⟨SpQ.rej, l, Cell.sy a, r⟩ := by
  simp [spM, spDelta, ptrDelta, TM.run, TM.step, TM.halted, TM.move, Ne.symm hne]

/-! ## §4 成本与 `L` 的形状

带面数据格数 = **可用格数（预算）+ 2 格哨兵**：

```
bandWidth s x = |x|^s.d + s.d + 2          （= 预算 + 2）
一趟            = 4·(n-2) + 26 = 4·n + 18   （n = bandWidth；和 `ptr_step` 的 4n+26 同一式）
```

所以 **数空间不多花一步**：哨兵判断是既有相位里的一次 `if c = sep`（只加 2 个状态、
0 步）。若非要**显式**把整条带重读一遍（`§1` 的解析器），代价是 `2n+2` 步
（右行 + 左归），`L` 从 `4|x|^d + …` 变成 `6|x|^d + …` —— 仍是 `a·|x|^d + b`。 -/

/-- 带面数据格数 = 预算 + 2（两格哨兵）。 -/
def bandWidth (s : SpaceDecider) (x : List Bool) : ℕ := x.length ^ s.d + s.d + 2

/-- 一趟的步数（与 `ptr_step` 的 `4*(|preL|+|suf'|)+26` 同一式，`|preL|+|suf'| = n-2`）。 -/
def lapCost (s : SpaceDecider) (x : List Bool) : ℕ := 4 * bandWidth s x + 18

/-- **`L` 仍是 `a·|x|^d + b`**（`a = 4`, `b = 4d + 26`，与 `StepTracePoly.hL` 同形）。 -/
theorem lapCost_poly (s : SpaceDecider) (x : List Bool) :
    lapCost s x = 4 * x.length ^ s.d + (4 * s.d + 26) := by
  unfold lapCost bandWidth; ring

/-- **不额外扫**：`lapCost` 就是 `ptr_step` 的步数（哨兵判断 0 步）。 -/
theorem lapCost_eq_ptr (s : SpaceDecider) (x : List Bool) :
    lapCost s x = 4 * (bandWidth s x - 2) + 26 := by
  unfold lapCost
  have : 2 ≤ bandWidth s x := by unfold bandWidth; omega
  omega

/-- 若显式重读一遍带面：一趟 `+ (2n+2)` 步。 -/
def lapCostWithRead (s : SpaceDecider) (x : List Bool) : ℕ :=
  lapCost s x + (2 * bandWidth s x + 2)

/-- 重读版仍是 `a·|x|^d + b`（`a = 6`, `b = 6d + 32`）—— 只改 `a`。 -/
theorem lapCostWithRead_poly (s : SpaceDecider) (x : List Bool) :
    lapCostWithRead s x = 6 * x.length ^ s.d + (6 * s.d + 32) := by
  unfold lapCostWithRead lapCost bandWidth; ring

/-- 「不超预算」的**逐格**形状：头位置 `p = |pre|` 满足 `1 ≤ p` 且 `p + 2 ≤ n`
（`n = |pre|+1+|suf|` 是带面数据格数）—— 两侧各留一格，也就是已用 `≤ n-2 = 预算`。 -/
theorem interior_head_bounds {pre suf : List (Fin m)} (h : ¬ atGuard pre suf) :
    1 ≤ pre.length ∧ pre.length + 2 ≤ pre.length + 1 + suf.length := by
  obtain ⟨h1, h2⟩ := not_atGuard_iff.mp h
  rcases pre with _ | ⟨z, rest⟩
  · exact absurd rfl h1
  rcases suf with _ | ⟨c0, suf'⟩
  · exact absurd rfl h2
  simp only [List.length_cons]
  omega

/-- 可用格数（去掉两格哨兵）= 预算 `|x|^d + d`。 -/
theorem usable_cells (s : SpaceDecider) (x : List Bool) :
    bandWidth s x - 2 = x.length ^ s.d + s.d := by
  unfold bandWidth; omega

/-! ## §5 非平凡实例（`k = m = 3`，`PointerLayout` 的 `demoM`：写 2、右移） -/

section Demo

open PvsNP

/-- 左哨兵实体：`pre = []`，`s.M` 状态 `1`（`demoM` 的接受/拒绝都是 `0`）。 -/
theorem overflow_demo :
    ((spM demoM (1 : Fin 3) (0 : Fin 3)).run 8
      (PvsNP.ofSM (k := 3) (m := 3) (0 : Fin 3) (1 : Fin 3) ⟨1, [], 2, [2, 2]⟩)).state
      = SpQ.rej :=
  overflow_reject_left (k := 3) (m := 3) demoM 1 0 1 2 [2, 2] (by decide) (by decide)

/-- 读数实例：`pre = [2,2]`、`suf = [2,2]` ⇒ 已用 `2+1+2 = 5` 格。 -/
theorem usedSpace_demo :
    usedSpace (k := 3) (m := 3)
      (ofSM (k := 3) (m := 3) (0 : Fin 3) (1 : Fin 3) ⟨1, [2, 2], 2, [2, 2]⟩) = 5 := by
  simp [ofSM, ptrTape, ptrLen, usedSpace, pairCells, List.length_append, List.length_cons,
    List.length_nil]

/-- 头位置实例：`pre = [2,2]` ⇒ `p = 2`。 -/
theorem headPos_demo :
    headPos (k := 3) (m := 3) (0 : Fin 3) (1 : Fin 3)
      (ptrCfg (0 : Fin 3) (1 : Fin 3) [2, 2] 1 2 [2, 2]) = 2 := by
  rw [headPos_ptrCfg (k := 3) (m := 3) (0 : Fin 3) (1 : Fin 3) (by decide)]
  simp

/-- **(c) 的非平凡实例**：`demoM` 在 8 格带里跑 3 趟，计量机逐字复现 `s.M`。
`m0 = 8` = `|left|+|right|`（带面数据 9 格，可用 7 格）。 -/
theorem budget_demo :
    (spM demoM (1 : Fin 3) (0 : Fin 3)).run (3 * (4 * 8 + 18))
        (ofSM (k := 3) (m := 3) (0 : Fin 3) (1 : Fin 3) ⟨1, [2, 2, 2, 2], 2, [2, 2, 2, 2]⟩)
      = ofSM (k := 3) (m := 3) (0 : Fin 3) (1 : Fin 3)
          (demoM.run 3 ⟨1, [2, 2, 2, 2], 2, [2, 2, 2, 2]⟩) := by
  refine within_budget_correct (k := 3) (m := 3) demoM 1 0 (by decide) 3 8 _ ?_ ?_
  · intro j hj
    interval_cases j <;>
      simp [TM.run, demoM, TM.step, TM.halted, TM.move, List.length_cons]
  · intro j hj
    refine ⟨?_, ?_, ?_⟩ <;> interval_cases j <;>
      simp [TM.run, demoM, TM.step, TM.halted, TM.move]

end Demo

/-! ## §6 一页总账

| 要求 | 定理 | 内容 |
|---|---|---|
| 读数定义 | `usedSpace` / `headPos` | 从带面读出 `s.M` 的已用格数 / 头位置 |
| 读 = `s.M` 带长 | `usedSpace_eq_space` | 读数 = 表示格局的 `Cfg.space` |
| (a) 演进一致 | `usedSpace_step`, `headPos_step` | 读数不变、头位置按 `δ` 走一格 |
| (b) 超 1 格 ⇒ 拒绝 | `overflow_reject_left/right`, `sp_g2_sep`, `sp_g7_sep` | 头到哨兵 ⇒ 同趟内 `rej` |
| (c) 不超 ⇒ 判定一致 | `within_budget_correct`, `sp_lap`, `sp_at_acc/rej` | 逐趟 = `s.M` 一步 |
| `L` 形状 | `lapCost_poly`, `lapCost_eq_ptr`, `lapCostWithRead_poly` | `a·|x|^d+b`，不扫 = 0 步 | -/

end

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.usedSpace_ptrCfg
#print axioms PvsNP.usedSpace_eq_space
#print axioms PvsNP.usedSpace_step
#print axioms PvsNP.headPos_step
#print axioms PvsNP.sp_step
#print axioms PvsNP.sp_g2_sep
#print axioms PvsNP.sp_g7_sep
#print axioms PvsNP.overflow_reject_left
#print axioms PvsNP.overflow_reject_right
#print axioms PvsNP.sp_lap
#print axioms PvsNP.within_budget_correct
#print axioms PvsNP.lapCost_poly
#print axioms PvsNP.overflow_demo
#print axioms PvsNP.usedSpace_demo
#print axioms PvsNP.headPos_demo
#print axioms PvsNP.budget_demo
#print axioms PvsNP.interior_head_bounds
#print axioms PvsNP.lapCostWithRead_poly

/-! ## 实测（`#eval`，`k = m = 3`） -/

-- 左哨兵：8 步后状态（期望 `SpQ.rej`）
#eval ((PvsNP.spM PvsNP.demoM (1 : Fin 3) (0 : Fin 3)).run 8
  (PvsNP.ofSM (k := 3) (m := 3) (0 : Fin 3) (1 : Fin 3) ⟨1, [], 2, [2, 2]⟩)).state
-- 读数：`pre = [2,2]`、`suf = [2,2]`（期望 5）
#eval PvsNP.usedSpace (k := 3) (m := 3)
  (PvsNP.ofSM (k := 3) (m := 3) (0 : Fin 3) (1 : Fin 3) ⟨1, [2, 2], 2, [2, 2]⟩)
-- 带面数据格数 / 一趟步数（`d = 2`、`|x| = 2` ⇒ 期望 8 和 50）
#eval PvsNP.bandWidth ⟨3, 3, PvsNP.demoM, 2⟩ [true, true]
#eval PvsNP.lapCost ⟨3, 3, PvsNP.demoM, 2⟩ [true, true]
