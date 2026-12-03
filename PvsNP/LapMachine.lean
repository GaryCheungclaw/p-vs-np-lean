import PvsNP.WindowBridge

/-!
# N37 串联 D.N：定位 → 6 格窗一步（run 11 的那颗核）→ 归位，每趟成本闭式

`WindowBridge.lean`（N36）给了三块零件、各自分开：

* `LocM`（块字母表）：从头扫到状态块，`pre.length + 1` 步（`loc_run_aux`）；
* `ScanStep6`（`Cell` 字母表）：6 格窗一步，字面闭式 `run 11`（`scanStep6_run`）。

本文件把**定位腿 + 6 格核 + 归位腿串成一台真机器** `N`（单一 `δ`、单一字母表
`NAlpha = Option (Cell k m)`、单一状态集 `NQ`），并证**每趟成本是闭式等式**：

```
LapCost n = 2 * n + 14        （n = 带面格数；a = 2、b = 14 是字面常数）
```

`2n+14` 是**等式**不是上界（§5 `lap_run_closed` 逐字等式；定位点 `i` 在求和里被消掉）：

```
1（离开哨兵）+ i（扫过前置格）+ 1（进核）+ 10（核内）+ 1（出核）
  + (n - i)（过窗含掉头）+ (n + 1)（归位含停机） = 2n + 14
```

`#eval` 用 3 块窗（6 格带面）跑出 26 = 2·6 + 14（§4）。

口径（诚实说明）：

* `N` 是**真机器**：`TM (NQ k m) (NAlpha k m)`，`δ` 逐条写死。串联靠相位标签把 `SQ6`
  的核状态嵌进 `NQ.ker`；`SQ6.done` 在 `N` 里**不是**停机态（`N` 的停机态只有
  `home/bad`），所以是「核跑完接着跑归位腿」，不是造接口。
* 带面布局：`none` = 左端 home 哨兵，`some c` = 普通格；窗 6 格
  `[st q, sy b, sy a, sy c, sy d, sep]`（`d` 是右邻的右邻，修掉 N35 的边界硬伤）。
  前置格 `pre` 可空、只含 `sy`；后置格 `post` 只要求无 `blank`（`st`/`sy`/`sep` 都行）。
* 本文件**不**声称接上了 `LapTMData.hlap`：还差 `encOf` 布局 ↔ 本机带面的翻译
  （§6 逐条列出）。

零 sorry / 零 admit / 零新增 axiom；只新建本文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace PvsNP

noncomputable section

variable {k m : ℕ}

/-! ## §1 字母表、状态集、机器本体 -/

/-- `N` 的字母表：`none` 是左端 home 哨兵，`some c` 是普通格。 -/
abbrev NAlpha (k m : ℕ) := Option (Cell k m)

/-- `N` 的状态：三相位 + 核状态（`SQ6` 嵌进 `ker`）+ 两个停机态。 -/
inductive NQ (k m : ℕ) where
  | scan0 : NQ k m
  | scan : NQ k m
  | scan2 : NQ k m
  | back : NQ k m
  | home : NQ k m
  | bad : NQ k m
  | ker (s : SQ6 k m) : NQ k m
  deriving DecidableEq, Repr

/-- 核状态永远不是停机态（`N` 只在 `home/bad` 停）。 -/
@[simp] theorem NQ.ker_ne_home (s : SQ6 k m) : (NQ.ker s : NQ k m) ≠ .home := by
  intro h; cases h

@[simp] theorem NQ.ker_ne_bad (s : SQ6 k m) : (NQ.ker s : NQ k m) ≠ .bad := by
  intro h; cases h

/-- 转移表：`scan0`（在哨兵上）→ `scan`（扫到状态格）→ `ker`（6 格核）→ `scan2`（越过窗口）
→ `back`（归位左行）→ `home`（停机）。 -/
def nDelta (M : TM (Fin k) (Fin m)) : NQ k m → NAlpha k m → NQ k m × NAlpha k m × Dir
  | .scan0, none => (.scan, none, .right)
  | .scan0, some c => (.scan0, some c, .right)
  | .scan, some (Cell.st q) => (.ker (SQ6.readL q), some (Cell.st q), .right)
  | .scan, some Cell.blank => (.back, some Cell.blank, .left)
  | .scan, some c => (.scan, some c, .right)
  | .scan, none => (.scan, none, .right)
  | .scan2, some Cell.blank => (.back, some Cell.blank, .left)
  | .scan2, c => (.scan2, c, .right)
  | .ker (SQ6.done), some c => (.scan2, some c, .right)
  | .ker (SQ6.bad), some c => (.bad, some c, .stay)
  | .ker s, some c =>
      let r := deltaStep6 M s c
      (.ker r.1, r.2.1, r.2.2)
  | .ker _, none => (.bad, none, .stay)
  | .back, none => (.home, none, .stay)
  | .back, some c => (.back, some c, .left)
  | .home, c => (.home, c, .stay)
  | .bad, c => (.bad, c, .stay)

/-- **串联机器 `N`**：定位到状态格 → 6 格核一步（进核 1 步 + 核内 10 步 + 出核 1 步）
→ 归位。 -/
def N (M : TM (Fin k) (Fin m)) : TM (NQ k m) (NAlpha k m) where
  start := .scan0
  accept := .home
  reject := .bad
  blank := some Cell.blank
  inp := fun _ => none
  δ := nDelta M

/-- 带子列表 → 格局（头在第一个格；空表用 blank）。 -/
def mzip (st : NQ k m) (l : List (NAlpha k m)) : List (NAlpha k m) → Cfg (NQ k m) (NAlpha k m)
  | [] => ⟨st, l, some Cell.blank, []⟩
  | x :: xs => ⟨st, l, x, xs⟩

/-! ## §2 一步引理（都绕开 `TM.step` 的 `if`，直接给结果格局） -/

/-- 哨兵上：`scan0` 右移进入 `scan`。 -/
theorem n_step_scan0_nil (M : TM (Fin k) (Fin m)) :
    (N M).step ⟨.scan0, [], none, []⟩ = ⟨.scan, [none], some Cell.blank, []⟩ := by
  simp [N, nDelta, TM.step, TM.halted, TM.move]

/-- 哨兵上：`scan0` 右移进入 `scan`（右带非空）。 -/
theorem n_step_scan0_cons (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m))
    (x : NAlpha k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.scan0, l, none, x :: xs⟩ = ⟨.scan, none :: l, x, xs⟩ := by
  simp [N, nDelta, TM.step, TM.halted, TM.move]

/-- `scan` 在符号格上右移。 -/
theorem n_step_sy (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (a : Fin m)
    (x : NAlpha k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.scan, l, some (Cell.sy a), x :: xs⟩
      = ⟨.scan, some (Cell.sy a) :: l, x, xs⟩ := by
  simp [N, nDelta, TM.step, TM.halted, TM.move]

/-- `scan` 在分隔格上右移。 -/
theorem n_step_sep (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m))
    (x : NAlpha k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.scan, l, some Cell.sep, x :: xs⟩
      = ⟨.scan, some Cell.sep :: l, x, xs⟩ := by
  simp [N, nDelta, TM.step, TM.halted, TM.move]

/-- `scan` 读到状态格：进核（`readL`），右移一格到左邻。 -/
theorem n_step_enter (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (q : Fin k)
    (b : Fin m) (x : NAlpha k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.scan, l, some (Cell.st q), some (Cell.sy b) :: x :: xs⟩
      = ⟨.ker (SQ6.readL q), some (Cell.st q) :: l, some (Cell.sy b), x :: xs⟩ := by
  simp [N, nDelta, TM.step, TM.halted, TM.move]

/-- `scan2` 在非空白格上右移（`scan2` 永不重触发核）。 -/
theorem n_step_scan2 (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (c : Cell k m)
    (h : c ≠ Cell.blank) (x : NAlpha k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.scan2, l, some c, x :: xs⟩ = ⟨.scan2, some c :: l, x, xs⟩ := by
  match c with
  | Cell.st q => simp [N, nDelta, TM.step, TM.halted, TM.move]
  | Cell.sy a => simp [N, nDelta, TM.step, TM.halted, TM.move]
  | Cell.sep => simp [N, nDelta, TM.step, TM.halted, TM.move]
  | Cell.blank => exact absurd rfl h

/-- `scan2` 在右端空白上：掉头转 `back`。 -/
theorem n_step_turn (M : TM (Fin k) (Fin m)) (y : NAlpha k m) (ys : List (NAlpha k m))
    (xs : List (NAlpha k m)) :
    (N M).step ⟨.scan2, y :: ys, some Cell.blank, xs⟩
      = ⟨.back, ys, y, some Cell.blank :: xs⟩ := by
  simp [N, nDelta, TM.step, TM.halted, TM.move]

/-- `back` 在非哨兵格上左移。 -/
theorem n_step_back_some (M : TM (Fin k) (Fin m)) (c c₀ : Cell k m) (l : List (NAlpha k m))
    (xs : List (NAlpha k m)) :
    (N M).step ⟨.back, some c :: l, some c₀, xs⟩ = ⟨.back, l, some c, some c₀ :: xs⟩ := by
  simp [N, nDelta, TM.step, TM.halted, TM.move]

/-- `back` 在哨兵上：停机于 `home`（`stay`，右带不动）。 -/
theorem n_step_back_halt (M : TM (Fin k) (Fin m)) (xs : List (NAlpha k m)) :
    (N M).step ⟨.back, [], none, xs⟩ = ⟨.home, [], none, xs⟩ := by
  simp [N, nDelta, TM.step, TM.halted, TM.move]

/-! ### 核内 10 步的单步引理（相位逐条） -/

theorem k_readL (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (q : Fin k) (b : Fin m)
    (x : NAlpha k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.ker (SQ6.readL q), l, some (Cell.sy b), x :: xs⟩
      = ⟨.ker (SQ6.readH q b), some (Cell.sy b) :: l, x, xs⟩ := by
  simp [N, nDelta, deltaStep6, TM.step, TM.halted, TM.move]

theorem k_readH (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (q : Fin k) (b a : Fin m)
    (x : NAlpha k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.ker (SQ6.readH q b), l, some (Cell.sy a), x :: xs⟩
      = ⟨.ker (SQ6.readR q b a), some (Cell.sy a) :: l, x, xs⟩ := by
  simp [N, nDelta, deltaStep6, TM.step, TM.halted, TM.move]

theorem k_readR (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (q : Fin k) (b a c : Fin m)
    (x : NAlpha k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.ker (SQ6.readR q b a), l, some (Cell.sy c), x :: xs⟩
      = ⟨.ker (SQ6.readR2 q b a c), some (Cell.sy c) :: l, x, xs⟩ := by
  simp [N, nDelta, deltaStep6, TM.step, TM.halted, TM.move]

theorem k_readR2 (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (q : Fin k) (b a c d : Fin m)
    (x : NAlpha k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.ker (SQ6.readR2 q b a c), l, some (Cell.sy d), x :: xs⟩
      = ⟨.ker (SQ6.readS q b a c d), some (Cell.sy d) :: l, x, xs⟩ := by
  simp [N, nDelta, deltaStep6, TM.step, TM.halted, TM.move]

theorem k_readS (M : TM (Fin k) (Fin m)) (ys : List (NAlpha k m)) (y : NAlpha k m)
    (q : Fin k) (b a c d : Fin m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.ker (SQ6.readS q b a c d), y :: ys, some Cell.sep, xs⟩
      = ⟨.ker (SQ6.w5 (outWin6 M q b a c d)), ys, y, some Cell.sep :: xs⟩ := by
  simp [N, nDelta, deltaStep6, outWin6, TM.step, TM.halted, TM.move]

theorem k_w5 (M : TM (Fin k) (Fin m)) (zs : List (NAlpha k m)) (z : NAlpha k m)
    (q : Fin k) (b a c d : Fin m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.ker (SQ6.w5 (outWin6 M q b a c d)), z :: zs, some (Cell.sy d), xs⟩
      = ⟨.ker (SQ6.w4 (outWin6 M q b a c d)), zs, z, some (outWin6 M q b a c d).o4 :: xs⟩ := by
  simp [N, nDelta, deltaStep6, TM.step, TM.halted, TM.move]

theorem k_w4 (M : TM (Fin k) (Fin m)) (zs : List (NAlpha k m)) (z : NAlpha k m)
    (q : Fin k) (b a c d : Fin m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.ker (SQ6.w4 (outWin6 M q b a c d)), z :: zs, some (Cell.sy c), xs⟩
      = ⟨.ker (SQ6.w3 (outWin6 M q b a c d)), zs, z, some (outWin6 M q b a c d).o3 :: xs⟩ := by
  simp [N, nDelta, deltaStep6, TM.step, TM.halted, TM.move]

theorem k_w3 (M : TM (Fin k) (Fin m)) (zs : List (NAlpha k m)) (z : NAlpha k m)
    (q : Fin k) (b a c d : Fin m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.ker (SQ6.w3 (outWin6 M q b a c d)), z :: zs, some (Cell.sy a), xs⟩
      = ⟨.ker (SQ6.w2 (outWin6 M q b a c d)), zs, z, some (outWin6 M q b a c d).o2 :: xs⟩ := by
  simp [N, nDelta, deltaStep6, TM.step, TM.halted, TM.move]

theorem k_w2 (M : TM (Fin k) (Fin m)) (zs : List (NAlpha k m)) (z : NAlpha k m)
    (q : Fin k) (b a c d : Fin m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.ker (SQ6.w2 (outWin6 M q b a c d)), z :: zs, some (Cell.sy b), xs⟩
      = ⟨.ker (SQ6.w1 (outWin6 M q b a c d)), zs, z, some (outWin6 M q b a c d).o1 :: xs⟩ := by
  simp [N, nDelta, deltaStep6, TM.step, TM.halted, TM.move]

theorem k_w1 (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (q : Fin k) (b a c d : Fin m)
    (c₀ : Cell k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.ker (SQ6.w1 (outWin6 M q b a c d)), l, some c₀, xs⟩
      = ⟨.ker SQ6.done, l, some (outWin6 M q b a c d).o0, xs⟩ := by
  simp [N, nDelta, deltaStep6, TM.step, TM.halted, TM.move]

/-- 出核：`ker done` 右移一格回 `scan2`。 -/
theorem n_step_resume (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (c : Cell k m)
    (x : NAlpha k m) (xs : List (NAlpha k m)) :
    (N M).step ⟨.ker SQ6.done, l, some c, x :: xs⟩
      = ⟨.scan2, some c :: l, x, xs⟩ := by
  simp [N, nDelta, TM.step, TM.halted, TM.move]

/-! ## §3 整腿的多步引理 -/

/-- **核内 10 步**（从 `readL q`（头在左邻）到 `done`，写回 6 格、头回窗首）。
N36 `scanStep6_run`（`run 11` = 进核 1 步 + 这 10 步）的后半段。 -/
theorem n_ker_run (M : TM (Fin k) (Fin m)) (l : List (NAlpha k m)) (q : Fin k)
    (b a c d : Fin m) (xs : List (NAlpha k m)) :
    (N M).run 10 ⟨.ker (SQ6.readL q), some (Cell.st q) :: l, some (Cell.sy b),
        some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: xs⟩
      = ⟨.ker SQ6.done, l, some (outWin6 M q b a c d).o0,
        some (outWin6 M q b a c d).o1 :: some (outWin6 M q b a c d).o2
          :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4
          :: some (outWin6 M q b a c d).o5 :: xs⟩ := by
  rw [show (N M).run 10 ⟨.ker (SQ6.readL q), some (Cell.st q) :: l, some (Cell.sy b),
        some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: xs⟩
      = (N M).run 9 ((N M).step ⟨.ker (SQ6.readL q), some (Cell.st q) :: l, some (Cell.sy b),
        some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: xs⟩) from rfl]
  rw [k_readL M (some (Cell.st q) :: l) q b (some (Cell.sy a)) (some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: xs)]
  rw [show (N M).run 9 ⟨.ker (SQ6.readH q b), some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy a), some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: xs⟩
      = (N M).run 8 ((N M).step ⟨.ker (SQ6.readH q b), some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy a), some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: xs⟩) from rfl]
  rw [k_readH M (some (Cell.sy b) :: some (Cell.st q) :: l) q b a (some (Cell.sy c)) (some (Cell.sy d) :: some Cell.sep :: xs)]
  rw [show (N M).run 8 ⟨.ker (SQ6.readR q b a), some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy c), some (Cell.sy d) :: some Cell.sep :: xs⟩
      = (N M).run 7 ((N M).step ⟨.ker (SQ6.readR q b a), some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy c), some (Cell.sy d) :: some Cell.sep :: xs⟩) from rfl]
  rw [k_readR M (some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l) q b a c (some (Cell.sy d)) (some Cell.sep :: xs)]
  rw [show (N M).run 7 ⟨.ker (SQ6.readR2 q b a c), some (Cell.sy c) :: some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy d), some Cell.sep :: xs⟩
      = (N M).run 6 ((N M).step ⟨.ker (SQ6.readR2 q b a c), some (Cell.sy c) :: some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy d), some Cell.sep :: xs⟩) from rfl]
  rw [k_readR2 M (some (Cell.sy c) :: some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l) q b a c d (some Cell.sep) xs]
  rw [show (N M).run 6 ⟨.ker (SQ6.readS q b a c d), some (Cell.sy d) :: some (Cell.sy c) :: some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l,
        some Cell.sep, xs⟩
      = (N M).run 5 ((N M).step ⟨.ker (SQ6.readS q b a c d), some (Cell.sy d) :: some (Cell.sy c) :: some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l,
        some Cell.sep, xs⟩) from rfl]
  rw [k_readS M (some (Cell.sy c) :: some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l) (some (Cell.sy d)) q b a c d xs]
  rw [show (N M).run 5 ⟨.ker (SQ6.w5 (outWin6 M q b a c d)), some (Cell.sy c) :: some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy d), some Cell.sep :: xs⟩
      = (N M).run 4 ((N M).step ⟨.ker (SQ6.w5 (outWin6 M q b a c d)), some (Cell.sy c) :: some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy d), some Cell.sep :: xs⟩) from rfl]
  rw [k_w5 M (some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l) (some (Cell.sy c)) q b a c d (some Cell.sep :: xs)]
  rw [show (N M).run 4 ⟨.ker (SQ6.w4 (outWin6 M q b a c d)), some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy c), some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs⟩
      = (N M).run 3 ((N M).step ⟨.ker (SQ6.w4 (outWin6 M q b a c d)), some (Cell.sy a) :: some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy c), some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs⟩) from rfl]
  rw [k_w4 M (some (Cell.sy b) :: some (Cell.st q) :: l) (some (Cell.sy a)) q b a c d (some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs)]
  rw [show (N M).run 3 ⟨.ker (SQ6.w3 (outWin6 M q b a c d)), some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy a), some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs⟩
      = (N M).run 2 ((N M).step ⟨.ker (SQ6.w3 (outWin6 M q b a c d)), some (Cell.sy b) :: some (Cell.st q) :: l,
        some (Cell.sy a), some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs⟩) from rfl]
  rw [k_w3 M (some (Cell.st q) :: l) (some (Cell.sy b)) q b a c d (some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs)]
  rw [show (N M).run 2 ⟨.ker (SQ6.w2 (outWin6 M q b a c d)), some (Cell.st q) :: l,
        some (Cell.sy b), some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs⟩
      = (N M).run 1 ((N M).step ⟨.ker (SQ6.w2 (outWin6 M q b a c d)), some (Cell.st q) :: l,
        some (Cell.sy b), some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs⟩) from rfl]
  rw [k_w2 M l (some (Cell.st q)) q b a c d (some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs)]
  rw [show (N M).run 1 ⟨.ker (SQ6.w1 (outWin6 M q b a c d)), l, some (Cell.st q),
        some (outWin6 M q b a c d).o1 :: some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs⟩
      = (N M).step ⟨.ker (SQ6.w1 (outWin6 M q b a c d)), l, some (Cell.st q),
        some (outWin6 M q b a c d).o1 :: some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs⟩ from rfl]
  rw [k_w1 M l q b a c d (Cell.st q) (some (outWin6 M q b a c d).o1 :: some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some Cell.sep :: xs)]
  rfl


/-- `back` 从首格跨到哨兵：左带只剩 `[none]`。 -/
theorem n_step_back_last (M : TM (Fin k) (Fin m)) (c : Cell k m)
    (xs : List (NAlpha k m)) :
    (N M).step ⟨.back, [none], some c, xs⟩ = ⟨.back, [], none, some c :: xs⟩ := by
  simp [N, nDelta, TM.step, TM.halted, TM.move]

/-- 定位腿：从第一个符号格扫过 `cs` 到达状态格。 -/
theorem n_scan_sy_run (M : TM (Fin k) (Fin m)) (acc : List (NAlpha k m)) :
    ∀ (c : Fin m) (cs : List (Fin m)) (q : Fin k) (rest : List (NAlpha k m)),
      (N M).run (cs.length + 1)
        ⟨.scan, acc, some (Cell.sy c),
          cs.map (fun a => some (Cell.sy a)) ++ some (Cell.st q) :: rest⟩
        = ⟨.scan, (cs.map (fun a => some (Cell.sy a))).reverse ++ some (Cell.sy c) :: acc,
            some (Cell.st q), rest⟩
  | c, [], q, rest => by
      simp [TM.run, n_step_sy]
  | c, a :: as, q, rest => by
      rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp]
      rw [TM.run_succ_step]
      simp only [List.map_cons]
      rw [List.cons_append]
      rw [n_step_sy M acc c (some (Cell.sy a))]
      rw [n_scan_sy_run M (some (Cell.sy c) :: acc) a as q rest]
      simp [List.reverse_cons, List.append_assoc]

/-- 定位整腿：离开哨兵 + 扫过 `pre` ⇒ 停在状态格上。 -/
theorem n_locate_run (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q : Fin k)
    (b a c d : Fin m) (post : List (Cell k m)) :
    (N M).run (pre.length + 1)
      ⟨.scan0, [], none,
        pre.map (fun a => some (Cell.sy a)) ++
        some (Cell.st q) :: some (Cell.sy b) :: some (Cell.sy a) :: some (Cell.sy c) ::
          some (Cell.sy d) :: some Cell.sep :: post.map (fun c => some c)⟩
      = ⟨.scan, (pre.map (fun a => some (Cell.sy a))).reverse ++ [none], some (Cell.st q),
          some (Cell.sy b) :: some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) ::
            some Cell.sep :: post.map (fun c => some c)⟩ := by
  cases pre with
  | nil =>
      simp [TM.run, n_step_scan0_cons]
  | cons c0 cs =>
      rw [show (c0 :: cs).length + 1 = (cs.length + 1) + 1 by simp]
      rw [TM.run_succ_step]
      simp only [List.map_cons]
      rw [List.cons_append]
      rw [n_step_scan0_cons]
      rw [n_scan_sy_run M [none] c0 cs q
        (some (Cell.sy b) :: some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) ::
          some Cell.sep :: post.map (fun c => some c))]
      simp [List.reverse_cons, List.append_assoc]

/-- `scan2` 走到最右端空白（右带已空时补 blank）的单步。 -/
theorem n_step_scan2_end (M : TM (Fin k) (Fin m)) (acc : List (NAlpha k m))
    (c : Cell k m) (hc : c ≠ Cell.blank) :
    (N M).step ⟨.scan2, acc, some c, []⟩
      = ⟨.scan2, some c :: acc, some Cell.blank, []⟩ := by
  match c with
  | Cell.st q => simp [N, nDelta, TM.step, TM.halted, TM.move]
  | Cell.sy a => simp [N, nDelta, TM.step, TM.halted, TM.move]
  | Cell.sep => simp [N, nDelta, TM.step, TM.halted, TM.move]
  | Cell.blank => exact absurd rfl hc

/-- 过窗腿：从 `c` 扫过 `cs` 到最右端空白。 -/
theorem n_scan2_run (M : TM (Fin k) (Fin m)) (acc : List (NAlpha k m)) :
    ∀ (c : Cell k m) (cs : List (Cell k m)),
      c ≠ Cell.blank → (∀ x ∈ cs, x ≠ Cell.blank) →
      (N M).run (cs.length + 1)
        ⟨.scan2, acc, some c, cs.map (fun c => some c)⟩
        = ⟨.scan2, (cs.map (fun c => some c)).reverse ++ some c :: acc,
            some Cell.blank, []⟩
  | c, [], hc, _ => by
      simp [TM.run, n_step_scan2_end M acc c hc]
  | c, x :: xs, hc, hxs => by
      rw [show (x :: xs).length + 1 = (xs.length + 1) + 1 by simp]
      rw [TM.run_succ_step]
      have hx : x ≠ Cell.blank := hxs x (by simp)
      simp only [List.map_cons]
      rw [n_step_scan2 M acc c hc (some x) (xs.map (fun c => some c))]
      rw [n_scan2_run M (some c :: acc) x xs hx (fun y hy => hxs y (by simp [hy]))]
      simp [List.reverse_cons, List.append_assoc]

/-- 归位腿（逆序格表）：从末格左行到哨兵并停机。 -/
theorem n_back_run_aux (M : TM (Fin k) (Fin m)) :
    ∀ (rs : List (Cell k m)) (c : Cell k m) (xs : List (NAlpha k m)),
      (N M).run (rs.length + 2)
        ⟨.back, rs.map (fun c => some c) ++ ([none] : List (NAlpha k m)), some c, xs⟩
        = ⟨.home, [], none, rs.reverse.map (fun c => some c) ++ some c :: xs⟩
  | [], c, xs => by
      rw [show (([].length : ℕ) + 2) = ((([] : List (Cell k m)).length) + 1) + 1 by omega]
      rw [TM.run_succ_step]
      simp only [List.map_nil, List.nil_append]
      rw [n_step_back_last M c xs]
      simp [TM.run, n_step_back_halt]
  | x :: rs, c, xs => by
      rw [show (x :: rs).length + 2 = ((x :: rs).length + 1) + 1 by omega]
      rw [TM.run_succ_step]
      rw [show (x :: rs).length + 1 = rs.length + 2 by simp]
      simp only [List.map_cons, List.cons_append]
      rw [n_step_back_some M x c (rs.map (fun c => some c) ++ ([none] : List (NAlpha k m))) xs]
      rw [n_back_run_aux M rs x (some c :: xs)]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

/-- 归位腿：从末格（头在 `c`，右带 `xs`）左边走到哨兵并停机。 -/
theorem n_back_run (M : TM (Fin k) (Fin m)) (cs : List (Cell k m)) (c : Cell k m)
    (xs : List (NAlpha k m)) :
    (N M).run (cs.length + 2)
      ⟨.back, (cs.map (fun c => some c)).reverse ++ ([none] : List (NAlpha k m)), some c, xs⟩
      = ⟨.home, [], none, (cs.map (fun c => some c)) ++ some c :: xs⟩ := by
  have h := n_back_run_aux M cs.reverse c xs
  simpa [List.map_reverse, List.length_reverse, List.reverse_reverse] using h

/-- 收尾腿（逆序格表）：掉头 + 归位 + 停机，共 `rs.length + 2` 步。 -/
theorem n_finish_run_aux (M : TM (Fin k) (Fin m)) :
    ∀ (rs : List (Cell k m)), rs ≠ [] →
      (N M).run (rs.length + 2)
        ⟨.scan2, rs.map (fun c => some c) ++ ([none] : List (NAlpha k m)), some Cell.blank, []⟩
        = ⟨.home, [], none,
            rs.reverse.map (fun c => some c) ++ ([some Cell.blank] : List (NAlpha k m))⟩
  | [], h => absurd rfl h
  | x :: rs, _ => by
      rw [show (x :: rs).length + 2 = ((x :: rs).length + 1) + 1 by omega]
      rw [TM.run_succ_step]
      rw [show (x :: rs).length + 1 = rs.length + 2 by simp]
      simp only [List.map_cons, List.cons_append]
      rw [n_step_turn M (some x) (rs.map (fun c => some c) ++ ([none] : List (NAlpha k m))) []]
      rw [n_back_run_aux M rs x [some Cell.blank]]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

/-- 收尾腿：过窗末端掉头 + 归位 + 停机，共 `n + 2` 步。 -/
theorem n_finish_run (M : TM (Fin k) (Fin m)) (cells : List (Cell k m)) (hne : cells ≠ []) :
    (N M).run (cells.length + 2)
      ⟨.scan2, (cells.map (fun c => some c)).reverse ++ ([none] : List (NAlpha k m)),
        some Cell.blank, []⟩
      = ⟨.home, [], none,
          (cells.map (fun c => some c)) ++ ([some Cell.blank] : List (NAlpha k m))⟩ := by
  have h := n_finish_run_aux M cells.reverse (by simpa using hne)
  simpa [List.map_reverse, List.length_reverse, List.reverse_reverse] using h

/-! ## §4 `#eval`：3 块窗（6 格带面）跑一趟 = 26 步 = 2·6 + 14

玩具 `M = toyM`（`(0,0) ↦ (1,1,R)`、`(0,1) ↦ (0,0,L)`、其余 `stay`）。
带面：`none` 哨兵 + `[st 0, sy 1, sy 0, sy 1, sy 1, sep]`（6 格）。
-/

/-- 实例带面（6 格窗，前 / 后缀为空）。 -/
def body6 : List (NAlpha 2 2) :=
  [some (Cell.st 0), some (Cell.sy 1), some (Cell.sy 0), some (Cell.sy 1), some (Cell.sy 1),
    some Cell.sep]

/-- 从哨兵出发的起始格局。 -/
def start6 : Cfg (NQ 2 2) (NAlpha 2 2) := ⟨.scan0, [], none, body6⟩

-- 26 步：停机、状态 home、带面 = 改写后的 6 格 ++ [blank]（27 步也停，因为停机后是常值）
#eval ((N toyM).run 26 start6).state
-- 紧：25 步还没停
#eval ((N toyM).run 26 start6).head
#eval ((N toyM).run 26 start6).right
#eval ((N toyM).run 26 start6).left
-- 2 * 6 + 14
#eval 2 * 6 + 14

/-- 9 格带面：前置 1 格、后置 2 格，定位点右移 1 ⇒ 成本只随格数变。 -/
def body9 : List (NAlpha 2 2) :=
  [some (Cell.sy 1), some (Cell.st 0), some (Cell.sy 1), some (Cell.sy 0), some (Cell.sy 1),
    some (Cell.sy 1), some Cell.sep, some (Cell.sy 1), some Cell.sep]

def lap9 : Cfg (NQ 2 2) (NAlpha 2 2) := ⟨.scan0, [], none, body9⟩

#eval decide ((N toyM).halted ((N toyM).run 32 lap9))
#eval decide ((N toyM).halted ((N toyM).run 31 lap9))
#eval ((N toyM).run 32 lap9).state
#eval ((N toyM).run 32 lap9).right

-- 精细定位：最小停机步数
#eval (((List.range 28).map (fun k => (k, decide ((N toyM).halted ((N toyM).run k start6))))))
#eval (((List.range 36).map (fun k => (k, decide ((N toyM).halted ((N toyM).run k lap9))))))

-- 2 * 9 + 14
#eval 2 * 9 + 14

/-! ## §5 整趟成本闭式（`n` 格带面 ⇒ `2n + 14` 步） -/

/-- 每趟成本：`n` 格带面 ⇒ `2 * n + 14` 步。 -/
def LapCost (n : ℕ) : ℕ := 2 * n + 14

/-- 定义即闭式。 -/
theorem LapCost_eq (n : ℕ) : LapCost n = 2 * n + 14 := rfl

/-- `outWin6` 的 5 个输出格：`o1..o4` 是符号格，`o5` 是分隔格（都非空白）。 -/
theorem outWin6_ne_blank (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c d : Fin m) :
    (outWin6 M q b a c d).o1 ≠ Cell.blank ∧
    (outWin6 M q b a c d).o2 ≠ Cell.blank ∧
    (outWin6 M q b a c d).o3 ≠ Cell.blank ∧
    (outWin6 M q b a c d).o4 ≠ Cell.blank ∧
    (outWin6 M q b a c d).o5 = Cell.sep := by
  unfold outWin6
  generalize hd : M.δ q a = r
  obtain ⟨q', a', dir⟩ := r
  cases dir <;> simp

/-- **整趟成本闭式**：`n = pre.length + 6 + post.length` 格带面，`2n + 14` 步回 `home`。 -/
theorem lap_run_closed (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q : Fin k)
    (b a c d : Fin m) (post : List (Cell k m))
    (hpost : ∀ x ∈ post, x ≠ Cell.blank) :
    (N M).run (2 * (pre.length + 6 + post.length) + 14)
      ⟨.scan0, [], none, pre.map (fun a => some (Cell.sy a)) ++ some (Cell.st q) :: some (Cell.sy b) :: some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: post.map (fun c => some c)⟩
      = ⟨.home, [], none, pre.map (fun a => some (Cell.sy a)) ++ some (outWin6 M q b a c d).o0 :: some (outWin6 M q b a c d).o1 :: some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some (outWin6 M q b a c d).o5 :: post.map (fun c => some c) ++ ([some Cell.blank] : List (NAlpha k m))⟩ := by
  have h1 : (N M).run (pre.length + 1) ⟨.scan0, [], none, pre.map (fun a => some (Cell.sy a)) ++ some (Cell.st q) :: some (Cell.sy b) :: some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: post.map (fun c => some c)⟩ = ⟨.scan, (pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m)), some (Cell.st q), some (Cell.sy b) :: some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: post.map (fun c => some c)⟩ :=
    n_locate_run M pre q b a c d post
  have h2 : (N M).run 1 ⟨.scan, (pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m)), some (Cell.st q), some (Cell.sy b) :: some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: post.map (fun c => some c)⟩ = ⟨.ker (SQ6.readL q), some (Cell.st q) :: ((pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m))), some (Cell.sy b), some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: post.map (fun c => some c)⟩ := by
    simpa [TM.run] using
      (n_step_enter M ((pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m))) q b (some (Cell.sy a))
        (some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: (post.map (fun c => some c))))
  have h3 : (N M).run 10 ⟨.ker (SQ6.readL q), some (Cell.st q) :: ((pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m))), some (Cell.sy b), some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: post.map (fun c => some c)⟩ = ⟨.ker SQ6.done, ((pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m))), some (outWin6 M q b a c d).o0, some (outWin6 M q b a c d).o1 :: some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some (outWin6 M q b a c d).o5 :: post.map (fun c => some c)⟩ :=
    n_ker_run M ((pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m))) q b a c d (post.map (fun c => some c))
  have h4 : (N M).run 1 ⟨.ker SQ6.done, ((pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m))), some (outWin6 M q b a c d).o0, some (outWin6 M q b a c d).o1 :: some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some (outWin6 M q b a c d).o5 :: post.map (fun c => some c)⟩ = ⟨.scan2, some (outWin6 M q b a c d).o0 :: ((pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m))), some (outWin6 M q b a c d).o1, some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some (outWin6 M q b a c d).o5 :: post.map (fun c => some c)⟩ := by
    simpa [TM.run] using
      (n_step_resume M ((pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m))) (outWin6 M q b a c d).o0 (some (outWin6 M q b a c d).o1)
        (some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some (outWin6 M q b a c d).o5 :: (post.map (fun c => some c))))
  have hnb : ∀ x ∈ ([(outWin6 M q b a c d).o2, (outWin6 M q b a c d).o3, (outWin6 M q b a c d).o4, (outWin6 M q b a c d).o5] ++ post).map (fun c => some c), x ≠ some Cell.blank := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    have hw' : w = (outWin6 M q b a c d).o2 ∨ w = (outWin6 M q b a c d).o3 ∨
        w = (outWin6 M q b a c d).o4 ∨ w = (outWin6 M q b a c d).o5 ∨ w ∈ post := by
      simpa using hw
    rcases hw' with rfl | rfl | rfl | rfl | hw
    · intro h; exact (outWin6_ne_blank M q b a c d).2.1 (Option.some.inj h)
    · intro h; exact (outWin6_ne_blank M q b a c d).2.2.1 (Option.some.inj h)
    · intro h; exact (outWin6_ne_blank M q b a c d).2.2.2.1 (Option.some.inj h)
    · intro h
      have h5 := (outWin6_ne_blank M q b a c d).2.2.2.2
      rw [h5] at h
      simp at h
    · intro h; exact hpost w hw (Option.some.inj h)
  have h5 : (N M).run (post.length + 5) ⟨.scan2, some (outWin6 M q b a c d).o0 :: ((pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m))), some (outWin6 M q b a c d).o1, some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some (outWin6 M q b a c d).o5 :: post.map (fun c => some c)⟩ =
      ⟨.scan2, (pre.map (fun a => some (Cell.sy a)) ++ some (outWin6 M q b a c d).o0 :: some (outWin6 M q b a c d).o1 :: some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some (outWin6 M q b a c d).o5 :: post.map (fun c => some c)).reverse ++ ([none] : List (NAlpha k m)), some Cell.blank, []⟩ := by
    have h := n_scan2_run M (some (outWin6 M q b a c d).o0 :: ((pre.map (fun a => some (Cell.sy a))).reverse ++ ([none] : List (NAlpha k m)))) (outWin6 M q b a c d).o1 ([(outWin6 M q b a c d).o2, (outWin6 M q b a c d).o3, (outWin6 M q b a c d).o4, (outWin6 M q b a c d).o5] ++ post)
      (outWin6_ne_blank M q b a c d).1
      (by
        intro x hx h
        exact hnb (some x) (List.mem_map.mpr ⟨x, hx, rfl⟩) (by rw [h]))
    rw [show ([(outWin6 M q b a c d).o2, (outWin6 M q b a c d).o3, (outWin6 M q b a c d).o4, (outWin6 M q b a c d).o5] ++ post).length + 1 = post.length + 5 by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega] at h
    simpa [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.append_assoc] using h
  have h6 : (N M).run (pre.length + 6 + post.length + 2)
      ⟨.scan2, (pre.map (fun a => some (Cell.sy a)) ++ some (outWin6 M q b a c d).o0 :: some (outWin6 M q b a c d).o1 :: some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some (outWin6 M q b a c d).o5 :: post.map (fun c => some c)).reverse ++ ([none] : List (NAlpha k m)), some Cell.blank, []⟩
      = ⟨.home, [], none, pre.map (fun a => some (Cell.sy a)) ++ some (outWin6 M q b a c d).o0 :: some (outWin6 M q b a c d).o1 :: some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some (outWin6 M q b a c d).o5 :: post.map (fun c => some c) ++ ([some Cell.blank] : List (NAlpha k m))⟩ := by
    have h := n_finish_run M
      (pre.map (fun a => Cell.sy a) ++
        [(outWin6 M q b a c d).o0, (outWin6 M q b a c d).o1, (outWin6 M q b a c d).o2,
         (outWin6 M q b a c d).o3, (outWin6 M q b a c d).o4, (outWin6 M q b a c d).o5] ++ post)
      (by simp)
    have hlen : (pre.map (fun a => Cell.sy a) ++
        [(outWin6 M q b a c d).o0, (outWin6 M q b a c d).o1, (outWin6 M q b a c d).o2,
         (outWin6 M q b a c d).o3, (outWin6 M q b a c d).o4, (outWin6 M q b a c d).o5] ++ post).length
          = pre.length + 6 + post.length := by
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    rw [hlen] at h
    simpa [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      List.append_assoc] using h
  rw [show 2 * (pre.length + 6 + post.length) + 14
        = (pre.length + 1) + (1 + (10 + (1 + ((post.length + 5) +
            (pre.length + 6 + post.length + 2))))) by omega]
  rw [TM.run_add]
  rw [h1]
  rw [TM.run_add]
  rw [h2]
  rw [TM.run_add]
  rw [h3]
  rw [TM.run_add]
  rw [h4]
  rw [TM.run_add]
  rw [h5]
  rw [h6]

/-- **整趟成本闭式**：`n = pre.length + 6 + post.length` 格带面，`2n + 14` 步回 `home`。 -/
theorem lap_run_cost (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q : Fin k)
    (b a c d : Fin m) (post : List (Cell k m))
    (hpost : ∀ x ∈ post, x ≠ Cell.blank) :
    (N M).run (LapCost (pre.length + 6 + post.length))
      ⟨.scan0, [], none, pre.map (fun a => some (Cell.sy a)) ++ some (Cell.st q) :: some (Cell.sy b) :: some (Cell.sy a) :: some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep :: post.map (fun c => some c)⟩
      = ⟨.home, [], none, pre.map (fun a => some (Cell.sy a)) ++ some (outWin6 M q b a c d).o0 :: some (outWin6 M q b a c d).o1 :: some (outWin6 M q b a c d).o2 :: some (outWin6 M q b a c d).o3 :: some (outWin6 M q b a c d).o4 :: some (outWin6 M q b a c d).o5 :: post.map (fun c => some c) ++ ([some Cell.blank] : List (NAlpha k m))⟩ := by
  simpa [LapCost] using lap_run_closed M pre q b a c d post hpost


/-! ## §6 缺口（诚实交接：本文件没做的部分）

`lap_run_closed` 证的是**本机 `N` 自己带面布局**上的整趟等式，不是 `LapTMData.hlap`。
要接上 `PvsNP/BlockLapTM.lean` 的 `hlap`，还差下面四件，均不在本文件口径内：

1. **布局翻译**：`encOf`（`BlockLapTM`）把每个 `Blk = Option (Fin k) × Fin m`
   铺成定宽 `W = lapWidth x` 的块；本文件的带面是 `Option (Cell k m)` 一格一符号。
   缺 `encOf … ↔ band` 的双向翻译引理（含 `W` 补空白、块边界、`sep` 位置）。
2. **入口/停机对齐**：`D.N.init x` 必须生成上述 `encOf` 布局（`hinit`）；本文件的
   起始格局是 `⟨.scan0, [], none, band⟩`，`inp` 是占位 `none`，没有证明它就是
   `D.N.init x` 的像。
3. **`hlap` 的整步形状**：`LapTMData.hlap` 要求
   `D.N.run (D.L x) (encOf … (s.M.run t …)) = encOf … (s.M.step …)`；
   本文件只给 `N` 从「哨兵 + 带面」到「哨兵 + 改写带面」的 `2n+14` 步等式，
   没有 `encOf` 的读写、也没有把 `D.L x` 与 `pre.length + 6 + post.length` 对齐。
4. **窗口抽取**：6 格窗要求状态格右边恰有 `b a c d sep` 五格且 `d` 是右邻的右邻；
   `encOf` 的块宽 `W` 可能使这 6 格跨块/含填充，缺「从 `encOf` 布局抽出这 6 格」
   的引理。`pre` 只含 `sy`、`post` 非 `blank` 也是本文件定理的前提（真布局未必满足）。

以上缺口**没有**用 `sorry`/`admit`/新 axiom 假装补上；本文件保持 0 error 0 warning。
-/

end

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.NQ.ker_ne_home
#print axioms PvsNP.n_step_enter
#print axioms PvsNP.n_ker_run
#print axioms PvsNP.k_readS
#print axioms PvsNP.n_step_resume
#print axioms PvsNP.n_step_back_halt
#print axioms PvsNP.n_step_back_last
#print axioms PvsNP.n_scan_sy_run
#print axioms PvsNP.n_locate_run
#print axioms PvsNP.n_step_scan2_end
#print axioms PvsNP.n_scan2_run
#print axioms PvsNP.n_back_run
#print axioms PvsNP.n_finish_run
#print axioms PvsNP.outWin6_ne_blank
#print axioms PvsNP.lap_run_closed
#print axioms PvsNP.lap_run_cost
#print axioms PvsNP.LapCost

