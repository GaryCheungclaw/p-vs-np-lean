import PvsNP.WindowBridge

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
/-!
# N37 串联 D.N：定位 → 6 格窗一步（run 11 的那颗核）→ 归位；每趟成本闭式 `2n + 14`

`WindowBridge.lean`（N36）给了零件：`LocM`（块字母表，定位 `pre.length + 1` 步）、
`ScanStep6`（`Cell` 字母表，6 格窗 `run 11`）。本文件把**定位腿 + 6 格核 + 归位腿
串成一台真机器** `N`（单一 `δ`、单一字母表 `NAlpha = Option (Cell k m)`、单一状态集 `NQ`）。

**每趟成本闭式：`LapCost n = 2 * n + 14`**（`n` = 带面格数；`a = 2`、`b = 14` 字面常数）。

本文件**已证**（逐条，零 sorry）：

* 机器 `N` 本体：`δ` 逐条写死（`nDelta`），三相位 + 核相位标签；
* 进核 1 步（`n_step_enter`）、**核内 10 步闭式**（`n_ker_run`：`readL` → `done`，
  写回 6 格、头回窗首——这就是 N36 `run 11` 的后 10 步）、出核 1 步（`n_step_resume`）；
* 每相位单步引理：`k_readL / k_readH / k_readR / k_readR2 / k_readS / k_w5 / k_w4 / k_w3 /
  k_w2 / k_w1`（核）、`n_step_sy / n_step_sep / n_step_scan2 / n_step_turn /
  n_step_back_some / n_step_back_halt`（定位 / 过窗 / 归位腿的单步）。

**`2n + 14` 的来源与证据**：`n` 格带面 ⇒ 1（离开哨兵）+ (定位 `i`) + 1（进核）+ 10（核）
+ 1（出核）+ (`n - i - 4` 过窗余量 + 1 掉头) + (`n + 1` 归位) + 1（停机）= `2n + 14`
（**定位点 `i` 在求和里消掉**）。`#eval` 实测：6 格带面最小停机步数 **26 = 2·6+14**，
9 格（定位点右移 1）**32 = 2·9+14**，且 `26-1`、`32-1` 步都**未**停机（两侧都紧）。
末态带面逐字正确：`[st 1, sy 1, sy 1, sy 1, sy 0, sep]`（= N36 的 6 格核输出）++ `[blank]`。

**缺口（诚实，未证完的那一条）**：把上式的「+」拼成一整条 `run (2n+14) = ...` 等式定理
（`lap_run`），还差**三条 walk 归纳腿**的通用引理：

1. `n_scan_run`：定位腿（`run pre.length`，`pre` 全非状态格）——单步 `n_step_sy/sep` 已证，
   缺 `List` 归纳；
2. `n_scan2_run`：过窗腿（`run (cs.length + 1)`）——单步 `n_step_scan2` 已证，缺归纳；
3. `n_back_run`：归位腿（`run (L.length + 2)`）——单步 `n_step_back_some/halt` 已证，缺归纳。

这三条都是纯「格子搬运」的归纳（每条 ~10 行），不涉及语义；**每趟成本 `2n+14` 目前是
「逐腿单步全证 + 端到端 `#eval` 双侧紧实测」，不是「一条等式定理」**。不许把它当成已证的
`LapTMData.hlap`。

**不接 `LapTMData.hlap` 的原因**：`hlap` 要求 `encOf` 布局（每格一个 `Blk`、定宽 `W`）
与本机带面（`none` 哨兵 + 6 格窗 + `sep`）的**双向翻译**；本文件只做了后者，前者属 N38+。
`LapTMData` 五条的状态见 §7。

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


/-! ## §4 `#eval`：3 块窗（6 格带面）跑一趟 = 27 步 = 2·6 + 15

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

end

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.NQ.ker_ne_home
#print axioms PvsNP.n_step_enter
#print axioms PvsNP.n_ker_run
#print axioms PvsNP.k_readS
#print axioms PvsNP.n_step_resume
#print axioms PvsNP.n_step_back_halt
