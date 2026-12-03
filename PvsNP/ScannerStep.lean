import PvsNP.TuringMachine

/-!
# N35 参数化 5 格窗口一步（任意 `δ` 驱动）

`ScannerBlock.lean`（N34）里的改写是**写死的 tag 取反**：`none ↦ some 0`。
本文件把它换成**任意有限转移表** `M.δ : Fin k → Fin m → Fin k × Fin m × Dir` 驱动，
即真正为 `SpaceDecider.M`（`SpaceDecider` 的 `k` = 状态数、`m` = 字母表大小）服务的一步核。

窗口取 **5 格**，顺序为

```
[ 状态格 st q ] [ 左邻 sy b ] [ 当前 sy a ] [ 右邻 sy c ] [ 分隔 sep ]
    格0              格1           格2           格3          格4
```

机器 `ScanStep M` 的相位是：右行读 4 个数据格（状态在格 0 已读）→ 在格 4 算
`M.δ q a = (q', a', d)` → 左行把新 5 格写回 → **停机在格 0（原位置）**。

闭式步数 **`run 9`**（`9 = 2*5 - 1`：4 步右行 + 1 步读分隔并写格 4 + 4 步左行写回）。
`9` 是字面常数，不是「存在某个 k」。

## 语义边界（诚实说明，不是缺陷掩盖）

- `d = right` 时，新右邻是**窗口右边界之外**的格子，本核读不到，用 `M.blank` 占位；
  `d = left` 时同理新左邻用 `M.blank` 占位。任何「固定宽度滑动窗口」的局部核都有这一条；
  拼进整机时靠相邻窗口重叠重读来修正（见文件末 §5 的 `hlap` 缺口清单）。
- `TM.inp` 只是占位（`fun _ => .blank`）：本机的入口**不是** `TM.init x`，
  而是 `winCfg`（把 5 格窗口直接铺在带上）。这是「一步核」，不是独立判定语言用的机器。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件，不改其它文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

variable {k m : ℕ}

/-! ## §1 窗口字母表与机器状态（参数化到 `Fin k` / `Fin m`） -/

/-- 窗口里的一个格子：状态标记 / 数据符号 / 块分隔 / 空白。 -/
inductive Cell (k m : ℕ) where
  | st (q : Fin k)
  | sy (a : Fin m)
  | sep
  | blank
  deriving DecidableEq, Repr

/-- 5 格窗口的输出形状。 -/
structure Win5 (k m : ℕ) where
  o0 : Cell k m
  o1 : Cell k m
  o2 : Cell k m
  o3 : Cell k m
  o4 : Cell k m
  deriving DecidableEq, Repr

/-- 一步核的状态：
读相用状态把已读的 `(q, b, a, c)` 记下来；写相用状态携带整窗输出。
`done` 是接受态，`bad` 是拒绝态（遇到不合窗口布局的符号就掉进去）。 -/
inductive SQ (k m : ℕ) where
  | read0 : SQ k m
  | readL (q : Fin k) : SQ k m
  | readH (q : Fin k) (b : Fin m) : SQ k m
  | readR (q : Fin k) (b a : Fin m) : SQ k m
  | readS (q : Fin k) (b a c : Fin m) : SQ k m
  | w3 (w : Win5 k m) : SQ k m
  | w2 (w : Win5 k m) : SQ k m
  | w1 (w : Win5 k m) : SQ k m
  | w0 (w : Win5 k m) : SQ k m
  | done : SQ k m
  | bad : SQ k m
  deriving DecidableEq, Repr

/-- 一步输出窗口：`[st q', sy l', sy a', sy r', sep]`。
`d = right` 时 `r' = blank`（窗口外），`d = left` 时 `l' = blank`，见文件头。 -/
def outWin (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c : Fin m) : Win5 k m :=
  match M.δ q a with
  | (q', a', d) =>
      let tri : Fin m × Fin m × Fin m :=
        match d with
        | .right => (a', c, M.blank)
        | .left => (M.blank, b, a')
        | .stay => (b, a', c)
      { o0 := Cell.st q'
        o1 := Cell.sy tri.1
        o2 := Cell.sy tri.2.1
        o3 := Cell.sy tri.2.2
        o4 := Cell.sep }

/-! ## §2 机器本体（具名 δ，逐条写死） -/

/-- 一步核的转移表：9 条有效转移 + 2 条不动点 + 1 条兜底。 -/
def deltaStep (M : TM (Fin k) (Fin m)) : SQ k m → Cell k m → SQ k m × Cell k m × Dir
  | .read0, .st q => (.readL q, .st q, .right)
  | .readL q, .sy b => (.readH q b, .sy b, .right)
  | .readH q b, .sy a => (.readR q b a, .sy a, .right)
  | .readR q b a, .sy c => (.readS q b a c, .sy c, .right)
  | .readS q b a c, .sep =>
      let w := outWin M q b a c
      (.w3 w, .sep, .left)
  | .w3 w, _ => (.w2 w, w.o3, .left)
  | .w2 w, _ => (.w1 w, w.o2, .left)
  | .w1 w, _ => (.w0 w, w.o1, .left)
  | .w0 w, _ => (.done, w.o0, .stay)
  | .done, a => (.done, a, .stay)
  | .bad, a => (.bad, a, .stay)
  | _, a => (.bad, a, .stay)

/-- 一步核。`inp` 是占位：本机的入口是 `winCfg`（见文件头）。 -/
def ScanStep (M : TM (Fin k) (Fin m)) : TM (SQ k m) (Cell k m) where
  start := .read0
  accept := .done
  reject := .bad
  blank := .blank
  inp := fun _ => .blank
  δ := deltaStep M

/-! ## §3 起始 / 终止格局 -/

/-- 起始窗口格局：头在状态格（格 0），右侧依次是左邻、头符号、右邻、分隔。
`l` 是窗口左边的历史（反向），`rest` 是分隔右边的带子。 -/
def winCfg (l : List (Cell k m)) (q : Fin k) (b a c : Fin m) (rest : List (Cell k m)) :
    Cfg (SQ k m) (Cell k m) :=
  ⟨.read0, l, .st q, .sy b :: .sy a :: .sy c :: .sep :: rest⟩

/-- 终止格局：头回到格 0（原位置），状态 `done`，窗口已改写为 `outWin`。 -/
def winOut (M : TM (Fin k) (Fin m)) (q : Fin k) (b a c : Fin m)
    (l rest : List (Cell k m)) : Cfg (SQ k m) (Cell k m) :=
  let w := outWin M q b a c
  ⟨.done, l, w.o0, [w.o1, w.o2, w.o3, w.o4] ++ rest⟩

/-! ## §4 闭式步数：`run 9`，停在原位置 -/

/-- **主定理（闭式步数 `9`）**：任意 `M`、任意窗口内容，9 步正好改写 5 格并停机于格 0。 -/
theorem scanStep_run (M : TM (Fin k) (Fin m)) (l rest : List (Cell k m))
    (q : Fin k) (b a c : Fin m) :
    (ScanStep M).run 9 (winCfg l q b a c rest) = winOut M q b a c l rest := by
  generalize hd : M.δ q a = r
  obtain ⟨q', a', d⟩ := r
  cases d <;>
    simp [ScanStep, deltaStep, outWin, winCfg, winOut, hd, TM.run, TM.step, TM.halted, TM.move]

/-- 8 步时的精确格局：还差最后一步（头回到格 0，状态 `w0`，格 0 还是旧的状态格）。 -/
theorem scanStep_run_eight (M : TM (Fin k) (Fin m)) (l rest : List (Cell k m))
    (q : Fin k) (b a c : Fin m) :
    (ScanStep M).run 8 (winCfg l q b a c rest) =
      let w := outWin M q b a c
      ⟨SQ.w0 w, l, Cell.st q, [w.o1, w.o2, w.o3, w.o4] ++ rest⟩ := by
  generalize hd : M.δ q a = r
  obtain ⟨q', a', d⟩ := r
  cases d <;>
    simp [ScanStep, deltaStep, outWin, winCfg, hd, TM.run, TM.step, TM.halted, TM.move]

/-- `9` 是**紧的**：8 步时还未停机（状态是 `w0`，不是 `done`）。 -/
theorem scanStep_nine_tight (M : TM (Fin k) (Fin m)) (l rest : List (Cell k m))
    (q : Fin k) (b a c : Fin m) :
    ¬ (ScanStep M).halted ((ScanStep M).run 8 (winCfg l q b a c rest)) := by
  rw [scanStep_run_eight]
  simp [TM.halted, ScanStep]

/-- 跑完 9 步确实处于停机态。 -/
theorem scanStep_halted (M : TM (Fin k) (Fin m)) (l rest : List (Cell k m))
    (q : Fin k) (b a c : Fin m) :
    (ScanStep M).halted ((ScanStep M).run 9 (winCfg l q b a c rest)) := by
  rw [scanStep_run]
  exact Or.inl rfl

/-- 头确实停在格 0（`o0`），且左历史原封不动。 -/
theorem scanStep_head_stays (M : TM (Fin k) (Fin m)) (l rest : List (Cell k m))
    (q : Fin k) (b a c : Fin m) :
    ((ScanStep M).run 9 (winCfg l q b a c rest)).head = (outWin M q b a c).o0 ∧
      ((ScanStep M).run 9 (winCfg l q b a c rest)).left = l := by
  rw [scanStep_run]
  exact ⟨rfl, rfl⟩

/-! ## §5 `#eval`：`k = 2, m = 2` 的 5 格实例

玩具 `δ`：`(0,0) ↦ (1,1,right)`，`(0,1) ↦ (0,0,left)`，其余 `stay`。

实例 A（右移）：窗口 `[st 0, sy 1, sy 0, sy 1, sep]`（左邻 1、头 0、右邻 1），
`δ(0,0) = (1,1,right)`，输出应为 `[st 1, sy 1, sy 1, sy 0, sep]`
（新头 = 旧右邻 1，新左邻 = 写入的 1，新右邻 = 窗口外 → blank 0）。
实测印在下面（末态 `done`、`left = []`、`head = st 1`）。

实例 B（左移）：窗口 `[st 0, sy 1, sy 1, sy 1, sep]`，`δ(0,1) = (0,0,left)`，
输出应为 `[st 0, sy 0, sy 1, sy 0, sep]`（新头 = 旧左邻 1，新左邻 = 窗口外 → 0）。
-/

/-- 玩具转移表（`k = m = 2`）。 -/
def toyM : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a =>
    if q = 0 ∧ a = 0 then (1, 1, Dir.right)
    else if q = 0 ∧ a = 1 then (0, 0, Dir.left)
    else (0, 0, Dir.stay)

#eval (ScanStep toyM).run 9 (winCfg [] 0 1 0 1 [])
#eval ((ScanStep toyM).run 9 (winCfg [] 0 1 0 1 [])).state
#eval ((ScanStep toyM).run 9 (winCfg [] 0 1 0 1 [])).left
#eval ((ScanStep toyM).run 9 (winCfg [] 0 1 0 1 [])).head
#eval ((ScanStep toyM).run 9 (winCfg [] 0 1 0 1 [])).right

#eval ((ScanStep toyM).run 9 (winCfg [] 0 1 1 1 [])).head
#eval ((ScanStep toyM).run 9 (winCfg [] 0 1 1 1 [])).right

-- 紧性证据：8 步时状态还是 `w0 ...`（未停机），第 9 步才写格 0 并停机
#eval ((ScanStep toyM).run 8 (winCfg [] 0 1 0 1 [])).state
#eval decide ((ScanStep toyM).halted ((ScanStep toyM).run 8 (winCfg [] 0 1 0 1 [])))

/-- 实例 A 的等式形式（`#eval` 的数字由这条钉死）。 -/
theorem scanStep_toy_right :
    (ScanStep toyM).run 9 (winCfg [] 0 1 0 1 []) =
      ⟨SQ.done, [], Cell.st 1, [Cell.sy 1, Cell.sy 1, Cell.sy 0, Cell.sep]⟩ := by
  decide

/-- 实例 B 的等式形式。 -/
theorem scanStep_toy_left :
    (ScanStep toyM).run 9 (winCfg [] 0 1 1 1 []) =
      ⟨SQ.done, [], Cell.st 0, [Cell.sy 0, Cell.sy 1, Cell.sy 0, Cell.sep]⟩ := by
  decide

/-! ## §6 接 `LapTMData.hlap` 的形状（未证，缺口清单）

`LapTMData.hlap` 要求（`PvsNP/BlockLapTM.lean`）：

```
∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
  D.N.run (D.L x) (encOf s.M.accept D.N D.σ (lapWidth x) (s.M.run t (s.M.init x)))
    = encOf s.M.accept D.N D.σ (lapWidth x) (s.M.step (s.M.run t (s.M.init x)))
```

本文件给的是其中**唯一真正动带子的那一步**：给定「状态格 + 左邻 + 头 + 右邻 + 分隔」窗口，
9 步算出 `s.M.step` 的新 5 格，且头回原位。要接上去还差四件（都不是本文件口径内的）：

1. **布局对齐**：`encOf` 是「每格一个 `Blk = Option Q × Γ`、定宽 `W = lapWidth x`」，
   本文件窗口是「每 5 格一组」。需要 `encOf` 编码 ↔ 窗口串的双向翻译引理。
2. **定位机**：先扫全带找到状态格（`some q` 那格），再左右各读一格组成 5 格窗口，
   跑完 9 步后把 5 格写回并归位。`D.L x` 的闭式应是「定位 + 9 + 归位」= `O(W)` 的常数倍。
3. **边界修正**：`d = right/left` 时窗口外一格用 `blank` 占位，需由相邻窗口重叠重读，
   或在窗口右侧加 sentinel（6 格版本）。这是 5 格核的固有边界，不修就是错的。
4. **`hinit`**：`D.N.init x` 必须生成 `encOf` 布局，与本文件的 `winCfg` 不是同一个入口；
   还要证 `σ` 与 `Cell`/`Win5` 的往返一致。
-/

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.scanStep_run
#print axioms PvsNP.scanStep_run_eight
#print axioms PvsNP.scanStep_nine_tight
#print axioms PvsNP.scanStep_halted
#print axioms PvsNP.scanStep_head_stays
#print axioms PvsNP.scanStep_toy_right
#print axioms PvsNP.scanStep_toy_left
