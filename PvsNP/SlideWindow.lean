import PvsNP.ScannerStep

/-!
# N40 滑窗机：`st` / `sep` 随头滑一格，带长**严格不变**

`LayoutBridge.lean` §6 给了结论：N37 的 `N` 拿不到 `hlap`，硬原因之一（第 3 条）是
**每趟 +1 格**（`lap_space_succ`），物理内容是 `lap_run_closed` 结论里末尾那个
`[Cell.blank]`；边界障碍是「`st`/`sep` 钉死在原位、窗口缓冲不对称」。

本文件按 §6 的药方造一台**新机器** `slM`，不动 `N`、不动任何已有文件：

```
带面布局   pre | st q  b  a  c  d  sep | post        （pre 是 sy 串，post 是 Cell 串）
头          在 `st q` 那格（与 N37 相同的入口形状，但 st 可滑动）
一趟 17 步 读 z（pre 尾）、st、b、a、c、d、sep、e（post 头）→ 算 δ → 逆序写回 8 格
```

滑动的意思（三种方向，逐一写死），位置 `-1..6` 是相对 `st` 的格偏移：

```
stay :  pre        [st q'  b  a' c  d  sep]        e :: post'      （原位重写）
right:  pre ++ [b] [st q' a' c  d  e  sep]            post'        （st/sep 右滑一格）
left :  pre'       [st q' z  b  a' c  sep]   d :: e :: post'      （st/sep 左滑一格）
```

三行都是 **7 格进、7 格出**（`b` 让给左带 / `z` 收进窗 / `d` 让给右带），所以
**带长逐字相等**（`slide_run_closed`，等式不是 `≤`）。代价与边界写在 §6。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件；`slM` 是真 `TM`（具名 `δ` 逐条写死，
不是 Prop 接口）；`#eval` 用 `k = m = 2` 的实体机器跑。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace PvsNP

noncomputable section

variable {k m : ℕ}

/-! ## §1 一趟的 8 格数据（输出形状由 `dr` 决定） -/

/-- 一趟读到的全部数据：`q'` 新状态、`a'` 写入符号、`dr` 方向、`z` 左外格、
`b` 左邻、`c` 右邻、`d` 右邻的右邻、`e` 右外格。 -/
structure SlD (k m : ℕ) where
  q' : Fin k
  a' : Fin m
  dr : Dir
  z : Fin m
  b : Fin m
  c : Fin m
  d : Fin m
  e : Fin m
  deriving DecidableEq, Repr

/-- 位置 `-1`（`z` 那格）的输出。 -/
def oM (X : SlD k m) : Cell k m :=
  match X.dr with
  | .left => .st X.q'
  | _ => .sy X.z

/-- 位置 `0`（`st` 那格）的输出。 -/
def o0 (X : SlD k m) : Cell k m :=
  match X.dr with
  | .stay => .st X.q'
  | .right => .sy X.b
  | .left => .sy X.z

/-- 位置 `1`（`b` 那格）的输出。 -/
def o1 (X : SlD k m) : Cell k m :=
  match X.dr with
  | .right => .st X.q'
  | _ => .sy X.b

/-- 位置 `2`（头那格）的输出：三个方向都一样是 `a'`。 -/
def o2 (X : SlD k m) : Cell k m := .sy X.a'

/-- 位置 `3`（`c` 那格）的输出：原样。 -/
def o3 (X : SlD k m) : Cell k m := .sy X.c

/-- 位置 `4`（`d` 那格）的输出。 -/
def o4 (X : SlD k m) : Cell k m :=
  match X.dr with
  | .left => .sep
  | _ => .sy X.d

/-- 位置 `5`（`sep` 那格）的输出。 -/
def o5 (X : SlD k m) : Cell k m :=
  match X.dr with
  | .stay => .sep
  | .right => .sy X.e
  | .left => .sy X.d

/-- 位置 `6`（`e` 那格）的输出。 -/
def o6 (X : SlD k m) : Cell k m :=
  match X.dr with
  | .right => .sep
  | _ => .sy X.e

/-! ## §2 状态集与转移表（具名，逐条写死） -/

/-- `slM` 的状态：`home` 是唯一的「趟首/趟末」态（**不是**停机态，所以可以连着跑第二趟），
`rz/…/re` 是右行读相，`s5…s0/sm/p2` 是左行写相（写满 8 格再定位），`hard` 是边界错，`halt` 是停机。 -/
inductive SlQ (k m : ℕ) where
  | home : SlQ k m
  | rz (q : Fin k) : SlQ k m
  | bq (q : Fin k) (z : Fin m) : SlQ k m
  | ra (q : Fin k) (z : Fin m) : SlQ k m
  | rb (q : Fin k) (z b : Fin m) : SlQ k m
  | rc (q : Fin k) (z b a : Fin m) : SlQ k m
  | rd (q : Fin k) (z b a c : Fin m) : SlQ k m
  | rs (q : Fin k) (z b a c d : Fin m) : SlQ k m
  | re (q : Fin k) (z b a c d : Fin m) : SlQ k m
  | s5 (X : SlD k m) : SlQ k m
  | s4 (X : SlD k m) : SlQ k m
  | s3 (X : SlD k m) : SlQ k m
  | s2 (X : SlD k m) : SlQ k m
  | s1 (X : SlD k m) : SlQ k m
  | s0 (X : SlD k m) : SlQ k m
  | sm (X : SlD k m) : SlQ k m
  | p2 (X : SlD k m) : SlQ k m
  | hard : SlQ k m
  | halt : SlQ k m
  deriving DecidableEq, Repr

/-- 转移表：17 条有效转移（8 读 + 8 写 + 1 定位）+ 兜底。
位置：`z = -1`、`st = 0`、`b = 1`、`a = 2`、`c = 3`、`d = 4`、`sep = 5`、`e = 6`。 -/
def slDelta (M : TM (Fin k) (Fin m)) : SlQ k m → Cell k m → SlQ k m × Cell k m × Dir
  | .home, .st q => (.rz q, .st q, .left)
  | .rz q, .sy z => (.bq q z, .sy z, .right)
  | .bq q z, a => (.ra q z, a, .right)
  | .ra q z, .sy b => (.rb q z b, .sy b, .right)
  | .rb q z b, .sy a => (.rc q z b a, .sy a, .right)
  | .rc q z b a, .sy c => (.rd q z b a c, .sy c, .right)
  | .rd q z b a c, .sy d => (.rs q z b a c d, .sy d, .right)
  | .rs q z b a c d, .sep => (.re q z b a c d, .sep, .right)
  | .re q z b a c d, .sy e =>
      match M.δ q a with
      | (q', a', dr) =>
          (.s5 ⟨q', a', dr, z, b, c, d, e⟩, o6 ⟨q', a', dr, z, b, c, d, e⟩, .left)
  | .s5 X, _ => (.s4 X, o5 X, .left)
  | .s4 X, _ => (.s3 X, o4 X, .left)
  | .s3 X, _ => (.s2 X, o3 X, .left)
  | .s2 X, _ => (.s1 X, o2 X, .left)
  | .s1 X, _ => (.s0 X, o1 X, .left)
  | .s0 X, _ => (.sm X, o0 X, .left)
  | .sm X, _ => (.p2 X, oM X, if X.dr = .left then .stay else .right)
  | .p2 X, a => (.home, a, if X.dr = .left then .stay else if X.dr = .stay then .stay else .right)
  | .hard, a => (.hard, a, .stay)
  | .halt, a => (.halt, a, .stay)
  | _, a => (.hard, a, .stay)

/-- 滑窗机本体。`inp` 是占位（入口是 `slCfg`，见文件头）；`blank` 只在越界时才会被写。 -/
def slM (M : TM (Fin k) (Fin m)) : TM (SlQ k m) (Cell k m) where
  start := .home
  accept := .halt
  reject := .hard
  blank := .blank
  inp := fun _ => .blank
  δ := slDelta M

/-! ## §3 布局：`st` 贴着头，`sep` 贴着窗口右端，两者都随头滑 -/

/-- 趟首/趟末格局：左带 = `pre`（逆序），头 = `st q`，右带 = `[b, a, c, d, sep] ++ post`。
**没有左端哨兵**：`pre` 就是带的左端（越界会掉进 `hard`，正好当作边界信号，见 §6）。 -/
def slCfg (pre : List (Fin m)) (q : Fin k) (b a c d : Fin m)
    (post : List (Cell k m)) : Cfg (SlQ k m) (Cell k m) :=
  ⟨.home, pre.reverse.map (fun x => Cell.sy x), Cell.st q,
    [Cell.sy b, Cell.sy a, Cell.sy c, Cell.sy d, Cell.sep] ++ post⟩

/-- 带长：`左带 + 1 + 右带`（与 `Cfg.space` 同一定义，此处自带一份以免依赖别的文件）。 -/
def tapeLen {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + 1 + c.right.length

/-- 布局的带长闭式：`pre.length + 6 + post.length`。 -/
theorem slCfg_len (pre : List (Fin m)) (q : Fin k) (b a c d : Fin m)
    (post : List (Cell k m)) :
    tapeLen (slCfg pre q b a c d post) = pre.length + 6 + post.length := by
  simp [slCfg, tapeLen]
  omega

/-! ## §4 分三段证：读 9 步 → 写 6 步 → 定位 2 步（避开 `TM.step` 的指数复制） -/

/-- `run` 的加法律：`run (n+m) c = run m (run n c)`（`run` 按第一参数递减）。 -/
theorem run_add {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n m : ℕ) (c : Cfg Q Γ) :
    M.run (n + m) c = M.run m (M.run n c) := by
  induction n generalizing c with
  | zero => simp [TM.run]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [TM.run]
    rw [ih]

/-- 一趟算出来的 8 格数据（`dr` 留作变量：三个方向共用同一份读相/写相）。 -/
def mkX (M : TM (Fin k) (Fin m)) (q : Fin k) (a z b c d e : Fin m) : SlD k m :=
  match M.δ q a with
  | (q', a', dr) => ⟨q', a', dr, z, b, c, d, e⟩

/-- **读相 9 步**：从 `st q` 出发，左读 `z`、右读 `b a c d sep e`，写回位置 6，停在 `sep`（位置 5）。 -/
theorem read9 (M : TM (Fin k) (Fin m)) (pre' : List (Fin m)) (z : Fin m) (q : Fin k)
    (b a c d e0 : Fin m) (post' : List (Cell k m)) :
    (slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
      = ⟨SlQ.s5 (mkX M q a z b c d e0),
          Cell.sy d :: Cell.sy c :: Cell.sy a :: Cell.sy b :: Cell.st q :: Cell.sy z
            :: pre'.reverse.map (fun x => Cell.sy x),
          Cell.sep,
          o6 (mkX M q a z b c d e0) :: post'⟩ := by
  generalize hd : M.δ q a = r
  obtain ⟨q', a', dr⟩ := r
  simp [slM, slDelta, slCfg, mkX, o6, hd,
    TM.run, TM.step, TM.halted, TM.move, List.reverse_append]

/-- **写相 6 步**：位置 5…0 依次写回 `o5…o0`，停在 `z`（位置 -1）。 -/
theorem write6 (M : TM (Fin k) (Fin m)) (X : SlD k m) (pre' : List (Fin m)) (q : Fin k)
    (a z b c d : Fin m) (post' : List (Cell k m)) :
    (slM M).run 6
        ⟨SlQ.s5 X,
          Cell.sy d :: Cell.sy c :: Cell.sy a :: Cell.sy b :: Cell.st q :: Cell.sy z
            :: pre'.reverse.map (fun x => Cell.sy x),
          Cell.sep,
          o6 X :: post'⟩
      = ⟨SlQ.sm X, pre'.reverse.map (fun x => Cell.sy x), Cell.sy z,
          [o0 X, o1 X, o2 X, o3 X, o4 X, o5 X, o6 X] ++ post'⟩ := by
  simp [slM, slDelta, TM.run, TM.step, TM.halted, TM.move]

/-- `stay` 的定位 2 步：原地不动，头停在 `st q'`。 -/
theorem finish_stay (M : TM (Fin k) (Fin m)) (X : SlD k m) (hX : X.dr = Dir.stay)
    (pre' : List (Fin m)) (z : Fin m) (post' : List (Cell k m)) :
    (slM M).run 2
        ⟨SlQ.sm X, pre'.reverse.map (fun x => Cell.sy x), Cell.sy z,
          [o0 X, o1 X, o2 X, o3 X, o4 X, o5 X, o6 X] ++ post'⟩
      = ⟨SlQ.home, oM X :: pre'.reverse.map (fun x => Cell.sy x), o0 X,
          [o1 X, o2 X, o3 X, o4 X, o5 X, o6 X] ++ post'⟩ := by
  simp [slM, slDelta, TM.run, TM.step, TM.halted, TM.move, hX]

/-- `right` 的定位 2 步：右滑一格，头停在位置 1 的 `st q'`。 -/
theorem finish_right (M : TM (Fin k) (Fin m)) (X : SlD k m) (hX : X.dr = Dir.right)
    (pre' : List (Fin m)) (z : Fin m) (post' : List (Cell k m)) :
    (slM M).run 2
        ⟨SlQ.sm X, pre'.reverse.map (fun x => Cell.sy x), Cell.sy z,
          [o0 X, o1 X, o2 X, o3 X, o4 X, o5 X, o6 X] ++ post'⟩
      = ⟨SlQ.home, o0 X :: oM X :: pre'.reverse.map (fun x => Cell.sy x), o1 X,
          [o2 X, o3 X, o4 X, o5 X, o6 X] ++ post'⟩ := by
  simp [slM, slDelta, TM.run, TM.step, TM.halted, TM.move, hX]

/-- `left` 的定位 2 步：左滑一格，头停在位置 -1 的 `st q'`。 -/
theorem finish_left (M : TM (Fin k) (Fin m)) (X : SlD k m) (hX : X.dr = Dir.left)
    (pre' : List (Fin m)) (z : Fin m) (post' : List (Cell k m)) :
    (slM M).run 2
        ⟨SlQ.sm X, pre'.reverse.map (fun x => Cell.sy x), Cell.sy z,
          [o0 X, o1 X, o2 X, o3 X, o4 X, o5 X, o6 X] ++ post'⟩
      = ⟨SlQ.home, pre'.reverse.map (fun x => Cell.sy x), oM X,
          [o0 X, o1 X, o2 X, o3 X, o4 X, o5 X, o6 X] ++ post'⟩ := by
  simp [slM, slDelta, TM.run, TM.step, TM.halted, TM.move, hX]

/-- `stay` 一趟：窗口原位重写，带面/左带/头位全不动，只有 `q→q'`、`a→a'`。 -/
theorem slide_run_stay (M : TM (Fin k) (Fin m)) (pre' : List (Fin m)) (z : Fin m)
    (q q' : Fin k) (b a a' c d e0 : Fin m) (post' : List (Cell k m))
    (hδ : M.δ q a = (q', a', Dir.stay)) :
    (slM M).run 17 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
      = slCfg (pre' ++ [z]) q' b a' c d (Cell.sy e0 :: post') := by
  have hX : (mkX M q a z b c d e0).dr = Dir.stay := by simp [mkX, hδ]
  have e1 : (slM M).run 17 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
      = (slM M).run 8 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))) := by
    have h := run_add (slM M) 9 8 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
    simpa using h
  have e2 : (slM M).run 8 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post')))
      = (slM M).run 2 ((slM M).run 6 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post')))) := by
    have h := run_add (slM M) 6 2 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post')))
    simpa using h
  rw [e1, e2, read9 M pre' z q b a c d e0 post',
    write6 M (mkX M q a z b c d e0) pre' q a z b c d post',
    finish_stay M (mkX M q a z b c d e0) hX pre' z post']
  simp [slCfg, mkX, hδ, oM, o0, o1, o2, o3, o4, o5, o6, List.reverse_append]

/-- `right` 一趟：`st`/`sep` **右滑一格**；旧的 `b` 让给左带，`e` 收进窗口，`post` 少一格。 -/
theorem slide_run_right (M : TM (Fin k) (Fin m)) (pre' : List (Fin m)) (z : Fin m)
    (q q' : Fin k) (b a a' c d e0 : Fin m) (post' : List (Cell k m))
    (hδ : M.δ q a = (q', a', Dir.right)) :
    (slM M).run 17 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
      = slCfg (pre' ++ [z] ++ [b]) q' a' c d e0 post' := by
  have hX : (mkX M q a z b c d e0).dr = Dir.right := by simp [mkX, hδ]
  have e1 : (slM M).run 17 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
      = (slM M).run 8 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))) := by
    have h := run_add (slM M) 9 8 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
    simpa using h
  have e2 : (slM M).run 8 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post')))
      = (slM M).run 2 ((slM M).run 6 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post')))) := by
    have h := run_add (slM M) 6 2 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post')))
    simpa using h
  rw [e1, e2, read9 M pre' z q b a c d e0 post',
    write6 M (mkX M q a z b c d e0) pre' q a z b c d post',
    finish_right M (mkX M q a z b c d e0) hX pre' z post']
  simp [slCfg, mkX, hδ, oM, o0, o1, o2, o3, o4, o5, o6,
    List.reverse_append, List.append_assoc]

/-- `left` 一趟：`st`/`sep` **左滑一格**；`pre` 的尾格 `z` 收进窗口，旧的 `d` 让给右带。 -/
theorem slide_run_left (M : TM (Fin k) (Fin m)) (pre' : List (Fin m)) (z : Fin m)
    (q q' : Fin k) (b a a' c d e0 : Fin m) (post' : List (Cell k m))
    (hδ : M.δ q a = (q', a', Dir.left)) :
    (slM M).run 17 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
      = slCfg pre' q' z b a' c (Cell.sy d :: Cell.sy e0 :: post') := by
  have hX : (mkX M q a z b c d e0).dr = Dir.left := by simp [mkX, hδ]
  have e1 : (slM M).run 17 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
      = (slM M).run 8 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))) := by
    have h := run_add (slM M) 9 8 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
    simpa using h
  have e2 : (slM M).run 8 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post')))
      = (slM M).run 2 ((slM M).run 6 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post')))) := by
    have h := run_add (slM M) 6 2 ((slM M).run 9 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post')))
    simpa using h
  rw [e1, e2, read9 M pre' z q b a c d e0 post',
    write6 M (mkX M q a z b c d e0) pre' q a z b c d post',
    finish_left M (mkX M q a z b c d e0) hX pre' z post']
  simp [slCfg, mkX, hδ, oM, o0, o1, o2, o3, o4, o5, o6]

/-! ## §5 `slide_run_closed`：任取 `δ`，一趟前后带长**严格相等** -/

/-- **主定理**：对任意 `δ`（按 `dr` 三路分派），`run 17` 一趟之后带长逐字等于之前。
这是 `lap_space_succ`（每趟 +1）的反面 —— 等式，不是 `≤`。 -/
theorem slide_run_closed (M : TM (Fin k) (Fin m)) (pre' : List (Fin m)) (z e0 : Fin m)
    (q : Fin k) (b a c d : Fin m) (post' : List (Cell k m)) :
    tapeLen ((slM M).run 17 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post')))
      = tapeLen (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post')) := by
  generalize hd : M.δ q a = r
  obtain ⟨q', a', dr⟩ := r
  cases dr
  · rw [slide_run_left M pre' z q q' b a a' c d e0 post' hd]
    rw [slCfg_len, slCfg_len]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [slide_run_right M pre' z q q' b a a' c d e0 post' hd]
    rw [slCfg_len, slCfg_len]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [slide_run_stay M pre' z q q' b a a' c d e0 post' hd, slCfg_len, slCfg_len]

/-- **两趟复合**：`home` 不是停机态，所以 34 步 = 两趟，第二趟从 `q'`/`a'` 接着跑。 -/
theorem slide_run_two_stay (M : TM (Fin k) (Fin m)) (pre' : List (Fin m)) (z e0 : Fin m)
    (q q' q'' : Fin k) (b a a' a'' c d : Fin m) (post' : List (Cell k m))
    (h1 : M.δ q a = (q', a', Dir.stay))
    (h2 : M.δ q' a' = (q'', a'', Dir.stay)) :
    (slM M).run 34 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
      = slCfg (pre' ++ [z]) q'' b a'' c d (Cell.sy e0 :: post') := by
  have h34 : (slM M).run 34 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
      = (slM M).run 17 ((slM M).run 17
          (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))) := by
    have := run_add (slM M) 17 17 (slCfg (pre' ++ [z]) q b a c d (Cell.sy e0 :: post'))
    simpa using this
  rw [h34, slide_run_stay M pre' z q q' b a a' c d e0 post' h1]
  exact slide_run_stay M pre' z q' q'' b a' a'' c d e0 post' h2

end

/-! ## §6 边界：两端各需要 1 格；最左/最右各跑一次（`#eval`）

**要不要哨兵、要几个、放哪**（逐条，都是可证/实测的）：

1. `right` 需要 `post` 头 1 格（`e`），`left` 需要 `pre` 尾 1 格（`z`），`stay` 严格说都不要，
   但本机为了**步数与方向无关**（固定 17）统一读两格 ⇒ 一律要 `pre` 尾 1 格 + `post` 头 1 格。
2. 所以：**每趟消耗移动方向 1 格，另一端吐回 1 格**；`k` 趟需要移动方向 `k` 格数据预垫
   （或每趟之间把带搬回去 —— 那就是二次时间/线性空间的经典 trade-off）。
3. `pre = []` 时 `left` 一趟会在 `z` 位置**物化**一格 `Cell.blank`，本机不认识它 ⇒ 掉 `hard`（拒绝）。
   这条不是缺陷，是「左端没有格子」的物理事实：要给 `pre` 至少 1 格（`pre'` 可空）。
4. 同理 `post = []` 时 `right` 一趟掉 `hard`：要给 `post` 至少 1 格。
5. **结论**：本布局不需要额外的「哨兵符号」，只需要 **左 1 格 + 右 1 格的真实格子**；
   若坚持要一个不耗的哨兵，那必须**两端各 2 格**（1 格给本趟吃、1 格留下来当哨兵），
   因为 `st`/`sep` 滑动时会盖掉吃掉的那一格。
-/

/-- 玩具 `δ`（`k = m = 2`）：`(0,0) ↦ (1,1,right)`、`(0,1) ↦ (0,0,left)`，其余 `stay`。 -/
def toyS : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a =>
    if q = 0 ∧ a = 0 then (1, 1, Dir.right)
    else if q = 0 ∧ a = 1 then (0, 0, Dir.left)
    else (0, 0, Dir.stay)

-- 中间位置 · `right` 一趟：`pre = [1]`、`post = [sy 1, sy 0]`，走 17 步
#eval tapeLen (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 0 1 1 [Cell.sy 1, Cell.sy 0])
#eval ((slM toyS).run 17 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 0 1 1 [Cell.sy 1, Cell.sy 0])).state
#eval ((slM toyS).run 17 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 0 1 1 [Cell.sy 1, Cell.sy 0])).head
#eval tapeLen ((slM toyS).run 17 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 0 1 1 [Cell.sy 1, Cell.sy 0]))
-- 16 步时还没归位（`p2`），17 步才 `home` ⇒ 17 是字面常数、不是上界
#eval ((slM toyS).run 16 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 0 1 1 [Cell.sy 1, Cell.sy 0])).state
-- 中间位置 · `left` 一趟：`δ(0,1) = left`，`pre = [1]`、`post = [sy 0]`
#eval ((slM toyS).run 17 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 1 1 1 [Cell.sy 0])).state
#eval ((slM toyS).run 17 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 1 1 1 [Cell.sy 0])).head
#eval tapeLen (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 1 1 1 [Cell.sy 0])
#eval tapeLen ((slM toyS).run 17 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 1 1 1 [Cell.sy 0]))
-- 连跑两趟（34 步，`right`，post 垫 2 格）：仍是 `home`，带长 10 → 10 不变
#eval ((slM toyS).run 34 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 0 1 1
    [Cell.sy 1, Cell.sy 0, Cell.sy 1])).state
#eval tapeLen ((slM toyS).run 34 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 0 1 1
    [Cell.sy 1, Cell.sy 0, Cell.sy 1]))
-- 最左（`pre = []`）跑 `left`：没有 `z` 格 ⇒ 掉 `hard`
#eval ((slM toyS).run 17 (slCfg ([] : List (Fin 2)) (0 : Fin 2) 1 1 1 1 [Cell.sy 0])).state
-- 最右（`post = []`）跑 `right`：没有 `e` 格 ⇒ 掉 `hard`
#eval ((slM toyS).run 17 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 0 1 1 [])).state
-- 两端各垫 1 格就都能跑：`left` 有 `z`、`right` 有 `e`
#eval ((slM toyS).run 17 (slCfg ([0, 1] : List (Fin 2)) (0 : Fin 2) 1 1 1 1 [Cell.sy 0])).state
#eval ((slM toyS).run 17 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 0 1 1 [Cell.sy 1])).state
-- 只要 1 格 post：第一趟 `right` 吃掉它，第二趟没得读 ⇒ 掉 `hard`（每趟吃 1 格，实测）
#eval ((slM toyS).run 34 (slCfg ([1] : List (Fin 2)) (0 : Fin 2) 1 0 1 1 [Cell.sy 1])).state

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.slCfg_len
#print axioms PvsNP.slide_run_stay
#print axioms PvsNP.slide_run_right
#print axioms PvsNP.slide_run_left
#print axioms PvsNP.slide_run_closed
#print axioms PvsNP.slide_run_two_stay
