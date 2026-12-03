import PvsNP.LapMachine
import PvsNP.BlockLapTM

/-!
# N39 布局桥：`Cell` 带面 ↔ 块编码 / `NAlpha` 带面，宽度账与末态对齐的逐字结论

## 本文件做什么

`LapMachine.lean`（N37）证了 `N` 在自己的带面上跑一趟恰好 `2n + 14` 步（`lap_run_closed`），
并在 §6 点名「还差 `encOf` 布局 ↔ 本机带面的翻译」四件。本文件把其中可证的部分证掉，
并把**证不掉的部分量化**（每条都带具体数字，不写 sorry、不造接口）：

1. **符号层翻译**：`bandOf : List (Cell k m) → List (NAlpha k m)`（`some` 包装）与
   `unBand`（去 `some`，遇哨兵 `none` 就失败）互为逆：`unBand (bandOf l) = some l`、
   `bandOf l' = l`（反向），由此 `bandOf` 单射。零假设。
2. **带面翻译 `tapeOfCfg`**：把 `Cfg` 按 N37 的**原地**布局写成
   `[左带余下(逆序)] ++ [st, 左邻, 头, 右邻, 右邻的右邻, sep] ++ [右带余下]`。
   证 `tapeOfCfg (winCfgOf …) = winBand …`（窗口形状无副作用）、
   `tapeOfCfg` 的长度 = `c.space + 2`（合法窗口上）。
3. **宽度账（本文件的核心数字）**：`NAlpha` 带面（含左端哨兵 `none`）的格数
   = `tapeOfCfg` 长度 + 1 = `c.space + 3`；对块串补齐到 `B` 后 = `B + 3`。
   取 `B = lapWidth x` 就得到 **`lapWidth x + 3 ≠ lapWidth x`**——这正是
   `LapTMData.hinit`（要求编码格数 = `lapWidth x`）与 `encOf`（`encOf_space`：恰好 `W`）
   之间无法直接对齐的差：**3 格**（哨兵 + 状态格 + `sep`）。
4. **末态对齐（逐格算清，不做假）**：把 `M.step` 的三个方向显式写出，把 `outWin6`
   的四个输出格显式写出，然后证明一趟之后的带面与 `tapeOfCfg (s.M.step c)` 的差：

   | `δ q a` 的方向 | 左带 | 右带 |
   |---|---|---|
   | `stay` | **逐字相等**（`lap_stay_exact`，整条列表等式） | 同左 |
   | `right` | **少 1 格**（丢掉旧左邻 `b`） | **多 1 格**（`d` 后插一个 `blank`） |
   | `left`  | **多 1 格**（左侧插一个 `blank`） | **少 1 格**（`sep` 前的 `d` 被覆盖） |

   即：**移动方向上的远端少一格，反方向多一格空白**——这就是「需要几格重叠」的答案：
   方向侧要多 1 格前瞻（`right` 要 `post` 头、`left` 要 `pre` 尾），并且 `st`/`sep`
   必须随头滑动一格；N37 把 `st`、`sep` 钉死在原位，所以一趟就不是原布局。
5. **`hlap` 没拿到，原因是硬的**（见 §6）：`LapTMData.N` 是结构里的自由机器，
   `hlap` 是**字段**不是定理；即使取 `N := N M`，`hinit` 也要求 `init x` 就是编码布局
   （`N.inp` 是占位 `none`），宽度还差 3 格，且每趟末尾多 1 格（`lap_space_succ`：
   一趟后格数 = 起格数 + 1 ⇒ `hspaceLap` 的上界 `lapWidth x` 在 `i = L` 处直接失效）。
   本文件**不**用「合法约束 ⇒ 空真」的写法糊过去，也**不**新增假设。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件；不改既有文件。
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

namespace PvsNP

noncomputable section

variable {k m : ℕ}

/-! ## §1 符号层：`Cell` 带面 ↔ `NAlpha` 带面（`some` / 去 `some`） -/

/-- 把 `Cell` 带面逐格包成 `NAlpha` 带面（`none` 是左端哨兵，正常格都是 `some`）。 -/
def bandOf (l : List (Cell k m)) : List (NAlpha k m) := l.map some

/-- 反向翻译：去 `some`；遇到哨兵 `none` 就失败（哨兵不是普通格）。 -/
def unBand : List (NAlpha k m) → Option (List (Cell k m))
  | [] => some []
  | none :: _ => none
  | some c :: t => (unBand t).map (List.cons c)

theorem unBand_cons_some (c : Cell k m) (t : List (NAlpha k m)) :
    unBand (some c :: t) = (unBand t).map (List.cons c) := rfl

/-- 正向往返：包 `some` 再去 `some` 原样回来。 -/
theorem unBand_bandOf (l : List (Cell k m)) : unBand (bandOf l) = some l := by
  induction l with
  | nil => rfl
  | cons c t ih =>
      show unBand (some c :: bandOf t) = some (c :: t)
      rw [unBand_cons_some, ih]
      rfl

/-- 反向往返：`unBand` 给出的原像**就是** `bandOf` 的像。 -/
theorem bandOf_unBand (l : List (NAlpha k m)) (l' : List (Cell k m))
    (h : unBand l = some l') : bandOf l' = l := by
  induction l generalizing l' with
  | nil =>
      simp only [unBand, Option.some.injEq] at h
      subst h; rfl
  | cons x t ih =>
      cases x with
      | none => simp [unBand] at h
      | some c =>
          rw [unBand_cons_some, Option.map_eq_some_iff] at h
          obtain ⟨l0, hl0, rfl⟩ := h
          show some c :: bandOf l0 = some c :: t
          rw [ih l0 hl0]

/-- `bandOf` 单射（去 `some` 是它的左逆）。 -/
theorem bandOf_injective : Function.Injective (bandOf (k := k) (m := m)) := by
  intro l1 l2 h
  have h1 : unBand (bandOf l1) = some l1 := unBand_bandOf l1
  rw [h, unBand_bandOf] at h1
  exact (Option.some.inj h1).symm

@[simp] theorem bandOf_length (l : List (Cell k m)) : (bandOf l).length = l.length := by
  simp [bandOf]

/-- `bandOf` 的像里没有哨兵 `none`。 -/
theorem none_notMem_bandOf (l : List (Cell k m)) : (none : NAlpha k m) ∉ bandOf l := by
  intro h
  obtain ⟨c, -, hc⟩ := List.mem_map.mp h
  cases hc

/-! ## §2 带面翻译 `tapeOfCfg`：`Cfg` → N37 的原地 6 格布局

布局（左带存的是「最近的在前」，见 `structure Cfg`）：把左带**去掉最近的一格**后逆序摊开，
再把「最近左邻、状态格、头格、右邻、右邻的右邻、`sep`」六格按序摆好，最后接右带**去掉前两格**的余下部分。
越界（左带空 / 右带不足 2 格）用默认符号 `fb` 补——这不是造假，而是布局本身的边界约定。
-/

/-- 一个格局的 N37 带面布局（不含左端哨兵）。`fb` 只是越界补齐用的默认符号。 -/
def tapeOfCfg (fb : Fin m) (c : Cfg (Fin k) (Fin m)) : List (Cell k m) :=
  (c.left.tail.reverse).map Cell.sy ++
    [Cell.st c.state, Cell.sy (c.left.headD fb), Cell.sy c.head,
      Cell.sy (c.right.headD fb), Cell.sy ((c.right.drop 1).headD fb), Cell.sep] ++
    (c.right.drop 2).map Cell.sy

/-- 完整带面 = 左端哨兵 + `tapeOfCfg`。 -/
def tapeOfCfgWithSentinel (fb : Fin m) (c : Cfg (Fin k) (Fin m)) : List (NAlpha k m) :=
  (none : NAlpha k m) :: bandOf (tapeOfCfg fb c)

/-- 6 格窗口的写法（`lap_run_closed` 用的就是这串，只是多套了 `some`）。 -/
def winBand (pre : List (Fin m)) (q : Fin k) (b a c d : Fin m) (post : List (Fin m)) :
    List (Cell k m) :=
  pre.map Cell.sy ++
    [Cell.st q, Cell.sy b, Cell.sy a, Cell.sy c, Cell.sy d, Cell.sep] ++
    post.map Cell.sy

/-- 6 格窗口对应的格局：左带 = `pre ++ [b]`（逆序存），头 `a`，右带 `c :: d :: post`。 -/
def winCfgOf (pre : List (Fin m)) (q : Fin k) (b a c d : Fin m) (post : List (Fin m)) :
    Cfg (Fin k) (Fin m) :=
  ⟨q, (pre ++ [b]).reverse, a, c :: d :: post⟩

/-- **窗口布局就是 `tapeOfCfg`**（无边界条件：左带 `pre ++ [b]` 非空、右带至少 2 格）。 -/
theorem tapeOfCfg_win (fb : Fin m) (pre : List (Fin m)) (q : Fin k) (b a c d : Fin m)
    (post : List (Fin m)) :
    tapeOfCfg fb (winCfgOf pre q b a c d post) = winBand pre q b a c d post := by
  simp [tapeOfCfg, winCfgOf, winBand, List.reverse_append]

/-- 窗口格局的格数（`pre.length + post.length + 4`）。 -/
theorem winCfgOf_space (pre : List (Fin m)) (q : Fin k) (b a c d : Fin m)
    (post : List (Fin m)) :
    (winCfgOf pre q b a c d post).space = pre.length + post.length + 4 := by
  simp [winCfgOf, Cfg.space]
  omega

/-- `winCfgOf` 的左邻/头/右邻/右邻的右邻能被逐字读回（翻译的逆方向）。 -/
theorem winCfgOf_read (pre : List (Fin m)) (q : Fin k) (b a c d : Fin m)
    (post : List (Fin m)) :
    (winCfgOf pre q b a c d post).left.head? = some b ∧
    (winCfgOf pre q b a c d post).state = q ∧
    (winCfgOf pre q b a c d post).head = a ∧
    (winCfgOf pre q b a c d post).right.head? = some c ∧
    ((winCfgOf pre q b a c d post).right.drop 1).head? = some d := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · simp [winCfgOf]
  · simp [winCfgOf]
  · simp [winCfgOf]

/-- `tapeOfCfg` 的长度 = 格数 + 2（合法窗口上；3 格开销的第一半）。 -/
theorem tapeOfCfg_length (fb : Fin m) (c : Cfg (Fin k) (Fin m))
    (hl : 1 ≤ c.left.length) (hr : 2 ≤ c.right.length) :
    (tapeOfCfg fb c).length = c.space + 2 := by
  have hl' : (c.left.tail.reverse).length + 1 = c.left.length := by
    rw [List.length_reverse, List.length_tail]
    omega
  have hr' : (c.right.drop 2).length + 2 = c.right.length := by
    rw [List.length_drop]
    omega
  have hsp : c.space = c.left.length + 1 + c.right.length := rfl
  simp only [tapeOfCfg, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

/-- 含左端哨兵时：`space = c.space + 3`（第二半：哨兵）。 -/
theorem tapeOfCfgWithSentinel_space (fb : Fin m) (c : Cfg (Fin k) (Fin m))
    (hl : 1 ≤ c.left.length) (hr : 2 ≤ c.right.length) :
    (⟨NQ.scan0, [], (none : NAlpha k m),
        bandOf (tapeOfCfg fb c)⟩ : Cfg (NQ k m) (NAlpha k m)).space = c.space + 3 := by
  have hlen := tapeOfCfg_length fb c hl hr
  have hbl : (bandOf (tapeOfCfg fb c)).length = (tapeOfCfg fb c).length := bandOf_length _
  have hsp : c.space = c.left.length + 1 + c.right.length := rfl
  simp only [Cfg.space, List.length_nil]
  omega

/-! ## §3 宽度账：块串补齐到 `B` ⇒ 带面格数 = `B + 3`（`encOf` 只有 `B`）

`encOf`（`BlockLapTM`）把 `markOf c` 经 `σ` 送进 `Fin M'` 再 `padTrunc` 到 `W`，
格数**恰好** `W`（`encOf_space`）。N37 的带面是「块 + 状态格 + `sep` + 哨兵」，
补齐到 `B` 块就是 `B + 3` 格。两者差 **3**，这是 `hinit` 无法成立的算术原因。
-/

/-- 补齐用的填充块的第一分量都是 `none`（没有状态块）。 -/
theorem replicate_fst_none (fb : Fin m) (n : ℕ) :
    ∀ x ∈ List.replicate n (((none : Option (Fin k)), fb) : Blk (Fin k) (Fin m)), x.1 = none := by
  induction n with
  | zero => intro x hx; simp at hx
  | succ n ih =>
      intro x hx
      rw [List.replicate_succ] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact ih x hx

/-- 带一个状态块的块串补齐后，摊成 `Cell` 的格数 = `B + 2`。 -/
theorem cellsOfBlks_length_padBlk (fb : Fin m) (pre : List (Blk (Fin k) (Fin m)))
    (q : Fin k) (a : Fin m) (post : List (Blk (Fin k) (Fin m)))
    (hpre : ∀ x ∈ pre, x.1 = none) (hpost : ∀ x ∈ post, x.1 = none) {B : ℕ}
    (hB : (pre ++ (some q, a) :: post).length ≤ B) :
    (cellsOfBlks (padBlk fb B (pre ++ (some q, a) :: post))).length = B + 2 := by
  have hnil : ∀ x ∈ (post ++ List.replicate
      (B - (pre ++ (some q, a) :: post).length)
      (((none : Option (Fin k)), fb) : Blk (Fin k) (Fin m))), x.1 = none := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hpost x hx
    · exact replicate_fst_none fb _ x hx
  have hcalc := cellsOfBlks_length pre hpre q a
    (post ++ List.replicate (B - (pre ++ (some q, a) :: post).length)
      (((none : Option (Fin k)), fb) : Blk (Fin k) (Fin m))) hnil
  have hpad : padBlk fb B (pre ++ (some q, a) :: post)
      = pre ++ (some q, a) :: (post ++ List.replicate
          (B - (pre ++ (some q, a) :: post).length)
          (((none : Option (Fin k)), fb) : Blk (Fin k) (Fin m))) := by
    simp [padBlk, List.append_assoc]
  rw [hpad, hcalc]
  have hc : (pre ++ (some q, a) :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

/-- **`markOf` 版本的宽度等式**：把 `markOf c` 补齐到 `B`，摊成 `Cell` 恰 `B + 2` 格。 -/
theorem cellsOfBlks_markOf_padBlk_length (fb : Fin m) (c : Cfg (Fin k) (Fin m)) {B : ℕ}
    (hB : c.space ≤ B) :
    (cellsOfBlks (padBlk fb B (markOf c))).length = B + 2 := by
  have hmk : markOf c =
      c.left.reverse.map (fun a => ((none : Option (Fin k)), a)) ++
        ((some c.state, c.head) :: c.right.map (fun a => ((none : Option (Fin k)), a))) := rfl
  rw [hmk]
  refine cellsOfBlks_length_padBlk fb _ c.state c.head _ ?_ ?_ ?_
  · intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    rfl
  · intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    rfl
  · rw [← hmk, markOf_length]; exact hB

/-- **核心数字**：块串补齐到 `B` ⇒ N37 带面（含哨兵）恰 `B + 3` 格。 -/
theorem band_space_padBlk (fb : Fin m) (c : Cfg (Fin k) (Fin m)) {B : ℕ} (hB : c.space ≤ B) :
    (⟨NQ.scan0, [], (none : NAlpha k m),
        bandOf (cellsOfBlks (padBlk fb B (markOf c)))⟩ : Cfg (NQ k m) (NAlpha k m)).space
      = B + 3 := by
  have hlen := cellsOfBlks_markOf_padBlk_length fb c hB
  have hbl : (bandOf (cellsOfBlks (padBlk fb B (markOf c)))).length
      = (cellsOfBlks (padBlk fb B (markOf c))).length := bandOf_length _
  simp only [Cfg.space, List.length_nil]
  omega

/-- 取 `B = lapWidth x`：带面格数 = `lapWidth x + 3`，**不等于** `lapWidth x`。 -/
theorem band_space_lapWidth (fb : Fin m) (c : Cfg (Fin k) (Fin m)) (x : List Bool)
    (hB : c.space ≤ lapWidth x) :
    (⟨NQ.scan0, [], (none : NAlpha k m),
        bandOf (cellsOfBlks (padBlk fb (lapWidth x) (markOf c)))⟩
        : Cfg (NQ k m) (NAlpha k m)).space = lapWidth x + 3 ∧
      lapWidth x + 3 ≠ lapWidth x := by
  refine ⟨band_space_padBlk fb c hB, by omega⟩

/-! ## §4 一步的真值：`M.step` 与 `outWin6` 在三个方向上的显式形式 -/

/-- **`right` 步的格局**（`¬ halted` 时）。 -/
theorem step_right (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q q' : Fin k)
    (b a a' c d : Fin m) (post : List (Fin m))
    (hδ : M.δ q a = (q', a', Dir.right))
    (hh : ¬ M.halted (winCfgOf pre q b a c d post)) :
    M.step (winCfgOf pre q b a c d post) = ⟨q', (pre ++ [b, a']).reverse, c, d :: post⟩ := by
  unfold TM.step
  rw [if_neg hh]
  simp [TM.move, winCfgOf, hδ]

/-- **`left` 步的格局**（`¬ halted` 时）。 -/
theorem step_left (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q q' : Fin k)
    (b a a' c d : Fin m) (post : List (Fin m))
    (hδ : M.δ q a = (q', a', Dir.left))
    (hh : ¬ M.halted (winCfgOf pre q b a c d post)) :
    M.step (winCfgOf pre q b a c d post) = ⟨q', pre.reverse, b, a' :: c :: d :: post⟩ := by
  by_cases hp : pre = []
  · subst hp
    unfold TM.step
    rw [if_neg hh]
    simp [TM.move, winCfgOf, hδ]
  · obtain ⟨p0, ps, rfl⟩ := List.exists_cons_of_ne_nil hp
    unfold TM.step
    rw [if_neg hh]
    simp [TM.move, winCfgOf, hδ]

/-- **`stay` 步的格局**（`¬ halted` 时）。 -/
theorem step_stay (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q q' : Fin k)
    (b a a' c d : Fin m) (post : List (Fin m))
    (hδ : M.δ q a = (q', a', Dir.stay))
    (hh : ¬ M.halted (winCfgOf pre q b a c d post)) :
    M.step (winCfgOf pre q b a c d post) = ⟨q', (pre ++ [b]).reverse, a', c :: d :: post⟩ := by
  unfold TM.step
  rw [if_neg hh]
  simp [TM.move, winCfgOf, hδ]

/-- **`outWin6` 在 `right` 方向上的四个输出格**。 -/
theorem outWin6_right (M : TM (Fin k) (Fin m)) (q q' : Fin k) (b a a' c d : Fin m)
    (hδ : M.δ q a = (q', a', Dir.right)) :
    outWin6 M q b a c d =
      ⟨Cell.st q', Cell.sy a', Cell.sy c, Cell.sy d, Cell.sy M.blank, Cell.sep⟩ := by
  simp [outWin6, hδ]

/-- **`outWin6` 在 `left` 方向上的四个输出格**。 -/
theorem outWin6_left (M : TM (Fin k) (Fin m)) (q q' : Fin k) (b a a' c d : Fin m)
    (hδ : M.δ q a = (q', a', Dir.left)) :
    outWin6 M q b a c d =
      ⟨Cell.st q', Cell.sy M.blank, Cell.sy b, Cell.sy a', Cell.sy c, Cell.sep⟩ := by
  simp [outWin6, hδ]

/-- **`outWin6` 在 `stay` 方向上的四个输出格**。 -/
theorem outWin6_stay (M : TM (Fin k) (Fin m)) (q q' : Fin k) (b a a' c d : Fin m)
    (hδ : M.δ q a = (q', a', Dir.stay)) :
    outWin6 M q b a c d =
      ⟨Cell.st q', Cell.sy b, Cell.sy a', Cell.sy c, Cell.sy d, Cell.sep⟩ := by
  simp [outWin6, hδ]

/-! ## §5 一趟之后的带面：`stay` 逐字对齐，`right`/`left` 各偏一格

`lap_run_closed` 的结论是「改写后的 6 格 ++ `post` ++ `[blank]`」。下面把它写成
`bandOf (winBand …)` 的形状，然后与 `tapeOfCfg (M.step c)` 逐项比较。
-/

/-- 跑一趟（`stay` 方向）：带面**逐字**等于 `M.step` 的布局，只多末尾 1 格 `blank`。 -/
theorem lap_stay_exact (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q q' : Fin k)
    (b a a' c d : Fin m) (post : List (Fin m))
    (hδ : M.δ q a = (q', a', Dir.stay)) :
    (N M).run (LapCost (pre.length + 6 + post.length))
      ⟨NQ.scan0, [], (none : NAlpha k m), bandOf (winBand pre q b a c d post)⟩
      = ⟨NQ.home, [], (none : NAlpha k m),
          bandOf (winBand pre q' b a' c d post) ++ [some Cell.blank]⟩ := by
  have hp : ∀ x ∈ post.map (fun c => (Cell.sy c : Cell k m)),
      x ≠ (Cell.blank : Cell k m) := by
    intro x hx h
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
    cases h
  have h := lap_run_closed M pre q b a c d
    (post.map (fun c => (Cell.sy c : Cell k m))) hp
  rw [outWin6_stay M q q' b a a' c d hδ] at h
  simpa [LapCost, winBand, bandOf, List.map_append, List.map_cons, List.map_map, Function.comp_def,
    List.append_assoc] using h

/-- 跑一趟（`right` 方向）：带面 = `[左带丢 1 格] ++ [新 6 格(最后 1 格是 blank)]`。 -/
theorem lap_right_band (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q q' : Fin k)
    (b a a' c d : Fin m) (post : List (Fin m))
    (hδ : M.δ q a = (q', a', Dir.right)) :
    (N M).run (LapCost (pre.length + 6 + post.length))
      ⟨NQ.scan0, [], (none : NAlpha k m), bandOf (winBand pre q b a c d post)⟩
      = ⟨NQ.home, [], (none : NAlpha k m),
          bandOf (winBand pre q' a' c d M.blank post) ++ [some Cell.blank]⟩ := by
  have hp : ∀ x ∈ post.map (fun c => (Cell.sy c : Cell k m)),
      x ≠ (Cell.blank : Cell k m) := by
    intro x hx h
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
    cases h
  have h := lap_run_closed M pre q b a c d
    (post.map (fun c => (Cell.sy c : Cell k m))) hp
  rw [outWin6_right M q q' b a a' c d hδ] at h
  simpa [LapCost, winBand, bandOf, List.map_append, List.map_cons, List.map_map, Function.comp_def,
    List.append_assoc] using h

/-- 跑一趟（`left` 方向）：带面 = `[新 6 格(第 2 格是 blank)]`，`d` 被 `c` 覆盖。 -/
theorem lap_left_band (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q q' : Fin k)
    (b a a' c d : Fin m) (post : List (Fin m))
    (hδ : M.δ q a = (q', a', Dir.left)) :
    (N M).run (LapCost (pre.length + 6 + post.length))
      ⟨NQ.scan0, [], (none : NAlpha k m), bandOf (winBand pre q b a c d post)⟩
      = ⟨NQ.home, [], (none : NAlpha k m),
          bandOf (winBand pre q' M.blank b a' c post) ++ [some Cell.blank]⟩ := by
  have hp : ∀ x ∈ post.map (fun c => (Cell.sy c : Cell k m)),
      x ≠ (Cell.blank : Cell k m) := by
    intro x hx h
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
    cases h
  have h := lap_run_closed M pre q b a c d
    (post.map (fun c => (Cell.sy c : Cell k m))) hp
  rw [outWin6_left M q q' b a a' c d hδ] at h
  simpa [LapCost, winBand, bandOf, List.map_append, List.map_cons, List.map_map, Function.comp_def,
    List.append_assoc] using h

/-- `bandOf` 摊开 6 格窗口的逐字形式（`lap_run_closed` 的入参形状）。 -/
theorem bandOf_winBand (pre : List (Fin m)) (q : Fin k) (b a c d : Fin m)
    (post : List (Fin m)) :
    bandOf (winBand pre q b a c d post)
      = pre.map (fun a => some (Cell.sy a)) ++
        some (Cell.st q) :: some (Cell.sy b) :: some (Cell.sy a) ::
          some (Cell.sy c) :: some (Cell.sy d) :: some Cell.sep ::
          post.map (fun c => some (Cell.sy c)) := by
  simp [winBand, bandOf, List.map_append, List.map_cons, List.map_map, Function.comp_def]

/-- 起格数：`带面长度 + 1`（左端哨兵那一格）。 -/
theorem lap_space_start (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q : Fin k)
    (b a c d : Fin m) (post : List (Fin m)) :
    (⟨NQ.scan0, [], (none : NAlpha k m), bandOf (winBand pre q b a c d post)⟩
        : Cfg (NQ k m) (NAlpha k m)).space = pre.length + 6 + post.length + 1 := by
  have hl : (bandOf (winBand pre q b a c d post)).length = pre.length + 6 + post.length := by
    rw [bandOf_winBand]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  unfold Cfg.space
  simp only [List.length_nil]
  omega

/-- 一趟后的格数：`n + 2`（比起点多 1，因为末尾物化了 `[blank]`）。 -/
theorem lap_space_end (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q : Fin k)
    (b a c d : Fin m) (post : List (Fin m)) :
    ((N M).run (2 * (pre.length + 6 + post.length) + 14)
        ⟨NQ.scan0, [], (none : NAlpha k m), bandOf (winBand pre q b a c d post)⟩
        : Cfg (NQ k m) (NAlpha k m)).space = pre.length + 6 + post.length + 2 := by
  have hp : ∀ x ∈ post.map (fun c => (Cell.sy c : Cell k m)),
      x ≠ (Cell.blank : Cell k m) := by
    intro x hx h
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
    cases h
  have h := lap_run_closed M pre q b a c d
    (post.map (fun c => (Cell.sy c : Cell k m))) hp
  simp only [List.length_map, List.map_map, Function.comp_def] at h
  rw [bandOf_winBand, h]
  unfold Cfg.space
  simp only [List.length_nil, List.length_append, List.length_map,
    List.length_cons, List.length_singleton]
  omega

/-- **每趟格数 +1**：`hspaceLap` 的直接反例（`start + 1 = end`）。 -/
theorem lap_space_succ (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q : Fin k)
    (b a c d : Fin m) (post : List (Fin m)) :
    (⟨NQ.scan0, [], (none : NAlpha k m), bandOf (winBand pre q b a c d post)⟩
        : Cfg (NQ k m) (NAlpha k m)).space + 1
      = ((N M).run (2 * (pre.length + 6 + post.length) + 14)
          ⟨NQ.scan0, [], (none : NAlpha k m), bandOf (winBand pre q b a c d post)⟩
          : Cfg (NQ k m) (NAlpha k m)).space := by
  rw [lap_space_start M pre q b a c d post, lap_space_end M pre q b a c d post]

/-! ### §5b 末态对齐的量化：`stay` 逐字，`right`/`left` 各差 1 格

「读完一趟的带面，再用 `winCfgOf` 读回格局」与真正的 `M.step` 比较。
`stay` 逐字相等（`lap_stay_align`）；`right` 左带少 1 格、右带多 1 格；
`left` 左带多 1 格、右带少 1 格。四条都是长度的等式，因此 `≠` 是数值事实，不是口头说明。
-/

/-- `stay`：一趟的末态**就是** `M.step` 的窗口格局（逐字）。 -/
theorem lap_stay_align (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q q' : Fin k)
    (b a a' c d : Fin m) (post : List (Fin m))
    (hδ : M.δ q a = (q', a', Dir.stay))
    (hh : ¬ M.halted (winCfgOf pre q b a c d post)) :
    M.step (winCfgOf pre q b a c d post) = winCfgOf pre q' b a' c d post :=
  step_stay M pre q q' b a a' c d post hδ hh

/-- `right`：末态带面的读回格局，左带比真值**少 1 格**（丢掉旧左邻 `b`），右带**多 1 格**（多一个 `blank`）。 -/
theorem lap_right_off_by_one (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q q' : Fin k)
    (b a a' c d : Fin m) (post : List (Fin m))
    (hδ : M.δ q a = (q', a', Dir.right))
    (hh : ¬ M.halted (winCfgOf pre q b a c d post)) :
    (M.step (winCfgOf pre q b a c d post)).left.length
        = (winCfgOf pre q' a' c d M.blank post).left.length + 1 ∧
      (M.step (winCfgOf pre q b a c d post)).right.length + 1
        = (winCfgOf pre q' a' c d M.blank post).right.length := by
  rw [step_right M pre q q' b a a' c d post hδ hh]
  constructor <;> simp [winCfgOf] <;> omega

/-- `left`：左带**多 1 格**（多一个 `blank`），右带**少 1 格**（`c` 覆盖了 `d`）。 -/
theorem lap_left_off_by_one (M : TM (Fin k) (Fin m)) (pre : List (Fin m)) (q q' : Fin k)
    (b a a' c d : Fin m) (post : List (Fin m))
    (hδ : M.δ q a = (q', a', Dir.left))
    (hh : ¬ M.halted (winCfgOf pre q b a c d post)) :
    (M.step (winCfgOf pre q b a c d post)).left.length + 1
        = (winCfgOf pre q' M.blank b a' c post).left.length ∧
      (M.step (winCfgOf pre q b a c d post)).right.length
        = (winCfgOf pre q' M.blank b a' c post).right.length + 1 := by
  by_cases hp : pre = []
  · subst hp
    rw [step_left M [] q q' b a a' c d post hδ hh]
    constructor <;> simp [winCfgOf] <;> omega
  · obtain ⟨p0, ps, rfl⟩ := List.exists_cons_of_ne_nil hp
    rw [step_left M (p0 :: ps) q q' b a a' c d post hδ hh]
    constructor <;> simp [winCfgOf] <;> omega

/-- 具体数值（`k = m = 2`，`toyM.δ 0 0 = (1,1,right)`）：`right` 一趟的带面 6 格，
而 `M.step` 的真布局是 7 格 —— **差 1**（真布局多了丢掉的 `sy b`）。 -/
theorem lap_right_length_gap :
    (tapeOfCfg (0 : Fin 2)
        (toyM.step (winCfgOf ([] : List (Fin 2)) (0 : Fin 2) 0 0 0 0 ([] : List (Fin 2))))).length
      ≠ (winBand ([] : List (Fin 2)) (1 : Fin 2) (1 : Fin 2) 0 0 0 ([] : List (Fin 2))).length := by
  decide

/-- 同一实例的两个长度（`#eval` 的等式形式）：7 ≠ 6。 -/
theorem lap_right_length_gap_vals :
    (tapeOfCfg (0 : Fin 2)
        (toyM.step (winCfgOf ([] : List (Fin 2)) (0 : Fin 2) 0 0 0 0 ([] : List (Fin 2))))).length = 7 ∧
      (winBand ([] : List (Fin 2)) (1 : Fin 2) (1 : Fin 2) 0 0 0 ([] : List (Fin 2))).length = 6 := by
  decide

/-! ## §6 `hlap` 的账：没拿到，三条硬原因（不用 sorry / 不用空真）

1. **`hlap` 是字段、`N` 是自由变量**：`LapTMData.hlap` 断言的是结构字段 `N` 的行为，
   不是可以「证明」的命题。任何形如「若 `N` 满足 … 则 `hlap`」的写法都只是把接口挪个位置
   （N31 的 `payloadStepGap_false` 已经证明过这类空真接口）。
2. **入口差 3 格（已证）**：`hinit` 要求 `N.init x = encOf … (lapWidth x) …`，右端格数 **恰好**
   `lapWidth x`（`encOf_space`），而 N37 布局含哨兵/状态格/`sep`，格数 `lapWidth x + 3`
   （`band_space_lapWidth` 的第二项）。`N.inp` 本身是占位 `fun _ => none`，`init x` 也不是编码布局。
3. **每趟 +1 格（已证）**：`lap_space_succ` 说一趟后格数 = 起格数 + 1；所以对
   `N` 来说 `hspaceLap`（`space ≤ lapWidth x`，`i ≤ L x`）在 `i = L` 处必然失效。
   这不是界没挑好，是 `lap_run_closed` 的结论里末尾那个 `[some Cell.blank]` 的物理内容。
4. **末态对齐差 ±1（已证）**：`stay` 逐字（`lap_stay_exact`）；`right` 左带少 1（丢 `b`）、
   右带多 1（`d` 后插 `blank`）；`left` 左带多 1（插 `blank`）、右带少 1（`c` 覆盖 `d`）。

要把 `hlap` 真正接上，需要改的不是证明而是**布局**：让 `st` 与 `sep` 随头滑动一格
（整带左移/右移一格，等价于每趟重写整带），并在移动方向多读 1 格（`right` 读 `post` 头、
`left` 读 `pre` 尾）。所需重叠：**移动方向 1 格**；带宽可以保持常数（滑动前后总格数不变）。
-/

/-! ## §7 数值证据（`#eval`，`k = m = 2`）与公理检查 -/

-- 6 格窗口 + 1 格哨兵 = 7 格：起格数
#eval ((⟨NQ.scan0, [], (none : NAlpha 2 2),
    bandOf (winBand ([] : List (Fin 2)) (0 : Fin 2) 1 0 1 0 ([] : List (Fin 2)))⟩
    : Cfg (NQ 2 2) (NAlpha 2 2)).space)
-- 一趟之后 = 8 格（多出的 `[blank]`）：2*9+14 步的成本下格数只涨 1
#eval (((N toyM).run (2 * (0 + 6 + 0) + 14)
    ⟨NQ.scan0, [], (none : NAlpha 2 2),
      bandOf (winBand ([] : List (Fin 2)) (0 : Fin 2) 1 0 1 0 ([] : List (Fin 2)))⟩
    : Cfg (NQ 2 2) (NAlpha 2 2)).space)
-- 带面翻译长度 = 格数 + 2：`pre = []`, `post = []`, 窗口格局格数 4
#eval (tapeOfCfg (0 : Fin 2) (winCfgOf ([] : List (Fin 2)) (0 : Fin 2) 1 0 1 0 ([] : List (Fin 2)))).length
#eval (winCfgOf ([] : List (Fin 2)) (0 : Fin 2) 1 0 1 0 ([] : List (Fin 2))).space
-- 块串补齐到 B=3 的带面：应为 3 + 3 = 6 格
#eval ((⟨NQ.scan0, [], (none : NAlpha 2 2),
    bandOf (cellsOfBlks (padBlk (0 : Fin 2) 3
      (markOf (⟨(0 : Fin 2), [], (0 : Fin 2), []⟩ : Cfg (Fin 2) (Fin 2)))))⟩
    : Cfg (NQ 2 2) (NAlpha 2 2)).space)

end

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.unBand_bandOf
#print axioms PvsNP.bandOf_injective
#print axioms PvsNP.tapeOfCfg_win
#print axioms PvsNP.tapeOfCfg_length
#print axioms PvsNP.tapeOfCfgWithSentinel_space
#print axioms PvsNP.band_space_padBlk
#print axioms PvsNP.band_space_lapWidth
#print axioms PvsNP.step_right
#print axioms PvsNP.step_left
#print axioms PvsNP.step_stay
#print axioms PvsNP.lap_stay_exact
#print axioms PvsNP.lap_right_band
#print axioms PvsNP.lap_left_band
#print axioms PvsNP.lap_stay_align
#print axioms PvsNP.lap_right_off_by_one
#print axioms PvsNP.lap_left_off_by_one
#print axioms PvsNP.lap_space_succ
