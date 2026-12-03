import PvsNP.PayloadStep

/-!
# N32 定宽块编码：编码器（无条件部分）+ 三条缺口的体检 + 正确接口

## 本文件为什么存在

`PayloadStep.lean`（N31）把一般情形压成一个结构 `PayloadStepGap`，三条字段里最硬的是
「与输入无关的 `f : ℕ → Cfg → Cfg`」+「一趟 = 一步」+「趟内不超预算」。本文件做五件事：

1. **造一个真正的定宽块编码**（`markOf` / `decode` / `blkStep` / `padBlk`），
   并**无条件**证明它是 `s.M` 的共轭：`blkRun n (markOf c) = markOf (s.M.run n c)`。
   块宽是常数（每格一块），补齐用空白（`padBlk`）。这部分零假设、零 sorry。
2. **体检 `PayloadStepGap`：它是不可满足的**（`payloadStepGap_false`）。原因：
   `hinj` 要求 `f t` 在整个无限类型 `Cfg` 上单射，而 `hinLap`（对**所有** `c`，`i = 0`）
   要求 `f t c` 的格数 ≤ `0^d' + d'`（取 `x = []`）——有限集装不下无限单射像。
   所以 N31 的条件式入口实际是**空真**的条件式。
3. **给出正确的细化** `BlockLapGap`：把 `f` 换成**按输入**的编码 `enc x`，把 `hinj/hinLap`
   限制在**可达格局**上（这正是它该有的含义），把「定宽」写成 `W x` 的显式上界，
   把「一趟 = 一步」写成可达序列上的逐点等式。然后**证明**：
   `BlockLapGap s → VerdictSimulates s`，从而 `(∀ s, Nonempty (BlockLapGap s)) →
   PSPACE ⊆ DSPACEStrict`。
4. 点名**为什么 `f` 的输入无关性必须放弃**：`StepTracePoly.f` 的类型 `ℕ → Cfg → Cfg`
   强迫同一个 `(t, c)` 对所有输入给同一个像，而「补齐到 `|x|^d' + d'`」的宽度本质按 `x`；
   这不是工艺问题，是接口把宽度信息从类型里拿掉了。
5. **非空性**：给出具体实例 `exDec`，证明 `BlockLapGap exDec` 真可满足
   （`exDec_blockLapGap`）——细化接口不是又一个空缺口。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件，未改任何既有文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

/-! ## §1 块编码：一格一块，头块带状态

字母：`Blk Q Γ = Option Q × Γ`。`(some q, a)` 是头块（状态 `q`、符号 `a`），
`(none, a)` 是普通格。**块宽恒为 1 个符号**（与输入无关）。
-/

/-- 块字母表：`(some q, a)` = 头块；`(none, a)` = 普通格。 -/
abbrev Blk (Q Γ : Type) : Type := Option Q × Γ

/-- 把格局摊平成块串（左带反向，头块居中）。 -/
def markOf {Q Γ : Type} (c : Cfg Q Γ) : List (Blk Q Γ) :=
  c.left.reverse.map (fun a => ((none : Option Q), a)) ++
    ((some c.state, c.head) :: c.right.map (fun a => ((none : Option Q), a)))

/-- 找头块并把块串拆回 `(左带(反向), 状态, 头符号, 右带)`。 -/
def splitHead {Q Γ : Type} : List (Blk Q Γ) → Option (List Γ × Q × Γ × List Γ)
  | [] => none
  | ((none : Option Q), a) :: t =>
      (splitHead t).map (fun p => (a :: p.1, p.2.1, p.2.2.1, p.2.2.2))
  | (some q, a) :: t => some ([], q, a, t.map Prod.snd)

/-- 解码：块串 → 格局（无头块则 `none`）。 -/
def decode {Q Γ : Type} (l : List (Blk Q Γ)) : Option (Cfg Q Γ) :=
  (splitHead l).map (fun p => ⟨p.2.1, p.1.reverse, p.2.2.1, p.2.2.2⟩)

/-- 块串长度 = 格数。 -/
theorem markOf_length {Q Γ : Type} (c : Cfg Q Γ) :
    (markOf c).length = c.space := by
  simp [markOf, Cfg.space]
  omega

/-- 编码的正确性（逐字往返）。 -/
theorem splitHead_mark {Q Γ : Type} (l : List Γ) (q : Q) (a : Γ) (r : List Γ) :
    splitHead (l.map (fun x => ((none : Option Q), x)) ++ (some q, a) :: r.map (fun x => ((none : Option Q), x)))
      = some (l, q, a, r) := by
  induction l with
  | nil => simp [splitHead]
  | cons x xs ih => simp [splitHead, ih]

theorem decode_markOf {Q Γ : Type} (c : Cfg Q Γ) : decode (markOf c) = some c := by
  unfold decode markOf
  rw [splitHead_mark]
  simp [List.reverse_reverse]

/-- 编码单射（**无条件**，不要求 `Γ` 有限、不要求任何预算）。 -/
theorem markOf_injective {Q Γ : Type} :
    Function.Injective (markOf (Q := Q) (Γ := Γ)) := by
  intro c c' h
  have h' := congrArg decode h
  rw [decode_markOf, decode_markOf] at h'
  exact Option.some.inj h'

/-- 补齐：把块串用空白头块之外的空格补到宽度 `W`（只补尾巴，不动已有块）。 -/
def padBlk {Q Γ : Type} (blank : Γ) (W : ℕ) (l : List (Blk Q Γ)) : List (Blk Q Γ) :=
  l ++ List.replicate (W - l.length) ((none : Option Q), blank)

/-- 补齐后宽度**恰好** `W`（当原串不超宽时）。这是「定宽」的算术内容。 -/
theorem padBlk_length {Q Γ : Type} (blank : Γ) {W : ℕ} {l : List (Blk Q Γ)}
    (h : l.length ≤ W) : (padBlk blank W l).length = W := by
  simp [padBlk, h]

/-! ## §2 块层面的单步与 `n` 步：**无条件的共轭**

`blkStepAux` 是纯列表改写：往右扫到头块，按 `δ` 改写，把标记挪一格；越界补空白。
它**不知道**宽度、不知道输入，只动常数个块 —— 这正是「一趟 = 一步」在编码层面的内容。
-/

/-- 块串上的单步（`acc` 是已扫过的左带，最近者在前）。 -/
def blkStepAux {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) : List (Blk Q Γ) → List (Blk Q Γ) → List (Blk Q Γ)
  | acc, [] => acc.reverse
  | acc, ((none : Option Q), a) :: t => blkStepAux M (((none : Option Q), a) :: acc) t
  | acc, (some q, a) :: t =>
      if M.halted ⟨q, [], a, t.map Prod.snd⟩ then
        acc.reverse ++ ((some q, a) :: t)
      else
        match M.δ q a with
        | (q', a', Dir.stay) => acc.reverse ++ ((some q', a') :: t)
        | (q', a', Dir.right) =>
            match t with
            | [] => acc.reverse ++ [((none : Option Q), a'), (some q', M.blank)]
            | (_, b) :: t' => acc.reverse ++ (((none : Option Q), a') :: (some q', b) :: t')
        | (q', a', Dir.left) =>
            match acc with
            | [] => (some q', M.blank) :: ((none : Option Q), a') :: t
            | (_, b) :: acc' => acc'.reverse ++ ((some q', b) :: ((none : Option Q), a') :: t)

/-- 普通格的扫描方程（逐字）。 -/
theorem blkStepAux_none {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (acc : List (Blk Q Γ)) (a : Γ) (t : List (Blk Q Γ)) :
    blkStepAux M acc (((none : Option Q), a) :: t)
      = blkStepAux M (((none : Option Q), a) :: acc) t := rfl

/-- 头块的改写方程（逐字）。 -/
theorem blkStepAux_some {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (acc : List (Blk Q Γ)) (q : Q) (a : Γ) (t : List (Blk Q Γ)) :
    blkStepAux M acc ((some q, a) :: t)
      = (if M.halted ⟨q, [], a, t.map Prod.snd⟩ then
          acc.reverse ++ ((some q, a) :: t)
         else
          match M.δ q a with
          | (q', a', Dir.stay) => acc.reverse ++ ((some q', a') :: t)
          | (q', a', Dir.right) =>
              match t with
              | [] => acc.reverse ++ [((none : Option Q), a'), (some q', M.blank)]
              | (_, b) :: t' => acc.reverse ++ (((none : Option Q), a') :: (some q', b) :: t')
          | (q', a', Dir.left) =>
              match acc with
              | [] => (some q', M.blank) :: ((none : Option Q), a') :: t
              | (_, b) :: acc' => acc'.reverse ++ ((some q', b) :: ((none : Option Q), a') :: t)) := rfl

/-- 普通格的符号投影：`(map (none,·) l).map snd = l`。 -/
theorem map_none_snd {Q Γ : Type} (l : List Γ) :
    (l.map (fun x => ((none : Option Q), x))).map Prod.snd = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- 从块串左端开始的一步。 -/
def blkStep {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (l : List (Blk Q Γ)) : List (Blk Q Γ) :=
  blkStepAux M [] l

/-- 扫描左带：扫过 `L` 的块（`L.reverse` 的书写顺序）后，累积器恰为 `L.map none ++ acc`。 -/
theorem blkStepAux_flat {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (L : List Γ) :
    ∀ (rest : List (Blk Q Γ)) (acc : List (Blk Q Γ)),
      blkStepAux M acc (L.reverse.map (fun x => ((none : Option Q), x)) ++ rest)
        = blkStepAux M (L.map (fun x => ((none : Option Q), x)) ++ acc) rest := by
  induction L using List.reverseRecOn with
  | nil => intro rest acc; simp
  | append_singleton xs x ih =>
      intro rest acc
      have hr : (xs ++ [x]).reverse.map (fun y => ((none : Option Q), y))
          = (((none : Option Q), x) :: xs.reverse.map (fun y => ((none : Option Q), y))) := by
        simp
      rw [hr, List.cons_append, blkStepAux_none, ih rest (((none : Option Q), x) :: acc)]
      simp [List.map_append, List.append_assoc]

/-- **一趟 = 一步（编码层面，无条件）**。 -/
theorem blkStep_markOf {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    blkStep M (markOf c) = markOf (M.step c) := by
  have hflat := blkStepAux_flat M c.left
    ((some c.state, c.head) :: c.right.map (fun a => ((none : Option Q), a))) []
  change blkStepAux M [] (c.left.reverse.map (fun a => ((none : Option Q), a)) ++
    ((some c.state, c.head) :: c.right.map (fun a => ((none : Option Q), a)))) = markOf (M.step c)
  rw [hflat]
  unfold TM.step
  by_cases hh : M.halted c
  · rw [if_pos hh]
    rw [blkStepAux_some]
    have hcond : M.halted ⟨c.state, [], c.head,
        (c.right.map (fun a => ((none : Option Q), a))).map Prod.snd⟩ := by
      rw [map_none_snd]
      simpa [TM.halted] using hh
    rw [if_pos hcond]
    simp only [List.append_nil]
    rw [← List.map_reverse]
    rfl
  · rw [if_neg hh]
    rw [blkStepAux_some]
    have hcond : ¬ M.halted ⟨c.state, [], c.head,
        (c.right.map (fun a => ((none : Option Q), a))).map Prod.snd⟩ := by
      rw [map_none_snd]
      simpa [TM.halted] using hh
    rw [if_neg hcond]
    cases hd : M.δ c.state c.head with
    | mk q' ad =>
      cases ad with
      | mk a' d =>
        cases d with
        | stay =>
            simp [TM.move, markOf, List.map_reverse]
        | right =>
            cases hr : c.right with
            | nil => simp [TM.move, markOf, List.map_reverse]
            | cons b r' => simp [TM.move, markOf, List.map_reverse]
        | left =>
            cases hl : c.left with
            | nil => simp [TM.move, markOf]
            | cons b l' => simp [TM.move, markOf, List.map_reverse, List.map_cons]

/-- 跑 `n` 步。 -/
def blkRun {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (l : List (Blk Q Γ)) : List (Blk Q Γ) :=
  (blkStep M)^[n] l

/-- **`n` 步共轭**：块串上跑 `n` 步 = 原机的 `n` 步。 -/
theorem blkRun_markOf {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    blkRun M n (markOf c) = markOf (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      show (blkStep M)^[n.succ] (markOf c) = markOf (M.run n.succ c)
      rw [Function.iterate_succ_apply']
      rw [show (blkStep M)^[n] (markOf c) = markOf (M.run n c) from ih c, blkStep_markOf]
      rw [← tm_run_succ M n c]

/-! ## §3 体检：`PayloadStepGap` 是**空真**的（三条字段不可能同时成立）

`hinj` 要求 `f t` 在整个 `Cfg`（无限类型）上单射；`hinLap` 取 `x = []、i = 0` 却要求
每个 `f t c` 的格数 ≤ `0^d' + d'`（常数）。有限集装不下无限单射像。
-/

/-- 空间有界格局的有限编码（仅用于有限性论证）。 -/
structure CfgCode (Q Γ : Type) (S : ℕ) where
  st : Q
  lft : Fin S → Option Γ
  hd : Γ
  rgt : Fin S → Option Γ
  deriving Fintype

/-- 把格局压进有限编码：状态、前 `S` 格的左右带、头符号。 -/
def cfgCode {Q Γ : Type} (S : ℕ) (c : Cfg Q Γ) : CfgCode Q Γ S :=
  ⟨c.state, fun i => c.left[i.val]?, c.head, fun i => c.right[i.val]?⟩

/-- 在 `space ≤ S` 的格局上，`cfgCode` 单射。 -/
theorem cfgCode_inj {Q Γ : Type} {S : ℕ} {c c' : Cfg Q Γ}
    (hc : c.space ≤ S) (hc' : c'.space ≤ S)
    (h : cfgCode S c = cfgCode S c') : c = c' := by
  have hst : c.state = c'.state := congrArg CfgCode.st h
  have hhd : c.head = c'.head := congrArg CfgCode.hd h
  have hleft : c.left = c'.left := by
    apply List.ext_getElem?
    intro n
    by_cases hn : n < S
    · have := congrArg (fun p : CfgCode Q Γ S => p.lft ⟨n, hn⟩) h
      simpa [cfgCode] using this
    · have h1 : c.left.length ≤ S := by
        have := hc; simp only [Cfg.space] at this; omega
      have h2 : c'.left.length ≤ S := by
        have := hc'; simp only [Cfg.space] at this; omega
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hright : c.right = c'.right := by
    apply List.ext_getElem?
    intro n
    by_cases hn : n < S
    · have := congrArg (fun p : CfgCode Q Γ S => p.rgt ⟨n, hn⟩) h
      simpa [cfgCode] using this
    · have h1 : c.right.length ≤ S := by
        have := hc; simp only [Cfg.space] at this; omega
      have h2 : c'.right.length ≤ S := by
        have := hc'; simp only [Cfg.space] at this; omega
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  cases c; cases c'
  simp_all

/-- 空间 ≤ `S` 的格局只有有限多个。 -/
theorem finite_bounded_cfg {K M' : ℕ} (S : ℕ) :
    Finite {c : Cfg (Fin K) (Fin M') // c.space ≤ S} :=
  Finite.of_injective (fun c => cfgCode S c.1) (by
    intro a b h
    exact Subtype.ext (cfgCode_inj a.2 b.2 h))

/-- `Cfg` 是无限类型（带长无界）。 -/
theorem infinite_cfg_of_decider (s : SpaceDecider) :
    Infinite (Cfg (Fin s.k) (Fin s.m)) :=
  Infinite.of_injective
    (fun n : ℕ => (⟨s.M.start, [], s.M.blank, List.replicate n s.M.blank⟩ : Cfg (Fin s.k) (Fin s.m)))
    (by
      intro n n' h
      have hl := congrArg (fun c : Cfg (Fin s.k) (Fin s.m) => c.right.length) h
      simpa using hl)

/-- **`PayloadStepGap` 不可满足**（N31 的条件式入口是空真）。 -/
theorem payloadStepGap_false {s : SpaceDecider} (h : PayloadStepGap s) : False := by
  obtain ⟨K, M', N, L, hL, f, d', hd, hfit, hinit, hstep, hinj, hinLap, hhalt, hacc, hover⟩ := h
  have hbound : ∀ c : Cfg (Fin s.k) (Fin s.m), (f 0 c).space ≤ 0 ^ d' + d' := fun c =>
    hinLap [] c 0 0 (Nat.zero_le _) (Nat.zero_le _)
  let g : Cfg (Fin s.k) (Fin s.m) → {c : Cfg (Fin K) (Fin M') // c.space ≤ 0 ^ d' + d'} :=
    fun c => ⟨f 0 c, hbound c⟩
  have hg : Function.Injective g := by
    intro a b hab
    exact hinj [] 0 (congrArg Subtype.val hab)
  have hfin : Finite (Cfg (Fin s.k) (Fin s.m)) := Finite.of_injective g hg
  exact @Finite.false _ (infinite_cfg_of_decider s) hfin

/-- 因而 N31 的 `∀ s, Nonempty (PayloadStepGap s)` 是**假命题**。 -/
theorem not_forall_payloadStepGap :
    ¬ (∀ s : SpaceDecider, Nonempty (PayloadStepGap s)) := by
  intro h
  let s0 : SpaceDecider :=
    ⟨1, 1, ⟨0, 0, 0, 0, (fun _ => 0), (fun _ _ => (0, 0, Dir.stay))⟩, 0⟩
  exact payloadStepGap_false (Classical.choice (h s0))

/-! ## §4 正确的接口：按输入的定宽块编码 + 可达轨迹（`BlockLapGap`）

把 N31 三条做不到/写错的字段改成：

* `f` → **按输入**的 `enc x`（宽度 `W x` 本质按 `|x|`，输入无关的 `f` 做不到）；
* `hinj` → **放弃**（块编码在「恰好填满 `W x`」的格局上单射，见 §1 的
  `markOf_injective`；补齐会抹掉尾部空白，故不能要求在全 `Cfg` 上单射）；
* `hinLap` → **可达轨迹**上的格数 ≤ `W x`（`hspaceLap`）；
* 「一趟 = 一步」→ 可达序列上的逐点等式 `hlap`。

这些是**机器建造者要交的账**，不是结论；但下面证明它们合起来就够。
-/

/-- 可核查的细化缺口：定宽块编码 + 一趟一格局 + 可达空间账 + 计数停机。 -/
structure BlockLapGap (s : SpaceDecider) where
  K : ℕ
  M' : ℕ
  N : TM (Fin K) (Fin M')
  d' : ℕ
  hd : s.d ≤ d'
  /-- 每趟的定宽（多项式）。 -/
  W : List Bool → ℕ
  hWpoly : ∀ x : List Bool, W x ≤ x.length ^ d' + d'
  /-- 按输入的块编码（宽度由 `W x` 兜底；具体构造见 §1）。 -/
  enc : List Bool → Cfg (Fin s.k) (Fin s.m) → Cfg (Fin K) (Fin M')
  hencSpace : ∀ (x : List Bool) (c : Cfg (Fin s.k) (Fin s.m)), (enc x c).space ≤ W x
  L : List Bool → ℕ
  hL : ∀ x : List Bool, 0 < L x
  hfit : ∀ x : List Bool, Tbudget s x * L x ≤ configCount K M' (x.length ^ d' + d')
  hinit : ∀ x : List Bool, N.init x = enc x (s.M.init x)
  /-- **一趟 = 一步**（可达序列上逐点）。 -/
  hlap : ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
    N.run (L x) (enc x (s.M.run t (s.M.init x))) = enc x (s.M.step (s.M.run t (s.M.init x)))
  /-- 趟内不超定宽。 -/
  hspaceLap : ∀ (x : List Bool) (t i : ℕ), t ≤ Tbudget s x → i ≤ L x →
    (N.run i (enc x (s.M.run t (s.M.init x)))).space ≤ W x
  hhalt : ∀ x : List Bool,
    N.halted (enc x (s.M.run (Tbudget s x) (s.M.init x)))
  hacc : ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
    ((enc x (s.M.run t (s.M.init x))).state = N.accept ↔
      (s.M.run t (s.M.init x)).state = s.M.accept)
  hover : ∀ x : List Bool,
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      (enc x (s.M.run (Tbudget s x) (s.M.init x))).state ≠ N.accept

/-- 轨迹由「一趟 = 一步」归纳出来（这一步是 N31 想要但 `f` 类型不许可的）。 -/
theorem blockTrace {s : SpaceDecider} (h : BlockLapGap s) :
    ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
      h.N.run (t * h.L x) (h.N.init x) = h.enc x (s.M.run t (s.M.init x)) := by
  intro x t ht
  induction t with
  | zero => rw [Nat.zero_mul, h.hinit x]; rfl
  | succ k ih =>
      have hk : k ≤ Tbudget s x := by omega
      rw [show (k + 1) * h.L x = k * h.L x + h.L x from by ring,
        TM.run_add (M := h.N) (k * h.L x) (h.L x), ih hk, h.hlap x k hk,
        tm_run_succ s.M k (s.M.init x)]

/-- **细化缺口 ⇒ `VerdictSimulates`**（再把 `f` 的输入无关性换成按输入编码后，链条仍然通）。 -/
theorem verdictSimulates_of_blockLapGap {s : SpaceDecider} (h : BlockLapGap s) :
    VerdictSimulates s := by
  have htrace := blockTrace h
  have hhalt' : ∀ x : List Bool, h.N.halted (h.N.run (Tbudget s x * h.L x) (h.N.init x)) := by
    intro x
    rw [htrace x (Tbudget s x) le_rfl]
    exact h.hhalt x
  have hspace : ∀ (x : List Bool) (i : ℕ), i ≤ Tbudget s x * h.L x →
      (h.N.run i (h.N.init x)).space ≤ x.length ^ h.d' + h.d' := by
    intro x i hi
    obtain ⟨t, r, ht, hr, he⟩ := exists_split_le_mul (L := h.L x) (h.hL x) (Tbudget s x) i hi
    rw [he, TM.run_add (M := h.N) (t * h.L x) r, htrace x t ht]
    exact le_trans (h.hspaceLap x t r ht hr) (h.hWpoly x)
  refine ⟨h.K, h.M', h.N, h.d', ?_, ?_⟩
  · intro x
    exact haltsInSpace_of_haltsInTime h.N x (h.hfit x) (hhalt' x) (fun i hi => hspace x i hi)
  · intro x
    have hspN : ∀ i ≤ configCount h.K h.M' (x.length ^ h.d' + h.d'),
        (h.N.run i (h.N.init x)).space ≤ x.length ^ h.d' + h.d' := by
      intro i hi
      by_cases hle : i ≤ Tbudget s x * h.L x
      · exact hspace x i hle
      · rw [TM.run_stable h.N (hhalt' x) (by omega)]
        exact hspace x (Tbudget s x * h.L x) le_rfl
    have haccN : acceptsInSpace h.N x (x.length ^ h.d' + h.d')
        = decide ((h.N.run (configCount h.K h.M' (x.length ^ h.d' + h.d')) (h.N.init x)).state = h.N.accept) :=
      acceptsInSpace_eq_state h.N x (x.length ^ h.d' + h.d')
        (configCount h.K h.M' (x.length ^ h.d' + h.d')) le_rfl hspN
    have hrunN : h.N.run (configCount h.K h.M' (x.length ^ h.d' + h.d')) (h.N.init x)
        = h.N.run (Tbudget s x * h.L x) (h.N.init x) :=
      TM.run_stable h.N (hhalt' x) (h.hfit x)
    by_cases hov : ∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x
    · have haccM : acceptsInSpace s.M x (x.length ^ s.d + s.d)
          = decide ((s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept) :=
        acceptsInSpace_eq_state s.M x (Mbudget s x) (Tbudget s x) le_rfl hov
      rw [haccN, haccM, hrunN]
      rw [show h.N.run (Tbudget s x * h.L x) (h.N.init x)
          = h.enc x (s.M.run (Tbudget s x) (s.M.init x)) from htrace x (Tbudget s x) le_rfl]
      simpa using (h.hacc x (Tbudget s x) le_rfl)
    · have hfalseM : acceptsInSpace s.M x (x.length ^ s.d + s.d) = false :=
        acceptsInSpace_false_of_overflow s.M x (Mbudget s x) hov
      have hfalseN : acceptsInSpace h.N x (x.length ^ h.d' + h.d') = false := by
        rw [haccN, hrunN,
          show h.N.run (Tbudget s x * h.L x) (h.N.init x)
            = h.enc x (s.M.run (Tbudget s x) (s.M.init x)) from htrace x (Tbudget s x) le_rfl]
        simp [h.hover x hov]
      rw [hfalseM, hfalseN]

/-- 端到端：`BlockLapGap`（对每个判定器）⇒ `PSPACE ⊆ DSPACEStrict`。 -/
theorem pspace_subset_dspaceStrict_of_blockLapGap
    (h : ∀ s : SpaceDecider, Nonempty (BlockLapGap s)) : PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_verdictSim
    (fun s => (h s).elim fun g => verdictSimulates_of_blockLapGap g)

/-! ## §5 具体数值见证（定宽补齐确实落到 `W`） -/

/-- 空格局 1 格，补到 4 格：**长度 4 ≠ 1**（逐字可核）。 -/
theorem padBlk_numeric :
    (padBlk (0 : Fin 3) 4 (markOf (⟨(0 : Fin 2), [], (0 : Fin 3), []⟩ : Cfg (Fin 2) (Fin 3)))).length = 4
      ∧ (markOf (⟨(0 : Fin 2), [], (0 : Fin 3), []⟩ : Cfg (Fin 2) (Fin 3))).length = 1 := by
  constructor <;> decide

/-! ## §6 非空性：细化接口**不是又一个空缺口**（给出一个具体实例）

`trivialTM`：`start = accept = reject = 0`，立刻停机、恒接受。对它 `BlockLapGap` 真可满足：
`N := trivialTM`、`enc x _ := trivialTM.init x`、`W x := |x| + 1`、`L ≡ 1`。
-/

/-- 立刻停机、恒接受的最小机。 -/
def trivialTM : TM (Fin 1) (Fin 1) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

theorem trivial_halted (c : Cfg (Fin 1) (Fin 1)) : trivialTM.halted c :=
  Or.inl (Subsingleton.elim c.state trivialTM.accept)

theorem trivial_run (n : ℕ) (c : Cfg (Fin 1) (Fin 1)) : trivialTM.run n c = c :=
  TM.run_of_halted trivialTM (trivial_halted c) n

theorem trivial_init_space_le (x : List Bool) : (trivialTM.init x).space ≤ x.length + 1 := by
  cases x with
  | nil => simp [TM.init, trivialTM, Cfg.space]
  | cons b bs => simp only [TM.init, trivialTM, Cfg.space, List.length_cons, List.length_map,
      List.length_nil]; omega

/-- 具体判定器（`k = m = 1`，预算 `n + 1`）。 -/
def exDec : SpaceDecider := ⟨1, 1, trivialTM, 1⟩

/-- **`BlockLapGap` 非空**（细化接口可满足；对比 §3 的 `payloadStepGap_false`）。 -/
theorem exDec_blockLapGap : Nonempty (BlockLapGap exDec) := by
  refine ⟨{
    K := 1
    M' := 1
    N := trivialTM
    d' := 1
    hd := le_rfl
    W := fun x => x.length + 1
    hWpoly := ?_
    enc := fun x _ => trivialTM.init x
    hencSpace := ?_
    L := fun _ => 1
    hL := ?_
    hfit := ?_
    hinit := ?_
    hlap := ?_
    hspaceLap := ?_
    hhalt := ?_
    hacc := ?_
    hover := ?_ }⟩
  · intro x; simp
  · intro x c; exact trivial_init_space_le x
  · intro x; omega
  · intro x
    show configCount 1 1 (x.length ^ 1 + 1) * 1 ≤ configCount 1 1 (x.length ^ 1 + 1)
    omega
  · intro x; rfl
  · intro x t ht; rw [trivial_run]
  · intro x t i ht hi
    show (trivialTM.run i (trivialTM.init x)).space ≤ x.length + 1
    rw [trivial_run]
    exact trivial_init_space_le x
  · intro x; exact trivial_halted _
  · intro x t ht
    show (trivialTM.init x).state = trivialTM.accept ↔
      (trivialTM.run t (trivialTM.init x)).state = trivialTM.accept
    rw [trivial_run]
  · intro x hov
    exact absurd (fun i hi => by
      show (trivialTM.run i (trivialTM.init x)).space ≤ Mbudget exDec x
      rw [trivial_run]
      have hMb : Mbudget exDec x = x.length + 1 := by
        show x.length ^ 1 + 1 = x.length + 1
        simp
      rw [hMb]
      exact trivial_init_space_le x) hov


end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.decode_markOf
#print axioms PvsNP.markOf_injective
#print axioms PvsNP.markOf_length
#print axioms PvsNP.padBlk_length
#print axioms PvsNP.blkStepAux_flat
#print axioms PvsNP.blkStep_markOf
#print axioms PvsNP.blkRun_markOf
#print axioms PvsNP.cfgCode_inj
#print axioms PvsNP.finite_bounded_cfg
#print axioms PvsNP.infinite_cfg_of_decider
#print axioms PvsNP.payloadStepGap_false
#print axioms PvsNP.blockTrace
#print axioms PvsNP.verdictSimulates_of_blockLapGap
#print axioms PvsNP.not_forall_payloadStepGap
#print axioms PvsNP.padBlk_numeric
#print axioms PvsNP.trivial_init_space_le
#print axioms PvsNP.exDec_blockLapGap
#print axioms PvsNP.pspace_subset_dspaceStrict_of_blockLapGap
