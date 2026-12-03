import PvsNP.BlockLapTM
import PvsNP.PointerLayout

/-!
# N42 指针布局接 `LapTMData`：翻译层 + 趟价 + 一个**真的**不可能性

本文件回答一个问题：`PointerLayout.lean`（N41）那台「带长恒定 `2n+3`、一趟 `4n+14`」的
指针机，能不能直接当 `LapTMData` 里的模拟机 `N`，把 `hinit / hlap / hspaceLap / hhalt / hfit`
五条接上？

**结论先说（诚实版）**：

* 翻译层（§1）**成立**，而且是逐字往返：指针布局 ↔ 块串 `Blk = Option Q × Γ`，
  状态从格 0 的 `st q` 读出，指针从交错标记 `sy one`（one-hot）读出，位置 = 标记对的序号。
* 指针机自己的趟价（§2）**成立**且在**每一步都精确**：`ptrLapCost (encSpace c) = 4·n + 14`。
* `hfit`（§3）**成立**，机器无关（只用 `configCount` 单调 + `max s.d 1`）。
* `hhalt`（§4）**成立**，而且是「无条件恒停」——见下面的冻结引理。
* **`hlap` 做不到**（§5），而且不是「难」，是**假**：
  `encOf` 把「是否接受」编进 `N` 的外状态（`stateTag` 给 `N.accept` / `N.reject`），
  而本文档的 TM 里 **halting 态是 `step` 的不动点**。于是每个编码格局都是 `N` 的停机格局，
  `N.run (L x) (encOf …)` 恒等于它自己，`hlap` 就退化成
  `encOf c_t = encOf c_{t+1}`——**模拟机在编码里一动不动**。
  推论：`LapTMData s` 的 `hlap` 逼出 `s.M` 的「接受与否」在 `t ≤ Tbudget` 上**恒定**。
  这不是工程问题，换什么 `N`、什么 `σ`、什么 `L` 都绕不过去（§5 的证明只用了 `hne + hL + hlap`）。
* 于是 `(∀ s, Nonempty (LapTMData s))` 是**假的**：§5 给了具体反例 `flipDec`
  （一步从「未接受」翻成「接受」），证明 `¬ Nonempty (LapTMData flipDec)`，
  故 `¬ (∀ s, Nonempty (LapTMData s))`。反面（非空）仍由 `exDec_lapTMData` 保证。

**缺的那条 `∀` 假设（精确写法）**：不是「`s` 是多项式空间判定器」，而是
「`s.M` 在 `Tbudget s x` 步内的接受状态恒定（等价地：`s.M` 的编码轨迹在 `encOf` 下不动）」。
所有非平凡判定器都不满足它，所以这条路在此接口下**必死**；要救只能改 `encOf`/`LapTMData`
（把 accept/reject 标签换成独立的第三、第四符号，让编码格局不再恒停）——那是改已有文件，
本文件按规矩不做。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件，未改任何既有文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

noncomputable section

variable {k m : ℕ}

/-! ## §1 翻译层：块串 ↔ 指针布局（双向，逐字）

块字母 `Blk (Fin k) (Fin m) = Option (Fin k) × Fin m`（`BlockEncode.lean`）：
`(some q, a)` 是头块，`(none, a)` 是普通块。

* **块串 → 布局**：`ptrOfBlocks`（先 `splitHead` 拆出头块，再铺 `ptrCfg`）。
* **布局 → 块串**：`ptrBlk`（数据区按指针位置切 `pre / 头块 / suf`），
  以及从带面直接读的三件套 `ptrState`（**趟首/趟末**格 0 的 `st q`）、
  `ptrPos`（one-hot 标记的序号）、`ptrData`（数据区符号串）。

`ptrOfBlocks (ptrBlk pre q a suf) = some (ptrCfg …)` 与
`decode (ptrBlk pre q a suf) = some ⟨q, pre.reverse, a, suf⟩` 是两条方向的往返。
-/

/-- 把（指针位置的）帧写成块串：`pre` 普通块、头块 `(some q, a)`、`suf` 普通块。 -/
def ptrBlk (pre : List (Fin m)) (q : Fin k) (a : Fin m) (suf : List (Fin m)) :
    List (Blk (Fin k) (Fin m)) :=
  pre.map (fun x => ((none : Option (Fin k)), x))
    ++ (some q, a) :: suf.map (fun x => ((none : Option (Fin k)), x))

/-- **块层往返（左）**：`ptrBlk` 经 `splitHead` 拆回同一帧。 -/
theorem blkFrame_ptrBlk (pre : List (Fin m)) (q : Fin k) (a : Fin m)
    (suf : List (Fin m)) :
    splitHead (ptrBlk pre q a suf) = some (pre, q, a, suf) :=
  splitHead_mark pre q a suf

/-- **块层往返（右）**：`decode ∘ ptrBlk` 给出原格局（左带反向）。 -/
theorem decode_ptrBlk (pre : List (Fin m)) (q : Fin k) (a : Fin m)
    (suf : List (Fin m)) :
    decode (ptrBlk pre q a suf) = some ⟨q, pre.reverse, a, suf⟩ := by
  unfold decode
  rw [blkFrame_ptrBlk]
  rfl

/-- 块串 → 指针布局：拆出头块后铺 `ptrCfg`（无头块则 `none`）。 -/
def ptrOfBlocks (zero one : Fin m) (l : List (Blk (Fin k) (Fin m))) :
    Option (Cfg (PtrQ k m) (Cell k m)) :=
  (splitHead l).map (fun p => ptrCfg zero one p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- **主往返**：`ptrOfBlocks ∘ ptrBlk = ptrCfg`（逐字）。 -/
theorem ptrOfBlocks_ptrBlk (zero one : Fin m) (pre : List (Fin m)) (q : Fin k)
    (a : Fin m) (suf : List (Fin m)) :
    ptrOfBlocks zero one (ptrBlk pre q a suf) = some (ptrCfg zero one pre q a suf) := by
  simp [ptrOfBlocks, ptrBlk, splitHead_mark]

/-- 从格局读「格 0 的状态」：`left` 空且头格是 `st q` 时给 `q`。 -/
def ptrState (c : Cfg (PtrQ k m) (Cell k m)) : Option (Fin k) :=
  match c.left, c.head with
  | [], Cell.st q => some q
  | _, _ => none

/-- 读指针位置：交错区 `(sy 标记, sy 数据)` 逐对走，遇 `one` 返回序号（one-hot）。 -/
def ptrPos (one : Fin m) : List (Cell k m) → Option ℕ
  | [] => none
  | Cell.sy b :: rest =>
      if b = one then some 0
      else
        match rest with
        | [] => none
        | _ :: rest' => (ptrPos one rest').map (fun n => n + 1)
  | _ => none

/-- 读数据区：逐对取第二个格；`[sep]` 收尾。 -/
def ptrData : List (Cell k m) → Option (List (Fin m))
  | [] => none
  | [Cell.sep] => some []
  | Cell.sy _ :: Cell.sy a :: rest => (ptrData rest).map (fun l => a :: l)
  | _ => none

/-- 状态读出（在 `ptrCfg` 上）。 -/
theorem ptrState_cfg (zero one : Fin m) (pre : List (Fin m)) (q : Fin k) (a : Fin m)
    (suf : List (Fin m)) : ptrState (ptrCfg zero one pre q a suf) = some q := rfl

/-- 位置读出：`|pre|`（标记对的序号就是指针位置）。 -/
theorem ptrPos_pair (one zero : Fin m) (hzo : zero ≠ one) (dl : List (Fin m))
    (s : Cell k m) (rest : List (Cell k m)) :
    ptrPos (k := k) one (pairCells (k := k) zero dl ++ Cell.sy one :: s :: rest)
      = some dl.length := by
  induction dl with
  | nil =>
    simp only [pairCells, List.flatMap_nil, List.nil_append]
    simp [ptrPos]
  | cons d ds ih =>
    have hp : pairCells (k := k) zero (d :: ds)
        = Cell.sy zero :: Cell.sy d :: pairCells (k := k) zero ds := by
      simp [pairCells, List.flatMap_cons]
    rw [hp, List.cons_append, List.cons_append]
    simp only [ptrPos]
    rw [if_neg hzo, ih]
    simp

/-- 位置读出（在 `ptrTape` 的标记区上）。 -/
theorem ptrPos_tape (zero one : Fin m) (hzo : zero ≠ one) (pre : List (Fin m))
    (q : Fin k) (a : Fin m) (suf : List (Fin m)) :
    ptrPos (k := k) one (pairCells (k := k) zero pre ++ Cell.sy one
        :: Cell.sy a :: (pairCells (k := k) zero suf ++ [Cell.sep])) = some pre.length :=
  ptrPos_pair (k := k) one zero hzo pre (Cell.sy a)
    (pairCells (k := k) zero suf ++ [Cell.sep])

/-- 数据读出（`pairCells dl ++ [sep]` 给出 `dl`）。 -/
theorem ptrData_pairs (zero : Fin m) (dl : List (Fin m)) :
    ptrData (k := k) (pairCells (k := k) zero dl ++ [Cell.sep]) = some dl := by
  induction dl with
  | nil => simp [pairCells, ptrData]
  | cons d ds ih =>
    have hp : pairCells (k := k) zero (d :: ds)
        = Cell.sy zero :: Cell.sy d :: pairCells (k := k) zero ds := by
      simp [pairCells, List.flatMap_cons]
    rw [hp, List.cons_append, List.cons_append]
    simp only [ptrData]
    rw [ih]
    rfl

/-- 数据读出（整个指针带面 → `pre ++ [a] ++ suf`）。 -/
theorem ptrData_tape (zero one : Fin m) (pre : List (Fin m)) (q : Fin k)
    (a : Fin m) (suf : List (Fin m)) :
    ptrData (k := k) (pairCells (k := k) zero pre ++ Cell.sy one
        :: Cell.sy a :: (pairCells (k := k) zero suf ++ [Cell.sep]))
      = some (pre ++ a :: suf) := by
  induction pre with
  | nil =>
    have hp0 : pairCells (k := k) zero ([] : List (Fin m)) = [] := by simp [pairCells]
    rw [hp0, List.nil_append]
    simp only [ptrData]
    rw [ptrData_pairs]
    rfl
  | cons z ps ih =>
    have hp : pairCells (k := k) zero (z :: ps)
        = Cell.sy zero :: Cell.sy z :: pairCells (k := k) zero ps := by
      simp [pairCells, List.flatMap_cons]
    rw [hp, List.cons_append, List.cons_append]
    simp only [ptrData]
    rw [ih]
    rfl

/-- **三件套一起在 `ptrCfg` 上成立**：状态 `q`、指针 `|pre|`、数据 `pre ++ a :: suf`。 -/
theorem ptr_read_roundtrip (zero one : Fin m) (hzo : zero ≠ one) (pre : List (Fin m))
    (q : Fin k) (a : Fin m) (suf : List (Fin m)) :
    ptrState (ptrCfg zero one pre q a suf) = some q ∧
    ptrPos (k := k) one (pairCells (k := k) zero pre ++ Cell.sy one
        :: Cell.sy a :: (pairCells (k := k) zero suf ++ [Cell.sep])) = some pre.length ∧
    ptrData (k := k) (pairCells (k := k) zero pre ++ Cell.sy one
        :: Cell.sy a :: (pairCells (k := k) zero suf ++ [Cell.sep]))
      = some (pre ++ a :: suf) :=
  ⟨ptrState_cfg zero one pre q a suf, ptrPos_tape zero one hzo pre q a suf,
    ptrData_tape zero one pre q a suf⟩

/-- 帧的切分自洽：`take |pre|`、`[|pre|]?`、`drop (|pre|+1)` 把 `pre ++ a :: suf` 切回三段。 -/
theorem ptr_split_frame (pre : List (Fin m)) (a : Fin m) (suf : List (Fin m)) :
    (pre ++ a :: suf).take pre.length = pre ∧
    (pre ++ a :: suf)[pre.length]? = some a ∧
    (pre ++ a :: suf).drop (pre.length + 1) = suf := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · simp

/-- **反向往返**：从带面读出的 `(q, |pre|, pre ++ a :: suf)` 重新铺回同一个 `ptrCfg`
（把数据串按读出的指针位置切三段）。 -/
theorem ptr_cfg_of_readout (zero one : Fin m) (pre : List (Fin m)) (q : Fin k)
    (a : Fin m) (suf : List (Fin m)) :
    ptrCfg zero one ((pre ++ a :: suf).take pre.length) q
        (((pre ++ a :: suf)[pre.length]?).getD a)
        ((pre ++ a :: suf).drop (pre.length + 1))
      = ptrCfg zero one pre q a suf := by
  obtain ⟨h1, h2, h3⟩ := ptr_split_frame pre a suf
  rw [h1, h2, h3]
  rfl

/-! ## §2 指针布局的趟价：`LapCost = 4 · encSpace + 14`（逐字） -/

/-- 编码带面的**数据格数** `n`：指针带面是 `2n+3` 格（`ptrCfg_len`），故 `(space - 3) / 2`。
对 `s.M` 的格局，这个 `n` 就是 `c.space`（数据格数）。 -/
def encSpace {Q Γ : Type} (c : Cfg Q Γ) : ℕ := (c.space - 3) / 2

/-- 指针机一趟的标称价：`4n + 14`（`n` = 数据格数）。 -/
def ptrLapCost (n : ℕ) : ℕ := 4 * n + 14

/-- `encSpace` 在 `ptrCfg` 上恰好是数据格数。 -/
theorem encSpace_ptrCfg (zero one : Fin m) (preL : List (Fin m)) (z : Fin m)
    (q : Fin k) (a : Fin m) (c : Fin m) (suf' : List (Fin m)) :
    encSpace (ptrCfg zero one (preL ++ [z]) q a (c :: suf'))
      = preL.length + suf'.length + 3 := by
  have hlen := ptrCfg_len zero one (preL ++ [z]) q a (c :: suf')
  have hsp : (ptrCfg zero one (preL ++ [z]) q a (c :: suf')).space
      = 2 * ((preL ++ [z]).length + 1 + (c :: suf').length) + 3 := by
    simpa [Cfg.space, ptrLen] using hlen
  unfold encSpace
  rw [hsp]
  have h2 : 2 * ((preL ++ [z]).length + 1 + (c :: suf').length) + 3 - 3
      = 2 * ((preL ++ [z]).length + 1 + (c :: suf').length) := by omega
  rw [h2, Nat.mul_div_cancel_left _ (n := 2) (by decide)]
  simp only [List.length_cons, List.length_nil, List.length_append]
  omega

/-- **逐字恒等式**：`ptrLapCost (encSpace c) = 4·(|preL|+|suf'|) + 26`
（右边就是 `ptr_step` 里那个字面常数；`|preL|+|suf'|+3 = n`，两边都是 `4n+14`）。 -/
theorem ptr_lap_cost_eq (zero one : Fin m) (preL : List (Fin m)) (z : Fin m)
    (q : Fin k) (a : Fin m) (c : Fin m) (suf' : List (Fin m)) :
    ptrLapCost (encSpace (ptrCfg zero one (preL ++ [z]) q a (c :: suf')))
      = 4 * (preL.length + suf'.length) + 26 := by
  rw [encSpace_ptrCfg]
  unfold ptrLapCost
  omega

/-- **一趟的 run 等式（价也接上）**：跑 `ptrLapCost (encSpace c)` 步正好到 `ptrNew`。 -/
theorem ptr_lap_run (M : TM (Fin k) (Fin m)) (one zero : Fin m) (hzo : zero ≠ one)
    (preL : List (Fin m)) (z a c : Fin m) (suf' : List (Fin m)) (q q' : Fin k)
    (a' : Fin m) (dir : Dir) (hδ : M.δ q a = (q', a', dir)) :
    (ptrM M one zero).run
        (ptrLapCost (encSpace (ptrCfg zero one (preL ++ [z]) q a (c :: suf'))))
        (ptrCfg zero one (preL ++ [z]) q a (c :: suf'))
      = ptrNew zero one preL z a' c suf' q' dir := by
  rw [ptr_lap_cost_eq zero one preL z q a c suf']
  exact ptr_step M one zero hzo preL z a c suf' q q' a' dir hδ

/-! ## §3 `hfit`：预算算术（机器无关，任何 `s` 都能用 `d' = max s.d 1` 过）

`Tbudget s x = configCount s.k s.m (Mbudget s x)`，`Mbudget s x = |x|^s.d + s.d`。
取 `L ≡ 1、K = s.k、M' = s.m、d' = max s.d 1`：
`configCount` 对第三个参数单调，`Mbudget ≤ |x|^d' + d'`（`d' ≥ s.d`，`0^0 = 1` 那格单独处理）。
-/

/-- `configCount` 对空间参数单调。 -/
theorem configCount_le_of_le {K M' S S' : ℕ} (h : S ≤ S') :
    configCount K M' S ≤ configCount K M' S' := by
  unfold configCount
  have h1 : S + 1 ≤ S' + 1 := by omega
  have h2 : (M' + 1) ^ S ≤ (M' + 1) ^ S' := Nat.pow_le_pow_right (by omega) h
  have hm : K * (S + 1) ≤ K * (S' + 1) := Nat.mul_le_mul_left K h1
  have := Nat.mul_le_mul hm h2
  omega

/-- `d' = max s.d 1 ≥ s.d`。 -/
theorem le_max_d (s : SpaceDecider) : s.d ≤ max s.d 1 := le_max_left _ _

/-- `1 ≤ max s.d 1`。 -/
theorem one_le_max_d (s : SpaceDecider) : 1 ≤ max s.d 1 := le_max_right _ _

/-- `Mbudget s x ≤ |x|^(max s.d 1) + max s.d 1`。 -/
theorem Mbudget_le_poly (s : SpaceDecider) (x : List Bool) :
    Mbudget s x ≤ x.length ^ max s.d 1 + max s.d 1 := by
  unfold Mbudget
  rcases Nat.eq_zero_or_pos s.d with hd | hd
  · rw [hd]
    have hmax : max (0 : ℕ) 1 = 1 := by simp
    rw [hmax, pow_zero, pow_one]
    omega
  · have hmax : max s.d 1 = s.d := max_eq_left (by omega : 1 ≤ s.d)
    rw [hmax]

/-- **`hfit`（`L ≡ 1`、`K = s.k`、`M' = s.m`、`d' = max s.d 1`）**。 -/
theorem hfit_const (s : SpaceDecider) (x : List Bool) :
    Tbudget s x * 1 ≤ configCount s.k s.m (x.length ^ max s.d 1 + max s.d 1) := by
  rw [Nat.mul_one]
  unfold Tbudget
  exact configCount_le_of_le (Mbudget_le_poly s x)

/-- 预算至少 `1`（反例要用 `t = 0 ≤ Tbudget`）。 -/
theorem one_le_Tbudget (s : SpaceDecider) (x : List Bool) : 1 ≤ Tbudget s x := by
  unfold Tbudget configCount
  exact Nat.succ_le_succ (Nat.zero_le _)

/-! ## §4 `hhalt`：编码格局**恒**是 `N` 的停机格局（这条对任何 `N/σ/W` 都无条件成立） -/

/-- `encOf` 的外状态永远是 `N.accept` 或 `N.reject`。 -/
theorem encOf_state_halting {k m K M' : ℕ} (qa : Fin k) (N : TM (Fin K) (Fin M'))
    (σ : Blk (Fin k) (Fin m) → Fin M') (W : ℕ) (c : Cfg (Fin k) (Fin m)) :
    (encOf qa N σ W c).state = N.accept ∨ (encOf qa N σ W c).state = N.reject := by
  rw [encOf_state]
  unfold stateTag
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **`encOf` 恒停机**（`hhalt` 的无条件核心）。 -/
theorem encOf_halting {k m K M' : ℕ} (qa : Fin k) (N : TM (Fin K) (Fin M'))
    (σ : Blk (Fin k) (Fin m) → Fin M') (W : ℕ) (c : Cfg (Fin k) (Fin m)) :
    N.halted (encOf qa N σ W c) := by
  unfold TM.halted
  exact encOf_state_halting qa N σ W c

/-- 停机格局上 `run` 不动（`encOf` 的带面因此也一动不动）。 -/
theorem encOf_run_self {k m K M' : ℕ} (qa : Fin k) (N : TM (Fin K) (Fin M'))
    (σ : Blk (Fin k) (Fin m) → Fin M') (W : ℕ) (c : Cfg (Fin k) (Fin m)) (n : ℕ) :
    N.run n (encOf qa N σ W c) = encOf qa N σ W c :=
  TM.run_of_halted N (encOf_halting qa N σ W c) n

/-- `encOf` 的格数**恰好** `W`（`W ≥ 1`）。所以 `hspaceLap` 对「不动的 `N`」是白送的：
`N.run i (encOf …)` 还是同一个格局，格数就是 `W = lapWidth x`。 -/
theorem encOf_space_eq {k m K M' : ℕ} (qa : Fin k) (N : TM (Fin K) (Fin M'))
    (σ : Blk (Fin k) (Fin m) → Fin M') {W : ℕ} (hW : 1 ≤ W) (c : Cfg (Fin k) (Fin m)) :
    (encOf qa N σ W c).space = W := by
  have hl : (padTrunc N.blank W ((markOf c).map σ)).length = W := padTrunc_length _ _ _
  show ([] : List (Fin M')).length + 1 + (padTrunc N.blank W ((markOf c).map σ)).tail.length = W
  rw [List.length_tail, hl]
  simp
  omega

/-- **`hspaceLap` 也是白送的**（在「编码格局不动」这一情形），不是额外工艺。 -/
theorem encOf_space_run {k m K M' : ℕ} (qa : Fin k) (N : TM (Fin K) (Fin M'))
    (σ : Blk (Fin k) (Fin m) → Fin M') {W : ℕ} (hW : 1 ≤ W)
    (c : Cfg (Fin k) (Fin m)) (i : ℕ) :
    (N.run i (encOf qa N σ W c)).space = W := by
  rw [encOf_run_self]
  exact encOf_space_eq qa N σ hW c

/-! ## §5 `hlap` **做不到**：冻结引理 + 状态恒定 + 具体反例

证明只用到 `hlap`、`hL`（`0 < L x`）、`hne`（`reject ≠ accept`）。一步一步：

1. `encOf c` 恒停机（§4）⇒ `N.run (L x) (encOf c) = encOf c`。
2. `hlap` 说它等于 `encOf (step c)`，于是 `encOf c = encOf (step c)`。
3. 取 `state`：`stateTag c.state = stateTag (step c).state`；
   `stateTag_eq_accept_iff`（要 `hne`）把「标签 = accept」翻成「状态 = `s.M.accept`」。
4. 归纳得：`t ≤ Tbudget` 时「是否接受」与 `t = 0` 相同——**接受状态恒定**。
5. 反例 `flipDec`：`t = 0` 未接受、`t = 1` 接受，且 `1 ≤ Tbudget flipDec []` ⇒ 矛盾。
-/

/-- `step (run t c) = run (t+1) c`（本仓库 `run` 是 `step` 的迭代）。 -/
theorem tm_step_run {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ)
    (c : Cfg Q Γ) : M.step (M.run t c) = M.run (t + 1) c := by
  induction t generalizing c with
  | zero => simp [TM.run]
  | succ t ih =>
    show M.step (M.run t (M.step c)) = M.run (t + 1) (M.step c)
    exact ih (M.step c)

/-- **冻结**：`hlap` 逼出 `encOf` 在相邻两刻**逐字相等**。 -/
theorem lapTMData_frozen {s : SpaceDecider} (D : LapTMData s) (x : List Bool) (t : ℕ)
    (ht : t ≤ Tbudget s x) :
    encOf s.M.accept D.N D.σ (lapWidth x) (s.M.run t (s.M.init x))
      = encOf s.M.accept D.N D.σ (lapWidth x) (s.M.run (t + 1) (s.M.init x)) := by
  have h := D.hlap x t ht
  rw [TM.run_of_halted D.N
    (encOf_halting s.M.accept D.N D.σ (lapWidth x) (s.M.run t (s.M.init x)))
    (D.L x)] at h
  rw [tm_step_run] at h
  exact h

/-- **状态恒定（一步）**：`hlap` + `hne` ⇒ 「接受与否」经一步不变。 -/
theorem lapTMData_state_step {s : SpaceDecider} (D : LapTMData s) (x : List Bool)
    (t : ℕ) (ht : t ≤ Tbudget s x) :
    ((s.M.run t (s.M.init x)).state = s.M.accept) ↔
    ((s.M.run (t + 1) (s.M.init x)).state = s.M.accept) := by
  have hf := lapTMData_frozen D x t ht
  have hs := congrArg (fun c : Cfg (Fin D.K) (Fin D.M') => c.state) hf
  rw [encOf_state, encOf_state] at hs
  have h1 := stateTag_eq_accept_iff s.M.accept D.N.accept D.N.reject D.hne
    (s.M.run t (s.M.init x)).state
  have h2 := stateTag_eq_accept_iff s.M.accept D.N.accept D.N.reject D.hne
    (s.M.run (t + 1) (s.M.init x)).state
  constructor
  · intro hq
    have hA : stateTag s.M.accept D.N.accept D.N.reject
        (s.M.run t (s.M.init x)).state = D.N.accept := h1.2 hq
    rw [hs] at hA
    exact h2.1 hA
  · intro hq
    have hA : stateTag s.M.accept D.N.accept D.N.reject
        (s.M.run (t + 1) (s.M.init x)).state = D.N.accept := h2.2 hq
    rw [← hs] at hA
    exact h1.1 hA

/-- **状态恒定（整段）**：`t ≤ Tbudget` 内「接受与否」与初始时刻相同。 -/
theorem lapTMData_state_eq_init {s : SpaceDecider} (D : LapTMData s) (x : List Bool)
    (t : ℕ) (ht : t ≤ Tbudget s x) :
    ((s.M.run t (s.M.init x)).state = s.M.accept) ↔
    ((s.M.init x).state = s.M.accept) := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
    have ht' : t ≤ Tbudget s x := by omega
    exact (lapTMData_state_step D x t ht').symm.trans (ih ht')

/-! ### 具体反例：`flipDec`（一步翻成接受）

状态 `0 = start`（非接受）、`1 = accept`、`2 = reject`；字母表 `{0, 1}`、`blank = 0`。
`δ`：`0 ↦ 1`、`1 ↦ 1`、`2 ↦ 2`（一律 `stay`）。
于是 `[]` 上：`t = 0` 未接受，`t = 1` 接受，且 `Tbudget = configCount 3 2 1 ≤ …` 至少 `1`。
-/

/-- 一步翻成接受的 3 状态机。 -/
def flipM : TM (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun _ => 0
  δ := fun q _ =>
    if q = 0 then (1, 0, Dir.stay)
    else if q = 1 then (1, 0, Dir.stay)
    else (2, 0, Dir.stay)

/-- 反例判定器（`d = 0`）。 -/
def flipDec : SpaceDecider where
  k := 3
  m := 2
  M := flipM
  d := 0

/-- `flipM` 在状态 `0` 上一律写 `0`、留在原地、转到 `1`。 -/
theorem flipM_delta_zero : (0 : Fin 2) = flipM.blank := rfl

theorem flipDec_step0 :
    flipDec.M.step (flipDec.M.init []) = (⟨1, [], 0, []⟩ : Cfg (Fin 3) (Fin 2)) := by
  have h1 : (0 : Fin 3) ≠ 1 := by decide
  have h2 : (0 : Fin 3) ≠ 2 := by decide
  simp [TM.step, TM.halted, TM.move, TM.init, flipDec, flipM, h1, h2]

/-- `flipDec` 在 `[]` 上一步到接受态。 -/
theorem flipDec_accept_one :
    (flipDec.M.run 1 (flipDec.M.init [])).state = flipDec.M.accept := by
  show (flipDec.M.step (flipDec.M.init [])).state = flipDec.M.accept
  rw [flipDec_step0]
  rfl

/-- `flipDec` 在 `[]` 上初始**不**接受。 -/
theorem flipDec_not_accept_zero :
    (flipDec.M.run 0 (flipDec.M.init [])).state ≠ flipDec.M.accept := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp [TM.run, TM.init, flipDec, flipM, h01]

/-- **`LapTMData` 对 `flipDec` 不存在**（`hlap` 的死穴，具体反例）。 -/
theorem flipDec_no_lapTMData : ¬ Nonempty (LapTMData flipDec) := by
  rintro ⟨D⟩
  have hT : 0 ≤ Tbudget flipDec [] :=
    Nat.zero_le _
  have h := lapTMData_state_step D [] 0 hT
  exact flipDec_not_accept_zero (h.2 flipDec_accept_one)

/-- **主不可能性**：`(∀ s, Nonempty (LapTMData s))` 是**假的**。 -/
theorem not_forall_lapTMData : ¬ (∀ s : SpaceDecider, Nonempty (LapTMData s)) :=
  fun h => flipDec_no_lapTMData (h flipDec)

/-- 另一面：`exDec` 上 `LapTMData` 真可满足（照抄 `BlockLapTM`，接口非空）。 -/
theorem lapTMData_nonvacuous : Nonempty (LapTMData exDec) := exDec_lapTMData

/-! ### 为什么「换 `N`」也不行：两道机器无关的死因

1. **`ptrM` 连 `hne` 都过不了**：`ptrM` 的 `accept = reject = .bad`。
2. 就算另配 `N`，只要 `encOf` 还是拿 `N.accept / N.reject` 当标签（这是 `LapTMData`
   的 `hacc/hover` 接口要求的），§4 的「编码格局恒停」+ `step` 的不动点性就必杀 `hlap`。
   反例证明没有用 `N` 的任何性质，只用了 `hne`、`hL`、`hlap`。
-/

/-- `ptrM` 的 `accept` 与 `reject` 是同一个态（故它不可能给出 `LapTMData.hne`）。 -/
theorem ptrM_accept_eq_reject (M : TM (Fin k) (Fin m)) (one zero : Fin m) :
    (ptrM M one zero).accept = (ptrM M one zero).reject := rfl

/-- `LapTMData` 的 `hlap` 与「非平凡」互斥：能在预算内从「未接受」走到「接受」的判定器
**没有** `LapTMData`。这条把 §5 的机制写成了可复用的判据。 -/
theorem no_lapTMData_of_accept_flip {s : SpaceDecider} (x : List Bool)
    (hflip : (s.M.init x).state ≠ s.M.accept)
    (hfin : (s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept) :
    ¬ Nonempty (LapTMData s) := by
  rintro ⟨D⟩
  exact hflip ((lapTMData_state_eq_init D x (Tbudget s x) le_rfl).1 hfin)

end

end PvsNP

/-! ## §6 公理检查 -/
#print axioms PvsNP.ptrOfBlocks_ptrBlk
#print axioms PvsNP.ptr_read_roundtrip
#print axioms PvsNP.ptr_lap_run
#print axioms PvsNP.hfit_const
#print axioms PvsNP.encOf_halting
#print axioms PvsNP.encOf_space_run
#print axioms PvsNP.lapTMData_frozen
#print axioms PvsNP.flipDec_no_lapTMData
#print axioms PvsNP.not_forall_lapTMData
#print axioms PvsNP.no_lapTMData_of_accept_flip
