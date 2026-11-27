import PvsNP.Interp
import PvsNP.CfgCodec
import PvsNP.TapeTable

/-!
# 语义层地基之一：步钟 / 空间钟 / 表驱动单步 / 单步空间账

本文件只**新增**，`SpaceSim.lean` 的核心定义（`Cfg.space`、`configCount`、`runInSpace`、
`acceptsInSpace`、`PSPACE`）一个字不动。三块内容：

## §1 时钟接口

* `HaltsInSpace M x S`：在空间 `S` 内**真的停机**（`runInSpace` 给出 halted 格局）。
  这是 `acceptsInSpace` 缺的那一条（`acceptsInSpace` 把「越界返回 `none`」和
  「跑到 `configCount` 还没停」都当 `false`，后者允许永不停机）。
* `HaltsInTime M x t`：步钟 —— 跑 `t` 步后处于 halted 状态（就是 `TM.haltsWithin`）。
* `spaceAt M x i` / `UsesSpace M x t S`：空间钟 —— 前 `t` 步每步的带子格数 `≤ S`。
* `haltsInSpace_iff_steps`：**两个钟的换算** —— 空间钟停机 ⟺ 存在步数 `t ≤ configCount k m S`
  使步钟响且空间钟在 `t` 内不超 `S`。
* `haltsInSpace_of_haltsInTime`：时间 ⇒ 空间（打包版）。
* `haltsInSpace_mono`：空间预算单调。

## §2 表驱动单步（解释器跑一步 = 被解释机器跑一步）

`SpaceDecider` 的转移表落在带子上是 `k·m` 个三元组 `(目标状态, 目标字符, 方向码)`
（行主序，见 `tableList` / `tableList_getElem`），**转移表读回**由 `Tape.readTable_codeBits`
给出。本文件把「读回的那张表」变成一台真机器 `tableTM`（`Q = Γ = ℕ`，值层面，
不是 `opaque`、不是假设），并证明：

* `halted_iff_val`：`halted` 判定与按 `val` 比较 `accept`/`reject` 等价；
* `castCfg_move`：值层面的移动 = 原机器移动的抹索引；
* `tableTM_step`：**单步模拟** —— `tableTM` 走一步（值层面）= 原机器走一步的抹索引；
* `tableTM_init`：初始格局一致（输入符号按 `M.inp b` 的值编码）；
* `step_sim`：**带子编码 ↔ 单步转移**的合成版 ——
  `decCfgOf` 解 `encCfgOf (M.step c)` 正好解出 `tableTM` 走一步之后的值。

## §3 一步的空间账

`step_space_le`：任意一步后带子格数 `≤` 一步前 `+ 1`（右移/左移各最多新开一格）。
`space_castCfg`：抹索引不改格数。于是 `tableTM_step_space`：解释器跑一步，增长上界 `+1`。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

/-! ## §1 时钟接口 -/

/-- **空间钟停机**：在空间 `S` 内跑到一个 halted 格局。

`acceptsInSpace` 没有这一条：越界返回 `none` 与「跑到 `configCount` 步还没停」
在它那里都只是 `false`，不区分「拒绝」与「永不停机」。 -/
def HaltsInSpace {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (S : ℕ) : Prop :=
  ∃ c : Cfg (Fin k) (Fin m),
    M.runInSpace S (configCount k m S) (M.init x) = some c ∧ M.halted c

/-- **步钟**：跑 `t` 步之后处于 halted 状态（即 `TM.haltsWithin`）。 -/
def HaltsInTime {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (t : ℕ) : Prop :=
  M.halted (M.run t (M.init x))

/-- 第 `i` 步时用掉的带子格数。 -/
def spaceAt {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (i : ℕ) : ℕ :=
  (M.run i (M.init x)).space

/-- **空间钟**：前 `t` 步（含第 `t` 步）每步格数都不超过 `S`。 -/
def UsesSpace {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (t S : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ t → spaceAt M x i ≤ S

/-- 步钟单调（已经停了就一直停，`TM.run_stable`）。 -/
theorem haltsInTime_mono {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) {t t' : ℕ}
    (htt : t ≤ t') (h : HaltsInTime M x t) : HaltsInTime M x t' := by
  unfold HaltsInTime at *
  rw [TM.run_stable M h htt]
  exact h

/-- **两个钟的换算**：空间钟停机 ⟺ 存在不超过 `configCount` 的步数，步钟响且空间不超 `S`。

正向用 `runInSpace_run_of_some`（`runInSpace` 给出 `some c` ⇒ `c` 是真轨迹第 `t` 步、
前 `t` 步不超空间）；反向用 `TM.runInSpace_eq_run` + `runInSpace_some_mono`。 -/
theorem haltsInSpace_iff_steps {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (S : ℕ) :
    HaltsInSpace M x S ↔
      ∃ t : ℕ, t ≤ configCount k m S ∧ HaltsInTime M x t ∧ UsesSpace M x t S := by
  constructor
  · rintro ⟨c, hrun, hhalt⟩
    obtain ⟨hrun', hspace⟩ :=
      runInSpace_run_of_some M S (configCount k m S) (M.init x) hrun
    refine ⟨configCount k m S, le_rfl, ?_, hspace⟩
    show M.halted (M.run (configCount k m S) (M.init x))
    rw [hrun']
    exact hhalt
  · rintro ⟨t, ht, hhalt, hspace⟩
    have hrun : M.runInSpace S t (M.init x) = some (M.run t (M.init x)) :=
      TM.runInSpace_eq_run M S t (M.init x) (fun i hi => hspace i hi)
    exact ⟨M.run t (M.init x), runInSpace_some_mono M hrun hhalt ht, hhalt⟩

/-- **时间 ⇒ 空间**：够大的空间预算下，步钟响就是空间钟停机。 -/
theorem haltsInSpace_of_haltsInTime {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {t S : ℕ} (ht : t ≤ configCount k m S) (hh : HaltsInTime M x t) (hS : UsesSpace M x t S) :
    HaltsInSpace M x S :=
  (haltsInSpace_iff_steps M x S).2 ⟨t, ht, hh, hS⟩

/-- 空间预算单调（`S ≤ S'`）。 -/
theorem haltsInSpace_mono {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) {S S' : ℕ}
    (hSS : S ≤ S') (h : HaltsInSpace M x S) : HaltsInSpace M x S' := by
  obtain ⟨t, ht, hhalt, hspace⟩ := (haltsInSpace_iff_steps M x S).1 h
  exact (haltsInSpace_iff_steps M x S').2
    ⟨t, le_trans ht (configCount_mono hSS), hhalt, fun i hi => le_trans (hspace i hi) hSS⟩

/-! ## §3 一步的空间账 -/

/-- **单步空间账（通用）**：一步之后带子格数最多涨 1。

三个分支：`stay` 不变；`right` 吃到右端空白时新开一格；`left` 吃到左端空白时新开一格。
（停机格局是固定点。） -/
theorem step_space_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).space ≤ c.space + 1 := by
  by_cases hh : M.halted c
  · rw [TM.step_of_halted M hh]
    exact Nat.le_succ _
  · rw [TM.step, if_neg hh]
    obtain ⟨s, a, d⟩ := M.δ c.state c.head
    cases d with
    | stay => simp [TM.move, Cfg.space]
    | right =>
      match hr : c.right with
      | [] => simp [TM.move, Cfg.space, hr]
      | y :: r' => simp [TM.move, Cfg.space, hr]; omega
    | left =>
      match hl : c.left with
      | [] => simp [TM.move, Cfg.space, hl]; omega
      | x :: l' => simp [TM.move, Cfg.space, hl]; omega

/-! ## §2 表驱动单步 -/

/-- 方向码的解码是 `dirCode` 的逆（解码函数复用 `SpaceDataCodec.decDir`）。 -/
theorem decDir_dirCode (d : Dir) : decDir (dirCode d) = d := by
  cases d <;> rfl

/-- 值层面的配置编码：把 `Fin` 索引抹成 `ℕ`。 -/
def castCfg {k m : ℕ} (c : Cfg (Fin k) (Fin m)) : Cfg ℕ ℕ :=
  ⟨c.state.val, c.left.map Fin.val, c.head.val, c.right.map Fin.val⟩

/-- 值层面的四元组（`decCfgOf` 的返回形状）。 -/
def vtuple (c : Cfg ℕ ℕ) : ℕ × List ℕ × ℕ × List ℕ :=
  (c.state, c.left, c.head, c.right)

/-- 抹索引不改格数。 -/
theorem space_castCfg {k m : ℕ} (c : Cfg (Fin k) (Fin m)) : (castCfg c).space = c.space := by
  simp [castCfg, Cfg.space]

/-- `halted` 判定在值层面等价于按 `val` 比较 `accept` / `reject`。 -/
theorem halted_iff_val {k m : ℕ} (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    M.halted c ↔ (c.state.val = M.accept.val ∨ c.state.val = M.reject.val) := by
  constructor
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)

/-- **表驱动机器**：把带子上读回的表变成一台真机器（`Q = Γ = ℕ`，值层面）。

`δ q g` 查第 `q·m + g` 项（行主序），得到 `(q', g', dirCode)`；查不到就不动。
停机判定就是「状态号等于 `accept` 或 `reject` 号」，与 `halted_iff_val` 逐字对应。 -/
def tableTM (m : ℕ) (start accept reject blank : ℕ) (inp : Bool → ℕ)
    (tbl : List (ℕ × ℕ × ℕ)) : TM ℕ ℕ where
  start := start
  accept := accept
  reject := reject
  blank := blank
  inp := inp
  δ := fun q g =>
    match tbl[q * m + g]? with
    | some e => (e.1, e.2.1, decDir e.2.2)
    | none => (q, g, Dir.stay)

/-- 一台 `SpaceDecider` 的**真机器版本**：表取自 `tableList`（带子上读回的同一张表）。 -/
def tableTMOf {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) : TM ℕ ℕ :=
  tableTM m M.start.val M.accept.val M.reject.val M.blank.val
    (fun b => (M.inp b).val) (tableList ⟨k, m, M, d⟩)

/-- 值层面的移动 = 原机器移动的抹索引（`TM.move` 只用到 `blank`）。 -/
theorem castCfg_move {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (s : Fin k)
    (l : List (Fin m)) (w : Fin m) (r : List (Fin m)) (dir : Dir) :
    (TM.move (M := tableTMOf M d) s.val (l.map Fin.val) w.val (r.map Fin.val) dir)
      = castCfg (TM.move M s l w r dir) := by
  cases dir with
  | stay => simp [TM.move, castCfg]
  | right =>
    match r with
    | [] => simp [TM.move, castCfg, tableTMOf, tableTM]
    | y :: r' => simp [TM.move, castCfg]
  | left =>
    match l with
    | [] => simp [TM.move, castCfg, tableTMOf, tableTM]
    | x :: l' => simp [TM.move, castCfg]

/-- `tableTMOf` 的转移函数就是表里那一项（值层面）。 -/
theorem tableTMOf_delta {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (c : Cfg (Fin k) (Fin m)) :
    (tableTMOf M d).δ c.state.val c.head.val
      = ((M.δ c.state c.head).1.val, (M.δ c.state c.head).2.1.val,
          (M.δ c.state c.head).2.2) := by
  have hidx : c.state.val * m + c.head.val < k * m := CodeBits.idx_lt c.state.isLt c.head.isLt
  have htab := tableList_getElem (⟨k, m, M, d⟩ : SpaceDecider) c.state c.head hidx
  simp only [tableTMOf, tableTM, htab, decDir_dirCode]

/-- **单步模拟**：`tableTM`（读表机）走一步，就是原机器走一步的抹索引。 -/
theorem tableTM_step {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (c : Cfg (Fin k) (Fin m))
    (hc : ¬ M.halted c) :
    (tableTMOf M d).step (castCfg c) = castCfg (M.step c) := by
  have hch : ¬ (tableTMOf M d).halted (castCfg c) := by
    intro h
    apply hc
    rw [halted_iff_val]
    simpa [TM.halted, castCfg, tableTMOf, tableTM] using h
  have hδ : (tableTMOf M d).δ (castCfg c).state (castCfg c).head
      = ((M.δ c.state c.head).1.val, (M.δ c.state c.head).2.1.val,
          (M.δ c.state c.head).2.2) := by
    simpa [castCfg] using tableTMOf_delta M d c
  calc (tableTMOf M d).step (castCfg c)
      = (tableTMOf M d).move ((M.δ c.state c.head).1.val) (castCfg c).left
          ((M.δ c.state c.head).2.1.val) (castCfg c).right ((M.δ c.state c.head).2.2) := by
        rw [TM.step, if_neg hch, hδ]
    _ = castCfg (TM.move M (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1
          c.right (M.δ c.state c.head).2.2) := by
        simpa [castCfg] using
          castCfg_move M d (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1
            c.right (M.δ c.state c.head).2.2
    _ = castCfg (M.step c) := by
        rw [TM.step, if_neg hc]

/-- 初始格局一致（输入符号按 `M.inp b` 的值编码）。 -/
theorem tableTM_init {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (x : List Bool) :
    (tableTMOf M d).init x = castCfg (M.init x) := by
  cases x with
  | nil => simp [TM.init, castCfg, tableTMOf, tableTM]
  | cons b bs => simp [TM.init, castCfg, tableTMOf, tableTM]

/-- **带子编码 ↔ 单步转移**：解 `encCfgOf (M.step c)` 正好解出读表机走一步的值。

即：解释器在编码上跑的这一步（`tableTM` 的一步）与编码所代表的机器的一步逐值相等。 -/
theorem step_sim {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (c : Cfg (Fin k) (Fin m))
    (hc : ¬ M.halted c) :
    Lookup.CfgCodec.decCfgOf ((M.step c).space) (Lookup.CfgCodec.encCfgOf (M.step c))
      = some (vtuple ((tableTMOf M d).step (castCfg c))) := by
  have hsp : (M.step c).space = (M.step c).left.length + (M.step c).right.length + 1 := by
    simp [Cfg.space]; omega
  rw [hsp, Lookup.CfgCodec.decCfgOf_encCfgOf, tableTM_step M d c hc]
  simp [vtuple, castCfg]

/-- **解释器一步的空间账**：读表机跑一步，带子格数增长 `≤ 1`。 -/
theorem tableTM_step_space {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (c : Cfg (Fin k) (Fin m)) :
    ((tableTMOf M d).step (castCfg c)).space ≤ c.space + 1 := by
  calc ((tableTMOf M d).step (castCfg c)).space
      ≤ (castCfg c).space + 1 := step_space_le _ _
    _ = c.space + 1 := by rw [space_castCfg]

/-! ## §4 多步模拟（把 §2 从一步抬到 `run` 层） -/

/-- 停机判定在两边一致：读表机停在 `castCfg c` 当且仅当 `M` 停在 `c`。 -/
theorem tableTM_halted_iff {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (c : Cfg (Fin k) (Fin m)) :
    (tableTMOf M d).halted (castCfg c) ↔ M.halted c := by
  have h1 : (tableTMOf M d).halted (castCfg c) ↔
      (c.state.val = M.accept.val ∨ c.state.val = M.reject.val) := by
    simp [TM.halted, castCfg, tableTMOf, tableTM]
  rw [h1, halted_iff_val M c]

/-- **多步模拟（主定理）**：读表机跑 `t` 步 = 原机器跑 `t` 步的抹索引。

停机后两边都是固定点（`TM.step_of_halted`），所以归纳不需要额外前提。 -/
theorem tableTM_run {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) :
    ∀ (t : ℕ) (c : Cfg (Fin k) (Fin m)),
      (tableTMOf M d).run t (castCfg c) = castCfg (M.run t c) := by
  intro t
  induction t with
  | zero => intro c; rfl
  | succ t ih =>
    intro c
    have hrun : M.run (t + 1) c = M.run t (M.step c) := rfl
    by_cases h : M.halted c
    · have hth : (tableTMOf M d).halted (castCfg c) := (tableTM_halted_iff M d c).2 h
      have hstep : (tableTMOf M d).step (castCfg c) = castCfg c := TM.step_of_halted _ hth
      show (tableTMOf M d).run t ((tableTMOf M d).step (castCfg c))
        = castCfg (M.run (t + 1) c)
      rw [hstep, ih c, TM.run_of_halted M h t, TM.run_of_halted M h (t + 1)]
    · have hstep : (tableTMOf M d).step (castCfg c) = castCfg (M.step c) :=
        tableTM_step M d c h
      show (tableTMOf M d).run t ((tableTMOf M d).step (castCfg c))
        = castCfg (M.run (t + 1) c)
      rw [hstep, ih (M.step c), hrun]

/-- 从初始格局出发的多步模拟（接 `tableTM_init`）。 -/
theorem tableTM_run_init {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (x : List Bool)
    (t : ℕ) :
    (tableTMOf M d).run t ((tableTMOf M d).init x) = castCfg (M.run t (M.init x)) := by
  rw [tableTM_init M d x]
  exact tableTM_run M d t (M.init x)

/-- **空间逐点相等**：读表机第 `t` 步的带子格数 = 原机器第 `t` 步的带子格数。

比「每步 `+1`」强：读表本身不占带子（表由 `tableTM` 的 `δ` 在值层面查），
所以模拟的空间账是**精确相等**，不是上界。 -/
theorem tableTM_run_space_eq {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (t : ℕ)
    (c : Cfg (Fin k) (Fin m)) :
    ((tableTMOf M d).run t (castCfg c)).space = (M.run t c).space := by
  rw [tableTM_run M d t c, space_castCfg]

/-- 从 `init` 出发：跑 `t` 步的带子格数 = 原机器跑 `t` 步的带子格数。 -/
theorem tableTM_run_space_eq_init {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (x : List Bool) (t : ℕ) :
    ((tableTMOf M d).run t ((tableTMOf M d).init x)).space = (M.run t (M.init x)).space := by
  rw [tableTM_run_init M d x t, space_castCfg]

/-- 停机时刻一致（`HaltsInTime` 的 `Fin`-free 形态，用在 `tableTMOf` 上）。 -/
theorem tableTM_halts_iff {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (x : List Bool)
    (t : ℕ) :
    (tableTMOf M d).halted ((tableTMOf M d).run t ((tableTMOf M d).init x))
      ↔ M.halted (M.run t (M.init x)) := by
  rw [tableTM_run_init M d x t, tableTM_halted_iff]

/-- **空间不爆**：原机器 `t` 步时装进 `S`，读表机也装进 `S`（而且是相等）。 -/
theorem tableTM_run_space_le {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (x : List Bool) (t : ℕ) {S : ℕ} (h : (M.run t (M.init x)).space ≤ S) :
    ((tableTMOf M d).run t ((tableTMOf M d).init x)).space ≤ S := by
  rw [tableTM_run_space_eq_init]
  exact h

/-- **严格口径向解释器迁移**：`M` 在空间 `S` 内真停机 ⇒ 读表机在**同样的步数上界**
（`configCount k m S`）内真停机，且全程格数 `≤ S`。

这就是「严格 `DSPACE` 见证机被解释后仍然严格」的第一步：步数界照搬 `haltsInSpace_iff_steps`，
两条账全部由多步模拟免费给出（轨迹相等、空间相等）。 -/
theorem tableTM_haltsInSpace_transfer {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (x : List Bool) {S : ℕ} (h : HaltsInSpace M x S) :
    ∃ t ≤ configCount k m S,
      (tableTMOf M d).halted ((tableTMOf M d).run t ((tableTMOf M d).init x)) ∧
      ∀ i ≤ t, ((tableTMOf M d).run i ((tableTMOf M d).init x)).space ≤ S := by
  obtain ⟨t, ht, hhalt, hspace⟩ := (haltsInSpace_iff_steps M x S).1 h
  refine ⟨t, ht, (tableTM_halts_iff M d x t).2 hhalt, ?_⟩
  intro i hi
  rw [tableTM_run_space_eq_init]
  exact hspace i hi

/-- **模拟总账**：轨迹、空间、停机三件事一并成立。

这是「解释器在编码上跑 = 被解释机器跑」的多步形态，也是 `SliceGapStrictFor`
那头要吃的第一条账（多步模拟 + 空间不爆）。 -/
theorem tableTM_simulates {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (x : List Bool)
    (t : ℕ) :
    (tableTMOf M d).run t ((tableTMOf M d).init x) = castCfg (M.run t (M.init x)) ∧
      ((tableTMOf M d).run t ((tableTMOf M d).init x)).space = (M.run t (M.init x)).space ∧
      ((tableTMOf M d).halted ((tableTMOf M d).run t ((tableTMOf M d).init x))
        ↔ M.halted (M.run t (M.init x))) :=
  ⟨tableTM_run_init M d x t, tableTM_run_space_eq_init M d x t, tableTM_halts_iff M d x t⟩

end PvsNP
