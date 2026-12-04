import PvsNP.NondetTMFresh
import PvsNP.RouteWilliams3

/-!
# W4 — NTIME 对时间界的单调性：把 `RouteWilliams3.NTMonotone` 从假设变成定理

`PvsNP/RouteWilliams3.lean` 里 `NTMonotone` 是显式假设，理由是「本仓库没有 NTM
形式化」。`PvsNP/NondetTMReal.lean` 现在有真的 `NondetTM` / `stepN` / `reach` /
`AcceptsWithin`，所以这条假设在本文件里被**证掉**（具体模型版）。

## 三件事

1. **慢化机 `slowDown M extra`**：先忠实模拟 `M`；一旦 `M` 的某一步**进入**
   接受态/拒绝态，就改成进入 `inr (true, extra)` / `inr (false, extra)`，之后
   空转 `extra` 步，最后停在 `inr (b, 0)`（`true`=接受、`false`=拒绝）。
   于是 `M` 在 `k` 步接受 ⟺ `slowDown M extra` 在 **`k + extra`** 步接受
   （不是 `k + extra + 1`：转入空转态的那一步和 `M` 进入接受态的那一步是**同一步**）。

2. **`slowDown_accepts_iff`**：`AcceptsWithin (slowDown M extra) x (n + extra) ↔
   AcceptsWithin M x n`。**有条件**：`M` 的接受/拒绝态**没有出边**
   （`δ accept = ∅`、`δ reject = ∅`），且 `start` 不是停机态。
   这不是技术性修补：若 `M` 能从接受态再走出去，「慢化」就不再保持语义
   （见 `sealState` 的注释）。标准的图灵机形式化都取「停机态无出边」，
   所以这是标准口径，不是真的限制。

3. **`NTMonotone` 的具体模型版** `NTMonotone_concrete : NTMonotone NTIME`，
   其中 `NTIME` 是 `DecidesWithin` 定义的机器模型类。这里有一个**必须说清的
   语义选择**（见 `DecidesWithin` 的注释）：类定义的第二支是「任何步数上的
   接受都蕴含 `x ∈ L`」（不会更晚才接受）。**正是这一支让单调性成立**；
   如果只写「`AcceptsWithin` 在 `f |x|` 处 ⟺ `x ∈ L`」，单调性是**假的**
   （机器可以恰好在 `f |x| + 1` 步才接受）。所以 `RouteWilliams3.NTMonotone`
   这条假设的真正内容，一半在类定义里，一半在机器模型里，本文件把两半都写死。

附加（本轮顺带证掉、比单调性本身更强）：常数间隙 `g = f + c` 的补零机
`slowDown M c` 把界从 `f` **恰好**平移到 `g`，且**双向**成立
（`NTMonotoneForBoundedGap`）。无界间隙 `g - f` 时，「固定状态集的一台机器
同时对齐所有输入长度」这件事本轮**不证**，写成具名 `Prop` `SlowDownToAnyBound`
（缺什么见其注释：`slowDown` 的计数器在状态集里，只能加常数）。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件，不改 `NondetTMReal.lean`。
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

open NondetTM

/-! ## §1 慢化机：状态、登记、转移 -/

/-- 慢化机的状态集：`inl q` = 正在模拟 `M`；`inr (b, m)` = 空转 `m` 步后停在答案 `b`
（`b = true` 表示接受，`b = false` 表示拒绝）。计数器 `m` 放在**状态**里，
所以 `extra` 必须是与输入无关的常数——这正是无界间隙要另说的原因。 -/
abbrev SlowQ (Q : Type) := Q ⊕ (Bool × ℕ)

/-- 「进入答案态」的登记：`M` 的接受态 → `inr (true, extra)`，
拒绝态 → `inr (false, extra)`，其它 → `inl q`。

    注意这里的关键点：`slowDown` 把 `M` **进入**接受态的转移直接改写成进入
    空转态，而不是「先进入 `M.accept` 再转」——后者要多花一步，
    慢化量就变成 `extra + 1`。代价是要求 `δ accept = ∅`（进入即停）。 -/
def sealState {Q Γ : Type} [DecidableEq Q] (M : NondetTM Q Γ) (extra : ℕ) (q : Q) : SlowQ Q :=
  if q = M.accept then Sum.inr (true, extra)
  else if q = M.reject then Sum.inr (false, extra)
  else Sum.inl q

/-- **慢化机**。`extra` 是额外的空转步数。 -/
def slowDown {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (extra : ℕ) : NondetTM (SlowQ Q) Γ where
  start := Sum.inl M.start
  accept := Sum.inr (true, 0)
  reject := Sum.inr (false, 0)
  blank := M.blank
  inp := M.inp
  δ := fun q a =>
    match q with
    | Sum.inl q => (M.δ q a).image (fun t => (t.1, t.2.1, sealState M extra t.2.2))
    | Sum.inr (b, 0) => ∅
    | Sum.inr (b, k + 1) => {(a, Dir.stay, Sum.inr (b, k))}

@[simp] theorem slowDown_start {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (extra : ℕ) : (slowDown M extra).start = Sum.inl M.start := rfl

@[simp] theorem slowDown_accept {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (extra : ℕ) : (slowDown M extra).accept = Sum.inr (true, 0) := rfl

@[simp] theorem slowDown_reject {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (extra : ℕ) : (slowDown M extra).reject = Sum.inr (false, 0) := rfl

@[simp] theorem slowDown_blank {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (extra : ℕ) : (slowDown M extra).blank = M.blank := rfl

@[simp] theorem slowDown_inp {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (extra : ℕ) : (slowDown M extra).inp = M.inp := rfl

/-- 不在停机态时，登记就是左嵌入。 -/
theorem sealState_of_ne {Q Γ : Type} [DecidableEq Q] {M : NondetTM Q Γ} {extra : ℕ} {q : Q}
    (h1 : q ≠ M.accept) (h2 : q ≠ M.reject) : sealState M extra q = Sum.inl q := by
  simp [sealState, h1, h2]

@[simp] theorem sealState_accept {Q Γ : Type} [DecidableEq Q] (M : NondetTM Q Γ) (extra : ℕ) :
    sealState M extra M.accept = Sum.inr (true, extra) := by
  simp [sealState]

@[simp] theorem sealState_reject {Q Γ : Type} [DecidableEq Q] (M : NondetTM Q Γ) (extra : ℕ)
    (h : M.reject ≠ M.accept) : sealState M extra M.reject = Sum.inr (false, extra) := by
  simp [sealState, h]

/-! ## §2 `moveN` / `fire` 的带不变量

`moveN` 只依赖带和方向；状态类型换了、空白符约定一致，带部分就逐字相同。
这是整个模拟引理的算术核心。 -/

/-- `moveN` 的带部分只依赖带，不依赖状态类型（空白符对齐即可）。 -/
theorem moveN_tape {Q Γ Q' : Type} (M : NondetTM Q Γ) (M' : NondetTM Q' Γ)
    (hb : M'.blank = M.blank) (s : Q) (s' : Q') (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (M'.moveN s' l a r d).left = (M.moveN s l a r d).left ∧
    (M'.moveN s' l a r d).head = (M.moveN s l a r d).head ∧
    (M'.moveN s' l a r d).right = (M.moveN s l a r d).right := by
  cases d <;> cases l <;> cases r <;> simp [NondetTM.moveN, hb]

/-- `moveN` 不改状态。 -/
theorem moveN_state {Q Γ : Type} (M : NondetTM Q Γ) (s : Q) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) : (M.moveN s l a r d).state = s := by
  cases d <;> cases l <;> cases r <;> rfl

/-- `fire` 的状态就是转移三元组的第三分量。 -/
theorem fire_state {Q Γ : Type} (M : NondetTM Q Γ) (c : Cfg Q Γ) (t : Γ × Dir × Q) :
    (M.fire c t).state = t.2.2 := by
  obtain ⟨a, d, q⟩ := t
  obtain ⟨s, l, h, r⟩ := c
  exact moveN_state M q l a r d

/-- `fire` 的带部分：两台机器带相同、写的符号和方向相同 ⇒ 结果带相同。 -/
theorem fire_tape {Q Γ Q' : Type} (M : NondetTM Q Γ) (M' : NondetTM Q' Γ)
    (hb : M'.blank = M.blank) (c : Cfg Q Γ) (c' : Cfg Q' Γ)
    (t : Γ × Dir × Q) (t' : Γ × Dir × Q')
    (hl : c'.left = c.left) (hh : c'.head = c.head) (hr : c'.right = c.right)
    (hw : t'.1 = t.1) (hd : t'.2.1 = t.2.1) :
    (M'.fire c' t').left = (M.fire c t).left ∧
    (M'.fire c' t').head = (M.fire c t).head ∧
    (M'.fire c' t').right = (M.fire c t).right := by
  obtain ⟨s, l, a, r⟩ := c
  obtain ⟨s', l', a', r'⟩ := c'
  obtain ⟨w, d, q⟩ := t
  obtain ⟨w', d', q'⟩ := t'
  simp only at hl hh hw hd hr
  simp only [NondetTM.fire, hl, hr, hw, hd]
  exact moveN_tape M M' hb q q' l w r d

/-! ## §3 忠实模拟：`M` 走 `k` 步，`slowDown` 也走 `k` 步（带相同、状态登记） -/

/-- **模拟引理**。若 `c` 是 `M` 从 `init x` 走 `k` 步的格局，则 `slowDown M extra`
也能走 `k` 步，落到「带逐字相同、状态是 `sealState c.state`」的格局。

    假设 `δ accept = ∅`、`δ reject = ∅`：`M` 到达停机态后不能再走，
所以模拟永远不会在「已经跳进空转态」之后还要跟一步 `M` 的转移。 -/
theorem reach_lift {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : NondetTM Q Γ)
    (extra : ℕ) (x : List Bool) (hstart : M.start ≠ M.accept) (hstartR : M.start ≠ M.reject)
    (hacc : ∀ a, M.δ M.accept a = ∅) (hrej : ∀ a, M.δ M.reject a = ∅) :
    ∀ (k : ℕ) {c : Cfg Q Γ}, c ∈ M.reach k (M.init x) →
      ∃ c' ∈ (slowDown M extra).reach k ((slowDown M extra).init x),
        c'.state = sealState M extra c.state ∧ c'.left = c.left ∧
        c'.head = c.head ∧ c'.right = c.right := by
  intro k
  induction k with
  | zero =>
    intro c hc
    have hceq : c = M.init x := by simpa [NondetTM.reach] using hc
    subst hceq
    refine ⟨(slowDown M extra).init x, NondetTM.mem_reach_zero _ _, ?_, ?_, ?_, ?_⟩
    · cases x <;> simp [NondetTM.init, slowDown, sealState, hstart, hstartR]
    · cases x <;> simp [NondetTM.init, slowDown]
    · cases x <;> simp [NondetTM.init, slowDown]
    · cases x <;> simp [NondetTM.init, slowDown]
  | succ k ih =>
    intro c hc
    obtain ⟨c₁, hc₁, hstep⟩ := by
      simpa only [NondetTM.reach, Finset.mem_biUnion] using hc
    obtain ⟨c₁', hc₁', hst, hl, hh, hr⟩ := ih hc₁
    obtain ⟨t, ht, hfire⟩ := by
      simpa only [NondetTM.stepN, Finset.mem_image] using hstep
    -- `c₁` 不在停机态，否则 `δ` 为空，`ht` 不可能
    have hneA : c₁.state ≠ M.accept := by
      intro h
      have hmem : t ∈ M.δ M.accept c₁.head := by rw [← h]; exact ht
      rw [hacc c₁.head] at hmem
      exact absurd hmem (by simp)
    have hneR : c₁.state ≠ M.reject := by
      intro h
      have hmem : t ∈ M.δ M.reject c₁.head := by rw [← h]; exact ht
      rw [hrej c₁.head] at hmem
      exact absurd hmem (by simp)
    have hseal : sealState M extra c₁.state = Sum.inl c₁.state := sealState_of_ne hneA hneR
    have hmem : (t.1, t.2.1, sealState M extra t.2.2) ∈
        (slowDown M extra).δ c₁'.state c₁'.head := by
      rw [hst, hseal, hh]
      simp only [slowDown, Finset.mem_image]
      exact ⟨t, ht, rfl⟩
    refine ⟨(slowDown M extra).fire c₁' (t.1, t.2.1, sealState M extra t.2.2),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact NondetTM.mem_reach_succ _ hc₁' (NondetTM.mem_stepN _ (t.1, t.2.1, sealState M extra t.2.2) hmem rfl)
    · show ((slowDown M extra).fire c₁' (t.1, t.2.1, sealState M extra t.2.2)).state =
        sealState M extra c.state
      rw [fire_state]
      have hcs : c.state = t.2.2 := by rw [← hfire]; exact fire_state M c₁ t
      rw [hcs]
    · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ c₁' t
        (t.1, t.2.1, sealState M extra t.2.2) hl hh hr rfl rfl
      exact hft.1.trans (by rw [hfire])
    · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ c₁' t
        (t.1, t.2.1, sealState M extra t.2.2) hl hh hr rfl rfl
      exact hft.2.1.trans (by rw [hfire])
    · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ c₁' t
        (t.1, t.2.1, sealState M extra t.2.2) hl hh hr rfl rfl
      exact hft.2.2.trans (by rw [hfire])

/-! ## §4 空转引理：从 `inr (b, m)` 空转 `m` 步到 `inr (b, 0)` -/

/-- 空转 `m` 步，带完全不动，状态从 `inr (b, m)` 到 `inr (b, 0)`。 -/
theorem spin_reach {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : NondetTM Q Γ) (extra : ℕ)
    (b : Bool) (l : List Γ) (a : Γ) (r : List Γ) :
    ∀ m : ℕ,
      (⟨Sum.inr (b, 0), l, a, r⟩ : Cfg (SlowQ Q) Γ) ∈
        (slowDown M extra).reach m ⟨Sum.inr (b, m), l, a, r⟩
  | 0 => NondetTM.mem_reach_zero _ _
  | m + 1 => by
    have hstep : (⟨Sum.inr (b, m), l, a, r⟩ : Cfg (SlowQ Q) Γ) ∈
        (slowDown M extra).stepN ⟨Sum.inr (b, m + 1), l, a, r⟩ := by
      refine NondetTM.mem_stepN _ (c := ⟨Sum.inr (b, m + 1), l, a, r⟩)
        (t := (a, Dir.stay, Sum.inr (b, m))) ?_ ?_
      · simp only [slowDown, Finset.mem_singleton]
      · simp [NondetTM.fire, NondetTM.moveN]
    exact NondetTM.mem_step_reach _ hstep (spin_reach M extra b l a r m)

/-! ## §5 反向不变量：`slowDown` 的任何路径都对应 `M` 的路径或一段空转 -/

/-- **反向不变量**（逆模拟）。`slowDown M extra` 从初始格局走 `j` 步的任何格局，
要么是「`M` 走 `j` 步的忠实镜像」（状态 `inl`，带逐字相同），
要么在某个**精确的**时刻 `k` 由 `M` 进入停机态那一步跳进了空转，之后空转到 `inr (b, m)`，
且 `k + (extra - m) = j`。

这个精确的时刻关系是整个文件的核心算术：转入空转与 `M` 进入答案态是**同一步**。 -/
theorem reach_invariant {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : NondetTM Q Γ)
    (extra : ℕ) (x : List Bool) :
    ∀ (j : ℕ) {c' : Cfg (SlowQ Q) Γ},
      c' ∈ (slowDown M extra).reach j ((slowDown M extra).init x) →
      (∃ c ∈ M.reach j (M.init x), c'.state = Sum.inl c.state ∧
          c'.left = c.left ∧ c'.head = c.head ∧ c'.right = c.right) ∨
      (∃ (k : ℕ) (b : Bool) (m : ℕ), k + (extra - m) = j ∧ m ≤ extra ∧
          c'.state = Sum.inr (b, m) ∧
          ∃ c ∈ M.reach k (M.init x), c.state = (if b then M.accept else M.reject) ∧
            c'.left = c.left ∧ c'.head = c.head ∧ c'.right = c.right) := by
  intro j
  induction j with
  | zero =>
    intro c' hc'
    left
    have hc'' : c' = (slowDown M extra).init x := by simpa [NondetTM.reach] using hc'
    subst hc''
    refine ⟨M.init x, NondetTM.mem_reach_zero _ _, ?_, ?_, ?_, ?_⟩
    · cases x <;> simp [NondetTM.init, slowDown]
    · cases x <;> simp [NondetTM.init, slowDown]
    · cases x <;> simp [NondetTM.init, slowDown]
    · cases x <;> simp [NondetTM.init, slowDown]
  | succ j ih =>
    intro c' hc'
    obtain ⟨e', he', hstep⟩ := by
      simpa only [NondetTM.reach, Finset.mem_biUnion] using hc'
    obtain ⟨t', ht', hfire'⟩ := by
      simpa only [NondetTM.stepN, Finset.mem_image] using hstep
    rcases ih he' with ⟨c₁, hc₁, hest, hel, heh, her⟩
      | ⟨k, b, m, hkm, hmle, hest, c₁, hc₁, hcst, hel, heh, her⟩
    · -- e' 是忠实镜像：这一步来自 `M.δ` 的像
      have ht'2 : t' ∈ (slowDown M extra).δ (Sum.inl c₁.state) c₁.head := by
        rw [← hest, ← heh]
        exact ht'
      simp only [slowDown, Finset.mem_image] at ht'2
      obtain ⟨t, ht, ht'eq⟩ := ht'2
      have h1 : t.1 = t'.1 := by simpa using congrArg Prod.fst ht'eq
      have h2 : t.2.1 = t'.2.1 := by
        simpa using congrArg (fun p : Γ × Dir × SlowQ Q => p.2.1) ht'eq
      have h3 : sealState M extra t.2.2 = t'.2.2 := by
        simpa using congrArg (fun p : Γ × Dir × SlowQ Q => p.2.2) ht'eq
      by_cases hqacc : t.2.2 = M.accept
      · -- 进入接受态：这一步直接跳进 `inr (true, extra)`
        right
        refine ⟨j + 1, true, extra, by simp, le_rfl, ?_, M.fire c₁ t, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hfire', fire_state, ← h3, hqacc]
          simp [sealState]
        · exact NondetTM.mem_reach_succ _ hc₁ (NondetTM.mem_stepN _ t ht rfl)
        · show (M.fire c₁ t).state = (if true then M.accept else M.reject)
          rw [fire_state]
          exact hqacc
        · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ e' t
            t' hel heh her h1.symm h2.symm
          exact (show c'.left = (M.fire c₁ t).left from by rw [← hfire']; exact hft.1)
        · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ e' t
            t' hel heh her h1.symm h2.symm
          exact (show c'.head = (M.fire c₁ t).head from by rw [← hfire']; exact hft.2.1)
        · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ e' t
            t' hel heh her h1.symm h2.symm
          exact (show c'.right = (M.fire c₁ t).right from by rw [← hfire']; exact hft.2.2)
      · by_cases hqrej : t.2.2 = M.reject
        · -- 进入拒绝态
          right
          have hra : M.reject ≠ M.accept := fun h => hqacc (hqrej.trans h)
          refine ⟨j + 1, false, extra, by simp, le_rfl, ?_, M.fire c₁ t, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hfire', fire_state, ← h3, hqrej]
            simp [sealState, hra]
          · exact NondetTM.mem_reach_succ _ hc₁ (NondetTM.mem_stepN _ t ht rfl)
          · show (M.fire c₁ t).state = (if false then M.accept else M.reject)
            rw [fire_state]
            exact hqrej
          · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ e' t
              t' hel heh her h1.symm h2.symm
            exact (show c'.left = (M.fire c₁ t).left from by rw [← hfire']; exact hft.1)
          · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ e' t
              t' hel heh her h1.symm h2.symm
            exact (show c'.head = (M.fire c₁ t).head from by rw [← hfire']; exact hft.2.1)
          · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ e' t
              t' hel heh her h1.symm h2.symm
            exact (show c'.right = (M.fire c₁ t).right from by rw [← hfire']; exact hft.2.2)
        · -- 非停机：忠实跟一步
          left
          have hseal : sealState M extra t.2.2 = Sum.inl t.2.2 := sealState_of_ne hqacc hqrej
          have hstate' : c'.state = Sum.inl (M.fire c₁ t).state := by
            rw [← hfire', fire_state, ← h3, hseal, fire_state]
          refine ⟨M.fire c₁ t, ?_, hstate', ?_, ?_, ?_⟩
          · exact NondetTM.mem_reach_succ _ hc₁ (NondetTM.mem_stepN _ t ht rfl)
          · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ e' t
              t' hel heh her h1.symm h2.symm
            exact (show c'.left = (M.fire c₁ t).left from by rw [← hfire']; exact hft.1)
          · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ e' t
              t' hel heh her h1.symm h2.symm
            exact (show c'.head = (M.fire c₁ t).head from by rw [← hfire']; exact hft.2.1)
          · have hft := fire_tape (M := M) (M' := slowDown M extra) (hb := rfl) c₁ e' t
              t' hel heh her h1.symm h2.symm
            exact (show c'.right = (M.fire c₁ t).right from by rw [← hfire']; exact hft.2.2)
    · -- e' 在空转：再空转一步
      have ht'2 : t' ∈ (slowDown M extra).δ (Sum.inr (b, m)) e'.head := by
        rw [← hest]
        exact ht'
      cases m with
      | zero =>
        simp only [slowDown] at ht'2
        exact absurd ht'2 (by simp)
      | succ m' =>
        simp only [slowDown, Finset.mem_singleton] at ht'2
        right
        refine ⟨k, b, m', ?_, by omega, ?_, c₁, hc₁, hcst, ?_, ?_, ?_⟩
        · omega
        · rw [← hfire', fire_state, ht'2]
        · have : c'.left = e'.left := by
            rw [← hfire', ht'2]
            simp [NondetTM.fire, NondetTM.moveN]
          exact this.trans hel
        · have : c'.head = e'.head := by
            rw [← hfire', ht'2]
            simp [NondetTM.fire, NondetTM.moveN]
          exact this.trans heh
        · have : c'.right = e'.right := by
            rw [← hfire', ht'2]
            simp [NondetTM.fire, NondetTM.moveN]
          exact this.trans her
/-! ## §6 反向主定理：`slowDown` 接受 ⇒ `M` 接受（界减 `extra`） -/

/-- **反向**（无条件）：`slowDown M extra` 在 `N` 步内接受 ⇒ `M` 在 `N - extra` 步内接受。 -/
theorem acceptsWithin_slowDown_back {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (extra : ℕ) (x : List Bool) {N : ℕ}
    (h : AcceptsWithin (slowDown M extra) x N) : AcceptsWithin M x (N - extra) := by
  obtain ⟨j, hj, c', hc', hst'⟩ := h
  rcases reach_invariant M extra x j hc' with ⟨c, hc, hst, _, _, _⟩
    | ⟨k, b, m, hkm, hmle, hst, c, hc, hcst, _, _, _⟩
  · -- `inl` 与接受态 `inr` 冲突
    rw [hst'] at hst
    exact absurd hst (by simp)
  · have hEq : (Sum.inr (b, m) : SlowQ Q) = Sum.inr (true, 0) := hst.symm.trans hst'
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
    obtain ⟨hb, hm⟩ := hEq
    refine ⟨k, by omega, c, hc, ?_⟩
    rw [hcst, hb]
    simp

/-! ## §7 主定理：`slowDown` 把接受界恰好平移 `extra` -/

/-- **正向**（需标准停机假设）：`M` 在 `n` 步内接受 ⇒ `slowDown M extra` 在 `n + extra` 步内接受。 -/
theorem acceptsWithin_slowDown_forward {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (extra : ℕ) (x : List Bool)
    (hstart : M.start ≠ M.accept) (hstartR : M.start ≠ M.reject)
    (hacc : ∀ a, M.δ M.accept a = ∅) (hrej : ∀ a, M.δ M.reject a = ∅)
    {n : ℕ} (h : AcceptsWithin M x n) :
    AcceptsWithin (slowDown M extra) x (n + extra) := by
  obtain ⟨k, hk, c, hc, hstc⟩ := h
  obtain ⟨c', hc', hc'st, hl, hh, hr⟩ := reach_lift M extra x hstart hstartR hacc hrej k hc
  have hstate : c'.state = Sum.inr (true, extra) := by
    rw [hc'st, hstc]
    simp [sealState]
  have hspin : (⟨Sum.inr (true, 0), c'.left, c'.head, c'.right⟩ : Cfg (SlowQ Q) Γ) ∈
      (slowDown M extra).reach extra c' := by
    obtain ⟨s, l, a, r⟩ := c'
    simp only at hstate
    rw [hstate]
    exact spin_reach M extra true l a r extra
  refine ⟨k + extra, by omega, ⟨Sum.inr (true, 0), c'.left, c'.head, c'.right⟩, ?_, rfl⟩
  exact NondetTM.mem_reach_add _ (n1 := k) (n2 := extra) hc' hspin

/-- **`slowDown_accepts_iff`**：`slowDown M extra` 在 `n + extra` 步内接受
    ⟺ `M` 在 `n` 步内接受。**前提**（标准停机假设）：
    `start` 不是停机态，且接受/拒绝态没有出边（`δ accept = ∅`、`δ reject = ∅`）。 -/
theorem slowDown_accepts_iff {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (extra : ℕ) (x : List Bool)
    (hstart : M.start ≠ M.accept) (hstartR : M.start ≠ M.reject)
    (hacc : ∀ a, M.δ M.accept a = ∅) (hrej : ∀ a, M.δ M.reject a = ∅) (n : ℕ) :
    AcceptsWithin (slowDown M extra) x (n + extra) ↔ AcceptsWithin M x n := by
  refine ⟨fun h => ?_, fun h => acceptsWithin_slowDown_forward M extra x hstart hstartR hacc hrej h⟩
  have := acceptsWithin_slowDown_back M extra x h
  rwa [Nat.add_sub_cancel] at this

/-! ## §8 具体模型的时间类：`NTMonotone` 被证掉

### 8.1 先说清语义（这一节是诚实账）

`DecidesWithin M L f` 有两支：

1. `L x → AcceptsWithin M x (f |x|)`：正确的接受是**及时**的；
2. `AcceptsWithin M x n → L x`（对**任意** `n`）：接受的**任何**路径都意味着 `x ∈ L`。

第二支不能省：它编码「机器不会更晚才接受」（停机后的正确性）。
**单调性恰恰靠的就是第二支**：只写「`AcceptsWithin` 在 `f |x|` 处 ⟺ `x ∈ L`」时，
单调性是**假**的：一个在 `f |x| + 1` 步才接受的全拒绝机器满足第一支，
却在界变大后“忘了”拒绝。所以 `RouteWilliams3.NTMonotone` 这条假设的内容，
一半是类定义选对了没有。 -/

/-- `M` 在时间界 `f` 内**判定** `L`（及时接受 + 任何步数上的接受都可靠）。 -/
def DecidesWithin {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (L : List Bool → Prop) (f : ℕ → ℕ) : Prop :=
  (∀ x : List Bool, L x → AcceptsWithin M x (f x.length)) ∧
  (∀ (x : List Bool) (n : ℕ), AcceptsWithin M x n → L x)

/-- 界变大不会把「及时」变丢（`AcceptsWithin` 对界单调）。 -/
theorem acceptsWithin_mono {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) {x : List Bool} {n m : ℕ}
    (hn : n ≤ m) (h : AcceptsWithin M x n) : AcceptsWithin M x m := by
  obtain ⟨k, hk, c, hc, hst⟩ := h
  exact ⟨k, le_trans hk hn, c, hc, hst⟩

/-- **单调性（机器层）**：界只增不减，**同一个机器就够**。 -/
theorem decidesWithin_mono {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {M : NondetTM Q Γ} {L : List Bool → Prop}
    {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n) (hM : DecidesWithin M L f) :
    DecidesWithin M L g :=
  ⟨fun x hx => acceptsWithin_mono M (hfg x.length) (hM.1 x hx), hM.2⟩

/-- 机器层、「存在一台机器」形态的单调性（`M' := M`）。 -/
theorem ntMonotone_machine {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] {M : NondetTM Q Γ}
    {L : List Bool → Prop} {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n)
    (hM : DecidesWithin M L f) :
    ∃ (Q' : Type) (_ : DecidableEq Q') (M' : NondetTM Q' Γ), DecidesWithin M' L g :=
  ⟨Q, inferInstance, M, decidesWithin_mono hfg hM⟩

/-- 具体模型的时间类 `NTIME(f)`（`BinLang = List Bool → Prop`）。 -/
def NTIME (f : ℕ → ℕ) (L : List Bool → Prop) : Prop :=
  ∃ (Q Γ : Type) (hQ : DecidableEq Q) (hΓ : DecidableEq Γ) (M : NondetTM Q Γ),
    @DecidesWithin Q Γ hQ hΓ M L f

/-- **`RouteWilliams3.NTMonotone` 的具体模型版，已证（不再是假设）**。 -/
theorem NTMonotone_concrete : RouteWilliams3.NTMonotone NTIME := by
  rintro f g hfg L ⟨Q, Γ, hQ, hΓ, M, hM⟩
  exact ⟨Q, Γ, hQ, hΓ, M, @decidesWithin_mono Q Γ hQ hΓ M L f g hfg hM⟩

/-! ### 8.2 常数间隙：慢化把界**恰好**平移（比单调性更强的两向陈述） -/

/-- **`NTMonotoneForBoundedGap`**：`g = f + c`（常数间隙）时，
具体的补零机 `slowDown M c` 把界从 `f` 平移到 `g`，**并且反向也成立**：
「`M` 在 `f` 内判定」⟺「`slowDown M c` 在 `f + c` 内判定」。 -/
theorem NTMonotoneForBoundedGap {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (c : ℕ) (L : List Bool → Prop) (f : ℕ → ℕ)
    (hstart : M.start ≠ M.accept) (hstartR : M.start ≠ M.reject)
    (hacc : ∀ a, M.δ M.accept a = ∅) (hrej : ∀ a, M.δ M.reject a = ∅) :
    DecidesWithin M L f ↔ DecidesWithin (slowDown M c) L (fun n => f n + c) := by
  constructor
  · rintro ⟨hcomp, hsound⟩
    exact ⟨fun x hx => acceptsWithin_slowDown_forward M c x hstart hstartR hacc hrej (hcomp x hx),
      fun x N hN => hsound x (N - c) (acceptsWithin_slowDown_back M c x hN)⟩
  · rintro ⟨hcomp, hsound⟩
    refine ⟨fun x hx => ?_, fun x N hN =>
      hsound x (N + c) (acceptsWithin_slowDown_forward M c x hstart hstartR hacc hrej hN)⟩
    have h1 : AcceptsWithin (slowDown M c) x (f x.length + c) := hcomp x hx
    have h2 := acceptsWithin_slowDown_back M c x h1
    simpa using h2

/-- **具名留白（本轮不证）**：把常数 `extra` 换成**输入相关**的补零。

    `slowDown` 的计数器住在**状态集**里，状态集不随输入长度变，所以只能加常数。
    无界间隙 `g - f` 需要「能跑到 `g |x|` 的计数器」，即需要 `g` 可时间构造
    （time-constructible）或带二进计数器的机器——那才是这台机器能“数到” `g |x|` 的前提。
    常数情形已由 `NTMonotoneForBoundedGap` 解决；这里只把差额写成具名 `Prop`。 -/
def SlowDownToAnyBound (f g : ℕ → ℕ) : Prop :=
  ∀ (Γ : Type) (hΓ : DecidableEq Γ) (Q : Type) (hQ : DecidableEq Q) (M : NondetTM Q Γ),
    (∀ n, f n ≤ g n) →
    ∃ (Q' : Type) (hQ' : DecidableEq Q'), ∃ M' : NondetTM Q' Γ,
      ∀ x : List Bool,
        @AcceptsWithin Q' Γ hQ' hΓ M' x (g x.length) ↔
          @AcceptsWithin Q Γ hQ hΓ M x (f x.length)

/-! ## §9 实例：一台玩具机 `toy2`（停机态无出边）—— 非空性 + `#eval` 实测 -/

/-- 玩具机状态：`q0` 模拟步、`qA` 接受、`qR` 拒绝。 -/
inductive Toy2Q where
  | q0
  | qA
  | qR
  deriving DecidableEq, Repr

/-- `q0` 对**任何**符号都有两条出边：留在 `q0`，或者立即进 `qA`（一步接受）；
    `qA` / `qR` 没有出边（标准停机假设）。 -/
def toy2Delta : Toy2Q → Bool → Finset (Bool × Dir × Toy2Q)
  | .q0, a => {(a, .stay, .qA), (a, .stay, .q0)}
  | .qA, _ => ∅
  | .qR, _ => ∅

/-- 一台满足 `slowDown_accepts_iff` 全部前提的玩具机：对任何输入都在 1 步内接受。 -/
def toy2 : NondetTM Toy2Q Bool where
  start := .q0
  accept := .qA
  reject := .qR
  blank := false
  inp := id
  δ := toy2Delta

/-- 前提账：`toy2` 真的满足三条标准假设（非空真，不是摆设）。 -/
theorem toy2_hypotheses :
    toy2.start ≠ toy2.accept ∧ toy2.start ≠ toy2.reject ∧
    (∀ a, toy2.δ toy2.accept a = ∅) ∧ (∀ a, toy2.δ toy2.reject a = ∅) :=
  ⟨by simp [toy2], by simp [toy2], fun _ => rfl, fun _ => rfl⟩

/-- `toy2` 对任意输入 1 步内接受。 -/
theorem toy2_accepts (x : List Bool) : AcceptsWithin toy2 x 1 := by
  refine ⟨1, le_rfl, ⟨Toy2Q.qA, (toy2.init x).left, (toy2.init x).head, (toy2.init x).right⟩,
    ?_, rfl⟩
  refine NondetTM.mem_reach_succ _ (NondetTM.mem_reach_zero _ _) ?_
  refine NondetTM.mem_stepN _ (t := ((toy2.init x).head, Dir.stay, Toy2Q.qA)) ?_ ?_
  · cases x <;> simp [toy2, toy2Delta, NondetTM.init]
  · cases x <;> simp [NondetTM.fire, NondetTM.moveN, toy2, NondetTM.init]

/-- **非空真**：`NTIME` 至少含一个非平凡实例（全语言，`1` 步）。
    这确认 `DecidesWithin`/`NTIME` 不是空接口。 -/
theorem NTIME_nonvacuous : NTIME (fun _ => 1) (fun _ => True) :=
  ⟨Toy2Q, Bool, inferInstance, inferInstance, toy2,
    ⟨fun x _ => toy2_accepts x, fun _ _ _ => trivial⟩⟩

/-! `#eval` 实测（`extra = 3`）：答案不变、步数恰加 3。 -/
-- info: 1
#eval (toy2.acceptsAt [] 1).card

-- info: 0
#eval ((slowDown toy2 3).acceptsAt [] 3).card

-- info: 1
#eval ((slowDown toy2 3).acceptsAt [] 4).card

/-- 定死版本（`decide`，非 native）：`toy2` 1 步后 1 条接受路径。 -/
theorem toy2_one_accept : (toy2.acceptsAt [] 1).card = 1 := by decide

/-- 定死版本：`slowDown toy2 3` 在 3 步处**没有**接受路径（不会早接受）。 -/
theorem slowDown_toy2_no_early : ((slowDown toy2 3).acceptsAt [] 3).card = 0 := by decide

/-- 定死版本：`slowDown toy2 3` 在 4 = 1 + 3 步处恰有 1 条接受路径（答案不变、步数 +3）。 -/
theorem slowDown_toy2_three : ((slowDown toy2 3).acceptsAt [] 4).card = 1 := by decide

end PvsNP
