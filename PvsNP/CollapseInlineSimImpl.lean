import PvsNP.CollapseCodeQuerySim

/-!
# L262 · `InlineSimSpec` 的对齐判定 + 可交的那几条

目标（L258 交棒的下一棒）：交出 `InlineSimSpec` 的**一个实例**，`codeQuerySim_of_inline`
自动给 `CodeQuerySim`。本文件先做**逐条对齐判定**，然后交**能交的部分**。

## 对齐判定（`InlineSimSpec` 的四条 vs 现成零件）

规格（`PvsNP.InlineSimSpec k m U d`，`U : TM (Fin k) (Fin m)`）要求 `U`：

| # | 条件 | 现成零件够不够 |
|---|---|---|
| 1 | 解码机接受 ⇒ `U` 在 `≤ \|w\|^d+d` 步内到 `accept` 且全程 `≤ \|w\|^d+d` 格 | ❌ 只差「解码 + 一步语义」的装配，但装配本身要一台**真**通用机 |
| 2 | 解码机拒绝 ⇒ `U` 在 `∀ t ≤ configCount` 内不到 `accept` | ❌ 同 1（需要真模拟的「不误接受」） |
| 3 | 非像串 ⇒ `U` 不到 `accept` | ⚠️ 这一条**不需要模拟**，只需「解码失败 ⇒ 拒绝」，是三条里最接近可交的 |

**逐件核对**（`NOTES_L258_CODEQUERYSIM.md` §4 的复用清单）：

1. **解码层** `CodeOracleRoute.codeQuery_inj`（`PvsNP/CodeOracleRoute.lean`）
   —— **确实存在**，`codeQuery s z S = codeQuery s' z' S' ⟹ s = s' ∧ z = z' ∧ S = S'`。
   这一件就是条件 1–3 的**唯一解码**依据，**可以直接复用**。
   ⚠️ 但它是 **Prop 层面**的唯一性；把它做成「有限状态机能在 `O(|w|)` 空间内完成解码」
   需要 `CodeOracleRoute` 之外的**解码机**（`PvsNP/Codec*` 一带推进中），本文件不声称有。

2. **一步语义** `InterpB*` / `UniversalStep6*`（`PvsNP/Interp*.lean` / `UniversalStep6*.lean`）
   —— 有「布局一步」的引理，但都是**无限状态骨架**（布局编码在带子上）上的；
   要把它们压到 `TM (Fin k) (Fin m)` 仍需 `UniversalFinS1..S10` 的装配，**尚未闭合**。

3. **通用机骨架** `UniversalSim.simTM`（`PvsNP/UniversalSim.lean:117`）
   —— **⚠️ 关键发现：这台机器不是 `InlineSimSpec` 的实例，连类型都对不上。**
   - `simTM v : TM SimSt (Option Bool)`，而 `SimSt`（`PvsNP/UniversalSim.lean:102`）含字段
     `buf : List Bool` ⇒ **状态集无限**，不是 `Fin k`；
   - 字母表是 `Option Bool`，不是 `Fin m`；
   - 更要紧的是**语义上完全不同**：`simTM v` 只是「把输入整条读进来，然后吐出 `v buf`」，
     它**一步模拟都不做**（`simDelta` 只读带子、最后调用外部函数 `v`）。
     它满足的是 `SimSpecAt`（`⊨ w ⟺ v w`，`v` 是**无约束**的 oracle 函数），
     而 `InlineSimSpec` 要求**真的跑**解码出来的机器 `s.M`。
     ⇒ `simTM` 给不了条件 1、2，**不能当实例用**（它没有 `s.M` 的任何信息）。

**结论（对齐判定）：把上述零件拼起来 *不* 恰好给出 `InlineSimSpec`。**
缺的正是「**有限状态 + 布局编码 + 真模拟**」这一整台机器 = `UniversalSim.UniversalSpaceSimFin`
（`PvsNP/UniversalSim.lean:81`，目前是**未证明的 `Prop`**）。条件 3（非像串 ⇒ 拒绝）
外加条件 1/2 的「预算内 = `configCount` 步」这两处边界，是**唯一**与「模拟」无关、
可能单独交付的部分 —— 本文件交掉这些**结构性结论**，并**不声称**已交出实例。

## 交付

| 定理 | 内容 |
|---|---|
| `TM.init_state` | `(M.init x).state = M.start`（`run 0 = id` 的接口）|
| `space_init_le` | `(M.init x).space ≤ x.length + 1` |
| `codeQuery_ne_nil` | `codeQuery s z S ≠ []`（像里没有空串）|
| **`inlineSimSpec_start_ne_accept`** | `InlineSimSpec ⟹ U.start ≠ U.accept`（用条件 3 + 空串非像）|
| **`inlineSimSpec_two_le_k`** | `InlineSimSpec ⟹ 2 ≤ k`（**一状态机器不可能满足规格**）|
| `acceptAllTM` / `acceptAllTM_accepts` | 条件 1 的前提**可满足**（有一个总接受的 `SpaceDecider`）|

## 红线

零 `sorry` / `admit`；公理只 `propext / Classical.choice / Quot.sound`；不改既有 `.lean`；
**没有**任何 `≤ₚ` 归约；**没有**声称 `InlineSimSpec` 无条件成立，也没有声称已交出实例。
-/

namespace PvsNP

open PvsNP.AskLoop

/-! ## §1 基本接口：初态的状态与空间 -/

/-- `init x` 的状态就是 `start`（`run 0 = id`）。 -/
theorem TM.init_state {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) :
    (M.init x).state = M.start := by
  cases x <;> rfl

/-- 初态占格 `≤ |x| + 1`（`space = left.length + 1 + right.length`，初态 `left = []`）。 -/
theorem space_init_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) :
    (M.init x).space ≤ x.length + 1 := by
  cases x with
  | nil => simp [TM.init, Cfg.space]
  | cons b bs => simp [TM.init, Cfg.space, List.length_cons] <;> omega

/-! ## §2 像的结构：`codeQuery` 永不为空 -/

/-- 查询串长度至少 2，故绝不为空串 ⇒ **空串不在像里**。 -/
theorem codeQuery_ne_nil (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    codeQuery s z S ≠ [] := by
  intro h
  have hl := codeQuery_length s z S
  rw [h] at hl
  simp at hl
  omega

/-! ## §3 规格的结构性后果（不需要真模拟） -/

/-- **`InlineSimSpec` ⟹ `U.start ≠ U.accept`。**
用条件 3（非像串 ⇒ 不到 `accept`）取 `w = []`：`[]` 不是任何 `codeQuery`，
而 `t = 0` 时 `U.run 0 (U.init [])` 的状态就是 `U.start`，必须 `≠ U.accept`。 -/
theorem inlineSimSpec_start_ne_accept {k m d : ℕ} {U : TM (Fin k) (Fin m)}
    (h : InlineSimSpec k m U d) : U.start ≠ U.accept := by
  obtain ⟨-, -, hNo⟩ := h
  have hnon : (U.run 0 (U.init [])).state ≠ U.accept :=
    hNo [] (fun s z S => (codeQuery_ne_nil s z S).symm) 0 (Nat.zero_le _)
  intro hsa
  apply hnon
  show (U.run 0 (U.init [])).state = U.accept
  rw [show U.run 0 (U.init []) = U.init [] from rfl, TM.init_state]
  exact hsa

/-- **`InlineSimSpec` ⟹ `2 ≤ k`。** 状态集里至少要有 `start` 与 `accept` 两个不同元素，
所以 `Fin k` 至少 2 元 —— **一状态的「通用机」不可能满足规格**。
（这条是给造机的人的一个硬下界：`k ≥ 2`。） -/
theorem inlineSimSpec_two_le_k {k m d : ℕ} {U : TM (Fin k) (Fin m)}
    (h : InlineSimSpec k m U d) : 2 ≤ k := by
  have hne : U.start ≠ U.accept := inlineSimSpec_start_ne_accept h
  have hval : U.start.val ≠ U.accept.val := fun hv => hne (Fin.ext hv)
  have h1 := U.start.isLt
  have h2 := U.accept.isLt
  omega

/-! ## §4 前提非空：有一个总接受的判定机

条件 1 的前提是 `acceptsInSpace s.M z S = true`。这里给出一个**具体**的
`SpaceDecider`，使该前提可满足 —— 同时说明 `codeQuery` 的「接受分支」不是空谈。 -/

/-- 常接受机：`start = accept = 0`，转移恒 `stay`，状态永远是 `0` ⇒ 立刻接受。 -/
private def acceptAllTM : TM (Fin 2) (Fin 1) :=
  { start := 0, accept := 0, reject := 1, blank := 0
    inp := fun _ => 0
    δ := fun _ _ => (0, 0, Dir.stay) }

/-- `acceptAllTM` 在任意预算 `|z| + 1` 下接受任意输入（初态即接受态，`t = 0`）。 -/
theorem acceptAllTM_accepts (z : List Bool) :
    acceptsInSpace acceptAllTM z (z.length + 1) = true := by
  unfold acceptsInSpace
  refine acceptsInSpaceBound_of_run acceptAllTM z (z.length + 1) 0
    (configCount 2 1 (z.length + 1)) (Nat.zero_le _) ?_ ?_
  · show (acceptAllTM.init z).state = acceptAllTM.accept
    rw [TM.init_state]
    rfl
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    show (acceptAllTM.init z).space ≤ z.length + 1
    exact space_init_le acceptAllTM z

/-- **条件 1 的前提可满足**：存在一台 `SpaceDecider` 在预算 `|z|+1` 下接受任意 `z`。 -/
theorem exists_accepting_decider :
    ∃ s : SpaceDecider, ∀ z : List Bool,
      acceptsInSpace s.M z (z.length + 1) = true :=
  ⟨⟨2, 1, acceptAllTM, 0⟩, acceptAllTM_accepts⟩

/-! ## §5 条件 2 的前提也非空：一台从不接受的判定机 -/

/-- 常拒绝机：`start = 0`、`accept = 1`，转移恒 `stay`，状态永远是 `0` ⇒ 永不到 `accept`。 -/
private def rejectAllTM : TM (Fin 2) (Fin 1) :=
  { start := 0, accept := 1, reject := 1, blank := 0
    inp := fun _ => 0
    δ := fun _ _ => (0, 0, Dir.stay) }

/-- `rejectAllTM` 跑 `i` 步后状态仍是 `0`（`δ` 恒回 `0`）。 -/
theorem rejectAllTM_run_state (i : ℕ) (z : List Bool) :
    (rejectAllTM.run i (rejectAllTM.init z)).state = 0 := by
  induction i with
  | zero =>
    rw [show rejectAllTM.run 0 (rejectAllTM.init z) = rejectAllTM.init z from rfl,
      TM.init_state]
    rfl
  | succ i ih =>
    have hstep : rejectAllTM.run (Nat.succ i) (rejectAllTM.init z)
        = rejectAllTM.step (rejectAllTM.run i (rejectAllTM.init z)) := by
      rw [Nat.succ_eq_add_one, TM.run_add (M := rejectAllTM) i 1]
      rfl
    rw [hstep]
    unfold TM.step
    by_cases hh : rejectAllTM.halted (rejectAllTM.run i (rejectAllTM.init z))
    · rw [if_pos hh]; exact ih
    · rw [if_neg hh]
      simp only [rejectAllTM, ih]
      rfl

/-- **`rejectAllTM` 在任意输入、任意预算下都拒绝**（状态恒 `0 ≠ 1 = accept`）。 -/
theorem rejectAllTM_not_accepts (z : List Bool) (S : ℕ) :
    acceptsInSpace rejectAllTM z S = false := by
  unfold acceptsInSpace TM.acceptsInSpaceBound
  rcases hr : rejectAllTM.runInSpace S (configCount 2 1 S) (rejectAllTM.init z) with _ | d
  · rfl
  · simp only []
    have hd : d.state = 0 := by
      obtain ⟨k, -, hk, -⟩ :=
        runInSpace_some_run rejectAllTM S (configCount 2 1 S) (rejectAllTM.init z) d hr
      rw [hk]; exact rejectAllTM_run_state k z
    have hne : ¬ (d.state = rejectAllTM.accept) := by
      rw [hd]; intro h; simp [rejectAllTM] at h
    simp only [decide_eq_false_iff_not]
    exact hne

/-- **条件 2 的前提非空**：存在一台 `SpaceDecider` 对任意 `z, S` 都拒绝。 -/
theorem exists_rejecting_decider :
    ∃ s : SpaceDecider, ∀ (z : List Bool) (S : ℕ),
      acceptsInSpace s.M z S = false :=
  ⟨⟨2, 1, rejectAllTM, 0⟩, fun z S => rejectAllTM_not_accepts z S⟩

end PvsNP

#print axioms PvsNP.TM.init_state
#print axioms PvsNP.space_init_le
#print axioms PvsNP.codeQuery_ne_nil
#print axioms PvsNP.inlineSimSpec_start_ne_accept
#print axioms PvsNP.inlineSimSpec_two_le_k
#print axioms PvsNP.acceptAllTM_accepts
#print axioms PvsNP.exists_accepting_decider
#print axioms PvsNP.rejectAllTM_run_state
#print axioms PvsNP.rejectAllTM_not_accepts
#print axioms PvsNP.exists_rejecting_decider
