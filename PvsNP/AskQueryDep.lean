import PvsNP.AskBranch

/-!
# F12 · 子机**真读查询**：结论随查询块内容变

F11（`NOTES_F11_BRANCH.md` §6.2）诚实指出最后一环：`hangHalt_run*` 的前提形是
「对所有 `r'` 子机结论相同」（`hbacc : ∀ r', …`），所以那套 run 定理只能表达
「子机型决定结论」，**不能**表达「同一条机器、答案随查询变」。

本文件补这一环的最小真件：

1. `qSub`：一台**真子机**（3 个有效态 `st/go/acc/rej`，字母表 `Bool`，`blank = false`）。
   从 `⟨st, [], false, r'⟩` 起：一步**右移扫进查询块**，第二步按「块首符号」判定 ——
   `r'.head = true ⇒ acc`、否则 `rej`。结论**真的读** `r'`，不是 `∀ r'` 同值。
2. `qSub_run_yes` / `qSub_run_no` / `qSub_run_nil`：逐字 + 步数（都是 2 步）。
3. `qAsk tru fal = seqBranch qSub (writeAnsB tru fal false) entryT entryF`：
   **同一台内层机、两条不同查询 ⇒ 出口符号不同**。
   `qAsk_run_yes` / `qAsk_run_no` / `qAsk_run_nil`（4 步），
   `askRoundB_depends_real`（一般形）+ `dep_demo`（`decide` 小例）。
4. 接口：`qAns z`（写回符号 = 查询块首符号，`[]` 时 `false`）——
   `qAsk_answer`（∀ `z` 的闭式）；`qAns_not_const`：**不是**任何 `constOracle`
   （正是 F10 硬否定挡掉的东西）。

⚠️ 与 `AskBranch.askRoundB` 的关系（老实说）：`askRoundB` 的 `hangHalt` 侧前提仍是
`∀ r'`，`qSub` 不满足（它对 `r'` 分叉）。要**字面**复用 `askRoundB_run_accept`，须把
`AskSingle.hangHalt_run` 复制成「逐 `r'`」版；`hangHalt_pre_run` / `run_dispatch_sub`
已经只吃 `hb r'`（单点），阻碍只剩「把 `pre_run` 的 `∃ r'` 与给定带子块对上」。见 NOTES。

零 sorry / 零 admit；公理 ⊆ propext / Quot.sound / Classical.choice。
-/

namespace PvsNP

namespace AskQueryDep

open TM
open AskBranch

/-! ## 1. 最小真子机 `qSub`：扫进查询块，按块首符号判定 -/

/-- 子机状态：`st` 起点、`go` 已右移一格（头压查询块首格）、`acc` / `rej` 停机态。 -/
inductive QS where
  | st
  | go
  | acc
  | rej
  deriving DecidableEq

/-- **最小真子机**：`st` 上右移一格扫进查询块；`go` 上按头格判：`true ⇒ acc`，否则 `rej`。
空白 = `false`，所以空块（头格是空白）落 `rej`。带子只读不写。 -/
def qSub : TM QS Bool where
  start := QS.st
  accept := QS.acc
  reject := QS.rej
  blank := false
  inp := id
  δ q a :=
    match q with
    | QS.st => (QS.go, a, Dir.right)
    | QS.go => if a = true then (QS.acc, a, Dir.stay) else (QS.rej, a, Dir.stay)
    | _ => (q, a, Dir.stay)

/-! ## 2. 两步的逐字结论 -/

theorem qSub_step_st (b : Bool) (r : List Bool) :
    qSub.step ⟨QS.st, [], false, b :: r⟩ = ⟨QS.go, [false], b, r⟩ := by
  unfold TM.step
  simp [TM.halted, qSub, TM.move]

theorem qSub_step_st_nil :
    qSub.step ⟨QS.st, [], false, []⟩ = ⟨QS.go, [false], false, []⟩ := by
  unfold TM.step
  simp [TM.halted, qSub, TM.move]

theorem qSub_step_go_true (l r : List Bool) :
    qSub.step ⟨QS.go, l, true, r⟩ = ⟨QS.acc, l, true, r⟩ := by
  unfold TM.step
  simp [TM.halted, qSub, TM.move]

theorem qSub_step_go_false {c : Bool} (hc : c ≠ true) (l r : List Bool) :
    qSub.step ⟨QS.go, l, c, r⟩ = ⟨QS.rej, l, c, r⟩ := by
  unfold TM.step
  simp [TM.halted, qSub, TM.move, hc]

/-- **有 `hw`（块首 `true`）⇒ 2 步落 `acc`**。 -/
theorem qSub_run_yes (rest : List Bool) :
    qSub.run 2 ⟨QS.st, [], false, true :: rest⟩ = ⟨QS.acc, [false], true, rest⟩ := by
  show qSub.step (qSub.step ⟨QS.st, [], false, true :: rest⟩) = _
  rw [qSub_step_st, qSub_step_go_true]

/-- **无 `hw`（块首 `c ≠ true`）⇒ 2 步落 `rej`**。 -/
theorem qSub_run_no {c : Bool} (hc : c ≠ true) (rest : List Bool) :
    qSub.run 2 ⟨QS.st, [], false, c :: rest⟩ = ⟨QS.rej, [false], c, rest⟩ := by
  show qSub.step (qSub.step ⟨QS.st, [], false, c :: rest⟩) = _
  rw [qSub_step_st, qSub_step_go_false hc]

/-- **空块 ⇒ 2 步落 `rej`**（头格是空白 `false ≠ true`）。 -/
theorem qSub_run_nil :
    qSub.run 2 ⟨QS.st, [], false, []⟩ = ⟨QS.rej, [false], false, []⟩ := by
  show qSub.step (qSub.step ⟨QS.st, [], false, []⟩) = _
  rw [qSub_step_st_nil, qSub_step_go_false (by decide)]

/-! ## 3. 一问（读查询版）：`qAsk = seqBranch qSub writeAnsB` -/

/-- **读查询一问**：`qSub` 读块首符号 ⇒ 接受写 `tru`、拒绝写 `fal`。 -/
def qAsk (tru fal : Bool) : TM (QS ⊕ WB) Bool :=
  seqBranch qSub (writeAnsB tru fal false) WB.entryT WB.entryF

theorem qAsk_init (tru fal : Bool) (z : List Bool) :
    (qAsk tru fal).init z = mapSt Sum.inl (qSub.init z) := by
  cases z <;> rfl

/-- 前两步沿途不进 `qSub` 的停机态（对 `true :: rest`）。 -/
theorem qSub_early_yes (rest : List Bool) :
    ∀ j, j < 2 → (qSub.run j ⟨QS.st, [], false, true :: rest⟩).state ≠ QS.acc ∧
      (qSub.run j ⟨QS.st, [], false, true :: rest⟩).state ≠ QS.rej := by
  intro j hj
  have hc0 : (qSub.run 0 ⟨QS.st, [], false, true :: rest⟩).state = QS.st := rfl
  have hc1 : (qSub.run 1 ⟨QS.st, [], false, true :: rest⟩).state = QS.go := by
    show (qSub.step ⟨QS.st, [], false, true :: rest⟩).state = QS.go
    rw [qSub_step_st]
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl
  · rw [hc0]; exact ⟨by decide, by decide⟩
  · rw [hc1]; exact ⟨by decide, by decide⟩

/-- 前两步沿途不进 `qSub` 的停机态（对 `c :: rest`，`c ≠ true`）。 -/
theorem qSub_early_no {c : Bool} (hc : c ≠ true) (rest : List Bool) :
    ∀ j, j < 2 → (qSub.run j ⟨QS.st, [], false, c :: rest⟩).state ≠ QS.acc ∧
      (qSub.run j ⟨QS.st, [], false, c :: rest⟩).state ≠ QS.rej := by
  intro j hj
  have hc0 : (qSub.run 0 ⟨QS.st, [], false, c :: rest⟩).state = QS.st := rfl
  have hc1 : (qSub.run 1 ⟨QS.st, [], false, c :: rest⟩).state = QS.go := by
    show (qSub.step ⟨QS.st, [], false, c :: rest⟩).state = QS.go
    rw [qSub_step_st]
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl
  · rw [hc0]; exact ⟨by decide, by decide⟩
  · rw [hc1]; exact ⟨by decide, by decide⟩

/-- 前两步沿途不进 `qSub` 的停机态（空块）。 -/
theorem qSub_early_nil :
    ∀ j, j < 2 → (qSub.run j ⟨QS.st, [], false, []⟩).state ≠ QS.acc ∧
      (qSub.run j ⟨QS.st, [], false, []⟩).state ≠ QS.rej := by
  intro j hj
  have hc0 : (qSub.run 0 ⟨QS.st, [], false, []⟩).state = QS.st := rfl
  have hc1 : (qSub.run 1 ⟨QS.st, [], false, []⟩).state = QS.go := by
    show (qSub.step ⟨QS.st, [], false, []⟩).state = QS.go
    rw [qSub_step_st_nil]
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl
  · rw [hc0]; exact ⟨by decide, by decide⟩
  · rw [hc1]; exact ⟨by decide, by decide⟩

/-- `WB` 内部的互异性（`decide`）。 -/
theorem wb_eT_done : WB.entryT ≠ WB.done := by decide
theorem wb_eT_bad : WB.entryT ≠ WB.bad := by decide
theorem wb_eF_done : WB.entryF ≠ WB.done := by decide
theorem wb_eF_bad : WB.entryF ≠ WB.bad := by decide

/-- 桥入 `entryT` 的两条边条件。 -/
theorem qAsk_eT_ne (tru fal : Bool) :
    WB.entryT ≠ (writeAnsB tru fal false).accept ∧
      WB.entryT ≠ (writeAnsB tru fal false).reject := by
  exact ⟨wb_eT_done, wb_eT_bad⟩

/-- 桥入 `entryF` 的两条边条件。 -/
theorem qAsk_eF_ne (tru fal : Bool) :
    WB.entryF ≠ (writeAnsB tru fal false).accept ∧
      WB.entryF ≠ (writeAnsB tru fal false).reject := by
  exact ⟨wb_eF_done, wb_eF_bad⟩

/-- 字面配置 = `mapSt Sum.inl` 形（`seqBranch` 的引理用后者）。 -/
theorem cfg_inl (q : QS) (l r : List Bool) (a : Bool) :
    (⟨Sum.inl q, l, a, r⟩ : Cfg (QS ⊕ WB) Bool) = mapSt Sum.inl ⟨q, l, a, r⟩ := rfl

/-- **块首 `true` ⇒ 4 步后写 `tru`**。 -/
theorem qAsk_run_yes (tru fal : Bool) (rest : List Bool) :
    (qAsk tru fal).run 4 ⟨Sum.inl QS.st, [], false, true :: rest⟩
      = ⟨Sum.inr WB.done, [false], tru, rest⟩ := by
  have hacc : (qSub.run 2 ⟨QS.st, [], false, true :: rest⟩).state = qSub.accept := by
    rw [qSub_run_yes]; exact rfl
  have hb := seqBranch_run_bridgeA (M1 := qSub) (M2 := writeAnsB tru fal false)
    WB.entryT WB.entryF rfl ⟨QS.st, [], false, true :: rest⟩ 2
    (qSub_early_yes rest) hacc (qAsk_eT_ne tru fal).1 (qAsk_eT_ne tru fal).2
  rw [show (4 : ℕ) = 2 + 1 + 1 by omega]
  unfold qAsk
  rw [cfg_inl, hb, qSub_run_yes, writeAnsB_run_one_true]
  rfl

/-- **块首 `c ≠ true` ⇒ 4 步后写 `fal`**。 -/
theorem qAsk_run_no (tru fal : Bool) {c : Bool} (hc : c ≠ true) (rest : List Bool) :
    (qAsk tru fal).run 4 ⟨Sum.inl QS.st, [], false, c :: rest⟩
      = ⟨Sum.inr WB.done, [false], fal, rest⟩ := by
  have hne : qSub.accept ≠ qSub.reject := by decide
  have hrej : (qSub.run 2 ⟨QS.st, [], false, c :: rest⟩).state = qSub.reject := by
    rw [qSub_run_no hc]; exact rfl
  have hb := seqBranch_run_bridgeR (M1 := qSub) (M2 := writeAnsB tru fal false)
    WB.entryT WB.entryF hne rfl
    ⟨QS.st, [], false, c :: rest⟩ 2
    (qSub_early_no hc rest) hrej (qAsk_eF_ne tru fal).1 (qAsk_eF_ne tru fal).2
  rw [show (4 : ℕ) = 2 + 1 + 1 by omega]
  unfold qAsk
  rw [cfg_inl, hb, qSub_run_no hc, writeAnsB_run_one_false]
  rfl

/-- **空块 ⇒ 4 步后写 `fal`**。 -/
theorem qAsk_run_nil (tru fal : Bool) :
    (qAsk tru fal).run 4 ⟨Sum.inl QS.st, [], false, []⟩
      = ⟨Sum.inr WB.done, [false], fal, []⟩ := by
  have hne : qSub.accept ≠ qSub.reject := by decide
  have hrej : (qSub.run 2 ⟨QS.st, [], false, []⟩).state = qSub.reject := by
    rw [qSub_run_nil]; exact rfl
  have hb := seqBranch_run_bridgeR (M1 := qSub) (M2 := writeAnsB tru fal false)
    WB.entryT WB.entryF hne rfl
    ⟨QS.st, [], false, []⟩ 2
    qSub_early_nil hrej (qAsk_eF_ne tru fal).1 (qAsk_eF_ne tru fal).2
  rw [show (4 : ℕ) = 2 + 1 + 1 by omega]
  unfold qAsk
  rw [cfg_inl, hb, qSub_run_nil, writeAnsB_run_one_false]
  rfl

/-! ## 4. 依赖定理：同一台内层机，两条查询 ⇒ 环出口符号不同 -/

/-- **依赖（一般形）**：同一台 `qAsk true false`、同一条内层机 `qSub`，
查询 `true :: rest₁` 与查询 `c :: rest₂`（`c ≠ true`）给出**不同**的出口头符号。 -/
theorem askRoundB_depends_real (rest₁ rest₂ : List Bool) {c : Bool} (hc : c ≠ true) :
    ((qAsk true false).run 4 ⟨Sum.inl QS.st, [], false, true :: rest₁⟩).head = true ∧
      ((qAsk true false).run 4 ⟨Sum.inl QS.st, [], false, c :: rest₂⟩).head = false ∧
      ((qAsk true false).run 4 ⟨Sum.inl QS.st, [], false, true :: rest₁⟩).head
        ≠ ((qAsk true false).run 4 ⟨Sum.inl QS.st, [], false, c :: rest₂⟩).head := by
  have hy := qAsk_run_yes true false rest₁
  have hn := qAsk_run_no true false hc rest₂
  refine ⟨?_, ?_, ?_⟩
  · rw [hy]
  · rw [hn]
  · rw [hy, hn]; exact (by decide : true ≠ false)

/-- **`decide` 小例**：两台查询、4 步内核直算，出口头格 `true` / `false`。 -/
example : ((qAsk true false).run 4 ⟨Sum.inl QS.st, [], false, [true, false]⟩).head = true :=
  by decide

example : ((qAsk true false).run 4 ⟨Sum.inl QS.st, [], false, [false, false]⟩).head = false :=
  by decide

/-- **`decide` 小例（空块）**：写回 `fal`。 -/
example : ((qAsk true false).run 4 ⟨Sum.inl QS.st, [], false, []⟩).head = false :=
  by decide

/-! ## 5. 接口：`qSub` 实现的答案函数是「查询块首符号」 -/

/-- 答案函数：`qSub` 写回的符号 = 查询块首符号（空块 = 空白 `false`）。 -/
def qAns (z : List Bool) : Bool :=
  match z with
  | [] => false
  | b :: _ => b

/-- **接口（闭式）**：对**任意**查询 `z`，`qAsk true false` 4 步后写回的正是 `qAns z`。 -/
theorem qAsk_answer (z : List Bool) :
    ∃ l r : List Bool,
      (qAsk true false).run 4 ⟨Sum.inl QS.st, [], false, z⟩
        = ⟨Sum.inr WB.done, l, qAns z, r⟩ := by
  match z with
  | [] => exact ⟨[false], [], qAsk_run_nil true false⟩
  | b :: rest =>
    by_cases hb : b = true
    · subst hb; exact ⟨[false], rest, qAsk_run_yes true false rest⟩
    · have hbf : b = false := by cases b <;> simp_all
      subst hbf
      exact ⟨[false], rest, qAsk_run_no true false (by decide) rest⟩

/-- **接口（非平凡）**：`qAns` **不是**任何固定常量的答案 —— 正是 F10 的 `constOracle`
挡掉的那种，`qSub` 越过了它。 -/
theorem qAns_not_const : ¬ ∃ c : Bool, ∀ z : List Bool, qAns z = c := by
  rintro ⟨c, hc⟩
  have h1 : qAns [true] = c := hc [true]
  have h2 : qAns [false] = c := hc [false]
  simp [qAns] at h1 h2
  cases c <;> simp_all

/-! ## 6. **字面**接上 `AskBranch.askRoundB`（`Fin 3` 版，`decide` 内核直算）

⚠️ 注意扫描的**方向**：`Ctl.scan` 是往左扫，所以子机看到的「查询块」是
`原头格 :: 原右带`（头格被退到右栈最前）。所以查块首格 = **原头格**。
因此内层机的 `inp` 必须把两个输入符号映到不同带符号（`Fin 3`：`blank = 0`、`hw = 1`、其余 `2`）。

`AskSingle.hangHalt_run*` 的 `∀ r'` 前提在这里**不能**用，所以这两条只用 `by decide`
把整条链（`hangHalt` 3 步 ⇒ 子机 2 步 ⇒ 写回 2 步 = 9 步）在内核里算完。 -/

/-- 内层骨架：`start = 0 = ask`，一步到 ask 点（被 `hangHalt` 截走）。 -/
def skel3 : TM (Fin 3) (Fin 3) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 1 else 2
  δ _ _ := (1, 0, Dir.stay)

/-- 查块机（`Fin 3` 版）：块首格 `= 1`（`hw`）⇒ 接受，否则拒绝。 -/
def qSub3 : TM QS (Fin 3) where
  start := QS.st
  accept := QS.acc
  reject := QS.rej
  blank := 0
  inp := fun b => if b then 1 else 2
  δ q a :=
    match q with
    | QS.st => (QS.go, a, Dir.right)
    | QS.go => if a = 1 then (QS.acc, a, Dir.stay) else (QS.rej, a, Dir.stay)
    | _ => (q, a, Dir.stay)

/-- **字面依赖**：同一台 `AskBranch.askRoundB skel3 0 qSub3 1 2`、同一条内层机 `qSub3`，
两条不同输入（⇒ 不同查询块）9 步后出口头格 `1` / `2`。 -/
theorem askRoundB_depends_real_literal :
    ((askRoundB skel3 0 qSub3 (1 : Fin 3) 2).run 9
        ((askRoundB skel3 0 qSub3 (1 : Fin 3) 2).init [true, true])).head = 1 ∧
      ((askRoundB skel3 0 qSub3 (1 : Fin 3) 2).run 9
        ((askRoundB skel3 0 qSub3 (1 : Fin 3) 2).init [false, true])).head = 2 := by
  refine ⟨?_, ?_⟩ <;> decide

end AskQueryDep

end PvsNP
