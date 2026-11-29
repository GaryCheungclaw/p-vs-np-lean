import PvsNP.DeciderExists
import PvsNP.TuringMachine

/-!
# T22 · 通用复现机 `UniversalSpaceSim`：规格 / 构造 / 定理

T21（`DeciderExists.lean`）留下的第一条义务是 `UniversalSpaceSim`：
一台普通 TM 在 tag 上忠实复现可计算那支 oracle `upspaceOracleC`。

本文件的结论分三层，**第二层是关键**：

## §1 规格

* `SimSpecAt Q U`：`U : TM Q (Option Bool)` 在**每个**输入 `w` 上
  「跑到接受态」 ⟺ `upspaceOracleC w = true`（无步数 / 无空间上界，与 T21 逐字同款）
* `UniversalSpaceSimAt`：`∃ (Q : Type) [DecidableEq Q], ∃ U, SimSpecAt Q U`
* `UniversalSpaceSimFin`：**忠实版**：`∃ (k : ℕ) (U : TM (Fin k) (Option Bool)), SimSpecAt`
* `bool_spec_iff`：T21 那个字面量 `UniversalSpaceSim`（`TM Bool (Option Bool)`）
  就是 `∃ U : TM Bool (Option Bool), SimSpecAt Bool U`（`Iff.rfl`）

## §2 构造（**新定理**，零 sorry）

`TM` 这个模型**不对状态集 `Q` 要求有限**（`TM` 结构只有 `start/accept/reject/blank/inp/δ`，
`Q` 是任意 `Type`，`run` 只要 `DecidableEq Q`）。于是「状态寄存器里随手放一个 `List Bool`」
是合法的机器。本文件据此给出**一台上界全无的复现机**：

* `simTM v`：状态 `⟨buf, phase, acc⟩`，从左到右读完带上输入，把前缀记在状态里，
  读到空白时用 `v buf` 一次性给答案（`phase := true`）。
* `universalSpaceSim_run`：`∀ w, ((∃ t, (U.run t (U.init w)).state = U.accept) ↔ v w = true)`
  —— 任意 `v : List Bool → Bool`（不只 tag oracle）。
* `universalSpaceSimAt`：`UniversalSpaceSimAt` 成立（`Q := SimSt`，无限状态集）。
* `universalSpaceSimAt_of_fin`：忠实版 ⇒ 无约束版（`Q := Fin k`）。

**诚实标注（本棒最重要的判断）**：`UniversalSpaceSimAt` 是**可满足的**，
因为 `Q` 无约束 + `δ` 可以是任意函数（含 `Classical.propDecidable` 那种非可计算 `δ`）。
所以「缺一台机器」这句话的**正确形式**是 `UniversalSpaceSimFin`（状态集有限：
真正的通用图灵机，图灵 1936），本仓库仍无形式化。T21 §3 的字面量
`UniversalSpaceSim`（`Q = Bool`，**只有 2 个状态**）比 `UniversalSpaceSimFin` 更弱，
2 状态机器显然不够做这件事；精确地否定它需要一条「2 状态机器计算力」的定理，本文件不给。

## §3 对 `FlipAccept` 的推进与**精确障碍**（新发现）

`FlipAccept B j`（`HFlipReal.lean:76`）要求 `∃ t, B.run t (homeAt B.start s) = homeAt B.accept s`
—— **格局逐字相等**。`homeAt` 的格局形状是 `⟨q, [none], b, bs⟩`（左边**显式写着一格空白**，
右边**没有尾部空白**）。而任何「读带上输入」的机器都必须先走到右端空白格上
（`δ` 只能看当前格符号，看不见左右带子 ⇒ 不踩空白无法知道输入结束），
一踩上去，那一格空白就会被 `move` 记进 zipper 的 `right`（左移把当前格压进右带），
之后再怎么走都删不掉 ⇒ **回不到 `homeAt` 的逐字形状**。

* `complementDeciderInit_all`：把 `FlipAccept` 的「出口」换成 `B.init`
  形状（只要求**状态**到 accept，不要求带子逐字回位），**则 `∀ j` 立刻成立**（新定理）。
* 结论：`FlipAccept` 的真正障碍**不是可计算性**（那一半本文件已破），
  而是 `homeAt` 的**原位返回**这条表示层要求。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace UniversalSim

open PvsNP.DeciderExists (UniversalSpaceSim)
open PvsNP.SelfRefSem (OtmAccept)

/-! ## §1 规格 -/

/-- **规格**：`U` 在**每个**输入 `w` 上跑到接受态 ⟺ `upspaceOracleC w = true`。
（无步数上界、无空间上界 —— 与 T21 `UniversalSpaceSim` 的定义体逐字同款。） -/
def SimSpecAt (Q : Type) [DecidableEq Q] (U : TM Q (Option Bool)) : Prop :=
  ∀ w : List Bool,
    ((∃ t : ℕ, (U.run t (U.init w)).state = U.accept) ↔ upspaceOracleC w = true)

/-- 无约束状态集的版本（`Q` 任意）。 -/
def UniversalSpaceSimAt : Prop :=
  ∃ (Q : Type) (inst : DecidableEq Q), ∃ U : TM Q (Option Bool), @SimSpecAt Q inst U

/-- **忠实版**：状态集有限（`Fin k`）—— 真正的通用模拟机。 -/
def UniversalSpaceSimFin : Prop :=
  ∃ (k : ℕ) (U : TM (Fin k) (Option Bool)), SimSpecAt (Fin k) U

/-- T21 那个字面量（`TM Bool (Option Bool)`）就是 `SimSpecAt Bool` 的存在式。 -/
theorem bool_spec_iff :
    UniversalSpaceSim ↔ ∃ U : TM Bool (Option Bool), SimSpecAt Bool U := Iff.rfl

/-- 忠实版 ⇒ 无约束版。 -/
theorem universalSpaceSimAt_of_fin (h : UniversalSpaceSimFin) : UniversalSpaceSimAt := by
  obtain ⟨k, U, hU⟩ := h
  exact ⟨Fin k, inferInstance, U, hU⟩

/-! ## §2 构造：一台「状态里带内存」的复现机

状态 `⟨buf, phase, acc⟩`：
* `phase = false`：还在读带子，`buf` 是已读前缀（顺序同输入）；
* `phase = true`：读完了，`acc` 是答案。

`accept = ⟨[], true, true⟩`、`reject = ⟨[], true, false⟩`。 -/

/-- 复现机的状态。 -/
structure SimSt where
  buf : List Bool
  phase : Bool
  acc : Bool
deriving DecidableEq, Repr

/-- 单步：读一格（写下同一个符号、右移一格）；读到空白 ⇒ 出答案（`v buf`）。 -/
def simDelta (v : List Bool → Bool) (q : SimSt) (a : Option Bool) : SimSt × Option Bool × Dir :=
  if q.phase then (q, a, Dir.stay)
  else
    match a with
    | some b => (⟨q.buf ++ [b], false, false⟩, some b, Dir.right)
    | none => (⟨[], true, v q.buf⟩, none, Dir.stay)

/-- **复现机** `U_v`：任何 `v : List Bool → Bool` 都行。 -/
def simTM (v : List Bool → Bool) : TM SimSt (Option Bool) where
  start := ⟨[], false, false⟩
  accept := ⟨[], true, true⟩
  reject := ⟨[], true, false⟩
  blank := none
  inp := some
  δ := simDelta v

/-! ### §2.1 格局族（读入前缀 `buf`、未读 `rest`） -/

/-- 读入 `buf`、还剩 `rest` 的格局：左边是已读部分（最近的在最前），头在 `rest` 的第一格。 -/
def rdCfg (buf rest : List Bool) : Cfg SimSt (Option Bool) :=
  match rest with
  | [] => ⟨⟨buf, false, false⟩, buf.reverse.map some, none, []⟩
  | b :: t => ⟨⟨buf, false, false⟩, buf.reverse.map some, some b, t.map some⟩

/-- `rdCfg` 的状态阶段永远是 `false`（还在读）。 -/
theorem rdCfg_phase (buf rest : List Bool) : (rdCfg buf rest).state.phase = false := by
  cases rest <;> rfl

/-- `init` 就是 `rdCfg [] w`。 -/
theorem init_eq_rdCfg (v : List Bool → Bool) (w : List Bool) :
    (simTM v).init w = rdCfg [] w := by
  cases w with
  | nil => rfl
  | cons b bs => rfl

/-- 读一格（非空余量）。 -/
theorem step_rdCfg_cons (v : List Bool → Bool) (buf : List Bool) (b : Bool) (t : List Bool) :
    (simTM v).step (rdCfg buf (b :: t)) = rdCfg (buf ++ [b]) t := by
  have h : ¬ (simTM v).halted (rdCfg buf (b :: t)) := by
    simp [TM.halted, simTM, rdCfg]
  unfold TM.step
  rw [if_neg h]
  cases t with
  | nil => simp [simTM, simDelta, rdCfg, TM.move, List.reverse_append]
  | cons c t' => simp [simTM, simDelta, rdCfg, TM.move, List.reverse_append]

/-- 读到空白：出答案（只看状态）。 -/
theorem step_rdCfg_nil_state (v : List Bool → Bool) (buf : List Bool) :
    ((simTM v).step (rdCfg buf [])).state = ⟨[], true, v buf⟩ := by
  have h : ¬ (simTM v).halted (rdCfg buf []) := by
    simp [TM.halted, simTM, rdCfg]
  unfold TM.step
  rw [if_neg h]
  simp [simTM, simDelta, rdCfg, TM.move]

/-- 答案态是停机态。 -/
theorem halted_verdict (v : List Bool → Bool) (buf : List Bool) :
    (simTM v).halted ⟨⟨[], true, v buf⟩, buf.reverse.map some, none, []⟩ := by
  cases hv : v buf <;> simp [TM.halted, simTM, hv]

/-! ### §2.2 跑 `t ≤ |w|` 步：前缀进状态 -/

theorem run_rdCfg_take (v : List Bool → Bool) :
    ∀ (t : ℕ) (buf w : List Bool), t ≤ w.length →
      (simTM v).run t (rdCfg buf w) = rdCfg (buf ++ w.take t) (w.drop t) := by
  intro t
  induction t with
  | zero =>
    intro buf w _
    simp only [List.take_zero, List.drop_zero, List.append_nil]
    rfl
  | succ t ih =>
    intro buf w hle
    cases w with
    | nil => simp at hle
    | cons b rest =>
      have hle' : t ≤ rest.length := by simpa using hle
      show (simTM v).run t ((simTM v).step (rdCfg buf (b :: rest))) = _
      rw [step_rdCfg_cons, ih (buf ++ [b]) rest hle']
      simp

/-! ### §2.3 跑满：`|w| + 1` 步后状态就是答案 -/

theorem run_rdCfg_full (v : List Bool → Bool) :
    ∀ (w buf : List Bool),
      ((simTM v).run (w.length + 1) (rdCfg buf w)).state = ⟨[], true, v (buf ++ w)⟩ := by
  intro w
  induction w with
  | nil =>
    intro buf
    show ((simTM v).run (0 + 1) (rdCfg buf [])).state = ⟨[], true, v (buf ++ [])⟩
    rw [Nat.zero_add, List.append_nil]
    have h1 : (simTM v).run 1 (rdCfg buf []) = (simTM v).step (rdCfg buf []) := rfl
    rw [h1]
    exact step_rdCfg_nil_state v buf
  | cons b rest ih =>
    intro buf
    show ((simTM v).run (rest.length + 1) ((simTM v).step (rdCfg buf (b :: rest)))).state = _
    rw [step_rdCfg_cons, ih (buf ++ [b])]
    simp

/-! ### §2.4 主定理：`∃ t` ⟺ `v w = true` -/

/-- 答案态 `⟨[], true, v w⟩` 等于 `accept` ⟺ `v w = true`。 -/
theorem verdict_eq_accept_iff (v : List Bool → Bool) (w : List Bool) :
    ((⟨[], true, v w⟩ : SimSt) = ⟨[], true, true⟩) ↔ v w = true := by
  constructor
  · intro h; exact congrArg SimSt.acc h
  · intro h; rw [h]

/-- **通用复现机的 `run` 定理**（任意 `v`）：到接受态 ⟺ `v w = true`。 -/
theorem universalSpaceSim_run (v : List Bool → Bool) (w : List Bool) :
    (∃ t : ℕ, ((simTM v).run t ((simTM v).init w)).state = (simTM v).accept) ↔ v w = true := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases hle : t ≤ w.length
    · -- 还没跑满：`phase = false`，不可能是 accept
      have htake : (simTM v).run t ((simTM v).init w) = rdCfg ([] ++ w.take t) (w.drop t) := by
        rw [init_eq_rdCfg]; exact run_rdCfg_take v t [] w hle
      rw [htake] at ht
      have hp : (rdCfg ([] ++ w.take t) (w.drop t)).state.phase = false := rdCfg_phase _ _
      have hq : (rdCfg ([] ++ w.take t) (w.drop t)).state.phase = true := by rw [ht]; rfl
      exact Bool.noConfusion (hp.symm.trans hq)
    · -- 已经跑满：状态冻结在答案态
      have hle' : w.length + 1 ≤ t := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle'
      rw [TM.run_add] at ht
      have hst : ((simTM v).run (w.length + 1) (rdCfg [] w)).state = ⟨[], true, v w⟩ :=
        run_rdCfg_full v w []
      have hhalt : (simTM v).halted ((simTM v).run (w.length + 1) (rdCfg [] w)) := by
        show ((simTM v).run (w.length + 1) (rdCfg [] w)).state = (simTM v).accept ∨
             ((simTM v).run (w.length + 1) (rdCfg [] w)).state = (simTM v).reject
        rw [hst]
        cases hv : v w with
        | false => exact Or.inr (by simp [simTM, hv])
        | true => exact Or.inl (by simp [simTM, hv])
      have hfix : (simTM v).run k ((simTM v).run (w.length + 1) ((simTM v).init w))
          = (simTM v).run (w.length + 1) ((simTM v).init w) := by
        rw [init_eq_rdCfg]
        exact TM.run_of_halted (simTM v) hhalt k
      rw [hfix] at ht
      rw [init_eq_rdCfg, run_rdCfg_full] at ht
      have h2 : (⟨[], true, v w⟩ : SimSt) = (simTM v).accept := by simpa using ht
      have hacc : (simTM v).accept = (⟨[], true, true⟩ : SimSt) := rfl
      rw [hacc] at h2
      exact (verdict_eq_accept_iff v w).mp h2
  · intro hv
    refine ⟨w.length + 1, ?_⟩
    rw [init_eq_rdCfg, run_rdCfg_full]
    have h3 : v w = true := by simpa using hv
    have h4 : (⟨[], true, v ([] ++ w)⟩ : SimSt) = (⟨[], true, true⟩ : SimSt) :=
      (verdict_eq_accept_iff v ([] ++ w)).mpr (by simpa using h3)
    simpa [simTM] using h4

/-! ## §2.5 打包：`UniversalSpaceSimAt` 成立 -/

theorem universalSpaceSimAt : UniversalSpaceSimAt :=
  ⟨SimSt, inferInstance, simTM upspaceOracleC, fun w => universalSpaceSim_run upspaceOracleC w⟩

/-! ## §3 `FlipAccept`：可实现的那一半 + 精确障碍

`FlipAccept` 的出口是 `homeAt B.accept s`（格局逐字相等）。把出口换成 `B.init` 形状
（只要求状态到 `accept`，不要求带子逐字回位），`∀ j` 就是本文件 `run` 定理的实例。
**所以 `FlipAccept` 卡的确实是「`homeAt` 原位返回」，不是可计算性。** -/

/-- 「`init` 出、状态进 accept」版本的全判定器规格。 -/
def ComplementDeciderInit (j : ℕ) : Prop :=
  ∃ (Q : Type) (inst : DecidableEq Q), ∃ B : TM Q (Option Bool),
    ∀ s : List Bool,
      ((∃ t : ℕ, (B.run t (B.init s)).state = B.accept) ↔ ¬ OtmAccept j s)

/-- **`∀ j`：补判定器（`init` 形状）存在** —— 任何 `j` 都有。 -/
theorem complementDeciderInit_all (j : ℕ) : ComplementDeciderInit j := by
  classical
  refine ⟨SimSt, inferInstance, simTM (fun s => !(decide (OtmAccept j s))), ?_⟩
  intro s
  rw [universalSpaceSim_run]
  by_cases h : OtmAccept j s <;> simp [h]

/-! ## §4 「最小窗」守恒律（通用 TM 引理）

上面 §3 的论证用到一条关于**任何** TM 的守恒律：`|left| + |right|`（记 `Cfg.width`）
沿轨迹**单调不减**（`stay`/带内左右移都不变，只有「走进没记录过的新格」才 +1）。
`homeAt q s` 的宽度是 `max 1 |s|`，所以从 `homeAt start s` 到达 `homeAt accept s`
（同一宽度）的那条轨迹上，**每一步都必须是宽度不变的**——机器一次也不能走进
「未记录的新格」。这是 §3 结论（读不到输入末端）的机器层根据。 -/

/-- 带子「已记录长度」：头左边记了几个格 + 右边记了几个格（`= space - 1`）。 -/
def Cfg.width {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + c.right.length

/-- **宽度单调不减**：一步要么保持宽度要么 +1。 -/
theorem step_width_ge {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    Cfg.width c ≤ Cfg.width (M.step c) := by
  by_cases h : M.halted c
  · simp [TM.step, h]
  · unfold TM.step
    rw [if_neg h]
    obtain ⟨s, a, d⟩ := M.δ c.state c.head
    cases d with
    | stay => simp [TM.move, Cfg.width]
    | left =>
      cases hl : c.left with
      | nil => simp [TM.move, Cfg.width, hl]
      | cons b l' => simp [TM.move, Cfg.width, hl] <;> omega
    | right =>
      cases hr : c.right with
      | nil => simp [TM.move, Cfg.width, hr]
      | cons b r' => simp [TM.move, Cfg.width, hr] <;> omega

/-- 跑 `t` 步：宽度只增。 -/
theorem run_width_ge {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (t : ℕ) (c : Cfg Q Γ), Cfg.width c ≤ Cfg.width (M.run t c) := by
  intro t
  induction t with
  | zero => intro c; exact le_rfl
  | succ t ih =>
    intro c
    exact le_trans (step_width_ge M c) (ih (M.step c))

/-- 「在家」格局的宽度：`max 1 |s|`。 -/
theorem homeAt_width {Q : Type} (q : Q) (s : List Bool) :
    Cfg.width (EnumLoop.homeAt q s) = max 1 s.length := by
  cases s with
  | nil => simp [Cfg.width, EnumLoop.homeAt, EnumLoop.homeT, Count.pack]
  | cons b bs =>
    have hm : max 1 (bs.length + 1) = bs.length + 1 := max_eq_right (by omega)
    simp [Cfg.width, EnumLoop.homeAt_cons, Count.pack, hm]
    omega

/-- **推论（守恒）**：从 `homeAt start s` 出发，宽度永远 ≥ `max 1 |s|`；
而 `homeAt accept s` 的宽度恰是 `max 1 |s|` —— 所以「到达出口」这条轨迹上
宽度必须**恒等**，每一步都是「带内步」（没有走进新格）。 -/
theorem home_run_width_ge {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (s : List Bool) (t : ℕ) :
    max 1 s.length ≤ Cfg.width (M.run t (EnumLoop.homeAt M.start s)) := by
  have h := run_width_ge M t (EnumLoop.homeAt M.start s)
  rw [homeAt_width] at h
  exact h

/-- **「无新格步」形式化**：若从 `homeAt start s` 跑到了出口 `homeAt accept s`，
则沿途每一步的宽度都**恰等于** `max 1 |s|` —— 机器一次也没走进未记录的新格。
（上界：宽度单调只增 + 终点宽度；下界：`home_run_width_ge`。） -/
theorem width_eq_of_home_reach {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {s : List Bool} {t : ℕ}
    (h : M.run t (EnumLoop.homeAt M.start s) = EnumLoop.homeAt M.accept s) :
    ∀ i ≤ t, Cfg.width (M.run i (EnumLoop.homeAt M.start s)) = max 1 s.length := by
  intro i hi
  have hge : max 1 s.length ≤ Cfg.width (M.run i (EnumLoop.homeAt M.start s)) :=
    home_run_width_ge M s i
  have hrun : M.run t (EnumLoop.homeAt M.start s)
      = M.run (t - i) (M.run i (EnumLoop.homeAt M.start s)) := by
    rw [← TM.run_add]
    congr 1
    omega
  have hle : Cfg.width (M.run i (EnumLoop.homeAt M.start s))
      ≤ Cfg.width (M.run t (EnumLoop.homeAt M.start s)) := by
    rw [hrun]
    exact run_width_ge M (t - i) _
  rw [h, homeAt_width] at hle
  omega

end UniversalSim
end PvsNP

#print axioms PvsNP.UniversalSim.bool_spec_iff
#print axioms PvsNP.UniversalSim.universalSpaceSimAt_of_fin
#print axioms PvsNP.UniversalSim.universalSpaceSim_run
#print axioms PvsNP.UniversalSim.universalSpaceSimAt
#print axioms PvsNP.UniversalSim.complementDeciderInit_all
#print axioms PvsNP.UniversalSim.step_width_ge
#print axioms PvsNP.UniversalSim.run_width_ge
#print axioms PvsNP.UniversalSim.homeAt_width
#print axioms PvsNP.UniversalSim.home_run_width_ge
#print axioms PvsNP.UniversalSim.width_eq_of_home_reach
