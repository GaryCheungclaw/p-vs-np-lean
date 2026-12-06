/-
# DockTwoQuery · 至多两次查询的机器也能 dock（同一位应答）

`DockSingleQuery` 把「窗口内至多问一次、所有提问共用一位 `b`、按时停机」的机器类
dock 掉了。本文件把它**推到至多两次查询**：

* §1 `QueriesAtMostTwo`（窗口内 `ask` 时刻落在两个点里）、`ConsistentAnswers`
  （所有提问的答案**彼此相同**——两次 payload 不同时这正是 `O p = O q`）。
  三条记账：`atMostTwo_of_atMostOne`（单查询类是特例）、`consistent_of_uniform`
  （同一位 `b` ⇒ 彼此相同）、`uniform_of_consistent`（彼此相同 + 至少问过一次 ⇒
  存在一位 `b`；注意这个 `b` 依赖 `x`，所以下面 dock 的切片必须把 `b` 当数据钉住）。
* §2 主定理 `dock_twoQuery`：`QueriesAtMostTwo ∧ UniformAnswer ∧ TimelyHalt` ⇒
  `FinalStateDockOn`（`k, m, p, x` 全任意）。手法与 `dock_singleQuery` 逐字相同：
  `overrideAsk V b` 把 `ask` 换成「按已存答案跳转、磁带不动」，`overrideAsk_run_eq_orun`
  给逐时刻对接，`dock_of_traj_and_halt` 收口。**计数条件在证明里不进轨迹对接**——
  轨迹对接只需要「每次提问都答 `b`」（`UniformAnswer`）；`QueriesAtMostTwo` 划定的是
  被覆盖的机器类（下面的实例与缓存读数用它），这一点在 §1 的注释里写明，不假装它被
  用进了 dock 的证明。
* §3 两台两查询的机器：`sameAskTM`（两次 payload 都是 `[true]`）与 `divergeAskTM`
  （第一次 `[true]`、第二次 `[false]`，分支 `yes ≠ no`），在输入 `[true,false]` 上
  各有 5 步轨迹（`by decide` 机检）。
* §4 非空实例：`sameAskTM` 在恒定 oracle 下 `p = 5` dock；`divergeAskTM` 在**恒定** oracle
  （`A [true] = A [false] = true`，故 `ConsistentAnswers` 成立）下 `p = 5` dock。
  §5 `≠`：把 oracle 换成 `A w := decide (w = [true])`（两次答案 true / false 不同），
  `¬ ConsistentAnswers`，且 `singleQuerySim true` 的 dock **失效**（`¬ DockEq`）——
  这就是「payload 不同时必须额外假设 `O p = O q`」的机检读数；`diff_payload_answer_ne`
  说明这条假设推不出来。

零 `sorry`、零新 `axiom`；只新建本文件。
-/
import PvsNP.DockSingleQuery

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

namespace PvsNP
namespace OracleSimSpace

open Polynomial

/-! ## §1 至多两次查询，与「答案彼此相同」 -/

/-- **至多查询两次**：窗口 `[0, T)` 内状态为 `ask` 的时刻都落在 `{t₁, t₂}` 里。
（比「至多一次」宽一格；`atMostTwo_of_atMostOne` 说明后者是特例。） -/
def QueriesAtMostTwo {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool) (T : ℕ) : Prop :=
  ∃ t₁ t₂ : ℕ, ∀ t < T,
    (V.orun A t (V.oinit x)).cfg.state = V.ask → t = t₁ ∨ t = t₂

/-- **答案彼此相同**：窗口内任意两次提问交出的答案相等。两次 payload 不同时，
这条就是 `O p = O q`；它是 dock 切片要显式钉住的内容（见 §5 的 `≠` 读数）。 -/
def ConsistentAnswers {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool) (T : ℕ) : Prop :=
  ∀ t₁ t₂ : ℕ, t₁ < T → t₂ < T →
    (V.orun A t₁ (V.oinit x)).cfg.state = V.ask →
    (V.orun A t₂ (V.oinit x)).cfg.state = V.ask →
    A ((V.orun A t₁ (V.oinit x)).buf) = A ((V.orun A t₂ (V.oinit x)).buf)

/-- 至多一次 ⇒ 至多两次（单查询类是本文件的特例）。 -/
theorem atMostTwo_of_atMostOne {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool) (T : ℕ)
    (h : QueriesAtMostOne V A x T) : QueriesAtMostTwo V A x T := by
  classical
  by_cases hex : ∃ t, t < T ∧ (V.orun A t (V.oinit x)).cfg.state = V.ask
  · obtain ⟨s, hs, hsa⟩ := hex
    exact ⟨s, s, fun t ht hta => Or.inl (h t s ht hs hta hsa)⟩
  · push Not at hex
    exact ⟨0, 0, fun t ht hta => absurd hta (hex t ht)⟩

/-- 同一位 `b`（`UniformAnswer`）⇒ 答案彼此相同。 -/
theorem consistent_of_uniform {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool) (T : ℕ) (b : Bool)
    (h : UniformAnswer V A x T b) : ConsistentAnswers V A x T :=
  fun t₁ t₂ h1 h2 ha1 ha2 => by rw [h t₁ h1 ha1, h t₂ h2 ha2]

/-- 所有提问的 payload 都等于同一个 `w` ⇒ 答案彼此相同（payload 相同时**不需要**
任何额外假设；这正是 `≠` 一侧要打掉的对称说法）。 -/
theorem consistent_of_payload_eq {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool) (T : ℕ) (w : List Bool)
    (hw : ∀ t < T, (V.orun A t (V.oinit x)).cfg.state = V.ask →
      (V.orun A t (V.oinit x)).buf = w) : ConsistentAnswers V A x T :=
  fun t₁ t₂ h1 h2 ha1 ha2 => by rw [hw t₁ h1 ha1, hw t₂ h2 ha2]

/-- 答案彼此相同 + 至少问过一次 ⇒ 存在一位 `b` 使所有提问都答 `b`。
⚠️ 这个 `b` 依赖 `x`（是「第一次提问的 payload 的答案」），所以它**不能**直接当
`SimFamily` 的固定参数；dock 的切片因此把 `b` 写成数据（`UniformAnswer` 里的那一位）。 -/
theorem uniform_of_consistent {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool) (T : ℕ)
    (hc : ConsistentAnswers V A x T)
    (hex : ∃ s, s < T ∧ (V.orun A s (V.oinit x)).cfg.state = V.ask) :
    ∃ b : Bool, UniformAnswer V A x T b := by
  obtain ⟨s, hs, hsa⟩ := hex
  exact ⟨A ((V.orun A s (V.oinit x)).buf),
    fun t ht hta => hc t s ht hs hta hsa⟩

/-! ## §2 主定理：至多两次查询 ⇒ dock -/

/-- **主定理**：`QueriesAtMostTwo ∧ UniformAnswer ∧ TimelyHalt` ⇒ `FinalStateDockOn`。
证明与 `dock_singleQuery` 同一条路：`overrideAsk V b` 编译成无 oracle 的 TM，
`overrideAsk_run_eq_orun` 逐时刻对接（只吃 `UniformAnswer`），`dock_of_traj_and_halt`
收口。`QueriesAtMostTwo` 是**机器类的界定**（§4 的实例都逐条验证它），它不进这条
轨迹对接的证明——把这一点显式写出来，免得读者以为哪里偷藏了一步。 -/
theorem dock_twoQuery (A : List Bool → Bool) (s : ℕ → ℕ)
    (b : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Bool) :
    FinalStateDockOn A s (singleQuerySim b)
      (fun k m V p x => QueriesAtMostTwo V A x (p.eval x.length) ∧
        UniformAnswer V A x (p.eval x.length) (b k m V p) ∧
        TimelyHalt V A x (p.eval x.length)) := by
  intro k m V p x hp
  obtain ⟨-, hU, hH⟩ := hp
  exact dock_of_traj_and_halt V (overrideAsk V (b k m V p)) A p x (ddEval k m V p)
    rfl rfl
    (fun t ht => overrideAsk_run_eq_orun V A x (b k m V p) (p.eval x.length) hU t ht)
    hH (ddEval_spec k m V p x)

/-! ## §3 两台两查询的机器与 5 步轨迹

**为什么 `k = 4` 不够**（`QueryCacheSemantics` 的 `twoQueryTM` 是 `k = 4`，但它从不
停机，进不了 `TimelyHalt` 切片）：这个模型只有一个 `ask` 状态、一对全局 `yes / no`；
要问第二次就必须让 `yes = no = 续态`（否则走 `no` 支的那次不会回到 `ask`），于是
「起点 / `ask` / 续态 / 接受 / 拒绝」是五个不同的角色，`k = 4` 只能让
`accept = reject` 或让 `start` 落进停机态，两者都把「两次查询」退化掉。所以下面的
非空实例是 `k = 5`（同 payload，最省）与 `k = 6`（不同 payload，多一个 `yes ≠ no` 的
分支态）。 -/

/-- 固定输入 `[true, false]`：第一格符号 `1`、第二格 `0`，用来让「第二次查询落在
不同的格子上」这件事可判定（`δ` 看头符号 `a` 分叉，见 `sameAskTM` 的 `q = 2` 支）。 -/
def xTF : List Bool := [true, false]

/-- **同一 payload 的两查询机**：`0 → 1(ask) → 2 → 1(ask) → 2 → 4(accept)`；
`yes = no = 2`（应答不影响轨迹），`wr` 在 `0`、`2` 都写 `true`，所以两次 payload 都是
`[true]`。`q = 2` 时看头符号：`1`（输入首格 `true`）就右移再问，`0`（第二格 `false`）
就收在 `accept = 4`。 -/
def sameAskTM : OTM (Fin 5) (Fin 2) where
  start := 0
  accept := 3
  reject := 4
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a =>
    if q = 0 then (1, a, Dir.stay)
    else if q = 2 then (if a = 1 then (1, a, Dir.right) else (3, a, Dir.stay))
    else (q, a, Dir.stay)
  ask := 1
  yes := 2
  no := 2
  wr := fun q _ => if q = 0 then some true else if q = 2 then some true else none

/-- **两次 payload 不同的两查询机**：`0 → 1(ask) → 2 → 1(ask) → 3/2`；
`yes = 2`、`no = 3`，`wr` 在 `0` 写 `true`、在 `2` 写 `false`，所以第一次 payload
`[true]`、第二次 `[false]`。`q = 3` 一律进 `reject = 7`；`q = 2` 看头符号：`1` 就右移
再问、`0` 就收在 `accept = 6`。 -/
def divergeAskTM : OTM (Fin 6) (Fin 2) where
  start := 0
  accept := 4
  reject := 5
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a =>
    if q = 0 then (1, a, Dir.stay)
    else if q = 2 then (if a = 1 then (1, a, Dir.right) else (4, a, Dir.stay))
    else if q = 3 then (5, a, Dir.stay)
    else (q, a, Dir.stay)
  ask := 1
  yes := 2
  no := 3
  wr := fun q _ => if q = 0 then some true else if q = 2 then some false else none

/-- 恒真 oracle（两次答案都是 `true`，故 `ConsistentAnswers` 成立）。 -/
def constTrue : List Bool → Bool := fun _ => true

/-- 只认 `[true]` 的 oracle：`A [true] = true`、`A [false] = false`（两次答案**不同**）。 -/
def isTrueOracle : List Bool → Bool := fun w => decide (w = [true])

-- 轨迹机检：状态与缓冲逐步算出（`decide` 直接跑 `orun`）
example : (sameAskTM.orun constTrue 1 (sameAskTM.oinit xTF)).cfg.state = (1 : Fin 5) := by decide
example : (sameAskTM.orun constTrue 2 (sameAskTM.oinit xTF)).cfg.state = (2 : Fin 5) := by decide
example : (sameAskTM.orun constTrue 3 (sameAskTM.oinit xTF)).cfg.state = (1 : Fin 5) := by decide
example : (sameAskTM.orun constTrue 4 (sameAskTM.oinit xTF)).cfg.state = (2 : Fin 5) := by decide
example : (sameAskTM.orun constTrue 5 (sameAskTM.oinit xTF)).cfg.state = (3 : Fin 5) := by decide
example : (sameAskTM.orun constTrue 1 (sameAskTM.oinit xTF)).buf = [true] := by decide
example : (sameAskTM.orun constTrue 3 (sameAskTM.oinit xTF)).buf = [true] := by decide
example : (divergeAskTM.orun isTrueOracle 3 (divergeAskTM.oinit xTF)).cfg.state = (1 : Fin 6) := by decide
example : (divergeAskTM.orun isTrueOracle 5 (divergeAskTM.oinit xTF)).cfg.state = (5 : Fin 6) := by decide
example : (divergeAskTM.orun constTrue 5 (divergeAskTM.oinit xTF)).cfg.state = (4 : Fin 6) := by decide
example : (divergeAskTM.orun isTrueOracle 3 (divergeAskTM.oinit xTF)).buf = [false] := by decide

/-! ## §4 非空实例 -/

/-- **实例一（两次同一 payload）**：`sameAskTM`，输入 `[true,false]`，恒定 oracle
`constTrue`、位 `b = true`，`p = 5`：两次 payload 都是 `[true]`，`QueriesAtMostTwo`
（`1, 3`）、`UniformAnswer`、`TimelyHalt`（第 5 步落在 `accept = 4`）全部机检。 -/
theorem dock_instance_samePayload :
    DockEq constTrue (singleQuerySim (fun _ _ _ _ => true)) 5 2 sameAskTM 5 xTF := by
  refine dock_twoQuery constTrue (fun _ => 0) (fun _ _ _ _ => true) 5 2 sameAskTM 5 xTF
    ⟨?_, ?_, ?_⟩
  · refine ⟨1, 3, ?_⟩
    intro t ht ha
    have ht5 : t < 5 := by simpa using ht
    interval_cases t
    · exact absurd ha (by decide)
    · decide
    · exact absurd ha (by decide)
    · decide
    · exact absurd ha (by decide)
  · intro t ht ha
    have ht5 : t < 5 := by simpa using ht
    interval_cases t
    · exact absurd ha (by decide)
    · decide
    · exact absurd ha (by decide)
    · decide
    · exact absurd ha (by decide)
  · rw [show ((5 : ℕ[X]).eval xTF.length) = 5 from by simp]
    show sameAskTM.toTM.halted ((sameAskTM.orun constTrue 5 (sameAskTM.oinit xTF)).cfg)
    decide

/-- **实例二（两次 payload 不同，但在 `ConsistentAnswers` 下）**：`divergeAskTM`，
恒定 oracle `constTrue` 使 `A [true] = A [false] = true`，故两次 payload `[true]`、
`[false]` 交出**同一答案**（`ConsistentAnswers`，由 `consistent_of_uniform` 得到）。
`p = 5` 上 dock 成立，第 5 步落在 `accept = 6`。 -/
theorem dock_instance_diffPayload_consistent :
    DockEq constTrue (singleQuerySim (fun _ _ _ _ => true)) 6 2 divergeAskTM 5 xTF := by
  refine dock_twoQuery constTrue (fun _ => 0) (fun _ _ _ _ => true) 6 2 divergeAskTM 5 xTF
    ⟨?_, ?_, ?_⟩
  · refine ⟨1, 3, ?_⟩
    intro t ht ha
    have ht5 : t < 5 := by simpa using ht
    interval_cases t
    · exact absurd ha (by decide)
    · decide
    · exact absurd ha (by decide)
    · decide
    · exact absurd ha (by decide)
  · intro t ht ha
    have ht5 : t < 5 := by simpa using ht
    interval_cases t
    · exact absurd ha (by decide)
    · decide
    · exact absurd ha (by decide)
    · decide
    · exact absurd ha (by decide)
  · rw [show ((5 : ℕ[X]).eval xTF.length) = 5 from by simp]
    show divergeAskTM.toTM.halted ((divergeAskTM.orun constTrue 5 (divergeAskTM.oinit xTF)).cfg)
    decide

/-- 实例二的 `ConsistentAnswers` 读数（两次 payload 不同、答案相同）。 -/
theorem diffPayload_consistent : ConsistentAnswers divergeAskTM constTrue xTF 5 := by
  refine consistent_of_uniform divergeAskTM constTrue xTF 5 true ?_
  intro t ht ha
  interval_cases t
  · exact absurd ha (by decide)
  · decide
  · exact absurd ha (by decide)
  · decide
  · exact absurd ha (by decide)

/-! ## §5 `≠`：去掉 `ConsistentAnswers` 后 dock 失效 -/

/-- `[true] ≠ [false]`（这是 §5 反例的 payload 对）。 -/
theorem payload_ne : ([true] : List Bool) ≠ [false] := by decide

/-- 已有的 `diff_payload_answer_ne` 机检：payload 不同**推不出**答案相同——
存在 oracle 让它们答得不一样。这正是 `ConsistentAnswers` 不能省的原因。 -/
theorem diff_payload_oracle_ne :
    ∃ O : List Bool → Bool, O [true] ≠ O [false] :=
  diff_payload_answer_ne payload_ne

/-- 反例 oracle 下两次答案**不同**，故 `ConsistentAnswers` 不成立。 -/
theorem diverge_not_consistent : ¬ ConsistentAnswers divergeAskTM isTrueOracle xTF 5 := by
  intro h
  have h13 := h 1 3 (by decide) (by decide) (by decide) (by decide)
  revert h13
  decide

/-- 更强的读数：`isTrueOracle` 下**没有**任何一位 `b` 能让两次提问都答 `b`
（故这个 `(V, A, x, T)` 根本进不了 `dock_twoQuery` 的切片；`ConsistentAnswers`
失败正是原因）。 -/
theorem diverge_no_uniform :
    ¬ ∃ b : Bool, UniformAnswer divergeAskTM isTrueOracle xTF 5 b :=
  fun ⟨b, h⟩ => diverge_not_consistent (consistent_of_uniform _ _ _ _ b h)

/-- `configCount 6 2 S ≥ 5`（反例里「跑满 `configCount` 步」已在第 5 步停机，只需这条下界）。 -/
theorem configCount_six_two_ge (S : ℕ) : 5 ≤ configCount 6 2 S := by
  unfold configCount
  change 5 ≤ 6 * (S + 1) * 3 ^ S + 1
  have h3 : (0 : ℕ) < 3 ^ S := pow_pos (by norm_num) S
  have hm : 6 * (S + 1) * 1 ≤ 6 * (S + 1) * 3 ^ S :=
    Nat.mul_le_mul_left (6 * (S + 1)) (by omega)
  have h8 : 6 ≤ 6 * (S + 1) * 3 ^ S := le_trans (by omega) hm
  omega

/-- **去掉 `ConsistentAnswers` 后 dock 不成立**：`isTrueOracle` 下两次查询答 `true` / `false`，
而模拟器把两次都按 `b = true` 跳转，于是第二次走 `yes = 2` 收在 `accept = 6`，
被模拟的机器走 `no = 3` 收在 `reject = 7` —— 终点接受性相反，`DockEq` 失败。 -/
theorem dock_fails_without_consistent :
    ¬ DockEq isTrueOracle (singleQuerySim (fun _ _ _ _ => true)) 6 2 divergeAskTM 5 xTF := by
  intro h
  have hhalt : (overrideAsk divergeAskTM true).halted
      ((overrideAsk divergeAskTM true).run 5 ((overrideAsk divergeAskTM true).init xTF)) := by
    decide
  have hcc : 5 ≤ configCount 6 2 (xTF.length ^ ddEval 6 2 divergeAskTM 5
      + ddEval 6 2 divergeAskTM 5) := configCount_six_two_ge _
  have hrun := run_stable_cfg (overrideAsk divergeAskTM true) hhalt hcc
  have h' : ((overrideAsk divergeAskTM true).run 5
      ((overrideAsk divergeAskTM true).init xTF)).state
      = (overrideAsk divergeAskTM true).accept ↔
      (divergeAskTM.orun isTrueOracle ((5 : ℕ[X]).eval xTF.length)
        (divergeAskTM.oinit xTF)).cfg.state = divergeAskTM.accept := by
    rw [← hrun]
    exact h
  have hL : ((overrideAsk divergeAskTM true).run 5
      ((overrideAsk divergeAskTM true).init xTF)).state
      = (overrideAsk divergeAskTM true).accept := by decide
  have hR : (divergeAskTM.orun isTrueOracle ((5 : ℕ[X]).eval xTF.length)
      (divergeAskTM.oinit xTF)).cfg.state ≠ divergeAskTM.accept := by
    rw [show ((5 : ℕ[X]).eval xTF.length) = 5 from by simp]
    decide
  exact hR (h'.mp hL)

/-! ## §6 数值与公理审计 -/

-- 两条具体读数：`configCount 6 2 5 = 6 * 6 * 3^5 + 1`，`configCount 5 2 5` 同理
example : configCount 6 2 5 = 6 * 6 * 243 + 1 := by decide
example : configCount 5 2 5 = 5 * 6 * 243 + 1 := by decide
example : configCount 10 2 5 ≠ configCount 6 2 5 := by decide

#print axioms dock_twoQuery
#print axioms atMostTwo_of_atMostOne
#print axioms consistent_of_uniform
#print axioms uniform_of_consistent
#print axioms dock_instance_samePayload
#print axioms dock_instance_diffPayload_consistent
#print axioms diffPayload_consistent
#print axioms diff_payload_oracle_ne
#print axioms diverge_not_consistent
#print axioms diverge_no_uniform
#print axioms dock_fails_without_consistent

end OracleSimSpace
end PvsNP
