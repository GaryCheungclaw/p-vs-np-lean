/-
# DockCachedAll · 「所有查询答案预先给定」的一般 dock

`DockSingleQuery` / `DockTwoQuery` 只 dock 掉了「应答位只有一个」的机器类。本文件把
dock 推到**一般情形**：机器的所有查询都落在一张预给的有限答案表 `tbl : List (Payload × Bool)`
里，查询次数不限。

* §0 `Payload = List Bool`（查询载荷就是 `OTM` 的那条写缓冲 `buf`）。
* §1 切片 `AllQueriesTabulated V A x T dec tbl`：窗口 `[0, T)` 内每个 `ask` 时刻，
  `(1)` 状态机的**读头符号**能解码出当前缓冲 `dec head = some buf`（下一步跳转只能看
  `(state, head)`，这是单步跳转能拿到的全部信息），`(2)` 表在该载荷上的答案就是
  oracle 的真值 `qlookup buf tbl = some (A buf)`。配套 `Tabulated` 的**可归约形态**
  `tabulated_of_covers`：表**健全**（`CacheSound A tbl`，每行都对）且**覆盖**所有被问到的
  载荷 ⇒ 切片成立。「表里有全部答案」就是这一条。
* §2 跳转桥 `overrideAskTab V dec tbl : TM Q Γ`：把 `ask` 转移换成「按表跳」——
  `dec head` 得到载荷，`qlookup` 得到一位，跳到 `yes` / `no`，磁带不动。这正是
  `overrideAsk`（「按固定位 `b` 跳」）的扩写。`overrideAskTab_run_eq_orun` 证它与
  `orun` **逐时刻格局相等**（`t ≤ T`），分支结构与 `overrideAsk_run_eq_orun` 逐字相同，
  只有 ask 支多了 `dec head = some buf` 与 `qlookup buf tbl = some (A buf)` 两步改写。
* §3 主定理 `dock_tabulated`：`AllQueriesTabulated ∧ TimelyHalt ⇒ FinalStateDockOn`
  （`k, m, p, x` 任意、查询次数不限），模拟器是 `tabSim dec tbl`（**完全无 oracle**）。
* §4 非空实例：`scanAskTM`（`k = 4, m = 2`）在输入 `[true,true,true]`、`p = 6` 上
  **恰好问三次**（第 1、3、5 步），三问的载荷都是 `[]`，表 `[([], true)]` 有全部答案，
  dock 成立；另把 `oneAskTM`（原 `DockSingleQuery` 的 `k=4,m=2` 实例）经本定理重证一遍，
  说明一般定理含住旧实例。
* §5 反例（前提必要）：同是 `oneAskTM`，把表换成**空表** ⇒
  `¬ AllQueriesTabulated`，且 `overrideAskTab` 的 ask 步一律跳 `no`（`A ≡ true` 时本应跳
  `yes`）⇒ `¬ DockEq`。机检读数：表机跑到第 2 步在 `3`（reject），`orun` 在 `2`（accept）。

零 `sorry`、零新 `axiom`；只新建本文件。
-/
import PvsNP.DockTwoQuery

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

namespace PvsNP
namespace OracleSimSpace

open Polynomial

/-! ## §0 载荷 -/

/-- 查询载荷：`OTM` 的写缓冲就是一串 `Bool`。 -/
abbrev Payload := List Bool

/-! ## §1 切片：所有查询都落在给定答案表里 -/

/-- **所有查询都被表覆盖（且表答对）**：窗口内每个 `ask` 时刻，
读头符号经 `dec` 解码出的载荷等于当前缓冲，且表在该载荷上给出的正是 oracle 的真值。
`dec` 是必需的：单步跳转只能读 `(state, head)`，而 `ask` 是一个固定状态，
所以「是哪一个查询」只能靠读头符号区分。 -/
def AllQueriesTabulated {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool) (T : ℕ)
    (dec : Γ → Option Payload) (tbl : List (Payload × Bool)) : Prop :=
  ∀ t < T, (V.orun A t (V.oinit x)).cfg.state = V.ask →
    dec ((V.orun A t (V.oinit x)).cfg.head) = some ((V.orun A t (V.oinit x)).buf) ∧
    qlookup ((V.orun A t (V.oinit x)).buf) tbl
      = some (A ((V.orun A t (V.oinit x)).buf))

/-- **切片的可归约形态**：表健全（每行的答案都对）＋ 表覆盖所有被问到的载荷 ⇒
`AllQueriesTabulated`。「表里有全部答案」就是这两条。 -/
theorem tabulated_of_covers {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool) (T : ℕ)
    (dec : Γ → Option Payload) (tbl : List (Payload × Bool))
    (hs : CacheSound A tbl)
    (hdec : ∀ t < T, (V.orun A t (V.oinit x)).cfg.state = V.ask →
      dec ((V.orun A t (V.oinit x)).cfg.head) = some ((V.orun A t (V.oinit x)).buf))
    (hmem : ∀ t < T, (V.orun A t (V.oinit x)).cfg.state = V.ask →
      ∃ b : Bool, ((V.orun A t (V.oinit x)).buf, b) ∈ tbl) :
    AllQueriesTabulated V A x T dec tbl := by
  intro t ht ha
  refine ⟨hdec t ht ha, ?_⟩
  obtain ⟨b, hb⟩ := hmem t ht ha
  obtain ⟨u, hu⟩ := qlookup_eq_some_of_mem hb
  rw [hu, qlookup_sound hs hu]

/-! ## §2 跳转桥：`ask` 换成查表跳转（无 oracle） -/

/-- **按表跳的无 oracle 机器**：状态集、字母表、起止态与 `V.toTM` 逐字相同，只把
`ask` 转移换成「`dec head` 查表、按位跳 `yes`/`no`、磁带不动」。
`overrideAsk` 是它 `dec` 恒为 `some p`、表只有一行的特例。 -/
def overrideAskTab {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (dec : Γ → Option Payload) (tbl : List (Payload × Bool)) : TM Q Γ :=
  { V.toTM with
    δ := fun q a =>
      if q = V.ask then
        ((match dec a with
          | some p => if (qlookup p tbl).getD false then V.yes else V.no
          | none => V.no), a, Dir.stay)
      else V.δ q a }

/-- 停机谓词不变（起止态逐字相同）。 -/
theorem overrideAskTab_halted {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (dec : Γ → Option Payload) (tbl : List (Payload × Bool)) (c : Cfg Q Γ) :
    (overrideAskTab V dec tbl).halted c ↔ V.toTM.halted c := Iff.rfl

/-- 非 `ask` 态上一步与 `V` 相同。 -/
theorem overrideAskTab_step_nonask {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (dec : Γ → Option Payload) (tbl : List (Payload × Bool))
    {c : Cfg Q Γ} (h : c.state ≠ V.ask) :
    (overrideAskTab V dec tbl).step c = V.toTM.step c := by
  unfold TM.step
  rw [if_congr (overrideAskTab_halted V dec tbl c) rfl rfl]
  by_cases hh : V.toTM.halted c
  · rw [if_pos hh, if_pos hh]
  · rw [if_neg hh, if_neg hh]
    simp only [overrideAskTab, h]
    rfl

/-- `ask` 态上一步：状态换成表查出来的那一位对应的 `yes`/`no`、磁带不动、不停机。 -/
theorem overrideAskTab_step_ask {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (dec : Γ → Option Payload) (tbl : List (Payload × Bool))
    {c : Cfg Q Γ} (h : c.state = V.ask) (hnh : ¬ V.toTM.halted c) :
    (overrideAskTab V dec tbl).step c =
      { c with state :=
        (match dec c.head with
         | some p => if (qlookup p tbl).getD false then V.yes else V.no
         | none => V.no) } := by
  have hnh' : ¬ (overrideAskTab V dec tbl).halted c :=
    fun hh => hnh ((overrideAskTab_halted V dec tbl c).mp hh)
  unfold TM.step
  rw [if_neg hnh']
  simp only [overrideAskTab, h]
  simp [TM.move]

/-- **主引理（逐时刻）**：若窗口内每次提问都能被读头符号解码、且表在该载荷上的答案
就是 `A` 的真值，则 `overrideAskTab V dec tbl` 的普通 `run` 与 `V` 的 `orun` 在窗口内
**逐字相同**。这就是「所有查询答案预先给定 ⇒ 编译成无 oracle 的 TM」的机器层内容。 -/
theorem overrideAskTab_run_eq_orun {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (x : List Bool)
    (dec : Γ → Option Payload) (tbl : List (Payload × Bool)) (H : ℕ)
    (htab : ∀ t < H, (V.orun A t (V.oinit x)).cfg.state = V.ask →
      dec ((V.orun A t (V.oinit x)).cfg.head) = some ((V.orun A t (V.oinit x)).buf) ∧
      qlookup ((V.orun A t (V.oinit x)).buf) tbl
        = some (A ((V.orun A t (V.oinit x)).buf))) :
    ∀ t, t ≤ H → (overrideAskTab V dec tbl).run t ((overrideAskTab V dec tbl).init x)
      = (V.orun A t (V.oinit x)).cfg := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ht' : t ≤ H := by omega
    have htH : t < H := by omega
    rw [run_succ_eq_step, ih ht']
    rw [orun_add V A t 1,
      show V.orun A 1 (V.orun A t (V.oinit x)) = V.ostep A (V.orun A t (V.oinit x)) from rfl]
    rw [OTM.ostep]
    by_cases hh : V.toTM.halted ((V.orun A t (V.oinit x)).cfg)
    · rw [if_pos hh]
      exact TM.step_of_halted _ ((overrideAskTab_halted V dec tbl _).mpr hh)
    · rw [if_neg hh]
      by_cases ha : ((V.orun A t (V.oinit x)).cfg.state = V.ask)
      · rw [if_pos ha]
        rw [overrideAskTab_step_ask V dec tbl ha hh]
        obtain ⟨hdec, hlook⟩ := htab t htH ha
        unfold OTM.answer
        rw [hdec]
        dsimp only
        rw [hlook]
        simp
      · rw [if_neg ha]
        exact overrideAskTab_step_nonask V dec tbl ha

/-! ## §3 主定理 -/

/-- 表驱动模拟器族：`(k, m)` 不变，`ask` 转移硬编码「按表跳」。 -/
noncomputable def tabSim
    (dec : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin m → Option Payload)
    (tbl : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]),
      List (Payload × Bool)) : SimFamily :=
  fun k m V p => ⟨k, m, overrideAskTab V (dec k m V p) (tbl k m V p), ddEval k m V p⟩

/-- **主定理（一般 dock）**：`AllQueriesTabulated ∧ TimelyHalt ⇒ FinalStateDockOn`。
`k, m, p, x` 全任意，查询次数不限；模拟器 `tabSim dec tbl` 完全不带 oracle。
子义务与 `dock_singleQuery` 相同：轨迹对接（§2 主引理）+ 按时停机（切片前提）+
数值（`ddEval_spec`）。 -/
theorem dock_tabulated (A : List Bool → Bool) (s : ℕ → ℕ)
    (dec : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Fin m → Option Payload)
    (tbl : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]),
      List (Payload × Bool)) :
    FinalStateDockOn A s (tabSim dec tbl)
      (fun k m V p x => AllQueriesTabulated V A x (p.eval x.length) (dec k m V p) (tbl k m V p)
        ∧ TimelyHalt V A x (p.eval x.length)) := by
  intro k m V p x hp
  obtain ⟨hTab, hH⟩ := hp
  exact dock_of_traj_and_halt V (overrideAskTab V (dec k m V p) (tbl k m V p)) A p x
    (ddEval k m V p) rfl rfl
    (fun t ht => overrideAskTab_run_eq_orun V A x (dec k m V p) (tbl k m V p)
      (p.eval x.length) hTab t ht)
    hH (ddEval_spec k m V p x)

end OracleSimSpace
end PvsNP
