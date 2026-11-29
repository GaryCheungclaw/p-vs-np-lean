import PvsNP.ChainWire
import PvsNP.HSemAssembly

/-!
# T17 · `DeviceLayer` 实例：(a) 内容无关前缀机 `x ↦ 1^n`

`HSemAssembly.DeviceLayer` 的唯一缺口拆成三小件：

* **(a) 内容无关前缀**：`x`（任意位串）→ 「链入口形」`homeAt (Sum.inl q) 1^n`
  （再 0 步重贴成 `zoneTM2` 的入口 `⟨inr (g (t+1)), [none], some true, pack 1^{n-1}⟩`）；
* (b) 数值拟合 `q.eval n = n + 2(t+1)`（显式参数，见 `deviceLayer_param`）；
* (c) 分段 δ + codec（下一段）。

本文件交付 **(a) 完整版**：`prefixTM`（4 个内部态，`O(n)` 步、一次右扫 + 一次左回），
主定理 `prefix_run`：`init x` 用 `2|x|+1` 步（`x = []` 时 1 步）到达
`homeAt (Sum.inl q) (replicate |x| true)`；`prefix_zone_entry`：同一落点重贴状态即
`zoneTM2` 的入口。判据：零 sorry / admit。

机器的想法（和 `ShiftOne` 同一套路）：位置 0 那格**擦成空白当唯一路标**，
右扫把每个内容格写成 `some true`，扫到右端空白再写一个 `true` 后左回；
左回沿途全非空白，碰到唯一空白（位置 0）就右移一格 —— 正好落在「左文 `[none]`、
头在第 1 格」的在家形。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace DevPrefix

open TM
open PvsNP.CandZone

variable {Q : Type} [DecidableEq Q]

/-! ## 1. 状态与转移表 -/

/-- 前缀机内部状态。 -/
inductive PS where
  /-- 起步：头在第 0 格，擦成空白、右移。 -/
  | p1
  /-- 右扫：把每格写成 `some true`、右移。 -/
  | w
  /-- 左回：碰到唯一空白（位置 0）就右移一格进「在家」。 -/
  | back
  /-- 永不进入（`reject` 占位）。 -/
  | rej
  deriving DecidableEq

/-- 转移表。`q` = 「在家」状态（进去就停机）。 -/
def pδ (q : Q) : Q ⊕ PS → Option Bool → (Q ⊕ PS) × Option Bool × Dir
  | Sum.inr .p1, none => (Sum.inl q, none, Dir.right)
  | Sum.inr .p1, some _ => (Sum.inr .w, none, Dir.right)
  | Sum.inr .w, some _ => (Sum.inr .w, some true, Dir.right)
  | Sum.inr .w, none => (Sum.inr .back, some true, Dir.left)
  | Sum.inr .back, none => (Sum.inl q, none, Dir.right)
  | Sum.inr .back, some b => (Sum.inr .back, some b, Dir.left)
  | Sum.inl _, a => (Sum.inl q, a, Dir.stay)
  | Sum.inr .rej, a => (Sum.inr .rej, a, Dir.stay)

/-- **内容无关前缀机**：`init x` → 「位置 0 空白、位置 1 起全是 `true`」的在家形。 -/
def prefixTM (q : Q) : TM (Q ⊕ PS) (Option Bool) where
  start := Sum.inr .p1
  accept := Sum.inl q
  reject := Sum.inr .rej
  blank := none
  inp := some
  δ := pδ q

omit [DecidableEq Q] in
theorem prefixTM_accept (q : Q) : (prefixTM q).accept = Sum.inl q := rfl

/-! ## 2. 单步展开 -/

theorem run_succ (q : Q) (k : ℕ) (c : Cfg (Q ⊕ PS) (Option Bool)) :
    (prefixTM q).run (k + 1) c = (prefixTM q).run k ((prefixTM q).step c) := rfl

theorem run_one (q : Q) (c : Cfg (Q ⊕ PS) (Option Bool)) :
    (prefixTM q).run 1 c = (prefixTM q).step c := rfl

theorem p1_step_nil (q : Q) (P : List (Option Bool)) :
    (prefixTM q).step ⟨Sum.inr PS.p1, P, none, []⟩ = ⟨Sum.inl q, none :: P, none, []⟩ := by
  simp [TM.step, TM.halted, prefixTM, pδ, TM.move]

theorem p1_step_end (q : Q) (P : List (Option Bool)) (b : Bool) :
    (prefixTM q).step ⟨Sum.inr PS.p1, P, some b, []⟩ = ⟨Sum.inr PS.w, none :: P, none, []⟩ := by
  simp [TM.step, TM.halted, prefixTM, pδ, TM.move]

theorem p1_step_cons (q : Q) (P : List (Option Bool)) (b b1 : Bool) (R : List (Option Bool)) :
    (prefixTM q).step ⟨Sum.inr PS.p1, P, some b, some b1 :: R⟩
      = ⟨Sum.inr PS.w, none :: P, some b1, R⟩ := by
  simp [TM.step, TM.halted, prefixTM, pδ, TM.move]

theorem w_step_cons (q : Q) (P : List (Option Bool)) (b b1 : Bool) (R : List (Option Bool)) :
    (prefixTM q).step ⟨Sum.inr PS.w, P, some b, some b1 :: R⟩
      = ⟨Sum.inr PS.w, some true :: P, some b1, R⟩ := by
  simp [TM.step, TM.halted, prefixTM, pδ, TM.move]

theorem w_step_end (q : Q) (P : List (Option Bool)) (b : Bool) :
    (prefixTM q).step ⟨Sum.inr PS.w, P, some b, []⟩
      = ⟨Sum.inr PS.w, some true :: P, none, []⟩ := by
  simp [TM.step, TM.halted, prefixTM, pδ, TM.move]

theorem w_finish_cons (q : Q) (p : Option Bool) (P : List (Option Bool)) :
    (prefixTM q).step ⟨Sum.inr PS.w, p :: P, none, []⟩
      = ⟨Sum.inr PS.back, P, p, some true :: []⟩ := by
  simp [TM.step, TM.halted, prefixTM, pδ, TM.move]

theorem back_step_cons (q : Q) (p : Option Bool) (P : List (Option Bool)) (b : Bool)
    (R : List (Option Bool)) :
    (prefixTM q).step ⟨Sum.inr PS.back, p :: P, some b, R⟩
      = ⟨Sum.inr PS.back, P, p, some b :: R⟩ := by
  simp [TM.step, TM.halted, prefixTM, pδ, TM.move]

theorem back_step_nil (q : Q) (b : Bool) (R : List (Option Bool)) :
    (prefixTM q).step ⟨Sum.inr PS.back, [], some b, R⟩
      = ⟨Sum.inr PS.back, [], none, some b :: R⟩ := by
  simp [TM.step, TM.halted, prefixTM, pδ, TM.move]

theorem home_step (q : Q) (h : Option Bool) (t : List (Option Bool)) :
    (prefixTM q).step ⟨Sum.inr PS.back, [], none, h :: t⟩
      = ⟨Sum.inl q, [none], h, t⟩ := by
  simp [TM.step, TM.halted, prefixTM, pδ, TM.move]

/-! ## 3. 右扫（写 `true`）：`⟨w, P, some ub, pack fr⟩` → 左文全 `true`、头在右端空白

`fr.length + 1` 步：把 `some ub` 与 `pack fr` 全写成 `some true`（右移），
最后一步落在右端空白上（也写 `true`）。 -/

/-- 辅助：`replicate k a ++ [a] = replicate (k+1) a`。 -/
theorem replicate_append_self (a : Option Bool) (k : ℕ) :
    List.replicate k a ++ [a] = List.replicate (k + 1) a := by
  exact List.replicate_append_replicate (n := k) (m := 1) (a := a)

theorem w_run (q : Q) (P : List (Option Bool)) (ub : Bool) (fr : List Bool) :
    (prefixTM q).run (fr.length + 1) ⟨Sum.inr PS.w, P, some ub, PvsNP.Count.pack fr⟩
      = ⟨Sum.inr PS.w, List.replicate (fr.length + 1) (some true) ++ P, none, []⟩ := by
  induction fr generalizing P ub with
  | nil =>
    rw [show ([].length + 1 : ℕ) = 1 from rfl, run_one]
    simp [PvsNP.Count.pack_nil, w_step_end]
  | cons m fr ih =>
    rw [show ((m :: fr).length + 1 : ℕ) = (fr.length + 1) + 1 from by simp,
      run_succ, PvsNP.Count.pack_cons, w_step_cons,
      ih (P := some true :: P) (ub := m)]
    have key : List.replicate (fr.length + 1) (some true) ++ some true :: P
        = List.replicate (fr.length + 1 + 1) (some true) ++ P := by
      rw [show (some true :: P) = ([some true] : List (Option Bool)) ++ P from rfl,
        ← List.append_assoc, replicate_append_self]
    rw [key]

/-! ## 4. 左回：碰到位置 0 那格唯一空白就停 -/

theorem back_run (q : Q) (L : List (Option Bool)) (hb : Bool) (r : List (Option Bool))
    (hL : ∀ v ∈ L, v ≠ none) :
    (prefixTM q).run (L.length + 1) ⟨Sum.inr PS.back, L ++ [none], some hb, r⟩
      = ⟨Sum.inr PS.back, [], none, L.reverse ++ some hb :: r⟩ := by
  induction L generalizing hb r with
  | nil =>
    rw [show ([].length + 1 : ℕ) = 1 from rfl, run_one, List.nil_append,
      back_step_cons q none [] hb r]
    simp
  | cons p L ih =>
    cases p with
    | none => exact absurd rfl (hL none (by simp))
    | some pb =>
      have hL' : ∀ v ∈ L, v ≠ none := fun v hv => hL v (by simp [hv])
      rw [show (some pb :: L).length + 1 = (L.length + 1) + 1 from by simp,
        run_succ, List.cons_append,
        back_step_cons q (some pb) (L ++ [none]) hb r]
      rw [ih (hb := pb) (r := some hb :: r) hL']
      simp [List.reverse_cons, List.append_assoc]

/-! ## 5. 主定理：`init x` → 在家形 `homeAt (Sum.inl q) 1^n` -/

/-- 终点在 `accept`（`Sum.inl q`）⇒ 停机。 -/
theorem step_home (q : Q) (L r : List (Option Bool)) (a : Option Bool) :
    (prefixTM q).step ⟨Sum.inl q, L, a, r⟩ = ⟨Sum.inl q, L, a, r⟩ :=
  TM.step_of_halted _ (Or.inl rfl)

/-- **`prefix_run`（本文件 (a) 的主交付）**：任意 `x`，用 `2|x|+1` 步（`x = []` 时 1 步）
从裸 `init x` 到达「位置 0 空白、位置 1 起全是 `true`」的在家形。 -/
theorem prefix_run (q : Q) (x : List Bool) :
    (prefixTM q).run (if x = [] then 1 else 2 * x.length + 1) ((prefixTM q).init x)
      = EnumLoop.homeAt (Sum.inl q) (List.replicate x.length true) := by
  match x with
  | [] =>
    have h1 : (prefixTM q).run 1 ((prefixTM q).init [])
        = EnumLoop.homeAt (Sum.inl q) (List.replicate 0 true) := by
      show (prefixTM q).run 1 (⟨Sum.inr PS.p1, [], none, []⟩ : Cfg (Q ⊕ PS) (Option Bool)) = _
      rw [run_one, p1_step_nil]
      rfl
    simpa using h1
  | [b0] =>
    have h1 : (prefixTM q).run (2 * 1 + 1) ((prefixTM q).init [b0])
        = EnumLoop.homeAt (Sum.inl q) (List.replicate 1 true) := by
      show (prefixTM q).run (2 * 1 + 1)
        (⟨Sum.inr PS.p1, [], some b0, []⟩ : Cfg (Q ⊕ PS) (Option Bool)) = _
      rw [show 2 * 1 + 1 = 1 + (1 + 1) from rfl, TM.run_add, TM.run_add]
      simp only [run_one, p1_step_end, w_finish_cons, home_step,
        EnumLoop.homeAt_cons, List.replicate_one, PvsNP.Count.pack_nil]
    simpa using h1
  | b0 :: b1 :: rest =>
    have h1 : (prefixTM q).run (2 * (b0 :: b1 :: rest).length + 1)
        ((prefixTM q).init (b0 :: b1 :: rest))
        = EnumLoop.homeAt (Sum.inl q)
            (List.replicate (b0 :: b1 :: rest).length true) := by
      have harith : 2 * (b0 :: b1 :: rest).length + 1
          = 1 + ((rest.length + 1) + (1 + ((rest.length + 1) + 1))) := by
        simp only [List.length_cons]; ring
      -- 各段落点
      have hstep1 : (prefixTM q).step ((prefixTM q).init (b0 :: b1 :: rest))
          = (⟨Sum.inr PS.w, [none], some b1, PvsNP.Count.pack rest⟩ :
              Cfg (Q ⊕ PS) (Option Bool)) := by
        show (prefixTM q).step
          (⟨Sum.inr PS.p1, [], some b0, some b1 :: PvsNP.Count.pack rest⟩ :
            Cfg (Q ⊕ PS) (Option Bool)) = _
        exact p1_step_cons q [] b0 b1 (PvsNP.Count.pack rest)
      have hw := w_run q [none] b1 rest
      have hstep3 : (prefixTM q).step
            (⟨Sum.inr PS.w,
              List.replicate (rest.length + 1) (some true) ++ [none], none, []⟩ :
              Cfg (Q ⊕ PS) (Option Bool))
          = (⟨Sum.inr PS.back, List.replicate rest.length (some true) ++ [none],
              some true, some true :: []⟩ : Cfg (Q ⊕ PS) (Option Bool)) := by
        rw [List.replicate_succ]
        exact w_finish_cons q (some true) (List.replicate rest.length (some true) ++ [none])
      have hne : ∀ v ∈ List.replicate rest.length (some true), v ≠ none := by
        intro v hv
        obtain ⟨-, rfl⟩ := List.mem_replicate.mp hv
        simp
      have hbk : (prefixTM q).run (rest.length + 1)
            (⟨Sum.inr PS.back, List.replicate rest.length (some true) ++ [none],
              some true, some true :: []⟩ : Cfg (Q ⊕ PS) (Option Bool))
          = (⟨Sum.inr PS.back, [], none,
              (List.replicate rest.length (some true)).reverse ++ some true :: [some true]⟩ :
              Cfg (Q ⊕ PS) (Option Bool)) := by
        simpa [List.length_replicate] using
          back_run q (List.replicate rest.length (some true)) true [some true] hne
      have hright :
          (List.replicate rest.length (some true)).reverse ++ some true :: [some true]
            = some true :: List.replicate (rest.length + 1) (some true) := by
        rw [List.reverse_replicate]
        show List.replicate rest.length (some true) ++ List.replicate 2 (some true)
            = some true :: List.replicate (rest.length + 1) (some true)
        rw [List.replicate_append_replicate,
          show rest.length + 2 = (rest.length + 1) + 1 from by ring, List.replicate_succ]
      rw [harith, TM.run_add, TM.run_add, TM.run_add, TM.run_add]
      simp only [run_one]
      simp only [hstep1, hw, hstep3, hbk]
      rw [hright, home_step]
      rw [show (b0 :: b1 :: rest).length = (rest.length + 1) + 1 from by simp,
        List.replicate_succ, List.replicate_succ, EnumLoop.homeAt_cons]
      congr 1
      rw [List.replicate_succ]
      simp [PvsNP.Count.pack]
    simpa using h1

/-! ## 6. 接缝：在家形重贴状态 = `zoneTM2` 的入口（0 步）

`zoneTM2` 的入口是 `⟨inr (g (t+1)), [none], some true, pack (1^{n-1})⟩`；
`prefixTM` 的落点带子（`n ≥ 1`）逐字就是它，只差状态那格。 -/

/-- `prefixTM` 落点的格局（类型钉死，方便投影）。 -/
def homeCfg (q : Q) (n : ℕ) : Cfg (Q ⊕ PS) (Option Bool) :=
  EnumLoop.homeAt (Sum.inl q) (List.replicate n true)

/-- 落点的逐字形（`n ≥ 1`）：左文 `[none]`、头 `some true`、右文 `pack 1^{n-1}`。 -/
theorem homeCfg_eq (q : Q) (n : ℕ) (hn : 1 ≤ n) :
    homeCfg q n
      = ⟨Sum.inl q, [none], some true, PvsNP.Count.pack (List.replicate (n - 1) true)⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  show EnumLoop.homeAt (Sum.inl q) (List.replicate (k + 1) true) = _
  rw [List.replicate_succ]
  simp [EnumLoop.homeAt_cons]

/-- **接缝**：前缀落点的带子 + 状态重贴 = `zoneTM2` 的入口（0 步，`n ≥ 1`）。 -/
theorem prefix_zone_entry (q : Q) (t n : ℕ) (hn : 1 ≤ n) :
    ((⟨Sum.inr (WS.g (t + 1)), [none], some true,
        PvsNP.Count.pack (List.replicate (n - 1) true)⟩ : Cfg (Q ⊕ WS) (Option Bool))
      = ⟨Sum.inr (WS.g (t + 1)), (homeCfg q n).left, (homeCfg q n).head,
          (homeCfg q n).right⟩) := by
  rw [homeCfg_eq q n hn]

end DevPrefix

/-! ## 7. (b) 时间多项式：前缀 `2n+1`、链 `chainSteps n t` 都是 `n` 的多项式

链的步数 `chainSteps n t = 4n + 2tn + 2t² + 6t + 6`（`t` 固定，`n` 是变量）。
这正是 `DeviceLayer` 里 `tp` 要的「多项式上界」在 (b) 上的形式：
`q.eval n = n + 2(t+1)` 一旦成立（`t` 固定），链的段长就被 `C (2t²+6t+6) + C (4+2t) · X` 压住。 -/

namespace DevTime

open Polynomial

/-- 前缀步数被 `2X + 3` 压住（`x = []` 时 1 步也满足）。 -/
theorem prefix_time_poly (x : List Bool) :
    (if x = [] then 1 else 2 * x.length + 1)
      ≤ ((Polynomial.C 2 * Polynomial.X + Polynomial.C 3 : ℕ[X])).eval x.length := by
  by_cases h : x = []
  · simp [h]
  · simp only [h, if_false]
    have : ((Polynomial.C 2 * Polynomial.X + Polynomial.C 3 : ℕ[X])).eval x.length
        = 2 * x.length + 3 := by simp
    omega

/-- **链段步数的多项式上界**（`t` 固定）：`chainSteps n t ≤ (2t²+6t+6) + (4+2t)·n`。 -/
theorem chainSteps_poly (t : ℕ) :
    ∃ tp : ℕ[X], ∀ n : ℕ, PvsNP.ChainWire.chainSteps n t ≤ tp.eval n := by
  refine ⟨Polynomial.C (2 * t * t + 6 * t + 6) + Polynomial.C (4 + 2 * t) * Polynomial.X,
    fun n => ?_⟩
  rw [PvsNP.ChainWire.chainSteps_eq]
  have h1 : (Polynomial.C (2 * t * t + 6 * t + 6)
        + Polynomial.C (4 + 2 * t) * Polynomial.X : ℕ[X]).eval n
      = (2 * t * t + 6 * t + 6) + (4 + 2 * t) * n := by simp
  rw [h1]
  nlinarith

end DevTime

/-! ## 8. (c) 的核：codec 的两条 `run` 同步引擎

`DeviceLayer` 的第三条字段（「每个时刻 `j` 都 `sim` 到环的第 `j` 步」）不是逐点硬证出来的，
而是**从一条「单步同步」推出全轨迹**。两个版本：

* `encode_run`：`sim` 是**函数** `enc`（codec 的编码侧），单步满足 `N.step (enc c) = enc (M.step c)`；
* `sim_run`：`sim` 是**关系**（`DeviceLayer` 用的形状），单步满足 `sim c c' → sim (M.step c) (N.step c')`。

两者都是 `run` 的归纳，跟 `HSemAssembly.run_eq_of_step_eq` 同一套路。 -/

namespace DevCodec

open TM

/-- **编码侧的 `run` 同步**：单步同步 ⇒ 全轨迹同步。 -/
theorem encode_run {Q Γ Q' Γ' : Type} [DecidableEq Q] [DecidableEq Q']
    (M : TM Q Γ) (N : TM Q' Γ') (enc : Cfg Q Γ → Cfg Q' Γ')
    (hstep : ∀ c : Cfg Q Γ, N.step (enc c) = enc (M.step c)) :
    ∀ (n : ℕ) (c : Cfg Q Γ), N.run n (enc c) = enc (M.run n c)
  | 0, c => rfl
  | n + 1, c => by
    rw [TM.run, TM.run, hstep, encode_run M N enc hstep n (M.step c)]

/-- **初始形同步**：`enc (M.init x) = N.init x` ⇒ `enc (M.run n (init x)) = N.run n (init x)`。 -/
theorem encode_run_init {Q Γ Q' Γ' : Type} [DecidableEq Q] [DecidableEq Q']
    (M : TM Q Γ) (N : TM Q' Γ') (enc : Cfg Q Γ → Cfg Q' Γ')
    (hstep : ∀ c : Cfg Q Γ, N.step (enc c) = enc (M.step c))
    (hinit : ∀ x : List Bool, enc (M.init x) = N.init x) (x : List Bool) :
    ∀ n : ℕ, N.run n (N.init x) = enc (M.run n (M.init x)) := by
  intro n
  rw [← hinit x]
  exact encode_run M N enc hstep n (M.init x)

/-- **关系版的轨迹同步**（`DeviceLayer` 的 `hsim` 就是它）：单步保 `sim` ⇒ 任意步保 `sim`。 -/
theorem sim_run {Q Γ Q' Γ' : Type} [DecidableEq Q] [DecidableEq Q']
    (M : TM Q Γ) (N : TM Q' Γ')
    (sim : Cfg Q Γ → Cfg Q' Γ' → Prop)
    (hstep : ∀ (c : Cfg Q Γ) (c' : Cfg Q' Γ'), sim c c' → sim (M.step c) (N.step c')) :
    ∀ (n : ℕ) (c : Cfg Q Γ) (c' : Cfg Q' Γ'), sim c c' → sim (M.run n c) (N.run n c')
  | 0, c, c', h => h
  | n + 1, c, c', h => by
    rw [TM.run, TM.run]
    exact sim_run M N sim hstep n _ _ (hstep c c' h)

/-- **接受保持的单点形** ⇒ 全轨迹形（`DeviceLayer` 的 `hacc` 若在单步处给，这里升级到 `run`）。 -/
theorem sim_accept_run {Q Γ Q' Γ' : Type} [DecidableEq Q] [DecidableEq Q']
    (M : TM Q Γ) (N : TM Q' Γ')
    (sim : Cfg Q Γ → Cfg Q' Γ' → Prop)
    (hstep : ∀ (c : Cfg Q Γ) (c' : Cfg Q' Γ'), sim c c' → sim (M.step c) (N.step c'))
    (hacc : ∀ (c : Cfg Q Γ) (c' : Cfg Q' Γ'), sim c c' →
      (c.state = M.accept ↔ c'.state = N.accept))
    (n : ℕ) (c : Cfg Q Γ) (c' : Cfg Q' Γ') (h : sim c c') :
    ((M.run n c).state = M.accept ↔ (N.run n c').state = N.accept) :=
  hacc _ _ (sim_run M N sim hstep n c c' h)

end DevCodec

/-! ## 9. 参数版装配：`deviceLayer_param` + `hsem_from_param`

`DeviceLayer` 的九个字段在 `deviceLayer_param` 里逐条对上：(a) 的落点形由 `prefix_run` /
`homeCfg_eq` 给（下游把 `M` 的 prefix 段接上即可）；(c) 的轨迹同步由 `sim_run` 把
「单步 `sim`」升级成「每 `j` 步 `sim`」；(b) 的 `q.eval n = n+2(t+1)` 以显式参数
`t` + `hfit` 传入（不硬凑：`ChainWire` 已证死 `q = X`、`X+1` 不可能，通吃需 `EvalPolyTM`
的 materialize，见 NOTES）。 -/

namespace DevLayer

open TM
open Polynomial

variable {k K : ℕ} {Q : Type} [DecidableEq Q]

/-- **`DeviceLayer` 的参数版实例**：逐字段装配（`hfit` 是 (b) 的显式参数）。 -/
theorem deviceLayer_param (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
    (B : TM Q (Option Bool)) (q : ℕ[X]) (bb : ℕ → ℕ)
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK B m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (sim : Cfg (Fin k) (Fin K) → Cfg (Q ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, sim (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM B).start (List.replicate (q.eval x.length) false)))
    (hsim : ∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
      ((EnumLoop.loopTM B).run j
        (EnumLoop.homeAt (EnumLoop.loopTM B).start (List.replicate (q.eval x.length) false))))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Q ⊕ Fin 6) (Option Bool)), sim c c' →
      (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM B).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb (q.eval x.length)) (q.eval x.length)) :
    HSemAssembly.DeviceLayer M T B q bb :=
  ⟨hInner, Tp, tp, sim, hTp, hpre, hsim, hacc, hT⟩

/-- **`hsem`（参数版）**：`deviceLayer_param` + `HSemAssembly.hsem_of_device`。 -/
theorem hsem_from_param {j : ℕ} (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
    (B : TM Q (Option Bool)) (q : ℕ[X]) (bb : ℕ → ℕ)
    (hflip : ∀ m : ℕ, ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s)
        ↔ SelfRefSem.OtmAccept j s))
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK B m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (sim : Cfg (Fin k) (Fin K) → Cfg (Q ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, sim (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM B).start (List.replicate (q.eval x.length) false)))
    (hsim : ∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
      ((EnumLoop.loopTM B).run j
        (EnumLoop.homeAt (EnumLoop.loopTM B).start (List.replicate (q.eval x.length) false))))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Q ⊕ Fin 6) (Option Bool)), sim c c' →
      (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM B).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb (q.eval x.length)) (q.eval x.length)) :
    SelfRefSem.HSem j q M T :=
  HSemAssembly.hsem_of_device M T B bb hflip
    (deviceLayer_param M T B q bb hInner Tp tp hTp sim hpre hsim hacc hT)

end DevLayer
end PvsNP

#print axioms PvsNP.DevPrefix.prefix_run
#print axioms PvsNP.DevPrefix.homeCfg_eq
#print axioms PvsNP.DevPrefix.prefix_zone_entry
#print axioms PvsNP.DevTime.prefix_time_poly
#print axioms PvsNP.DevTime.chainSteps_poly
#print axioms PvsNP.DevCodec.encode_run
#print axioms PvsNP.DevCodec.encode_run_init
#print axioms PvsNP.DevCodec.sim_run
#print axioms PvsNP.DevCodec.sim_accept_run
#print axioms PvsNP.DevLayer.deviceLayer_param
#print axioms PvsNP.DevLayer.hsem_from_param
