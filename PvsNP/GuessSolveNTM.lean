/-
  PvsNP/GuessSolveNTM.lean — M1b：把 `hGuess`（「猜 + 判定」⇒ NTIME）从假设变成定理

  ## 两个结论（一负一正）

  ### 负：`RouteWilliams3.GuessAndSolve` 在具体机器类 `NTIME` 下**不成立**

  `start = accept` 是「0 步内接受任何输入」的**唯一**方式（`accepts_within_zero`）。
  取 `t n = n`、`src n = 0`、`L = {[]}`，接口的三条前提全部成立，
  结论却要求一台**单台**机器在 0 步接受空串，于是它也在 0 步接受 `[true]`，
  而 `[true] ∉ L` —— 矛盾（`guessAndSolve_NTIME_false`）。
  根子是 `∀ n, n + src n ≤ t n` 在 `src 0 = 0, t 0 = 0` 处没有余量，
  而任何单台机器「发现输入结束」都至少要多看一格空白。

  ### 正：补上那一步（`n + src n + 1 ≤ t n`）以后，接口真的能造出来

  `mkMachineU src dec enc` 是一台**真的、与 n 无关的单台非确定机**
  （状态集 `GQU` 固定，`n` 由机器读带时自己数出来）：
  阶段一逐格读输入；读到空白时 `n := |xs|`，非确定地猜 `B = src n` 位（每步 2 路分支，
  猜出的位记在状态里）；最后一位的转移**同时**完成判定，不多花一步。
  接受态 `.fin true` ⇔ 存在长度 `B` 的猜测 `w` 使 `dec n x (enc n w) = true`
  （`machine_sound` / `machine_complete`，两头都是真定理）。

  步数闭式（`n = |x|`、`B = src n`）：`steps = n + B`（`B ≥ 1`），`n + 1`（`B = 0`），
  即 `steps = n + Nat.max 1 B ≤ n + B + 1`。故修正接口 `GuessAndSolveFix`
  （唯一差别：`n + src n ≤ t n` → `n + src n + 1 ≤ t n`）被无条件证明。

  ## 与 `hGuess` 原签名的逐条差

  | 项 | `RouteWilliams3.GuessAndSolve` | 本文件 `GuessAndSolveFix` |
  |---|---|---|
  | 时间界前提 | `n + src n ≤ t n` | `n + src n + 1 ≤ t n`（多一步）|
  | 机器类 | 抽象 `NT` | 具体 `NTIME`（单台 `NondetTM`；`NTMonotone_concrete` 已证）|
  | 描述编码 | 未提（`RouteWilliams3` §8 自认「未建模」）| 显式 `enc` + `enc_size`/`enc_surj` |
  | `dec` 成本 | 未提 | 按模型记 1 步 |

  ## 口径
  零 `sorry` / 零 `admit` / 零新增 `axiom`；只新建本文件。
  单文件编译：`lake env lean PvsNP/GuessSolveNTM.lean`。
-/

import PvsNP.NTMonotone
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace PvsNP
namespace GuessSolveNTM

open PvsNP.RouteWilliams3

/-! ## §1 位串工具 -/

/-- 丢掉前 `k` 个符号（越界给 `[]`）。按 `k` 先递归，这样 `dropN x 0` 是 `rfl`。 -/
def dropN (x : List Bool) : Nat → List Bool
  | 0 => x
  | k + 1 => match x with
      | [] => []
      | _ :: as => dropN as k

/-- 取前 `k` 个符号（越界给整条）。 -/
def takeN (x : List Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => match x with
      | [] => []
      | a :: as => a :: takeN as k

/-- 第 `k` 位（空格当 `false`）。 -/
def headB (x : List Bool) (k : Nat) : Bool := (dropN x k).headD false

@[simp] theorem dropN_zero (x : List Bool) : dropN x 0 = x := by simp [dropN]
@[simp] theorem dropN_succ (a : Bool) (as : List Bool) (k : Nat) :
    dropN (a :: as) (k + 1) = dropN as k := rfl
@[simp] theorem takeN_zero (x : List Bool) : takeN x 0 = [] := by simp [takeN]
@[simp] theorem takeN_succ (a : Bool) (as : List Bool) (k : Nat) :
    takeN (a :: as) (k + 1) = a :: takeN as k := rfl

/-- 取满即原串。 -/
theorem takeN_eq_self : ∀ (x : List Bool) (k : Nat), x.length ≤ k → takeN x k = x
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => by simp at h
  | a :: as, k + 1, h => by
      have ih := takeN_eq_self as k (by simp at h; omega)
      simp [takeN, ih]

/-- 多取一位 = 原前缀再接这一位（读带不变量的算术核心）。 -/
theorem takeN_succ_eq : ∀ (x : List Bool) (k : Nat), k < x.length →
    takeN x (k + 1) = takeN x k ++ [headB x k]
  | [], 0, h => by simp at h
  | [], _ + 1, h => by simp at h
  | _ :: _, 0, _ => by simp [takeN, dropN, headB]
  | a :: as, k + 1, h => by
      have ih := takeN_succ_eq as k (by simp at h; omega)
      simp only [takeN, List.length_cons, dropN, headB] at h ⊢
      rw [ih, List.cons_append]
      simp [headB]

/-- 掉过头就是 `[]`。 -/
theorem dropN_eq_nil : ∀ (x : List Bool) (k : Nat), x.length ≤ k → dropN x k = []
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: as, k + 1, h => by
      have ih := dropN_eq_nil as k (by simp at h; omega)
      simp [dropN, ih]

/-- `dropN x k = headB x k :: dropN x (k+1)`（`k < |x|`）。 -/
theorem dropN_cons : ∀ (x : List Bool) (k : Nat), k < x.length →
    dropN x k = headB x k :: dropN x (k + 1)
  | [], 0, h => by simp at h
  | [], _ + 1, h => by simp at h
  | a :: _, 0, _ => by simp [dropN, headB]
  | a :: as, k + 1, h => by
      have ih := dropN_cons as k (by simp at h; omega)
      simp only [dropN, List.length_cons, headB] at h ⊢
      rw [ih]
      simp

/-- `(l ++ [b]).reverse.map some = some b :: l.reverse.map some`。 -/
theorem cons_reverse_map (l : List Bool) (b : Bool) :
    (l ++ [b]).reverse.map some = some b :: l.reverse.map some := by
  simp

/-! ## §2 机器 -/

/-- 状态：`rd xs`（已读 `xs`）、`gs j xs w`（已猜 `j` 位 `w`）、`fin b`（停机）。 -/
inductive GQU where
  | rd (xs : List Bool)
  | gs (j : Nat) (xs w : List Bool)
  | fin (b : Bool)
  deriving DecidableEq, Repr

section Machine

variable {C : CircuitClass} {m : Nat → Nat}
variable (src : Nat → Nat) (dec : (n : Nat) → List Bool → C.Circuit (m n) → Bool)
variable (enc : (n : Nat) → List Bool → C.Circuit (m n))

/-- 转移函数：读一位 / 检测结束（`B = 0` 直接判、`B = 1` 猜一位并判、否则进 `gs 1`）/
猜一位（`j + 1 = B` 时同时判定）。 -/
def gDeltaU : GQU → Option Bool → Finset (Option Bool × Dir × GQU)
  | .rd xs, a =>
      match a with
      | none =>
          if _hB : src xs.length = 0 then
            ({(none, .stay, .fin (dec xs.length xs (enc xs.length [])))} :
              Finset (Option Bool × Dir × GQU))
          else if _h1 : src xs.length = 1 then
            {(none, .stay, .fin (dec xs.length xs (enc xs.length [false]))),
             (none, .stay, .fin (dec xs.length xs (enc xs.length [true])))}
          else
            {(none, .stay, .gs 1 xs [false]), (none, .stay, .gs 1 xs [true])}
      | some b => {(a, .right, .rd (xs ++ [b]))}
  | .gs j xs w, _ =>
      if _hj : j < src xs.length then
        if _h1 : j + 1 = src xs.length then
          {(none, .stay, .fin (dec xs.length xs (enc xs.length (w ++ [false])))),
           (none, .stay, .fin (dec xs.length xs (enc xs.length (w ++ [true]))))}
        else
          {(none, .stay, .gs (j + 1) xs (w ++ [false])),
           (none, .stay, .gs (j + 1) xs (w ++ [true]))}
      else ∅
  | .fin _, _ => ∅

/-- 「猜 + 判定」通用机（单台，状态集与 `n` 无关）。 -/
def mkMachineU : NondetTM GQU (Option Bool) where
  start := .rd []
  accept := .fin true
  reject := .fin false
  blank := none
  inp := some
  δ := gDeltaU src dec enc

/-! ## §3 规范格局 -/

/-- 读带第 `k` 步的规范格局（左带是已读前缀的**逆序**）。 -/
def rdCfg (x : List Bool) (k : Nat) : Cfg GQU (Option Bool) :=
  ⟨.rd (takeN x k), (takeN x k).reverse.map some, (dropN x k).head?, (dropN x (k + 1)).map some⟩

/-- 输入读完之后的冻结带面。 -/
def gsCfg (x : List Bool) (j : Nat) (w : List Bool) : Cfg GQU (Option Bool) :=
  ⟨.gs j x w, x.reverse.map some, none, []⟩

/-- 停机格局（带面冻结）。 -/
def finCfg (x : List Bool) (b : Bool) : Cfg GQU (Option Bool) :=
  ⟨.fin b, x.reverse.map some, none, []⟩

theorem init_eq_rdCfg (x : List Bool) : (mkMachineU src dec enc).init x = rdCfg x 0 := by
  cases x with
  | nil => rfl
  | cons a as => simp [NondetTM.init, mkMachineU, rdCfg, takeN, dropN]

/-- `rdCfg x |x|` 的显式形式。 -/
theorem rdCfg_full (x : List Bool) :
    rdCfg x x.length = ⟨GQU.rd x, x.reverse.map some, none, []⟩ := by
  simp only [rdCfg, takeN_eq_self x x.length (le_refl _),
    dropN_eq_nil x x.length (le_refl _), dropN_eq_nil x (x.length + 1) (by omega),
    List.head?_nil, List.map_nil]

/-! ## §4 单步计算（`↔`，两头都要） -/

/-- 读带一步（`k + 1 ≤ |x|`）：后继唯一。 -/
theorem mem_step_rd {x : List Bool} {k : Nat} (hk : k + 1 ≤ x.length)
    {c' : Cfg GQU (Option Bool)} :
    c' ∈ (mkMachineU src dec enc).stepN (rdCfg x k) ↔ c' = rdCfg x (k + 1) := by
  have hk' : k < x.length := by omega
  have hhead : (dropN x k).head? = some (headB x k) := by
    rw [dropN_cons x k hk']; rfl
  have h3 : takeN x (k + 1) = takeN x k ++ [headB x k] := takeN_succ_eq x k hk'
  by_cases hlast : k + 1 < x.length
  · have h2 : dropN x (k + 1) = headB x (k + 1) :: dropN x (k + 1 + 1) :=
      dropN_cons x (k + 1) hlast
    simp only [NondetTM.stepN, mkMachineU, gDeltaU, rdCfg, hhead, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl, hf⟩
      rw [← hf]
      simp only [NondetTM.fire, NondetTM.moveN, rdCfg, h2, h3, cons_reverse_map,
        List.map_cons, List.head?_cons]
      try rfl
    · rintro rfl
      exact ⟨_, rfl, by
        simp only [NondetTM.fire, NondetTM.moveN, rdCfg, h2, h3, cons_reverse_map,
          List.map_cons, List.head?_cons]
        try rfl⟩
  · have h2 : dropN x (k + 1) = [] := dropN_eq_nil x (k + 1) (by omega)
    have h4 : dropN x (k + 1 + 1) = [] := dropN_eq_nil x (k + 1 + 1) (by omega)
    simp only [NondetTM.stepN, mkMachineU, gDeltaU, rdCfg, hhead, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl, hf⟩
      rw [← hf]
      simp only [NondetTM.fire, NondetTM.moveN, rdCfg, h2, h4, h3, cons_reverse_map,
        List.map_nil, List.head?_nil, Option.getD_none]
      try rfl
    · rintro rfl
      exact ⟨_, rfl, by
        simp only [NondetTM.fire, NondetTM.moveN, rdCfg, h2, h4, h3, cons_reverse_map,
          List.map_nil, List.head?_nil, Option.getD_none]
        try rfl⟩

/-- 检测到输入结束：后继穷举（三种 `B` 分支）。 -/
theorem mem_step_detect (x : List Bool) {c' : Cfg GQU (Option Bool)} :
    c' ∈ (mkMachineU src dec enc).stepN ⟨GQU.rd x, x.reverse.map some, none, []⟩ ↔
      ((src x.length = 0 ∧ c' = finCfg x (dec x.length x (enc x.length [])))
        ∨ (src x.length = 1 ∧ (c' = finCfg x (dec x.length x (enc x.length [false]))
            ∨ c' = finCfg x (dec x.length x (enc x.length [true]))))
        ∨ (src x.length ≠ 0 ∧ src x.length ≠ 1 ∧
            (c' = gsCfg x 1 [false] ∨ c' = gsCfg x 1 [true]))) := by
  by_cases h0 : src x.length = 0
  · simp [NondetTM.stepN, NondetTM.fire, NondetTM.moveN, mkMachineU, gDeltaU, h0, finCfg]
  · by_cases h1 : src x.length = 1
    · simp [NondetTM.stepN, NondetTM.fire, NondetTM.moveN, mkMachineU, gDeltaU, h0, h1, finCfg]
    · simp [NondetTM.stepN, NondetTM.fire, NondetTM.moveN, mkMachineU, gDeltaU, h0, h1, gsCfg]

/-- 猜一位但还没到 `B`：后继是两个 `gs`。 -/
theorem mem_step_gs_lt {x : List Bool} {j : Nat} {w : List Bool}
    (hj : j < src x.length) (hj1 : j + 1 < src x.length)
    {c' : Cfg GQU (Option Bool)} :
    c' ∈ (mkMachineU src dec enc).stepN (gsCfg x j w) ↔
      (c' = gsCfg x (j + 1) (w ++ [false]) ∨ c' = gsCfg x (j + 1) (w ++ [true])) := by
  simp [NondetTM.stepN, NondetTM.fire, NondetTM.moveN, mkMachineU, gDeltaU, gsCfg, hj, hj1,
    show ¬ j + 1 = src x.length by omega]

/-- 猜最后一位（`j + 1 = B`）：后继是两个 `fin`。 -/
theorem mem_step_gs_last {x : List Bool} {j : Nat} {w : List Bool}
    (hj : j < src x.length) (hj1 : j + 1 = src x.length)
    {c' : Cfg GQU (Option Bool)} :
    c' ∈ (mkMachineU src dec enc).stepN (gsCfg x j w) ↔
      (c' = finCfg x (dec x.length x (enc x.length (w ++ [false])))
        ∨ c' = finCfg x (dec x.length x (enc x.length (w ++ [true])))) := by
  simp [NondetTM.stepN, NondetTM.fire, NondetTM.moveN, mkMachineU, gDeltaU, gsCfg, hj, hj1, finCfg]

/-- 停机态无出边。 -/
theorem mem_step_fin {x : List Bool} {b : Bool} {c' : Cfg GQU (Option Bool)} :
    c' ∉ (mkMachineU src dec enc).stepN (finCfg x b) := by
  simp [NondetTM.stepN, NondetTM.fire, NondetTM.moveN, mkMachineU, gDeltaU, finCfg]

/-! ## §5 可达格局刻画 + 可靠性 -/

/-- 第 `k` 步可达格局的完整刻画（`B = src x.length`）。 -/
def PhaseOK (x : List Bool) (B : Nat) (k : Nat) (c : Cfg GQU (Option Bool)) : Prop :=
  (k ≤ x.length ∧ c = rdCfg x k) ∨
  (∃ (j : Nat) (w : List Bool), 1 ≤ j ∧ j < B ∧ k = x.length + j ∧ w.length = j ∧
      c = gsCfg x j w) ∨
  (∃ w : List Bool, w.length = B ∧ B = 0 ∧ k = x.length + 1 ∧
      c = finCfg x (dec x.length x (enc x.length w))) ∨
  (∃ w : List Bool, w.length = B ∧ 1 ≤ B ∧ k = x.length + B ∧
      c = finCfg x (dec x.length x (enc x.length w)))

theorem reach_phase (x : List Bool) : ∀ (k : Nat) {c : Cfg GQU (Option Bool)},
    c ∈ (mkMachineU src dec enc).reach k ((mkMachineU src dec enc).init x) →
      PhaseOK (dec := dec) (enc := enc) x (src x.length) k c := by
  intro k
  induction k with
  | zero =>
    intro c hc
    have hc' : c = (mkMachineU src dec enc).init x := by simpa [NondetTM.reach] using hc
    subst hc'
    rw [init_eq_rdCfg]
    exact Or.inl ⟨Nat.zero_le _, rfl⟩
  | succ k ih =>
    intro c hc
    obtain ⟨mid, hmid, hstep⟩ := by
      simpa [NondetTM.reach, Finset.mem_biUnion] using hc
    rcases ih hmid with ⟨hk, rfl⟩ | ⟨j, w, hj1, hjB, hk, hwl, rfl⟩ |
      ⟨w, hwl, hB0, hk, rfl⟩ | ⟨w, hwl, hB1, hk, rfl⟩
    · -- 读带阶段
      by_cases hkn : k < x.length
      · have hc' := (mem_step_rd (src := src) (dec := dec) (enc := enc) (x := x) (k := k)
          (by omega)).mp hstep
        rw [hc']
        exact Or.inl ⟨by omega, rfl⟩
      · have hkx : k = x.length := by omega
        rw [hkx] at hstep
        rw [rdCfg_full] at hstep
        rcases (mem_step_detect (src := src) (dec := dec) (enc := enc) x).mp hstep with
          ⟨h0, rfl⟩ | ⟨h1, rfl | rfl⟩ | ⟨h0, h1, rfl | rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨[], h0.symm, h0, by omega, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨[false], h1.symm, by omega, by omega, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨[true], h1.symm, by omega, by omega, rfl⟩))
        · exact Or.inr (Or.inl ⟨1, [false], by omega, by omega, by omega, by simp, rfl⟩)
        · exact Or.inr (Or.inl ⟨1, [true], by omega, by omega, by omega, by simp, rfl⟩)
    · -- 猜测阶段
      by_cases hlast : j + 1 = src x.length
      · rcases (mem_step_gs_last (src := src) (dec := dec) (enc := enc) (x := x) (j := j)
            (w := w) hjB hlast).mp hstep with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨w ++ [false], by simp [hwl, hlast], by omega,
            by omega, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨w ++ [true], by simp [hwl, hlast], by omega,
            by omega, rfl⟩))
      · rcases (mem_step_gs_lt (src := src) (dec := dec) (enc := enc) (x := x) (j := j)
            (w := w) hjB (by omega)).mp hstep with rfl | rfl
        · exact Or.inr (Or.inl ⟨j + 1, w ++ [false], by omega, by omega,
            by omega, by simp [hwl], rfl⟩)
        · exact Or.inr (Or.inl ⟨j + 1, w ++ [true], by omega, by omega,
            by omega, by simp [hwl], rfl⟩)
    · exact absurd hstep (mem_step_fin (src := src) (dec := dec) (enc := enc))
    · exact absurd hstep (mem_step_fin (src := src) (dec := dec) (enc := enc))

/-- **可靠性**：接受 ⇒ 存在长度 `B` 的猜测使 `dec` 为真。 -/
theorem machine_sound {x : List Bool} {N : Nat}
    (h : (mkMachineU src dec enc).AcceptsWithin x N) :
    ∃ w : List Bool, w.length = src x.length ∧
      dec x.length x (enc x.length w) = true := by
  obtain ⟨k, _hk, c, hc, hst⟩ := h
  rcases reach_phase (src := src) (dec := dec) (enc := enc) x k hc with
    ⟨-, rfl⟩ | ⟨j, w, -, -, -, -, rfl⟩ | ⟨w, hwl, -, -, rfl⟩ | ⟨w, hwl, -, -, rfl⟩
  · exact absurd hst (by simp [rdCfg, mkMachineU])
  · exact absurd hst (by simp [gsCfg, mkMachineU])
  · exact ⟨w, hwl, by simpa [finCfg, mkMachineU] using hst⟩
  · exact ⟨w, hwl, by simpa [finCfg, mkMachineU] using hst⟩

end Machine

/-! ## §6 构造路径（完备性） -/

section Complete

variable {C : CircuitClass} {m : Nat → Nat}
variable (src : Nat → Nat) (dec : (n : Nat) → List Bool → C.Circuit (m n) → Bool)
variable (enc : (n : Nat) → List Bool → C.Circuit (m n))

/-- 读带阶段的路径（`k ≤ |x|`）。 -/
theorem reach_rd (x : List Bool) : ∀ (k : Nat), k ≤ x.length →
    rdCfg x k ∈ (mkMachineU src dec enc).reach k ((mkMachineU src dec enc).init x)
  | 0, _ => by
      rw [init_eq_rdCfg]
      exact NondetTM.mem_reach_zero _ _
  | k + 1, hk => by
      have hprev := reach_rd x k (by omega)
      exact NondetTM.mem_reach_succ _ hprev
        ((mem_step_rd (src := src) (dec := dec) (enc := enc) (x := x) (k := k) (by omega)).mpr rfl)

/-- `B = 0`：检测步直接到 `fin`。 -/
theorem reach_detect_zero (x : List Bool) (hB : src x.length = 0) :
    finCfg x (dec x.length x (enc x.length [])) ∈
      (mkMachineU src dec enc).reach (x.length + 1) ((mkMachineU src dec enc).init x) := by
  have hprev := reach_rd (src := src) (dec := dec) (enc := enc) x x.length (le_refl _)
  rw [rdCfg_full] at hprev
  exact NondetTM.mem_reach_succ _ hprev
    ((mem_step_detect (src := src) (dec := dec) (enc := enc) x).mpr (Or.inl ⟨hB, rfl⟩))

/-- `B = 1`：两个分支都直接到 `fin`。 -/
theorem reach_detect_one (x : List Bool) (hB : src x.length = 1) (b : Bool) :
    finCfg x (dec x.length x (enc x.length [b])) ∈
      (mkMachineU src dec enc).reach (x.length + 1) ((mkMachineU src dec enc).init x) := by
  have hprev := reach_rd (src := src) (dec := dec) (enc := enc) x x.length (le_refl _)
  rw [rdCfg_full] at hprev
  refine NondetTM.mem_reach_succ _ hprev ((mem_step_detect (src := src) (dec := dec)
    (enc := enc) x).mpr ?_)
  rcases b with _ | _
  · exact Or.inr (Or.inl ⟨hB, Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨hB, Or.inr rfl⟩)

/-- `B ≥ 2`：检测步猜第一位，进 `gs 1`。 -/
theorem reach_detect_gs (x : List Bool) (h0 : src x.length ≠ 0) (h1 : src x.length ≠ 1)
    (b : Bool) :
    gsCfg x 1 [b] ∈ (mkMachineU src dec enc).reach (x.length + 1)
      ((mkMachineU src dec enc).init x) := by
  have hprev := reach_rd (src := src) (dec := dec) (enc := enc) x x.length (le_refl _)
  rw [rdCfg_full] at hprev
  refine NondetTM.mem_reach_succ _ hprev ((mem_step_detect (src := src) (dec := dec)
    (enc := enc) x).mpr ?_)
  rcases b with _ | _
  · exact Or.inr (Or.inr ⟨h0, h1, Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨h0, h1, Or.inr rfl⟩)

/-- 猜测阶段：长度 `v.length ≥ 1` 且 `< B` 的前缀。 -/
theorem reach_gs (x : List Bool) :
    ∀ (v : List Bool), 1 ≤ v.length → v.length < src x.length →
      gsCfg x v.length v ∈ (mkMachineU src dec enc).reach (x.length + v.length)
        ((mkMachineU src dec enc).init x) := by
  intro v
  induction v using List.reverseRecOn with
  | nil => intro h1 _; exact absurd h1 (by simp)
  | append_singleton v b ih =>
      intro h1 hlt
      by_cases hv : v = []
      · subst hv
        simpa [List.length_singleton] using
          reach_detect_gs (src := src) (dec := dec) (enc := enc) x
            (by simp at hlt; omega) (by simp at hlt; omega) b
      · have h1' : 1 ≤ v.length := by
          cases v with
          | nil => exact absurd rfl hv
          | cons a as => simp
        have hlt' : v.length < src x.length := by simp at hlt; omega
        have hprev := ih h1' hlt'
        have hstep : gsCfg x (v.length + 1) (v ++ [b]) ∈
            (mkMachineU src dec enc).stepN (gsCfg x v.length v) := by
          rcases b with _ | _
          · exact (mem_step_gs_lt (src := src) (dec := dec) (enc := enc) (x := x)
              (j := v.length) (w := v) (by omega) (by simp at hlt; omega)).mpr (Or.inl rfl)
          · exact (mem_step_gs_lt (src := src) (dec := dec) (enc := enc) (x := x)
              (j := v.length) (w := v) (by omega) (by simp at hlt; omega)).mpr (Or.inr rfl)
        have hgoal : gsCfg x (v.length + 1) (v ++ [b]) ∈
            (mkMachineU src dec enc).reach ((x.length + v.length) + 1)
              ((mkMachineU src dec enc).init x) :=
          NondetTM.mem_reach_succ (mkMachineU src dec enc) hprev hstep
        simpa [List.length_append, Nat.add_assoc] using hgoal

/-- 最后一步：从 `gs (B-1) w.dropLast` 到 `fin`（`B ≥ 1`）。 -/
theorem reach_fin (x : List Bool) (w : List Bool) (hw : w.length = src x.length)
    (hB1 : 1 ≤ src x.length) :
    finCfg x (dec x.length x (enc x.length w)) ∈
      (mkMachineU src dec enc).reach (x.length + src x.length)
        ((mkMachineU src dec enc).init x) := by
  by_cases hB : src x.length = 1
  · have hw' : w = [w.headD false] := by
      cases w with
      | nil => simp at hw; omega
      | cons a as =>
          have has : as = [] := List.eq_nil_of_length_eq_zero (by simp at hw; omega)
          subst has; rfl
    rw [hw']
    simpa [hB] using reach_detect_one (src := src) (dec := dec) (enc := enc) x hB (w.headD false)
  · have hB2 : 2 ≤ src x.length := by omega
    have hwne : w ≠ [] := by intro h; rw [h] at hw; simp at hw; omega
    have hlast : w.dropLast ++ [w.getLast hwne] = w := List.dropLast_append_getLast hwne
    have hlen : (w.dropLast).length = src x.length - 1 := by
      rw [List.length_dropLast, hw]
    have h1 : 1 ≤ (w.dropLast).length := by omega
    have hlt : (w.dropLast).length < src x.length := by omega
    have hprev := reach_gs (src := src) (dec := dec) (enc := enc) x w.dropLast h1 hlt
    have hstep : finCfg x (dec x.length x (enc x.length w)) ∈
        (mkMachineU src dec enc).stepN (gsCfg x (w.dropLast).length w.dropLast) := by
      have key : finCfg x (dec x.length x
          (enc x.length (w.dropLast ++ [w.getLast hwne]))) ∈
          (mkMachineU src dec enc).stepN (gsCfg x (w.dropLast).length w.dropLast) := by
        rcases hgl : w.getLast hwne with _ | _
        · exact (mem_step_gs_last (src := src) (dec := dec) (enc := enc) (x := x)
            (j := (w.dropLast).length) (w := w.dropLast) (by omega) (by omega)).mpr (Or.inl rfl)
        · exact (mem_step_gs_last (src := src) (dec := dec) (enc := enc) (x := x)
            (j := (w.dropLast).length) (w := w.dropLast) (by omega) (by omega)).mpr (Or.inr rfl)
      rw [hlast] at key
      exact key
    have hgoal : finCfg x (dec x.length x (enc x.length w)) ∈
        (mkMachineU src dec enc).reach (x.length + (w.dropLast).length + 1)
          ((mkMachineU src dec enc).init x) :=
      NondetTM.mem_reach_succ (mkMachineU src dec enc) hprev hstep
    have hidx : x.length + (w.dropLast).length + 1 = x.length + src x.length := by omega
    rw [hidx] at hgoal
    exact hgoal

/-- **完备性**：存在长度为 `B` 且 `dec` 为真的猜测 ⇒ 在 `|x| + B + 1` 步内接受。 -/
theorem machine_complete {x : List Bool} {N : Nat} (hN : x.length + src x.length + 1 ≤ N)
    (h : ∃ w : List Bool, w.length = src x.length ∧
      dec x.length x (enc x.length w) = true) :
    (mkMachineU src dec enc).AcceptsWithin x N := by
  obtain ⟨w, hwl, hdec⟩ := h
  rcases Nat.eq_zero_or_pos (src x.length) with hB0 | hBpos
  · have hw : w = [] := List.eq_nil_of_length_eq_zero (by rw [hwl, hB0])
    subst hw
    refine ⟨x.length + 1, by omega, _, reach_detect_zero (src := src) (dec := dec)
      (enc := enc) x hB0, ?_⟩
    simp [finCfg, mkMachineU, hdec]
  · refine ⟨x.length + src x.length, by omega, _,
      reach_fin (src := src) (dec := dec) (enc := enc) x w hwl hBpos, ?_⟩
    simp [finCfg, mkMachineU, hdec]

end Complete

/-! ## §7 修正接口及其定理 -/

/-- **修正版「猜 + 判定 ⇒ NTIME」**：与 `RouteWilliams3.GuessAndSolve` **逐字相同**，
唯一差别是第三条前提从 `n + src n ≤ t n` 改成 `n + src n + 1 ≤ t n`
（多出的那一步就是「机器发现输入结束」必须看的空格）。 -/
def GuessAndSolveFix (NT : (Nat → Nat) → BinLang → Prop) (C : CircuitClass)
    (m : Nat → Nat) : Prop :=
  ∀ (t src : Nat → Nat)
    (P : (n : Nat) → List Bool → C.Circuit (m n) → Prop)
    (dec : (n : Nat) → List Bool → C.Circuit (m n) → Bool)
    (L : BinLang),
    (∀ (n : Nat) (x : List Bool), x.length = n →
      (L x ↔ ∃ d : C.Circuit (m n), C.size (m n) d ≤ src n ∧ P n x d)) →
    (∀ (n : Nat) (x : List Bool) (d : C.Circuit (m n)), x.length = n →
      C.size (m n) d ≤ src n → (dec n x d = true ↔ P n x d)) →
    (∀ n : Nat, n + src n + 1 ≤ t n) →
    NT t L

/-- **主定理**：给定一个「保规模 + 满射」的描述编码 `enc`，
修正版接口在具体机器类 `NTIME` 上**无条件成立**。 -/
theorem guessAndSolveFix_NTIME (C : CircuitClass) (m : Nat → Nat)
    (enc : (n : Nat) → List Bool → C.Circuit (m n))
    (enc_size : ∀ (n B : Nat) (w : List Bool), w.length = B → C.size (m n) (enc n w) ≤ B)
    (enc_surj : ∀ (n B : Nat) (d : C.Circuit (m n)), C.size (m n) d ≤ B →
      ∃ w : List Bool, w.length = B ∧ enc n w = d) :
    GuessAndSolveFix NTIME C m := by
  intro t src P dec L h1 h2 h3
  refine ⟨GQU, Option Bool, inferInstance, inferInstance, mkMachineU src dec enc, ?_, ?_⟩
  · -- 及时：`L x` ⇒ 在 `t |x|` 步内接受
    intro x hx
    obtain ⟨d, hd, hP⟩ := (h1 x.length x rfl).mp hx
    obtain ⟨w, hwl, hw⟩ := enc_surj x.length (src x.length) d hd
    have hdec : dec x.length x (enc x.length w) = true := by
      rw [hw]; exact (h2 x.length x d rfl hd).mpr hP
    exact machine_complete (src := src) (dec := dec) (enc := enc) (x := x)
      (h3 x.length) ⟨w, hwl, hdec⟩
  · -- 可靠：任何步数上的接受 ⇒ `L x`
    intro x n hn
    obtain ⟨w, hwl, hdec⟩ := machine_sound (src := src) (dec := dec) (enc := enc) hn
    have hsz : C.size (m x.length) (enc x.length w) ≤ src x.length :=
      enc_size x.length (src x.length) w hwl
    exact (h1 x.length x rfl).mpr
      ⟨enc x.length w, hsz, (h2 x.length x (enc x.length w) rfl hsz).mp hdec⟩

/-! ## §8 原接口在 `NTIME` 下**不成立**（机器层反例） -/

/-- 「0 步接受」逼出 `start = accept`。 -/
theorem accepts_within_zero {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (x : List Bool) (h : M.AcceptsWithin x 0) :
    M.start = M.accept := by
  obtain ⟨k, hk, c, hc, hst⟩ := h
  have hk0 : k = 0 := by omega
  subst hk0
  have hc0 : c = M.init x := by simpa [NondetTM.reach] using hc
  subst hc0
  have hst' : (M.init x).state = M.accept := hst
  cases x <;> exact hst'

/-- 只有一个电路的平凡电路类（反例用）。 -/
def oneClass : CircuitClass where
  Circuit := fun _ => PUnit
  size := fun _ _ => 0
  eval := fun _ _ _ => true
  truthTable := fun n _ => List.replicate (2 ^ n) true
  truthTable_length := fun n _ => by simp

/-- **原接口不成立**：`t n = n`、`src n = 0`、`L = {[]}` 满足全部前提，
但结论会要求单台机器「0 步接受空串而拒绝 `[true]`」—— 不可能。 -/
theorem guessAndSolve_NTIME_false :
    ¬ GuessAndSolve NTIME oneClass (fun _ => 0) := by
  intro h
  have hNT := h (fun n => n) (fun _ => 0) (fun _ x _ => x = []) (fun _ x _ => decide (x = []))
    (fun x => x = [])
    (by
      intro n x _
      exact ⟨fun hx => ⟨PUnit.unit, by simp [oneClass, hx]⟩,
        fun ⟨d, _, hx⟩ => hx⟩)
    (by intro n x d _ _; simp)
    (by intro n; omega)
  obtain ⟨Q, Γ, hQ, hΓ, M, hcomp, hsound⟩ := hNT
  have h0 : M.AcceptsWithin [] 0 := hcomp [] rfl
  have hstart : M.start = M.accept := accepts_within_zero M [] h0
  have hstate : (M.init [true]).state = M.accept := by
    have h' : (M.init [true]).state = M.start := rfl
    rw [h']; exact hstart
  have hacc1 : M.AcceptsWithin [true] 0 :=
    ⟨0, le_refl 0, M.init [true], NondetTM.mem_reach_zero M _, hstate⟩
  exact absurd (hsound [true] 0 hacc1) (by simp)

/-! ## §9 `#eval` 实测 -/

/-- 演示用电路类：只有一个（无输入）门。 -/
def demoClass : CircuitClass where
  Circuit := fun _ => Unit
  size := fun _ _ => 0
  eval := fun _ _ _ => true
  truthTable := fun n _ => List.replicate (2 ^ n) true
  truthTable_length := fun n _ => by simp

/-- 演示 solver：对长度 2 的输入一律「满足」。 -/
def demoSrc : Nat → Nat := fun _ => 2
def demoDec : (n : Nat) → List Bool → demoClass.Circuit 0 → Bool :=
  fun _ x _ => x.length == 2
def demoEnc : (n : Nat) → List Bool → demoClass.Circuit 0 := fun _ _ => ()

-- 期望：真（机器是单台、可计算的）
#eval (mkMachineU (C := demoClass) (m := fun _ => 0) demoSrc demoDec demoEnc).start

-- 期望：[1, 1, 1, 2, 1, 0]
-- 解读：0/1/2 步还在读带（各 1 个格局）；第 3 步检测到结束并猜出第一位（2 个分支）；
-- 第 4 步（= |x| + B = 2 + 2）判定完成（1 个接受格局）；第 5 步没有出边。
#eval (List.range 6).map (fun k =>
  ((mkMachineU (C := demoClass) (m := fun _ => 0) demoSrc demoDec demoEnc).reach k
    ((mkMachineU (C := demoClass) (m := fun _ => 0) demoSrc demoDec demoEnc).init [true, false])).card)

-- 期望：1（第 4 步恰有一个接受格局）
#eval ((mkMachineU (C := demoClass) (m := fun _ => 0) demoSrc demoDec demoEnc).acceptsAt
  [true, false] 4).card

-- 期望：0（第 3 步还没有接受格局）
#eval ((mkMachineU (C := demoClass) (m := fun _ => 0) demoSrc demoDec demoEnc).acceptsAt
  [true, false] 3).card

end GuessSolveNTM
end PvsNP
