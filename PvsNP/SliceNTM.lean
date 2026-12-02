/-
# S2-L3b · 切片语言的猜测阶段做成真 `NTM`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom` /
`native_decide`；公理只 `propext` / `Classical.choice` / `Quot.sound`（文末自证）。

## 0. 诚实登记（先读这一段）

切片语言的语义（`SpaceSim.QueryKind.eval (.slice j q)` 的右端）是

  `∃ y, y.length = q.eval x.length ∧ d.M 在 oracle O 下接受 y`。

本文件只做**第一步可以真做的那一半**：

1. **真非确定机 `guessTM N`**（§2）：状态数有限（`N+2` 个），每步二分支写 `0/1`，
   恰好走 `N+1` 步进入接受态，接受配置的已写带段恰好是 `N` 位猜测。
   机检 `NAccepts x t ↔ N+1 ≤ t`（**精确步数**，不是上界猜的）。
2. **语义层复合 `SliceNTM`**（§3）：猜测阶段是上面那台真机；「在 oracle 下跑 `d.M`」
   这一环**不构造机器**，登记成具名谓词 `RunOracleUnderTM` + 结构字段 `link`。
   `sliceNTM_accepts_iff_slice` 给出切片语言的 `∃ y` 形状。
3. **空间账**（§4）：接受配置占带 `≤ |x| + N + 2` 格；总线
   `≤ 5(log₂ n + 2)² + (n + N + 2)`（Savitch 项常数 5 来自 `SavitchLift`）。

**没有**的东西（别拿它吹）：

* 没有把 `d.M`（OTM）编译成 `TM (Fin k) (Fin m)`：`link` 是前提，不是定理；
* 没有 `q.eval |x|` 的算术机器（本文件把 `N` 当机器参数，和 `enumSpaceDecider` 同一个惯例）；
* 没有由本文件推出 `NP ⊆ PSPACE` 或 Savitch 机器版。

-/
import PvsNP.NondetTM
import PvsNP.SavitchLift
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## §2 · 猜测机

状态 `Fin (N+2)`：`0` = 还没写；`k`（`1 ≤ k ≤ N`）= 已写 `k` 位；`N+1` = 接受。
只向右走，每步把当前格改写成 `some false` 或 `some true` 并二分支。
输入 `x` 的符号会被覆盖掉（正好当猜测带的开头 `N` 格）；
输入比 `N` 长时右边残留原输入，但这不影响「已写带段 = 恰好 `N` 位」的账。 -/

/-- 猜测机的状态：`Fin (N+2)`。`0` 起写，`k` 已写 `k` 位，`N+1` 接受。 -/
def guessStart (N : ℕ) : Fin (N + 2) := ⟨0, by omega⟩

/-- 接受态：`N+1`。 -/
def guessAccept (N : ℕ) : Fin (N + 2) := ⟨N + 1, by omega⟩

/-- 单步：格内符号任意，写出 `some false` / `some true` 两支。
（`stepN` 只在非接受态被 `NStep` 调用；接受态由 `NStep` 自己吸收。） -/
def guessStep (N : ℕ) (s : Fin (N + 2)) (a : Option Bool) :
    List (Fin (N + 2) × Option Bool × Dir) :=
  if h : s.val < N then
    [ (⟨s.val + 1, by omega⟩, some false, Dir.right),
      (⟨s.val + 1, by omega⟩, some true, Dir.right) ]
  else if hs : s.val = N then
    [ (guessAccept N, a, Dir.stay) ]
  else
    [ (s, a, Dir.stay) ]

/-- **猜测机**：写 `N` 位猜测的非确定单带机。 -/
def guessTM (N : ℕ) : NTM (Fin (N + 2)) (Option Bool) where
  start := guessStart N
  accept := guessAccept N
  blank := none
  inp := some
  stepN := guessStep N

/-! ### §2.1 单步的展开式（三条，`simp` 用） -/

theorem guessStep_of_lt {N k : ℕ} (hk : k < N) (a : Option Bool) :
    guessStep N ⟨k, by omega⟩ a =
      [(⟨k + 1, by omega⟩, some false, Dir.right),
       (⟨k + 1, by omega⟩, some true, Dir.right)] := by
  simp [guessStep, hk]

theorem guessStep_of_eq {N : ℕ} (a : Option Bool) :
    guessStep N ⟨N, by omega⟩ a = [(guessAccept N, a, Dir.stay)] := by
  have h1 : ¬ (⟨N, by omega⟩ : Fin (N + 2)).val < N := by simp
  rw [guessStep, dite_eq_right h1]
  simp [guessAccept]

theorem guessStep_of_accept {N : ℕ} (a : Option Bool) :
    guessStep N (guessAccept N) a = [(guessAccept N, a, Dir.stay)] := by
  have h1 : ¬ (guessAccept N).val < N := by simp [guessAccept]
  have h2 : ¬ (guessAccept N).val = N := by simp [guessAccept]
  rw [guessStep, dite_eq_right h1, dite_eq_right h2]

/-- 已写 `k < N` 位时状态不是接受态。 -/
theorem guessState_ne_accept {N k : ℕ} (hk : k < N) :
    (⟨k, by omega⟩ : Fin (N + 2)) ≠ guessAccept N := by
  intro h
  have hv := congrArg Fin.val h
  simp only [guessAccept, Fin.val_mk] at hv
  omega

/-- 已写满 `N` 位时状态还不是接受态（还差一步）。 -/
theorem guessStateN_ne_accept {N : ℕ} :
    (⟨N, by omega⟩ : Fin (N + 2)) ≠ guessAccept N := by
  intro h
  have hv := congrArg Fin.val h
  simp only [guessAccept, Fin.val_mk] at hv
  omega

/-- `Dir.right` 只改带头右边的结构；状态的左带恰好压入新符号。 -/
theorem move_right_left {Q Γ : Type} [DecidableEq Q] (M : NTM Q Γ) (s : Q)
    (l : List Γ) (a : Γ) (r : List Γ) :
    (M.move s l a r Dir.right).left = a :: l := by
  cases r <;> rfl

/-- 状态为 `k < N` 时单步后继集恰是两支写入。 -/
theorem guess_nstep_of_lt {N k : ℕ} (hk : k < N)
    (c : Cfg (Fin (N + 2)) (Option Bool)) (hstate : c.state = ⟨k, by omega⟩) :
    (guessTM N).NStep c =
      [(guessTM N).move ⟨k + 1, by omega⟩ c.left (some false) c.right Dir.right,
       (guessTM N).move ⟨k + 1, by omega⟩ c.left (some true) c.right Dir.right] := by
  have hne : c.state ≠ (guessTM N).accept := by
    rw [hstate]
    exact guessState_ne_accept hk
  rw [NTM.nstep_not_accept (M := guessTM N) hne, hstate]
  simp only [guessTM]
  rw [guessStep_of_lt hk c.head]
  rfl

/-- 状态为 `N` 时单步后继集恰是「转入接受态」（`stay`，带不变）。 -/
theorem guess_nstep_of_eq {N : ℕ} (c : Cfg (Fin (N + 2)) (Option Bool))
    (hstate : c.state = ⟨N, by omega⟩) :
    (guessTM N).NStep c =
      [(guessTM N).move (guessAccept N) c.left c.head c.right Dir.stay] := by
  have hne : c.state ≠ (guessTM N).accept := by
    rw [hstate]
    exact guessStateN_ne_accept
  rw [NTM.nstep_not_accept (M := guessTM N) hne, hstate]
  simp only [guessTM]
  rw [guessStep_of_eq]
  rfl

/-- `Dir.right` 不会增加右带长度。 -/
theorem move_right_right_len {Q Γ : Type} [DecidableEq Q] (M : NTM Q Γ) (s : Q)
    (l : List Γ) (a : Γ) (r : List Γ) :
    (M.move s l a r Dir.right).right.length ≤ r.length := by
  cases r with
  | nil => simp [NTM.move]
  | cons b r' => simp [NTM.move]

/-! ### §2.2 走 `k` 步的形状：状态值、左带词、非空 -/

/-- 走 `k ≤ N` 步，状态值恰好是 `k`（确定性状态推进，分支只影响带）。 -/
theorem guess_nrun_state_le {N : ℕ} (x : List Bool) :
    ∀ (k : ℕ), k ≤ N → ∀ c ∈ (guessTM N).NRun k ((guessTM N).init x), c.state.val = k := by
  intro k
  induction k with
  | zero =>
    intro _ c hc
    have hc0 : c = (guessTM N).init x := by simpa [NTM.NRun] using hc
    subst hc0
    cases x <;> rfl
  | succ k ih =>
    intro hk c hc
    have hmem : c ∈ (guessTM N).NRun (k + 1) ((guessTM N).init x) := hc
    rw [show (guessTM N).NRun (k + 1) ((guessTM N).init x)
        = ((guessTM N).NRun k ((guessTM N).init x)).flatMap (guessTM N).NStep from rfl,
      List.mem_flatMap] at hmem
    obtain ⟨d, hd, hcd⟩ := hmem
    have hdk : d.state.val = k := ih (by omega) d hd
    have hst : d.state = ⟨k, by omega⟩ := Fin.ext hdk
    have hne : d.state ≠ (guessTM N).accept := by
      rw [hst]
      exact guessState_ne_accept (by omega)
    rw [guess_nstep_of_lt (N := N) (k := k) (by omega) d hst] at hcd
    simp at hcd
    rcases hcd with rfl | rfl <;> cases d.right <;> simp [NTM.move]

/-- 走 `k ≤ N` 步，左带就是「某个长度 `k` 的词」的反序（`some` 编码）。 -/
theorem guess_nrun_left_le {N : ℕ} (x : List Bool) :
    ∀ (k : ℕ), k ≤ N → ∀ c ∈ (guessTM N).NRun k ((guessTM N).init x),
      ∃ y : List Bool, y.length = k ∧ c.left = (y.map some).reverse := by
  intro k
  induction k with
  | zero =>
    intro _ c hc
    refine ⟨[], rfl, ?_⟩
    have hc0 : c = (guessTM N).init x := by simpa [NTM.NRun] using hc
    subst hc0
    cases x <;> rfl
  | succ k ih =>
    intro hk c hc
    rw [show (guessTM N).NRun (k + 1) ((guessTM N).init x)
        = ((guessTM N).NRun k ((guessTM N).init x)).flatMap (guessTM N).NStep from rfl,
      List.mem_flatMap] at hc
    obtain ⟨d, hd, hcd⟩ := hc
    obtain ⟨y, hy, hyl⟩ := ih (by omega) d hd
    have hdk : d.state.val = k := guess_nrun_state_le x k (by omega) d hd
    have hst : d.state = ⟨k, by omega⟩ := Fin.ext hdk
    have hne : d.state ≠ (guessTM N).accept := by
      rw [hst]
      exact guessState_ne_accept (by omega)
    rw [guess_nstep_of_lt (N := N) (k := k) (by omega) d hst] at hcd
    simp at hcd
    rcases hcd with rfl | rfl
    · refine ⟨y ++ [false], by simp [hy], ?_⟩
      rw [move_right_left, hyl]
      simp [List.map_append, List.reverse_append]
    · refine ⟨y ++ [true], by simp [hy], ?_⟩
      rw [move_right_left, hyl]
      simp [List.map_append, List.reverse_append]

/-- 走 `k ≤ N+1` 步，后继集非空（不接受前每步都有两支）。 -/
theorem guess_nrun_nonempty {N : ℕ} (x : List Bool) :
    ∀ (k : ℕ), k ≤ N + 1 → (guessTM N).NRun k ((guessTM N).init x) ≠ [] := by
  intro k
  induction k with
  | zero => intro _; simp [NTM.NRun]
  | succ k ih =>
    intro hk
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _
      (ih (by omega) : (guessTM N).NRun k ((guessTM N).init x) ≠ [])
    have hdk : d.state.val = k := guess_nrun_state_le x k (by omega) d hd
    intro hnil
    rcases lt_or_eq_of_le (show k ≤ N by omega) with hlt | heq
    · have hst : d.state = ⟨k, by omega⟩ := Fin.ext hdk
      have hmem : (guessTM N).move ⟨k + 1, by omega⟩ d.left (some false) d.right Dir.right
          ∈ (guessTM N).NRun (k + 1) ((guessTM N).init x) := by
        rw [show (guessTM N).NRun (k + 1) ((guessTM N).init x)
            = ((guessTM N).NRun k ((guessTM N).init x)).flatMap (guessTM N).NStep from rfl]
        exact List.mem_flatMap.2 ⟨d, hd, by
          rw [guess_nstep_of_lt (N := N) (k := k) hlt d hst]
          exact List.mem_cons_self⟩
      rw [hnil] at hmem
      simp at hmem
    · have hst : d.state = ⟨N, by omega⟩ := Fin.ext (hdk.trans heq)
      have hmem : (guessTM N).move (guessAccept N) d.left d.head d.right Dir.stay
          ∈ (guessTM N).NRun (k + 1) ((guessTM N).init x) := by
        rw [show (guessTM N).NRun (k + 1) ((guessTM N).init x)
            = ((guessTM N).NRun k ((guessTM N).init x)).flatMap (guessTM N).NStep from rfl]
        exact List.mem_flatMap.2 ⟨d, hd, by
          rw [guess_nstep_of_eq (N := N) d hst]
          exact List.mem_singleton.2 rfl⟩
      rw [hnil] at hmem
      simp at hmem

/-- 走 `N+1` 步后状态就是接受态（此时已写满 `N` 位）。 -/
theorem guess_nrun_state_accept {N : ℕ} (x : List Bool) :
    ∀ c ∈ (guessTM N).NRun (N + 1) ((guessTM N).init x), c.state = guessAccept N := by
  intro c hc
  rw [show (guessTM N).NRun (N + 1) ((guessTM N).init x)
      = ((guessTM N).NRun N ((guessTM N).init x)).flatMap (guessTM N).NStep from rfl,
    List.mem_flatMap] at hc
  obtain ⟨d, hd, hcd⟩ := hc
  have hdk : d.state.val = N := guess_nrun_state_le x N le_rfl d hd
  have hst : d.state = ⟨N, by omega⟩ := Fin.ext hdk
  have hne : d.state ≠ (guessTM N).accept := by
    rw [hst]
    exact guessStateN_ne_accept
  rw [guess_nstep_of_eq (N := N) d hst] at hcd
  simp only [List.mem_singleton] at hcd
  subst hcd
  rfl

/-- 接受态吸收：一旦都到接受态，后继集不变。 -/
theorem guess_nrun_stable {N : ℕ} (x : List Bool) (j : ℕ) :
    (guessTM N).NRun (N + 1 + j) ((guessTM N).init x)
      = (guessTM N).NRun (N + 1) ((guessTM N).init x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hstep : (guessTM N).NRun (N + 1 + (j + 1)) ((guessTM N).init x)
        = ((guessTM N).NRun (N + 1 + j) ((guessTM N).init x)).flatMap (guessTM N).NStep := by
      rw [show N + 1 + (j + 1) = (N + 1 + j) + 1 from by omega]
      rfl
    rw [hstep, ih]
    have hflat : ∀ l : List (Cfg (Fin (N + 2)) (Option Bool)),
        (∀ c ∈ l, c.state = (guessTM N).accept) → l.flatMap (guessTM N).NStep = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons c cs ihc =>
        intro hl
        have hc : c.state = (guessTM N).accept := hl c (by simp)
        have hcs : ∀ d ∈ cs, d.state = (guessTM N).accept :=
          fun d hd => hl d (by simp [hd])
        simp [List.flatMap_cons, NTM.nstep_accept (M := guessTM N) hc, ihc hcs]
    have : ((guessTM N).NRun (N + 1) ((guessTM N).init x)).flatMap (guessTM N).NStep
        = (guessTM N).NRun (N + 1) ((guessTM N).init x) :=
      hflat _ (guess_nrun_state_accept x)
    rw [this]

/-- 走 `N+1` 步（接受步）时左带仍是某个长度 `N` 的词。 -/
theorem guess_nrun_left_accept {N : ℕ} (x : List Bool) :
    ∀ c ∈ (guessTM N).NRun (N + 1) ((guessTM N).init x),
      ∃ y : List Bool, y.length = N ∧ c.left = (y.map some).reverse := by
  intro c hc
  rw [show (guessTM N).NRun (N + 1) ((guessTM N).init x)
      = ((guessTM N).NRun N ((guessTM N).init x)).flatMap (guessTM N).NStep from rfl,
    List.mem_flatMap] at hc
  obtain ⟨d, hd, hcd⟩ := hc
  obtain ⟨y, hy, hyl⟩ := guess_nrun_left_le x N le_rfl d hd
  have hdk : d.state.val = N := guess_nrun_state_le x N le_rfl d hd
  have hst : d.state = ⟨N, by omega⟩ := Fin.ext hdk
  rw [guess_nstep_of_eq (N := N) d hst] at hcd
  simp only [List.mem_singleton] at hcd
  subst hcd
  exact ⟨y, hy, hyl⟩

/-- 所有 `k ≥ N+1` 步的状态都是接受态。 -/
theorem guess_nrun_state_ge {N : ℕ} (x : List Bool) {k : ℕ} (hk : N + 1 ≤ k) :
    ∀ c ∈ (guessTM N).NRun k ((guessTM N).init x), c.state = guessAccept N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show N + 1 + j = N + 1 + j from rfl, guess_nrun_stable x j]
  exact guess_nrun_state_accept x

/-! ### §2.3 接受判据：**精确** `N+1` 步 -/

/-- **主定理（猜测机）**：`guessTM N` 在 `x` 上接受 ⟺ `t ≥ N+1`。

与 `x` 的内容无关（输入只被覆盖），但**不是**恒接受机：每个 `x` 都要恰好
`N+1` 步，`N` 位猜测由二分支真正写出来。 -/
theorem guessTM_accepts_iff {N : ℕ} (x : List Bool) (t : ℕ) :
    (guessTM N).NAccepts x t ↔ N + 1 ≤ t := by
  constructor
  · rintro ⟨s, hs, c, hc, hacc⟩
    by_contra hcon
    have hsn : s ≤ N := by omega
    have hval := guess_nrun_state_le x s hsn c hc
    have hv : (guessTM N).accept.val = N + 1 := rfl
    have : c.state.val = N + 1 := by rw [hacc, hv]
    omega
  · intro ht
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _
      (guess_nrun_nonempty x (N + 1) le_rfl)
    exact ⟨N + 1, ht, c, hc, guess_nrun_state_accept x c hc⟩

/-- 接受配置的已写带段恰好是 `N` 位猜测（这是 §2 要的「带上正好 `N` 个猜测位」）。 -/
theorem guessTM_accepts_word {N : ℕ} (x : List Bool) {t : ℕ}
    (h : (guessTM N).NAccepts x t) :
    ∃ (s : ℕ) (_ : s ≤ t) (c : Cfg (Fin (N + 2)) (Option Bool)),
      c ∈ (guessTM N).NRun s ((guessTM N).init x) ∧ c.state = (guessTM N).accept ∧
      ∃ y : List Bool, y.length = N ∧ c.left = (y.map some).reverse := by
  obtain ⟨s, hs, c, hc, hacc⟩ := h
  have hsn : N + 1 ≤ s := (guessTM_accepts_iff x s).1 ⟨s, le_rfl, c, hc, hacc⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hsn
  have hc' : c ∈ (guessTM N).NRun (N + 1) ((guessTM N).init x) := by
    simpa [guess_nrun_stable x j] using hc
  obtain ⟨y, hy, hyl⟩ := guess_nrun_left_accept x c hc'
  exact ⟨N + 1 + j, hs, c, hc, hacc, y, hy, hyl⟩

/-! ## §3 · 语义层复合：`SliceNTM` + 具名前提 `RunOracleUnderTM`

⚠️ 这一节**不构造**「把 `d.M` 编成 `TM`」的机器（见 §0）。猜测阶段是真机；
第二阶段登记为谓词 + 衔接前提。 -/

/-- **具名前提**：`d.M` 在 oracle 下接受哪些猜测词。本文件只登记语义，
不构造它的机器实现（机器层缺口见 §0）。 -/
def RunOracleUnderTM (dAccepts : List Bool → Prop) (y : List Bool) : Prop := dAccepts y

/-- **切片机（语义层组合）**：固定的真猜测机 + 第二阶段谓词 + 衔接前提。 -/
structure SliceNTM (q : ℕ[X]) (n : ℕ) where
  /-- 判定阶段（具名前提）：`d.M` 接受的猜测词集合。 -/
  dAccepts : List Bool → Prop
  /-- **衔接前提**（本文件唯一未证的一环，故列为结构字段）：
      猜测机一旦接受，带上就有某个 `q.eval n` 位的词，且该词属于 `d.M` 的接受集。 -/
  link : ∀ (x : List Bool) (t : ℕ), (guessTM (q.eval n)).NAccepts x t →
    ∃ y : List Bool, y.length = q.eval n ∧ RunOracleUnderTM dAccepts y

/-- 猜测阶段（真机，固定）。 -/
def SliceNTM.guess (S : SliceNTM q n) : NTM (Fin (q.eval n + 2)) (Option Bool) :=
  guessTM (q.eval n)

/-- 复合机的接受：就是猜测阶段接受（第二阶段的语义由 `link` 保证）。 -/
def SliceNTM.NAccepts (S : SliceNTM q n) (x : List Bool) (t : ℕ) : Prop :=
  (guessTM (q.eval n)).NAccepts x t

/-- **主定理（切片语义）**：复合机接受 ⟺ 时间够 + 存在 `q.eval n` 位的猜测词
使 `d.M`（在 oracle 下）接受。 -/
theorem sliceNTM_NAccepts_iff {q : ℕ[X]} {n : ℕ} (S : SliceNTM q n)
    (x : List Bool) (t : ℕ) :
    S.NAccepts x t ↔
      q.eval n + 1 ≤ t ∧ ∃ y : List Bool, y.length = q.eval n ∧ RunOracleUnderTM S.dAccepts y := by
  constructor
  · intro h
    exact ⟨(guessTM_accepts_iff x t).1 h, S.link x t h⟩
  · rintro ⟨ht, _⟩
    exact (guessTM_accepts_iff x t).2 ht

/-- **切片语言的 `∃ y` 形状**（`∃ t` 把时间界吸收掉）：
   `∃ y, |y| = q(|x|) ∧ d.M 接受 y`。 -/
theorem sliceNTM_accepts_iff_slice {q : ℕ[X]} (S : SliceNTM q x.length) :
    (∃ t : ℕ, S.NAccepts x t) ↔
      ∃ y : List Bool, y.length = q.eval x.length ∧ RunOracleUnderTM S.dAccepts y := by
  constructor
  · rintro ⟨t, ht⟩
    exact (sliceNTM_NAccepts_iff S x t).1 ht |>.2
  · rintro ⟨y, hy, hd⟩
    exact ⟨q.eval x.length + 1, (sliceNTM_NAccepts_iff S x _).2 ⟨le_rfl, y, hy, hd⟩⟩

/-! ## §4 · 空间账

`tapeCells` 是左右带 + 1 格带头的显式计数。猜测机只向右走，所以
右带不增长、左带每步最多 +1。 -/

/-- 配置占带格数（左右带 + 带头那一格）。 -/
def ntmTapeCells {Q Γ : Type} (c : Cfg Q Γ) : ℕ :=
  c.left.length + 1 + c.right.length

/-- 走 `k` 步，左带长度不超过 `k`。 -/
theorem guess_left_length_le {N : ℕ} (x : List Bool) :
    ∀ (k : ℕ) (c : Cfg (Fin (N + 2)) (Option Bool)),
      c ∈ (guessTM N).NRun k ((guessTM N).init x) → c.left.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro c hc
    have hc0 : c = (guessTM N).init x := by simpa [NTM.NRun] using hc
    subst hc0
    cases x <;> simp [NTM.init]
  | succ k ih =>
    intro c hc
    rw [show (guessTM N).NRun (k + 1) ((guessTM N).init x)
        = ((guessTM N).NRun k ((guessTM N).init x)).flatMap (guessTM N).NStep from rfl,
      List.mem_flatMap] at hc
    obtain ⟨d, hd, hcd⟩ := hc
    have hdle := ih d hd
    by_cases hacc : d.state = (guessTM N).accept
    · rw [NTM.nstep_accept (M := guessTM N) hacc] at hcd
      simp only [List.mem_singleton] at hcd
      subst hcd
      omega
    · have hk : k ≤ N := by
        by_contra hk'
        exact hacc (guess_nrun_state_ge x (k := k) (by omega) d hd)
      have hdk : d.state.val = k := guess_nrun_state_le x k hk d hd
      have hst : d.state = ⟨k, by omega⟩ := Fin.ext hdk
      rcases lt_or_eq_of_le hk with hlt | heq
      · rw [guess_nstep_of_lt (N := N) (k := k) hlt d hst] at hcd
        simp at hcd
        rcases hcd with rfl | rfl <;> rw [move_right_left] <;> simp <;> omega
      · have hstN : d.state = ⟨N, by omega⟩ := Fin.ext (hdk.trans heq)
        rw [guess_nstep_of_eq (N := N) d hstN] at hcd
        simp only [List.mem_singleton] at hcd
        subst hcd
        show d.left.length ≤ k + 1
        omega

/-- 走 `k` 步，右带长度不超过初始右带长度（只向右走，边扫边覆盖）。 -/
theorem guess_right_length_le {N : ℕ} (x : List Bool) :
    ∀ (k : ℕ) (c : Cfg (Fin (N + 2)) (Option Bool)),
      c ∈ (guessTM N).NRun k ((guessTM N).init x) → c.right.length ≤ x.length := by
  intro k
  induction k with
  | zero =>
    intro c hc
    have hc0 : c = (guessTM N).init x := by simpa [NTM.NRun] using hc
    subst hc0
    cases x <;> simp [NTM.init]
  | succ k ih =>
    intro c hc
    rw [show (guessTM N).NRun (k + 1) ((guessTM N).init x)
        = ((guessTM N).NRun k ((guessTM N).init x)).flatMap (guessTM N).NStep from rfl,
      List.mem_flatMap] at hc
    obtain ⟨d, hd, hcd⟩ := hc
    have hdle := ih d hd
    by_cases hacc : d.state = (guessTM N).accept
    · rw [NTM.nstep_accept (M := guessTM N) hacc] at hcd
      simp only [List.mem_singleton] at hcd
      subst hcd
      exact hdle
    · have hk : k ≤ N := by
        by_contra hk'
        exact hacc (guess_nrun_state_ge x (k := k) (by omega) d hd)
      have hdk : d.state.val = k := guess_nrun_state_le x k hk d hd
      have hst : d.state = ⟨k, by omega⟩ := Fin.ext hdk
      rcases lt_or_eq_of_le hk with hlt | heq
      · rw [guess_nstep_of_lt (N := N) (k := k) hlt d hst] at hcd
        simp at hcd
        rcases hcd with rfl | rfl <;>
          exact le_trans (move_right_right_len (guessTM N) _ _ _ _) hdle
      · have hstN : d.state = ⟨N, by omega⟩ := Fin.ext (hdk.trans heq)
        rw [guess_nstep_of_eq (N := N) d hstN] at hcd
        simp only [List.mem_singleton] at hcd
        subst hcd
        show d.right.length ≤ x.length
        exact hdle

/-- 接受配置的占带（在 `N+1` 步）不超过 `|x| + N + 2`。 -/
theorem guess_tapeCells_accept_le {N : ℕ} (x : List Bool) :
    ∃ c ∈ (guessTM N).NRun (N + 1) ((guessTM N).init x),
      c.state = guessAccept N ∧ ntmTapeCells c ≤ x.length + N + 2 := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _
    (guess_nrun_nonempty x (N + 1) le_rfl)
  have hacc := guess_nrun_state_accept x c hc
  have hleft := guess_left_length_le x (N + 1) c hc
  have hright := guess_right_length_le x (N + 1) c hc
  refine ⟨c, hc, hacc, ?_⟩
  unfold ntmTapeCells
  omega

/-- **切片空间预算**：Savitch 项（常数 5，见 `SavitchLift.acceptScan_space_le_five`）
加猜测/输入项。 -/
def sliceSpaceBudget (n N : ℕ) : ℕ :=
  5 * (Nat.log2 n + 2) ^ 2 + (n + N + 2)

/-- **主定理（空间账）**：猜测阶段的接受配置装得进预算。 -/
theorem sliceNTM_space_le_budget (q : ℕ[X]) (x : List Bool) :
    ∃ c ∈ (guessTM (q.eval x.length)).NRun (q.eval x.length + 1)
        ((guessTM (q.eval x.length)).init x),
      c.state = (guessTM (q.eval x.length)).accept ∧
      ntmTapeCells c ≤ sliceSpaceBudget x.length (q.eval x.length) := by
  obtain ⟨c, hc, hacc, hle⟩ := guess_tapeCells_accept_le (N := q.eval x.length) x
  exact ⟨c, hc, hacc, by unfold sliceSpaceBudget; omega⟩

/-- 预算的显式展开（便于人工核对）。 -/
theorem sliceSpaceBudget_explicit (n N : ℕ) :
    sliceSpaceBudget n N = 5 * (Nat.log2 n + 2) ^ 2 + n + N + 2 := by
  unfold sliceSpaceBudget
  ring

/-! ## §5 · 边界自检（具体 `N` 钉住行为） -/

-- `N = 0`：没有猜测位，一步就接受。
example (x : List Bool) : (guessTM 0).NAccepts x 1 :=
  (guessTM_accepts_iff x 1).2 (by omega)

example (x : List Bool) : ¬ (guessTM 0).NAccepts x 0 := by
  intro h
  have := (guessTM_accepts_iff x 0).1 h
  omega

-- `N = 3`：恰好 4 步接受，3 步不够。
example (x : List Bool) : (guessTM 3).NAccepts x 4 :=
  (guessTM_accepts_iff x 4).2 (by omega)

example (x : List Bool) : ¬ (guessTM 3).NAccepts x 3 := by
  intro h
  have := (guessTM_accepts_iff x 3).1 h
  omega

-- 状态数与接受态索引。
example : (guessTM 5).accept.val = 6 := rfl
example : Fintype.card (Fin 7) = 7 := rfl

-- 预算在具体数上的值（`x.length = 4`、`q.eval 4 = 3` 时是 `5·16 + 9`）。
example : sliceSpaceBudget 4 3 = 5 * (2 + 2) ^ 2 + 4 + 3 + 2 := by decide

/-! ## §6 · 公理自证 -/

#print axioms guessTM_accepts_iff
#print axioms guessTM_accepts_word
#print axioms guess_nrun_state_ge
#print axioms sliceNTM_NAccepts_iff
#print axioms sliceNTM_accepts_iff_slice
#print axioms sliceNTM_space_le_budget
#print axioms sliceSpaceBudget_explicit

end PvsNP
