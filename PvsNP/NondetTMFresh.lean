import PvsNP.TuringMachine
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

/-!
# R5b — 非确定单带图灵机（真定义 + 一台 2 路分支玩具机）

仓库里原有的一切机器都是确定的（`PvsNP.TM`：`δ : Q → Γ → Q × Γ × Dir`）。
本文件补上公共洞的第一块：**非确定机**。

* `NondetTM`：`δ : Q → Γ → Finset (Γ × Dir × Q)` —— 每个（状态，读到的符号）
  给出一个**有限**的后继集合（写什么、往哪走、进哪个状态）。
* `stepN`：一步的后继格局集合（`Finset`）。
* `runs n c c'`：存在一条**长度恰为 `n`** 的路径从 `c` 到 `c'`（`c' ∈ reach n c`）。
* `runsLE n c c'`：存在一条长度 **≤ n** 的路径。
* `AcceptsWithin x n`：存在一条长度 ≤ n 的路径，终点在 `accept` 状态。

玩具机 `toy`：3 个状态（`q0 / q1 / qA`）、2 个带符号（`Bool`），
每个状态对任何符号都恰好有 **2 条**出边（写 `true` 进 `q0`，或写 `false` 前进
`q0 ↦ q1 ↦ qA ↦ q1`），头始终右移。

结果（全部 `decide` / `#eval` 实测，非空真）：
* `toyWords_length : (toyWords k).length = 2^k` —— 选择序列恰好 `2^k` 条；
* `toy_paths_three : (toy.reach 3 toyInit).card = 8` —— 3 步后恰有 8 个互不相同的格局；
* `toy_one_accept : (toy.acceptsAt [] 3).card = 1` —— 3 步后**恰有一条**接受路径。

口径：零 sorry / 零 admit / 零新增 axiom；只新建本文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

/-! ## §1 非确定单带图灵机 -/

/-- 非确定单带图灵机。`δ q a` 是有限个 `(写入符号, 头方向, 新状态)` 三元组。 -/
structure NondetTM (Q Γ : Type) where
  /-- 起始状态 -/
  start : Q
  /-- 接受状态 -/
  accept : Q
  /-- 拒绝状态 -/
  reject : Q
  /-- 空白符号 -/
  blank : Γ
  /-- 输入字母表 `Bool` 嵌入带字母表 -/
  inp : Bool → Γ
  /-- 非确定转移：每个（状态，符号）给一个有限后继集 -/
  δ : Q → Γ → Finset (Γ × Dir × Q)

namespace NondetTM

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-- 停机：处于接受或拒绝状态。 -/
def halted (M : NondetTM Q Γ) (c : Cfg Q Γ) : Prop :=
  c.state = M.accept ∨ c.state = M.reject

instance haltedDec (M : NondetTM Q Γ) (c : Cfg Q Γ) : Decidable (M.halted c) := by
  unfold halted; infer_instance

/-- 移动头（写出区域之外的格子都是空白），与确定版 `TM.move` 同口径。 -/
def moveN (M : NondetTM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) : Dir → Cfg Q Γ
  | .stay => ⟨s, l, a, r⟩
  | .left => match l with
    | [] => ⟨s, [], M.blank, a :: r⟩
    | b :: l' => ⟨s, l', b, a :: r⟩
  | .right => match r with
    | [] => ⟨s, a :: l, M.blank, []⟩
    | b :: r' => ⟨s, a :: l, b, r'⟩

/-- 把一条转移三元组作用到格局上。 -/
def fire (M : NondetTM Q Γ) (c : Cfg Q Γ) (t : Γ × Dir × Q) : Cfg Q Γ :=
  M.moveN t.2.2 c.left t.1 c.right t.2.1

/-- 一步：所有后继格局。**不**对停机格局做特殊处理（非确定机停机 = 无出边）。 -/
def stepN (M : NondetTM Q Γ) (c : Cfg Q Γ) : Finset (Cfg Q Γ) :=
  (M.δ c.state c.head).image (fun t => M.fire c t)

/-- 从 `c` 出发、**恰好 `n` 步**可达的格局集合。 -/
def reach (M : NondetTM Q Γ) : ℕ → Cfg Q Γ → Finset (Cfg Q Γ)
  | 0, c => {c}
  | n + 1, c => (reach M n c).biUnion (fun c' => M.stepN c')

/-- `c'` 在从 `c` 出发的一条长度恰为 `n` 的路径上。 -/
def runs (M : NondetTM Q Γ) (n : ℕ) (c c' : Cfg Q Γ) : Prop := c' ∈ M.reach n c

/-- `c'` 在从 `c` 出发的一条长度 ≤ `n` 的路径上。 -/
def runsLE (M : NondetTM Q Γ) (n : ℕ) (c c' : Cfg Q Γ) : Prop :=
  ∃ k, k ≤ n ∧ c' ∈ M.reach k c

/-- 输入 `x` 上的初始格局（头在第一个输入符号上）。 -/
def init (M : NondetTM Q Γ) (x : List Bool) : Cfg Q Γ :=
  match x with
  | [] => ⟨M.start, [], M.blank, []⟩
  | b :: bs => ⟨M.start, [], M.inp b, bs.map M.inp⟩

/-- 存在一条长度 ≤ `n` 的路径，终点状态是 `accept`。 -/
def AcceptsWithin (M : NondetTM Q Γ) (x : List Bool) (n : ℕ) : Prop :=
  ∃ k, k ≤ n ∧ ∃ c ∈ M.reach k (M.init x), c.state = M.accept

/-- 长度为**恰好** `n` 的路径里，终点在 `accept` 的那些格局。 -/
def acceptsAt (M : NondetTM Q Γ) (x : List Bool) (n : ℕ) : Finset (Cfg Q Γ) :=
  (M.reach n (M.init x)).filter (fun c => c.state = M.accept)

/-! ### §1.1 两条拼接引理 -/

theorem mem_reach_zero (M : NondetTM Q Γ) (c : Cfg Q Γ) : c ∈ M.reach 0 c := by
  simp [reach]

theorem mem_reach_succ (M : NondetTM Q Γ) {n : ℕ} {c c' c'' : Cfg Q Γ}
    (h1 : c' ∈ M.reach n c) (h2 : c'' ∈ M.stepN c') : c'' ∈ M.reach (n + 1) c := by
  simp only [reach, Finset.mem_biUnion]
  exact ⟨c', h1, h2⟩

/-- 一条边接一段路径。 -/
theorem mem_step_reach (M : NondetTM Q Γ) {n : ℕ} :
    ∀ {c₀ c₁ c₂ : Cfg Q Γ}, c₁ ∈ M.stepN c₀ → c₂ ∈ M.reach n c₁ →
      c₂ ∈ M.reach (n + 1) c₀ := by
  induction n with
  | zero =>
    intro c₀ c₁ c₂ hs hr
    have h : c₂ = c₁ := by simpa [reach] using hr
    subst h
    simpa [reach] using hs
  | succ n ih =>
    intro c₀ c₁ c₂ hs hr
    obtain ⟨mid, hmid, hstep⟩ := by
      simpa [reach, Finset.mem_biUnion] using hr
    have h₁ : mid ∈ M.reach (n + 1) c₀ := ih hs hmid
    have h₂ : c₂ ∈ M.reach ((n + 1) + 1) c₀ := M.mem_reach_succ h₁ hstep
    simpa using h₂

/-- 路径拼接：先走 `n1` 步到 `c'`，再走 `n2` 步 → 总长 `n1 + n2`。 -/
theorem mem_reach_add (M : NondetTM Q Γ) {n1 : ℕ} :
    ∀ {n2 : ℕ} {c c' c'' : Cfg Q Γ}, c' ∈ M.reach n1 c →
      c'' ∈ M.reach n2 c' → c'' ∈ M.reach (n1 + n2) c := by
  induction n1 with
  | zero =>
    intro n2 c c' c'' h1 h2
    have h : c' = c := by simpa [reach] using h1
    subst h
    simpa using h2
  | succ n1 ih =>
    intro n2 c c' c'' h1 h2
    obtain ⟨mid, hmid, hstep⟩ := by
      simpa [reach, Finset.mem_biUnion] using h1
    have hA : c'' ∈ M.reach (n2 + 1) mid := M.mem_step_reach hstep h2
    have hB : c'' ∈ M.reach (n1 + (n2 + 1)) c := ih hmid hA
    simpa [Nat.succ_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hB

theorem mem_stepN (M : NondetTM Q Γ) {c c' : Cfg Q Γ} (t : Γ × Dir × Q)
    (ht : t ∈ M.δ c.state c.head) (h : M.fire c t = c') : c' ∈ M.stepN c := by
  simp only [stepN, Finset.mem_image]
  exact ⟨t, ht, h⟩

end NondetTM

/-! ## §2 玩具机：3 状态、2 带符号、每步 2 路分支 -/

/-- 玩具机的三个状态。 -/
inductive ToyQ where
  | q0
  | q1
  | qA
  deriving DecidableEq, BEq, Repr

/-- 转移表：每个状态、每个符号都恰有两条出边。

* 分支 A（写 `true`）→ 回 `q0`；
* 分支 B（写 `false`）→ `q0 ↦ q1`，`q1 ↦ qA`，`qA ↦ q1`。
-/
def toyDelta : ToyQ → Bool → Finset (Bool × Dir × ToyQ)
  | .q0, _ => {(true, .right, .q0), (false, .right, .q1)}
  | .q1, _ => {(true, .right, .q0), (false, .right, .qA)}
  | .qA, _ => {(true, .right, .q0), (false, .right, .q1)}

/-- 玩具非确定机。 -/
def toy : NondetTM ToyQ Bool :=
  { start := .q0
    accept := .qA
    reject := .q1
    blank := false
    inp := id
    δ := toyDelta }

/-- 选择位：`false` 走分支 A（写 `true` 回 `q0`），`true` 走分支 B。 -/
def toyEdge (q : ToyQ) (bit : Bool) : Bool × Dir × ToyQ :=
  match bit with
  | false => (true, .right, .q0)
  | true =>
    match q with
    | .q0 => (false, .right, .q1)
    | .q1 => (false, .right, .qA)
    | .qA => (false, .right, .q1)

/-- `toyEdge` 真的落在转移集里（不是凭空捏的路径）。 -/
theorem toyEdge_mem (q : ToyQ) (a bit : Bool) : toyEdge q bit ∈ toyDelta q a := by
  cases q <;> cases bit <;> simp [toyEdge, toyDelta]

/-- 玩具机在空输入上的初始格局。 -/
def toyInit : Cfg ToyQ Bool := toy.init []

/-- 按一个选择位走一步。 -/
def toyStepCfg (c : Cfg ToyQ Bool) (bit : Bool) : Cfg ToyQ Bool :=
  toy.fire c (toyEdge c.state bit)

theorem toyStepCfg_mem (c : Cfg ToyQ Bool) (bit : Bool) :
    toyStepCfg c bit ∈ toy.stepN c := by
  refine NondetTM.mem_stepN toy (toyEdge c.state bit) ?_ rfl
  exact toyEdge_mem c.state c.head bit

/-- 沿一串选择位走。 -/
def toyRunFrom (c : Cfg ToyQ Bool) : List Bool → Cfg ToyQ Bool
  | [] => c
  | b :: bs => toyRunFrom (toyStepCfg c b) bs

/-- 从初始格局沿一串选择位走到的那个格局。 -/
def toyRun (w : List Bool) : Cfg ToyQ Bool := toyRunFrom toyInit w

/-- 每条选择序列都是真路径。 -/
theorem toyRunFrom_runs (c : Cfg ToyQ Bool) (w : List Bool) :
    toyRunFrom c w ∈ toy.reach w.length c := by
  induction w generalizing c with
  | nil => simpa [toyRunFrom] using NondetTM.mem_reach_zero toy c
  | cons b bs ih =>
    have h1 : toyStepCfg c b ∈ toy.reach 1 c :=
      NondetTM.mem_reach_succ toy (NondetTM.mem_reach_zero toy c) (toyStepCfg_mem c b)
    have h2 : toyRunFrom (toyStepCfg c b) bs ∈ toy.reach bs.length (toyStepCfg c b) :=
      ih (toyStepCfg c b)
    have h3 : toyRunFrom (toyStepCfg c b) bs ∈ toy.reach (1 + bs.length) c :=
      NondetTM.mem_reach_add toy (n1 := 1) (n2 := bs.length)
        (c := c) (c' := toyStepCfg c b) h1
        (c'' := toyRunFrom (toyStepCfg c b) bs) h2
    simpa [toyRunFrom, Nat.add_comm] using h3

/-- 枚举所有长度 `k` 的选择序列（`2^k` 条）。 -/
def toyWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let l := toyWords n
    l.map (fun w => w ++ [false]) ++ l.map (fun w => w ++ [true])

/-- **路径条数**：长度 `k` 的选择序列恰好 `2^k` 条。 -/
theorem toyWords_length (k : ℕ) : (toyWords k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [toyWords, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- 等价的公开名字（任务书口径）。 -/
theorem toy_paths (k : ℕ) : (toyWords k).length = 2 ^ k := toyWords_length k

/-! ## §3 `#eval` 实测（k = 3） -/

-- info: 8
#eval (toyWords 3).length

-- info: 8
#eval (toy.reach 3 toyInit).card

-- info: 1
#eval (toy.acceptsAt [] 3).card

-- info: 1
#eval (toy.acceptsAt [] 2).card

-- 打印 3 步后唯一接受的选择序列
#eval (toyWords 3).filter (fun w => (toyRun w).state == ToyQ.qA)

/-! ## §4 定死的结论（`decide`，非 native，无新 axiom） -/

/-- `toyWords k` 里每条选择序列长度都恰是 `k`。 -/
theorem toyWords_length_mem (k : ℕ) : ∀ w ∈ toyWords k, w.length = k := by
  induction k with
  | zero =>
    intro w hw
    simp only [toyWords, List.mem_singleton] at hw
    subst hw
    rfl
  | succ k ih =>
    intro w hw
    simp only [toyWords, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [ih v hv]

/-- 每条选择序列都真能跑（终点确实在 `reach k` 里）。 -/
theorem toy_all_paths_legal (k : ℕ) :
    ∀ w ∈ toyWords k, NondetTM.runs toy k toyInit (toyRun w) := by
  intro w hw
  have h := toyRunFrom_runs toyInit w
  have hl : w.length = k := toyWords_length_mem k w hw
  simpa [NondetTM.runs, toyRun, hl] using h

/-- 2 步后恰有 `2^2 = 4` 个互不相同的格局。 -/
theorem toy_paths_two : (toy.reach 2 toyInit).card = 4 := by decide

/-- **3 步后恰有 `2^3 = 8` 个互不相同的格局**（= 8 条路径，无碰撞）。 -/
theorem toy_paths_three : (toy.reach 3 toyInit).card = 8 := by decide

/-- 3 步后**恰有一条**接受路径。 -/
theorem toy_one_accept : (toy.acceptsAt [] 3).card = 1 := by decide

/-- 2 步后也恰有一条接受路径。 -/
theorem toy_one_accept_two : (toy.acceptsAt [] 2).card = 1 := by decide

/-- 3 步后唯一接受的选择序列就是 `[false, true, true]`。 -/
theorem toy_accept_word : (toyWords 3).filter (fun w => (toyRun w).state = ToyQ.qA)
    = [[false, true, true]] := by decide

end PvsNP
