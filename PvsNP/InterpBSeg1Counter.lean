import PvsNP.InterpBSeg1Init

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unnecessarySimpa false

/-!
# L191 · 段 1 计数器落带：`Seg1CounterLandPending`

**不改任何已存在的 `.lean`。** 详见 `NOTES_L191_SEG1COUNTER.md`。

## 本卡结论（先判后做，最重要的两条）

1. **`Seg1CounterLandPending` 是 FALSE，不是「弱」**。
   反例：`k = 1, m = 1, P = 1, ki = 0, ctrl = 0, B = 1` 时
   `stateCount 1 1 0 0 = 1`，状态集 `Fin 1` 只有一个元素 ⇒ 任何 `s` 都恒停，
   `run` 是恒等；取 `x = []`、`N = 5`：带长只有 1，`ContainsRun mark 5` 不可能。
   见 §4 `seg1CounterLandPending_false`（真证明，零 sorry）。

2. **修正版（加一条 `1 < stateCount`）= 真定理**：
   一台「逐格写 `mark` 并右移」的机在 `N` 步内把 `N` 个 `mark` 写进带子左端，
   `ContainsRun mark N` 成立；而 `N ≤ |x| + N + 2` 平凡。
   见 §2（`appendMarksTM` + 真 `run` 等式）、§3（落带引理）、§5（修正版 Prop 兑现）。

## 为什么不是「|x|+N+2 步的三段复合机」

- 原本设想的 `scanR ▸ appendMarks ▸ copyTM` 复合机对 `ContainsRun` **毫无必要**：
  追加写结束后 `ContainsRun` 已经在带上，左扫只会把带子搬走，不会让它消失，
  但也不会让它「更成立」；而复合机需要跨机状态/字母表改名与相位计数器，
  在 Prop 为假的前提下纯属白烧。
- 所以本文件给的是**最省的诚实机**：`N` 步（`N ≤ |x|+N+2` 自动满足）。
- 真正的段 1 缺口需要**更强的**表述（计数器长度必须由外层预算 `N` 给定、
  且机器不随输入定制）——这一点 L189 的 §6 已说；本文件只补上「写 N 个 mark 的
  真机 + 真 run 等式」，并把待消 Prop 的真值钉死。
-/

namespace PvsNP
namespace InterpBSeg1Counter

open PvsNP.InterpBSeg1Init
open PvsNP.InterpBSeg2

/-! ## §1 `ContainsRun` 的长度下界（反例用的核心引理） -/

/-- `l` 里有一段 `k` 个 `mark` ⇒ `k ≤ l.length`。 -/
theorem containsRun_le_length {γ : Type} {mark : γ} {k : ℕ} {l : List γ}
    (h : ContainsRun mark k l) : k ≤ l.length := by
  obtain ⟨pre, post, rfl⟩ := h
  simp only [List.length_append, List.length_replicate]
  omega

/-! ## §2 追加写 `mark` 的右移机 `appendMarksTM` + 真 `run` 等式

`δ` 零算术：恒写 `mark`、恒右移，状态恒为 `start`。`start ≠ acc` 保证不停机。 -/

section AppendMarks

variable {Q Γ : Type} [DecidableEq Q]

/-- **追加写机**：`start ≠ acc`、`δ := (start, mark, right)`、`inp := mark`。
每一步把当前头格改写成 `mark` 并把头右移一格 ⇒ `N` 步后左栈恰好是 `N` 个 `mark`。 -/
def appendMarksTM (start acc : Q) (blank mark : Γ) : TM Q Γ where
  start := start
  accept := acc
  reject := acc
  blank := blank
  inp := fun _ => mark
  δ := fun _ _ => (start, mark, Dir.right)

theorem appendMarks_not_halted (start acc : Q) (blank mark : Γ) (h : start ≠ acc)
    (L : List Γ) (a : Γ) (R : List Γ) :
    ¬ (appendMarksTM start acc blank mark).halted ⟨start, L, a, R⟩ := by
  rintro (hh | hh)
  · exact h hh
  · exact h hh

/-- 右带已空时的单步。 -/
theorem appendMarks_step_nil (start acc : Q) (blank mark : Γ) (h : start ≠ acc)
    (L : List Γ) (a : Γ) :
    (appendMarksTM start acc blank mark).step ⟨start, L, a, []⟩
      = ⟨start, mark :: L, blank, []⟩ := by
  have hnh := appendMarks_not_halted start acc blank mark h L a []
  rw [TM.step, if_neg hnh]
  cases L with
  | nil => rfl
  | cons c L' => rfl

/-- 右带非空时的单步。 -/
theorem appendMarks_step_cons (start acc : Q) (blank mark : Γ) (h : start ≠ acc)
    (L : List Γ) (a b : Γ) (r : List Γ) :
    (appendMarksTM start acc blank mark).step ⟨start, L, a, b :: r⟩
      = ⟨start, mark :: L, b, r⟩ := by
  have hnh := appendMarks_not_halted start acc blank mark h L a (b :: r)
  rw [TM.step, if_neg hnh]
  cases L with
  | nil => rfl
  | cons c L' => rfl

/-- `replicate` 与 cons 的拼接（尾部）：`replicate N a ++ a :: L = replicate (N+1) a ++ L`。 -/
theorem replicate_cons_append {γ : Type} (N : ℕ) (a : γ) (L : List γ) :
    List.replicate N a ++ a :: L = List.replicate (N + 1) a ++ L := by
  rw [show a :: L = List.replicate 1 a ++ L from rfl, ← List.append_assoc,
    ← List.replicate_add]

/-- **真 `run` 等式（左栈精确）**：从 `⟨start, L, a, R⟩` 走 `N` 步，左栈恰为
`replicate N mark ++ L`（状态恒为 `start`，头/右带不细究——本文件只需左栈）。 -/
theorem appendMarks_run_left (start acc : Q) (blank mark : Γ) (h : start ≠ acc) :
    ∀ (N : ℕ) (L : List Γ) (a : Γ) (R : List Γ),
      ((appendMarksTM start acc blank mark).run N ⟨start, L, a, R⟩).left
        = List.replicate N mark ++ L := by
  intro N
  induction N with
  | zero =>
      intro L a R
      rfl
  | succ N ih =>
      intro L a R
      show ((appendMarksTM start acc blank mark).run N
        ((appendMarksTM start acc blank mark).step ⟨start, L, a, R⟩)).left = _
      cases R with
      | nil =>
          rw [appendMarks_step_nil start acc blank mark h]
          rw [ih (mark :: L) blank []]
          exact replicate_cons_append N mark L
      | cons b r =>
          rw [appendMarks_step_cons start acc blank mark h]
          rw [ih (mark :: L) b r]
          exact replicate_cons_append N mark L

end AppendMarks

/-! ## §3 落带引理：`N` 步后带子上出现 `N` 个 `mark`（`ContainsRun`）

从 `init x`（左栈空）出发，`N` 步后左栈 = `replicate N mark`，故整带
`left.reverse ++ head :: right = replicate N mark ++ (head :: right)`，
`ContainsRun mark N` 取 `pre = []`、`post = head :: right`。 -/

section Land

variable {Q Γ : Type} [DecidableEq Q]

/-- 左栈已空（`L = []`）时，`N` 步后整带以 `N` 个 `mark` 开头。 -/
theorem appendMarks_contains_nil (start acc : Q) (blank mark : Γ) (h : start ≠ acc)
    (N : ℕ) (a : Γ) (R : List Γ) :
    ContainsRun mark N
      (((appendMarksTM start acc blank mark).run N ⟨start, [], a, R⟩).left.reverse
        ++ ((appendMarksTM start acc blank mark).run N ⟨start, [], a, R⟩).head
          :: ((appendMarksTM start acc blank mark).run N ⟨start, [], a, R⟩).right) := by
  have hl : ((appendMarksTM start acc blank mark).run N ⟨start, [], a, R⟩).left
      = List.replicate N mark := by
    rw [appendMarks_run_left start acc blank mark h N [] a R, List.append_nil]
  refine ⟨[], ((appendMarksTM start acc blank mark).run N ⟨start, [], a, R⟩).head
    :: ((appendMarksTM start acc blank mark).run N ⟨start, [], a, R⟩).right, ?_⟩
  rw [hl, List.reverse_replicate]
  rfl

/-- **落带**：任何输入 `x`，`appendMarksTM` 在 `N` 步后整带含 `N` 个 `mark` 的连续块。 -/
theorem appendMarks_land (start acc : Q) (blank mark : Γ) (h : start ≠ acc) :
    ∀ (N : ℕ) (x : List Bool),
      ContainsRun mark N
        (((appendMarksTM start acc blank mark).run N
            ((appendMarksTM start acc blank mark).init x)).left.reverse
          ++ ((appendMarksTM start acc blank mark).run N
            ((appendMarksTM start acc blank mark).init x)).head
            :: ((appendMarksTM start acc blank mark).run N
              ((appendMarksTM start acc blank mark).init x)).right) := by
  intro N x
  cases x with
  | nil =>
      have hi : (appendMarksTM start acc blank mark).init [] = ⟨start, [], blank, []⟩ := rfl
      rw [hi]
      exact appendMarks_contains_nil start acc blank mark h N blank []
  | cons b bs =>
      have hi : (appendMarksTM start acc blank mark).init (b :: bs)
          = ⟨start, [], mark, bs.map (fun _ => mark)⟩ := rfl
      rw [hi]
      exact appendMarks_contains_nil start acc blank mark h N mark (bs.map (fun _ => mark))

end Land

/-! ## §4 `Seg1CounterLandPending` 的否定（反例：`stateCount = 1` 的退化点）

取 `k = 1, m = 1, P = 1, ki = 0, ctrl = 0, B = 1` ⇒ 状态集 `Fin 1`（单元素）。
任何 `s : TM (Fin 1) (Fin 4)` 的 `start` 只能等于 `accept`，故恒停、`run = id`；
输入 `[]` 时带长 `1`，而 `N = 5` 的 `ContainsRun` 要求带长 ≥ 5。矛盾。 -/

/-- 最小的 OTM 实例（`Fin 1` 状态、恒 `stay`），只用于反例。 -/
def trivialOTM : OTM (Fin 1) (Fin 1) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun q g => (q, g, Dir.stay)
  ask := 0
  yes := 0
  no := 0
  wr := fun _ _ => none

/-- **`Seg1CounterLandPending` 为假**（真反例，零 sorry）。 -/
theorem seg1CounterLandPending_false : ¬ Seg1CounterLandPending := by
  intro h
  have hP : 0 < 1 := by norm_num
  have hB : 0 < 1 := by norm_num
  obtain ⟨s, hs⟩ := h 1 1 1 0 0 1 hP hB trivialOTM
  -- `Fin (stateCount 1 1 0 0)` 只有一个元素：任何状态都等于 `s.accept`。
  have hsub : ∀ q : Fin (stateCount 1 1 0 0), q = s.accept := by
    intro q
    apply Fin.ext
    have hq : q.val < 1 := by simpa [stateCount] using q.isLt
    have ha : s.accept.val < 1 := by simpa [stateCount] using s.accept.isLt
    omega
  obtain ⟨n, _hnle, hrun⟩ := hs (0 : Fin 1) [] 5
  have hhalt : s.halted (s.init []) := Or.inl (hsub s.start)
  have hr : s.run n (s.init []) = s.init [] := TM.run_of_halted s hhalt n
  rw [hr] at hrun
  -- 空输入时带子只有 1 格。
  have hlen1 : ((s.init []).left.reverse
      ++ (s.init []).head :: (s.init []).right).length = 1 := by
    simp [TM.init]
  have hlen := containsRun_le_length hrun
  omega

/-! ## §5 修正版 Prop（加 `1 < stateCount`）及其兑现

与 `Seg1CounterLandPending` 逐字相同，只多一条「状态集至少 2 个元素」——这恰是
退化反例排除的条件。机器取 §2 的 `appendMarksTM`，`start = 0`、`accept = 1`。 -/

/-- **修正版缺口**：`stateCount ≥ 2` 时的计数器落带。 -/
def Seg1CounterLandPending' : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (_hP : 0 < P) (hB : 0 < B)
    (_hS : 1 < stateCount k P ki ctrl) (M : OTM (Fin k) (Fin m)),
    ∃ s : TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)),
      ∀ (p : Fin P) (x : List Bool) (N : ℕ),
        ∃ n : ℕ, n ≤ x.length + N + 2
          ∧ ContainsRun (markEmbed (m := m) (B := B) ⟨0, hB⟩) N
              ((s.run n (s.init x)).left.reverse
                ++ (s.run n (s.init x)).head :: (s.run n (s.init x)).right)

/-- **修正版 Prop 的兑现**：`N` 步（≤ `|x| + N + 2`）写出 `N` 个 `mark`。 -/
theorem seg1CounterLandPending'_holds : Seg1CounterLandPending' := by
  intro k m P ki ctrl B _hP hB hS _M
  let q0 : Fin (stateCount k P ki ctrl) := ⟨0, by omega⟩
  let q1 : Fin (stateCount k P ki ctrl) := ⟨1, by omega⟩
  have hne : q0 ≠ q1 := by
    intro hh
    have hv : (0 : ℕ) = 1 := by simpa [q0, q1] using congrArg Fin.val hh
    omega
  refine ⟨appendMarksTM q0 q1 ⟨0, by unfold altCount; omega⟩
    (markEmbed (m := m) (B := B) ⟨0, hB⟩), ?_⟩
  intro p x N
  refine ⟨N, by omega, ?_⟩
  exact appendMarks_land q0 q1 ⟨0, by unfold altCount; omega⟩
    (markEmbed (m := m) (B := B) ⟨0, hB⟩) hne N x

/-! ## §6 整机别名 `counterLandTM` + `counterLand_run`（具体类型，`N` 步落地） -/

/-- **段 1 计数器落带机**（具体类型的整机别名）：`N` 步写出 `N` 个 `mark`。 -/
def counterLandTM (k m P ki ctrl B : ℕ) (hS : 1 < stateCount k P ki ctrl) (hB : 0 < B) :
    TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)) :=
  appendMarksTM ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by unfold altCount; omega⟩
    (markEmbed (m := m) (B := B) ⟨0, hB⟩)

/-- **整机落地**：`counterLandTM` 在 `N` 步（≤ `|x| + N + 2`）后整带含 `N` 个 `mark`。 -/
theorem counterLand_run (k m P ki ctrl B : ℕ) (hS : 1 < stateCount k P ki ctrl)
    (hB : 0 < B) (x : List Bool) (N : ℕ) :
    N ≤ x.length + N + 2
      ∧ ContainsRun (markEmbed (m := m) (B := B) ⟨0, hB⟩) N
          (((counterLandTM k m P ki ctrl B hS hB).run N
              ((counterLandTM k m P ki ctrl B hS hB).init x)).left.reverse
            ++ ((counterLandTM k m P ki ctrl B hS hB).run N
              ((counterLandTM k m P ki ctrl B hS hB).init x)).head
              :: ((counterLandTM k m P ki ctrl B hS hB).run N
                ((counterLandTM k m P ki ctrl B hS hB).init x)).right) := by
  have hne : (⟨0, by omega⟩ : Fin (stateCount k P ki ctrl)) ≠ ⟨1, by omega⟩ := by
    intro hh
    have hv : (0 : ℕ) = 1 := by simpa using congrArg Fin.val hh
    omega
  have h := appendMarks_land (Q := Fin (stateCount k P ki ctrl)) (Γ := Fin (altCount m B))
    (⟨0, by omega⟩ : Fin (stateCount k P ki ctrl)) ⟨1, by omega⟩
    (⟨0, by unfold altCount; omega⟩ : Fin (altCount m B))
    (markEmbed (m := m) (B := B) ⟨0, hB⟩) hne N x
  exact ⟨by omega, by simpa [counterLandTM] using h⟩

/-- **一处拿全**：修正版成立 + 原版为假。 -/
theorem seg1_counter_summary : Seg1CounterLandPending' ∧ ¬ Seg1CounterLandPending :=
  ⟨seg1CounterLandPending'_holds, seg1CounterLandPending_false⟩

end InterpBSeg1Counter
end PvsNP

#print axioms PvsNP.InterpBSeg1Counter.containsRun_le_length
#print axioms PvsNP.InterpBSeg1Counter.appendMarks_step_nil
#print axioms PvsNP.InterpBSeg1Counter.appendMarks_step_cons
#print axioms PvsNP.InterpBSeg1Counter.replicate_cons_append
#print axioms PvsNP.InterpBSeg1Counter.appendMarks_run_left
#print axioms PvsNP.InterpBSeg1Counter.appendMarks_contains_nil
#print axioms PvsNP.InterpBSeg1Counter.appendMarks_land
#print axioms PvsNP.InterpBSeg1Counter.seg1CounterLandPending_false
#print axioms PvsNP.InterpBSeg1Counter.seg1CounterLandPending'_holds
#print axioms PvsNP.InterpBSeg1Counter.counterLand_run
#print axioms PvsNP.InterpBSeg1Counter.seg1_counter_summary
