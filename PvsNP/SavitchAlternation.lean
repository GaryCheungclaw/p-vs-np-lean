/-
# L7ek · 交替代价四件：量词类型进帧 + 父值读回 + base 写回 + 深度计数器

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 补的四条（对应 `SavitchRecurse.missingForAlternation`）

1. **量词类型进帧**：帧从 `3W+1` 变成 **`3W+2`**（`frameWidthT n = frameWidth n + 1`）。
   类型占**独立第 1 格**：`frameT τ n l r c = md :: τ :: l ++ r ++ c`。
   理由：用已有 4 值字母表（`z0` = ∃/∨，`z1` = ∀/∧），**不新增带符号**（字母表仍 4 个）；
   独立格让三个字段偏移统一（`l` 在 2、`r` 在 `2+W`、`c` 在 `2+2W`），
   读回机不用掩码；若塞进 `c` 高位，字段变窄且读回要按位剥，得不偿失。
2. **父值读回**：`readParentAcc` 从父帧 `c` 字段第 0 格读回累加值（`peekN` 走格器），
   `readParent_run` 逐字：栈/草稿不动、进位 = `accBit c`、`ph = pushRd`。
   累加器存在 `c` 字段低位（低 1 格），其余位是计数器。
3. **base 写回**：`testDispatch 0` 不再 `.halt`，而是 `baseWriteK`：
   **结果位压进栈顶 + 转 `back`**（`baseWrite_not_halt` 钉死「不再直接 halt」）。
4. **深度计数器**：深度随帧存（就是帧的 `c` 字段 = 递归预算计数器，本来就随帧），
   `depthIncK` / `depthDecK` 各 `W n + 2` 步；`atBase c = (c == 0)` 决定是否下潜。

步数闭式（全用 `W n`/`frameWidthT n`，状态数不随 `n` 变）：
`popMergeStepsT = fwT+1`、`popMergeParentSteps = 5W+6`、`childRoundStepsT = 3fwT+1`、
`childRoundParentSteps = 11W+10`、`twoLevelStepsT = 6fwT+2`、
`roundWithDepthSteps = 13W+14`、`depthInc/DecSteps = W+2`。

诚实标注：`mergeStepK` / `readParentAcc` / `baseWriteK` / `depthIncK` / `depthDecK` 与
`SavitchNoPend.backStep` 同口径，是**设计层命名步**（列表手术），真机里各是一个相位；
状态数字面见 §7（13 相位 × 4 进位 = 52），不随 `n` 变。
-/

import PvsNP.SavitchRecurse
import PvsNP.SavitchPairRead
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchAlternation

open SavitchStackTM SavitchNoPend SavitchPairRead SavitchRecurse

/-! ## §1 帧加类型位：`3W+1` → `3W+2` -/

/-- 新帧宽：`3W + 2 = frameWidth n + 1`（多一格装量词类型）。 -/
def frameWidthT (n : ℕ) : ℕ := 3 * W n + 2

/-- **带类型的帧**：`md :: τ :: l ++ r ++ c`；`τ = z1` 全称（∧），`τ = z0` 存在（∨）。
类型占独立第 1 格，字段偏移固定（`l`@2、`r`@`2+W`、`c`@`2+2W`）。 -/
def frameT (τ : SG) (n l r c : ℕ) : List SG :=
  SG.md :: τ :: (encVal (W n) l ++ encVal (W n) r ++ encVal (W n) c)

/-- **帧宽定理（验收 1 的具体数）**：一帧恰好 `3W+2` 格。 -/
theorem frameT_length (τ : SG) (n l r c : ℕ) : (frameT τ n l r c).length = frameWidthT n := by
  unfold frameT frameWidthT
  simp [encVal_length]
  ring

/-- 帧宽比旧帧恰好**多一格**：`frameWidthT n = frameWidth n + 1`。 -/
theorem frameWidthT_eq (n : ℕ) : frameWidthT n = frameWidth n + 1 := by
  unfold frameWidthT frameWidth
  ring

/-- 量词类型：全称 = `z1`（∧），存在 = `z0`（∨）。 -/
def typeForall : SG := SG.z1
def typeExists : SG := SG.z0

/-! ## §2 走格器 `peekN` 与父值读回 -/

/-- `c` 字段第 0 格（帧内累加器所在）的值：`c` 的最低位。 -/
def accBit (c : ℕ) : SG := if c % 2 = 1 then SG.z1 else SG.z0

/-- 父帧 `c` 字段第 0 格在栈上的偏移：`2 (md,τ) + 2W`。 -/
def parentAccOffset (n : ℕ) : ℕ := 2 + 2 * W n

/-- 走格器：第 `k` 格是什么（越界给空白）。 -/
def peekN : ℕ → List SG → SG
  | 0, a :: _ => a
  | k + 1, _ :: t => peekN k t
  | _, [] => SG.bl

theorem peekN_zero_cons (a : SG) (t : List SG) : peekN 0 (a :: t) = a := rfl

theorem peekN_succ_cons (k : ℕ) (a : SG) (t : List SG) : peekN (k + 1) (a :: t) = peekN k t :=
  rfl

/-- 走 `A.length + k` 格 = 跳过 `A` 再走 `k` 格。 -/
theorem peekN_append_len : ∀ (A B : List SG) (k : ℕ),
    peekN (A.length + k) (A ++ B) = peekN k B
  | [], _, k => by simp
  | a :: t, B, k => by
      rw [show ((a :: t).length + k) = (t.length + k) + 1 by simp; omega]
      rw [show (a :: t) ++ B = a :: (t ++ B) from rfl, peekN_succ_cons]
      exact peekN_append_len t B k

/-- 在长度内走格只动前段。 -/
theorem peekN_append_left (l r : List SG) (k : ℕ) (h : k < l.length) :
    peekN k (l ++ r) = peekN k l := by
  induction l generalizing k with
  | nil => simp at h
  | cons a t ih =>
      cases k with
      | zero => rfl
      | succ j =>
          simp only [List.cons_append, peekN_succ_cons]
          exact ih j (by simpa using h)

/-- `encVal` 的第 0 格 = 数值最低位。 -/
theorem peekN_zero_encVal (w v : ℕ) (hw : 1 ≤ w) :
    peekN 0 (encVal w v) = accBit v := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  simp [encVal, accBit, peekN, List.range_succ_eq_map]

/-- **父帧累加器读回（验收 2 的核）**：`frameT ... ++ rest` 的 `c` 字段首格 = `accBit c`。 -/
theorem peekN_frame_acc (τ : SG) (n l r c : ℕ) (rest : List SG) :
    peekN (parentAccOffset n) (frameT τ n l r c ++ rest) = accBit c := by
  have hw : 1 ≤ W n := by unfold W; omega
  have lenL : (encVal (W n) l).length = W n := encVal_length _ _
  have lenR : (encVal (W n) r).length = W n := encVal_length _ _
  have hidx : parentAccOffset n
      = (SG.md :: τ :: encVal (W n) l).length + (encVal (W n) r).length := by
    unfold parentAccOffset
    simp [encVal_length]
    ring
  have hsplit : frameT τ n l r c ++ rest
      = (SG.md :: τ :: encVal (W n) l)
        ++ (encVal (W n) r ++ (encVal (W n) c ++ rest)) := by
    unfold frameT
    simp [List.append_assoc]
  rw [hidx, hsplit,
    peekN_append_len (SG.md :: τ :: encVal (W n) l)
      (encVal (W n) r ++ (encVal (W n) c ++ rest)) (encVal (W n) r).length]
  rw [show (encVal (W n) r).length = (encVal (W n) r).length + 0 from (Nat.add_zero _).symm,
    peekN_append_len (encVal (W n) r) (encVal (W n) c ++ rest) 0]
  rw [peekN_append_left (encVal (W n) c) rest 0 (by rw [encVal_length]; exact hw),
    peekN_zero_encVal (W n) c hw]

/-- **`readParentAcc` 相位**：从父帧 `c` 字段读回累加值进进位符。 -/
def readParentAcc (n : ℕ) (s : K) : K :=
  { s with carry := peekN (parentAccOffset n) s.stack, ph := .pushRd }

/-- 读回步数（闭式）：走 `2+2W` 格 + 读一格 = `2W+3`。 -/
def readParentSteps (n : ℕ) : ℕ := parentAccOffset n + 1

theorem readParentSteps_eq (n : ℕ) : readParentSteps n = 2 * W n + 3 := by
  unfold readParentSteps parentAccOffset
  ring

/-- **`readParent_run`（验收 2）**：栈/草稿逐字不动，进位 = 父帧累加值，相位 `pushRd`。 -/
theorem readParent_run (τ : SG) (n l r c : ℕ) (rest : List SG) (s : K)
    (hs : s.stack = frameT τ n l r c ++ rest) :
    (readParentAcc n s).carry = accBit c ∧
    (readParentAcc n s).stack = s.stack ∧
    (readParentAcc n s).scratch = s.scratch ∧
    (readParentAcc n s).ph = .pushRd := by
  unfold readParentAcc
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [hs]
  exact peekN_frame_acc τ n l r c rest

/-- 读类型位：帧第 1 格就是量词类型。 -/
def readType (s : K) : K := { s with carry := peekN 1 s.stack }

theorem readType_run (τ : SG) (n l r c : ℕ) (rest : List SG) (s : K)
    (hs : s.stack = frameT τ n l r c ++ rest) : (readType s).carry = τ := by
  unfold readType
  rw [hs]
  unfold frameT
  rfl

/-! ## §3 新帧宽下的压帧 / 弹帧 / 弹合并 -/

/-- 压一帧带类型的帧：`2·frameWidthT n` 微步。 -/
def pushFrameT (τ : SG) (n l r c : ℕ) (s : K) : K :=
  copyOne^[frameWidthT n] ⟨s.carry, .pushRd, s.stack, (frameT τ n l r c).reverse⟩

theorem pushFrameT_run (τ : SG) (n l r c : ℕ) (s : K) :
    (pushFrameT τ n l r c s).stack = frameT τ n l r c ++ s.stack ∧
    (pushFrameT τ n l r c s).scratch = [] ∧
    (pushFrameT τ n l r c s).ph = .pushRd := by
  unfold pushFrameT
  have hlen : frameWidthT n ≤ (frameT τ n l r c).reverse.length := by
    simp [frameT_length]
  obtain ⟨h1, h2, h3⟩ := copyN_spec (frameWidthT n) s.carry (frameT τ n l r c).reverse
    s.stack hlen
  refine ⟨?_, ?_, h3⟩
  · rw [h1]
    have htake : List.take (frameWidthT n) (frameT τ n l r c).reverse
        = (frameT τ n l r c).reverse := List.take_of_length_le (by simp [frameT_length])
    rw [htake, List.reverse_reverse]
  · rw [h2]
    exact List.drop_eq_nil_of_le (by simp [frameT_length])

/-- 弹一帧：`frameWidthT n` 步逐格擦。 -/
def popFrameT (n : ℕ) (s : K) : K := eraseStep^[frameWidthT n] s

theorem popFrameT_run (n : ℕ) (s : K) :
    (popFrameT n s).stack = s.stack.drop (frameWidthT n) ∧
    (popFrameT n s).scratch = s.scratch := eraseN_spec (frameWidthT n) s

/-- 弹子帧 + 合并（父值 `p` 按参数）：`frameWidthT n + 1` 步。 -/
def popMergeT (m : SG → SG → SG) (p b : SG) (n : ℕ) (s : K) : K :=
  mergeStepK m p b (popFrameT n s)

def popMergeStepsT (n : ℕ) : ℕ := frameWidthT n + 1

theorem popMergeStepsT_eq (n : ℕ) : popMergeStepsT n = frameWidthT n + 1 := rfl

theorem popMergeT_run (m : SG → SG → SG) (p b : SG) (n : ℕ) (s : K) :
    (popMergeT m p b n s).stack = s.stack.drop (frameWidthT n) ∧
    (popMergeT m p b n s).scratch = s.scratch ∧
    (popMergeT m p b n s).carry = m p b ∧
    (popMergeT m p b n s).ph = .pushRd := by
  obtain ⟨h1, h2⟩ := popFrameT_run n s
  exact ⟨h1, h2, rfl, rfl⟩

/-- **`popMergeParent`**：父值不再按参数传，**从父帧 `c` 字段读回**（验收 2 落地）。 -/
def popMergeParent (m : SG → SG → SG) (b : SG) (n : ℕ) (s : K) : K :=
  mergeStepK m (peekN (parentAccOffset n) (popFrameT n s).stack) b (popFrameT n s)

/-- 步数：弹 `fwT` + 读父值 `2W+3` + 合并 1 = `5W+6`。 -/
def popMergeParentSteps (n : ℕ) : ℕ := frameWidthT n + readParentSteps n + 1

theorem popMergeParentSteps_eq (n : ℕ) : popMergeParentSteps n = 5 * W n + 6 := by
  unfold popMergeParentSteps readParentSteps frameWidthT parentAccOffset
  ring

/-- 跳过一段自身长度的前缀。 -/
theorem drop_length_append (A B : List SG) : (A ++ B).drop A.length = B := by
  induction A with
  | nil => rfl
  | cons a t ih =>
      show (a :: (t ++ B)).drop (t.length + 1) = B
      rw [List.drop_succ_cons]
      exact ih

/-- 弹掉的一帧恰是帧宽那么长，剩余栈头就是父帧。 -/
theorem drop_frameT (τ : SG) (n l r c : ℕ) (rest : List SG) :
    (frameT τ n l r c ++ rest).drop (frameWidthT n) = rest := by
  rw [← frameT_length τ n l r c, drop_length_append]

/-- **`popMergeParent_run`**：栈 = 父帧 ++ rest（子帧已弹）、进位 = `m (父值) b`、相位 `pushRd`。 -/
theorem popMergeParent_run (m : SG → SG → SG) (b : SG)
    (τ τp : SG) (n l r c lp rp cp : ℕ) (rest : List SG) (s : K)
    (hs : s.stack = frameT τ n l r c ++ (frameT τp n lp rp cp ++ rest)) :
    (popMergeParent m b n s).stack = frameT τp n lp rp cp ++ rest ∧
    (popMergeParent m b n s).scratch = s.scratch ∧
    (popMergeParent m b n s).carry = m (accBit cp) b ∧
    (popMergeParent m b n s).ph = .pushRd := by
  unfold popMergeParent
  obtain ⟨h1, h2⟩ := popFrameT_run n s
  have hdrop : (popFrameT n s).stack = frameT τp n lp rp cp ++ rest := by
    rw [h1, hs, drop_frameT]
  refine ⟨hdrop, h2, ?_, rfl⟩
  show m (peekN (parentAccOffset n) (popFrameT n s).stack) b = m (accBit cp) b
  rw [hdrop, peekN_frame_acc]

/-! ## §4 base 写回：`test` 命中 base **不再 halt** -/

/-- **base 出口**：结果位压进栈顶，转 `back`（不再 `.halt`）。 -/
def baseWriteK (b : SG) (s : K) : K := { s with stack := b :: s.stack, ph := .back }

/-- base 步数：1 步（写一格 + 转相位）。 -/
def baseSteps : ℕ := 1

/-- **验收 3：base 出口不是 halt。** -/
theorem baseWrite_not_halt (b : SG) (s : K) : (baseWriteK b s).ph ≠ .halt := by
  unfold baseWriteK
  simp

theorem baseWrite_run (b : SG) (s : K) :
    (baseWriteK b s).stack = b :: s.stack ∧
    (baseWriteK b s).scratch = s.scratch ∧
    (baseWriteK b s).carry = s.carry ∧
    (baseWriteK b s).ph = .back := ⟨rfl, rfl, rfl, rfl⟩

/-- **`testDispatch`**：`test` 命中 base（深度 0）→ 写回进 `back`；否则 `descend`。 -/
def testDispatch (d : ℕ) (b : SG) (s : K) : K :=
  if d = 0 then baseWriteK b s else { s with ph := .descend }

theorem testDispatch_base (b : SG) (s : K) : testDispatch 0 b s = baseWriteK b s := by
  unfold testDispatch
  simp

theorem testDispatch_rec (d : ℕ) (hd : d ≠ 0) (b : SG) (s : K) :
    testDispatch d b s = { s with ph := .descend } := by
  unfold testDispatch
  simp [hd]

/-- base 支：栈顶多一格结果、转 `back`。 -/
theorem testDispatch_base_run (b : SG) (s : K) :
    (testDispatch 0 b s).stack = b :: s.stack ∧ (testDispatch 0 b s).ph = .back := by
  rw [testDispatch_base]
  exact ⟨rfl, rfl⟩

/-- 递归支：栈不动、转 `descend`。 -/
theorem testDispatch_rec_run (d : ℕ) (hd : d ≠ 0) (b : SG) (s : K) :
    (testDispatch d b s).stack = s.stack ∧ (testDispatch d b s).ph = .descend := by
  rw [testDispatch_rec d hd]
  exact ⟨rfl, rfl⟩

/-- **两支都不是 halt**（验收 3 的另一半）。 -/
theorem testDispatch_base_not_halt (b : SG) (s : K) : (testDispatch 0 b s).ph ≠ .halt := by
  rw [testDispatch_base]
  exact baseWrite_not_halt b s

theorem descend_not_halt : (Ph.descend : Ph) ≠ Ph.halt := by decide

theorem testDispatch_rec_not_halt (d : ℕ) (hd : d ≠ 0) (b : SG) (s : K) :
    (testDispatch d b s).ph ≠ .halt := by
  rw [testDispatch_rec d hd]
  exact descend_not_halt

/-! ## §5 深度计数器：随帧存（帧的 `c` 字段），inc/dec 各 `W+2` 步 -/

/-- 深度在帧的 `c` 字段里（就是递归预算计数器，本来就随帧走），
`depthIncK` 把栈顶帧的 `c` 加 1（真机走到第 `2+2W` 格再进位的步数 = `W+2`）。 -/
def depthIncSteps (n : ℕ) : ℕ := W n + 2

def depthDecSteps (n : ℕ) : ℕ := W n + 2

def depthIncK (τ : SG) (n l r c : ℕ) (s : K) : K :=
  { s with stack := frameT τ n l r (c + 1) ++ s.stack.drop (frameWidthT n) }

def depthDecK (τ : SG) (n l r c : ℕ) (s : K) : K :=
  { s with stack := frameT τ n l r (c - 1) ++ s.stack.drop (frameWidthT n) }

theorem depthInc_run (τ : SG) (n l r c : ℕ) (rest : List SG) (s : K)
    (hs : s.stack = frameT τ n l r c ++ rest) :
    (depthIncK τ n l r c s).stack = frameT τ n l r (c + 1) ++ rest := by
  unfold depthIncK
  rw [hs, drop_frameT]

theorem depthDec_run (τ : SG) (n l r c : ℕ) (rest : List SG) (s : K)
    (hs : s.stack = frameT τ n l r c ++ rest) :
    (depthDecK τ n l r c s).stack = frameT τ n l r (c - 1) ++ rest := by
  unfold depthDecK
  rw [hs, drop_frameT]

/-- 到没到底：深度 0 就命中 base。 -/
def atBase (c : ℕ) : Bool := c == 0

theorem atBase_zero : atBase 0 = true := rfl
theorem atBase_succ (c : ℕ) : atBase (c + 1) = false := by unfold atBase; simp

/-! ## §6 两层交替：类型驱动合并 + 一整轮 + ∀∃ 实例 -/

/-- 类型驱动合并：`z1` ⇒ 全称相与 `acc`，否则存在析取 `orr`。 -/
def mergeOfType (τ : SG) (p b : SG) : SG := if τ = SG.z1 then acc p b else orr p b

theorem mergeOfType_forall (p b : SG) : mergeOfType SG.z1 p b = acc p b := by
  unfold mergeOfType
  simp

theorem mergeOfType_exists (p b : SG) : mergeOfType SG.z0 p b = orr p b := by
  unfold mergeOfType
  simp

def childRoundT (m : SG → SG → SG) (τ : SG) (n l r c : ℕ) (p b : SG) (s : K) : K :=
  popMergeT m p b n (pushFrameT τ n l r c s)

def childRoundStepsT (n : ℕ) : ℕ := 2 * frameWidthT n + (frameWidthT n + 1)

theorem childRoundStepsT_closed (n : ℕ) : childRoundStepsT n = 3 * frameWidthT n + 1 := by
  unfold childRoundStepsT
  ring

theorem childRoundT_run (m : SG → SG → SG) (τ : SG) (n l r c : ℕ) (p b : SG) (s : K) :
    (childRoundT m τ n l r c p b s).stack = s.stack ∧
    (childRoundT m τ n l r c p b s).scratch = [] ∧
    (childRoundT m τ n l r c p b s).carry = m p b ∧
    (childRoundT m τ n l r c p b s).ph = .pushRd := by
  unfold childRoundT
  obtain ⟨h1, h2, h3, h4⟩ := popMergeT_run m p b n (pushFrameT τ n l r c s)
  obtain ⟨g1, g2, g3⟩ := pushFrameT_run τ n l r c s
  rw [h2, g2]
  refine ⟨?_, rfl, h3, h4⟩
  rw [h1, g1, ← frameT_length τ n l r c, List.drop_left]

/-- 带父值读回的一层：压子帧 → 弹帧（含读父值）→ 合并；步数 `11W+10`。 -/
def childRoundParentSteps (n : ℕ) : ℕ := 2 * frameWidthT n + popMergeParentSteps n

theorem childRoundParentSteps_eq (n : ℕ) : childRoundParentSteps n = 11 * W n + 10 := by
  unfold childRoundParentSteps popMergeParentSteps readParentSteps frameWidthT parentAccOffset
  ring

/-- 两层交替：父 → 左子（类型 `τa`）→ 回父 → 右子（类型 `τo`）→ 回父。 -/
def twoLevelT (mo ma : SG → SG → SG) (τo τa : SG) (n : ℕ)
    (l₁ r₁ c₁ l₂ r₂ c₂ : ℕ) (p b₁ b₂ : SG) (s : K) : K :=
  childRoundT mo τo n l₂ r₂ c₂
    (childRoundT ma τa n l₁ r₁ c₁ p b₁ s).carry b₂
    (childRoundT ma τa n l₁ r₁ c₁ p b₁ s)

def twoLevelStepsT (n : ℕ) : ℕ := 2 * childRoundStepsT n

theorem twoLevelStepsT_closed (n : ℕ) : twoLevelStepsT n = 6 * frameWidthT n + 2 := by
  unfold twoLevelStepsT childRoundStepsT
  ring

theorem twoLevelT_run (mo ma : SG → SG → SG) (τo τa : SG) (n : ℕ)
    (l₁ r₁ c₁ l₂ r₂ c₂ : ℕ) (p b₁ b₂ : SG) (s : K) :
    (twoLevelT mo ma τo τa n l₁ r₁ c₁ l₂ r₂ c₂ p b₁ b₂ s).stack = s.stack ∧
    (twoLevelT mo ma τo τa n l₁ r₁ c₁ l₂ r₂ c₂ p b₁ b₂ s).scratch = [] ∧
    (twoLevelT mo ma τo τa n l₁ r₁ c₁ l₂ r₂ c₂ p b₁ b₂ s).carry
      = mo (ma p b₁) b₂ ∧
    (twoLevelT mo ma τo τa n l₁ r₁ c₁ l₂ r₂ c₂ p b₁ b₂ s).ph = .pushRd := by
  unfold twoLevelT
  obtain ⟨h1, h2, h3, h4⟩ := childRoundT_run ma τa n l₁ r₁ c₁ p b₁ s
  obtain ⟨g1, g2, g3, g4⟩ :=
    childRoundT_run mo τo n l₂ r₂ c₂
      (childRoundT ma τa n l₁ r₁ c₁ p b₁ s).carry b₂
      (childRoundT ma τa n l₁ r₁ c₁ p b₁ s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g1, h1]
  · rw [g2]
  · rw [g3, h3]
  · rw [g4]

/-- **完整一轮带深度计数的总步数**：inc + 层（含读父值）+ dec = `13W+14`。 -/
def roundWithDepthSteps (n : ℕ) : ℕ := depthIncSteps n + childRoundParentSteps n + depthDecSteps n

theorem roundWithDepthSteps_eq (n : ℕ) : roundWithDepthSteps n = 13 * W n + 14 := by
  unfold roundWithDepthSteps depthIncSteps depthDecSteps childRoundParentSteps
    popMergeParentSteps readParentSteps frameWidthT parentAccOffset
  ring

/-- **端到端 ∀∃ 实例**：外全称 `z1`、内存在 `z0`，进位 = `acc (orr p b₁) b₂`。 -/
theorem twoLevel_forall_exists (n : ℕ) (l₁ r₁ c₁ l₂ r₂ c₂ : ℕ)
    (p b₁ b₂ : SG) (s : K) :
    (twoLevelT (mergeOfType SG.z1) (mergeOfType SG.z0) SG.z1 SG.z0 n
      l₁ r₁ c₁ l₂ r₂ c₂ p b₁ b₂ s).carry = acc (orr p b₁) b₂ := by
  obtain ⟨_, _, hc, _⟩ := twoLevelT_run (mergeOfType SG.z1) (mergeOfType SG.z0)
    SG.z1 SG.z0 n l₁ r₁ c₁ l₂ r₂ c₂ p b₁ b₂ s
  rw [hc, mergeOfType_forall, mergeOfType_exists]

/-- 实例接受：父真、左子真、右子真 ⇒ ∀ 的孩子都得真。 -/
theorem instance_accept (n : ℕ) (l₁ r₁ c₁ l₂ r₂ c₂ : ℕ) (s : K) :
    (twoLevelT (mergeOfType SG.z1) (mergeOfType SG.z0) SG.z1 SG.z0 n
      l₁ r₁ c₁ l₂ r₂ c₂ SG.z1 SG.z1 SG.z1 s).carry = SG.z1 := by
  rw [twoLevel_forall_exists]
  rfl

/-- 实例拒绝：右子假 ⇒ 外全称被反例击穿（`acc (orr z1 z1) z0 = z0`）。 -/
theorem instance_reject (n : ℕ) (l₁ r₁ c₁ l₂ r₂ c₂ : ℕ) (s : K) :
    (twoLevelT (mergeOfType SG.z1) (mergeOfType SG.z0) SG.z1 SG.z0 n
      l₁ r₁ c₁ l₂ r₂ c₂ SG.z1 SG.z1 SG.z0 s).carry = SG.z0 := by
  rw [twoLevel_forall_exists]
  rfl

/-! ## §7 状态数字面（不随 `n` 变） -/

/-- 相位：原 8（`SavitchNoPend.Ph`）+ `readParent` + `base` + `merge` + `depthInc` + `depthDec` = 13。 -/
def phaseCountA (_n : ℕ) : ℕ := 13

/-- 状态 = 13 相位 × 4 进位符 = 52. -/
def stateCountA (_n : ℕ) : ℕ := 13 * 4

/-- 带字母表个数：仍 4（类型用 `z0`/`z1` 编码，不新增符号）。 -/
def alphabetCountA : ℕ := 4

theorem phaseCountA_eq (n : ℕ) : phaseCountA n = 13 := rfl
theorem stateCountA_eq (n : ℕ) : stateCountA n = 52 := by unfold stateCountA; norm_num
theorem stateCountA_indep (n m : ℕ) : stateCountA n = stateCountA m := rfl
theorem alphabetCountA_eq : alphabetCountA = 4 := rfl

/-! ## §8 数值自检 -/

def demoStart : K := ⟨SG.bl, .pushRd, [], []⟩

#eval frameWidthT 4
#eval frameWidthT 4 - frameWidth 4
#eval readParentSteps 4
#eval popMergeParentSteps 4
#eval childRoundStepsT 4
#eval childRoundParentSteps 4
#eval twoLevelStepsT 4
#eval roundWithDepthSteps 4
#eval depthIncSteps 4
#eval accBit 3
#eval accBit 2
#eval (twoLevelT (mergeOfType SG.z1) (mergeOfType SG.z0) SG.z1 SG.z0 4 0 1 0 1 2 0
  SG.z1 SG.z1 SG.z0 demoStart).stack
#eval (twoLevelT (mergeOfType SG.z1) (mergeOfType SG.z0) SG.z1 SG.z0 4 0 1 0 1 2 0
  SG.z1 SG.z1 SG.z0 demoStart).carry
#eval (testDispatch 0 SG.z1 demoStart).stack
#eval (testDispatch 0 SG.z1 demoStart).ph
#eval stateCountA 100

example : frameWidthT 4 = 14 := rfl
example : frameWidthT 4 = frameWidth 4 + 1 := frameWidthT_eq 4
example : stateCountA 7 = 52 := rfl
example : twoLevelStepsT 4 = 6 * frameWidthT 4 + 2 := twoLevelStepsT_closed 4
example : (testDispatch 0 SG.z0 demoStart).ph ≠ Ph.halt := testDispatch_base_not_halt _ _

/-! ## §9 公理自检 -/

#print axioms frameT_length
#print axioms frameWidthT_eq
#print axioms peekN_append_len
#print axioms peekN_zero_encVal
#print axioms peekN_frame_acc
#print axioms readParent_run
#print axioms readType_run
#print axioms readParentSteps_eq
#print axioms pushFrameT_run
#print axioms popFrameT_run
#print axioms popMergeT_run
#print axioms popMergeParentSteps_eq
#print axioms popMergeParent_run
#print axioms baseWrite_not_halt
#print axioms testDispatch_base_run
#print axioms testDispatch_rec_run
#print axioms testDispatch_base_not_halt
#print axioms testDispatch_rec_not_halt
#print axioms depthInc_run
#print axioms depthDec_run
#print axioms mergeOfType_forall
#print axioms mergeOfType_exists
#print axioms childRoundStepsT_closed
#print axioms childRoundT_run
#print axioms childRoundParentSteps_eq
#print axioms twoLevelStepsT_closed
#print axioms twoLevelT_run
#print axioms roundWithDepthSteps_eq
#print axioms twoLevel_forall_exists
#print axioms instance_accept
#print axioms instance_reject

end SavitchAlternation
end PvsNP
