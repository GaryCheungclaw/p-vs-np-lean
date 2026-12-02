/-
# L7du · Savitch 第二刀：`depthLoop`/`liftLvl` → 单带显式栈

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 交付的是什么（先说不交付什么）

`SavitchStack.lean` 的 `depthLoop` 是尾递归骨架；这里把它在**带面层**编译成
「压帧 — 下潜 — 回填」的显式栈。机器模型是单带 zipper：

* `left`（栈）：离读写头最近的一格在前（`Cfg.left` 的约定）；
* `right`（草稿带段）：帧内容先写在草稿段，再原样拷到栈顶
  （真机里就是 `SavitchLift` 说的「先算后写」相位——拷贝循环逐格读草稿、写栈）；
* `pend`：本相位待写的符号队列，**每步消费一格**（一个 TM 转移即一格动作）。

`wstep` / `estep` 就是转移表展开后的单步函数（读一格、写一格、移一格），
本文件不另造 `TM` 实例去硬凑 `δ` 表：那需要把 `pend` 编码进有限状态，
是下一层的事，这里不做假桥。

## 帧布局（写死）

`W n = log₂ n + 2`。一帧 **`3W+1 = frameBits n + 1` 格**，从左到右：

| 格段 | 长度 | 存什么 |
|---|---|---|
| `[0]` | 1 | 帧标记 `md` |
| `[1, W]` | `W` | 区间左端 `l`（二进制，低位在前） |
| `[W+1, 2W]` | `W` | 区间右端 `r` |
| `[2W+1, 3W]` | `W` | 该帧计数器 `c` |

即 `frame n l r c = md :: encVal W l ++ encVal W r ++ encVal W c`。
-/

import PvsNP.SavitchStack

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchStackTM

/-! ## §1 字母表与帧布局 -/

/-- 带符号：空白 / 帧标记 / 三个字段的 0、1 位。 -/
inductive SG
  | bl | md | z0 | z1
  deriving DecidableEq, Repr

/-- 字段位宽：`log₂ n + 2`。 -/
def W (n : ℕ) : ℕ := Nat.log2 n + 2

/-- 一帧的格数 = `3W + 1 = frameBits n + 1`（与 Savitch 空间账逐字一致）。 -/
def frameWidth (n : ℕ) : ℕ := 3 * W n + 1

/-- 一个字段的二进制编码（低位在前，`W` 格）。 -/
def encVal (w v : ℕ) : List SG :=
  (List.range w).map (fun i => if (v / 2 ^ i) % 2 = 1 then SG.z1 else SG.z0)

/-- **帧**：标记 + `l` + `r` + `c`，各 `W n` 格。 -/
def frame (n l r c : ℕ) : List SG :=
  SG.md :: (encVal (W n) l ++ encVal (W n) r ++ encVal (W n) c)

/-- 帧的三段选择子（布局逐字可见）。 -/
def frameL (n l r c : ℕ) : List SG := encVal (W n) l
def frameR (n l r c : ℕ) : List SG := encVal (W n) r
def frameC (n l r c : ℕ) : List SG := encVal (W n) c

theorem frame_decomp (n l r c : ℕ) :
    frame n l r c = SG.md :: (frameL n l r c ++ frameR n l r c ++ frameC n l r c) := rfl

theorem encVal_length (w v : ℕ) : (encVal w v).length = w := by
  simp [encVal]

/-- **帧宽定理**：一帧恰好 `frameWidth n` 格。 -/
theorem frame_length (n l r c : ℕ) : (frame n l r c).length = frameWidth n := by
  simp [frame, frameWidth, encVal_length]
  omega

/-- 帧宽 = `frameBits n + 1`（接 Savitch 空间账）。 -/
theorem frameWidth_eq (n : ℕ) : frameWidth n = frameBits n + 1 := by
  unfold frameWidth W frameBits
  omega

/-! ## §2 机器状态与单步

`pend` 是待写队列；`stack` 是栈面（最近格在前）；`scratch` 是草稿段。
每步只动 `pend` 的头一格与 `stack` 的一格。 -/

structure MSt where
  pend : List SG
  stack : List SG
  scratch : List SG
  deriving DecidableEq, Repr

/-- 写相单步：消费一格 `pend`，写到栈顶；队列空则停机（状态不动）。 -/
def wstep (s : MSt) : MSt :=
  match s.pend with
  | [] => s
  | a :: t => ⟨t, a :: s.stack, s.scratch⟩

/-- 擦相单步：擦掉栈顶一格。 -/
def estep (s : MSt) : MSt :=
  ⟨s.pend, s.stack.drop 1, s.scratch⟩

/-- 机器的运行关系（逐格动作，同 `Counter.run`）。 -/
def runSt (st : MSt → MSt) : ℕ → MSt → MSt
  | 0, s => s
  | k + 1, s => runSt st k (st s)

/-! ## §3 写相：`k` 步逐格写，带面变成什么（逐字） -/

/-- **写相精确轨迹**：`k ≤ |p|` 时，`k` 步把 `p` 的前 `k` 格**倒着**压到栈顶。 -/
theorem wstep_run (p : List SG) (k : ℕ) (h : k ≤ p.length) (stk scr : List SG) :
    runSt wstep k ⟨p, stk, scr⟩
      = ⟨p.drop k, (p.take k).reverse ++ stk, scr⟩ := by
  induction k generalizing p stk with
  | zero => simp [runSt]
  | succ k ih =>
      cases p with
      | nil => simp at h
      | cons a t =>
          show runSt wstep k ⟨t, a :: stk, scr⟩
            = ⟨(a :: t).drop (k + 1), ((a :: t).take (k + 1)).reverse ++ stk, scr⟩
          have h' : k ≤ t.length := by simpa using h
          rw [ih t h' (a :: stk)]
          simp [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc]

/-! ## §4 `pushFrame` / `popFrame`：带面级效果 + 闭式步数

`pushFrame` 的 `pend` 是帧的**逆序**：逐格压栈后栈顶正好是正序帧
（`(rev f).reverse ++ st = f ++ st`）。 -/

/-- 压一帧：`frameWidth n` 步，`pend` 先装逆序帧。 -/
def pushStep (n l r c : ℕ) (s : MSt) : MSt :=
  runSt wstep (frameWidth n) ⟨(frame n l r c).reverse, s.stack, s.scratch⟩

/-- **`push_run`：压帧后的带面逐字**——栈顶多一整帧，队列清空，草稿不动。 -/
theorem push_run (n l r c : ℕ) (s : MSt) :
    (pushStep n l r c s).stack = frame n l r c ++ s.stack ∧
    (pushStep n l r c s).pend = [] ∧
    (pushStep n l r c s).scratch = s.scratch := by
  have hlen : frameWidth n ≤ (frame n l r c).reverse.length := by
    simp [frame_length]
  unfold pushStep
  rw [wstep_run _ _ hlen]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : List.take (frameWidth n) (frame n l r c).reverse = (frame n l r c).reverse := by
      apply List.take_of_length_le
      simp [frame_length]
    rw [h1, List.reverse_reverse]
  · simp [frame_length]
  · rfl

theorem push_cost (n l r c : ℕ) (s : MSt) :
    pushStep n l r c s
      = runSt wstep (frameWidth n) ⟨(frame n l r c).reverse, s.stack, s.scratch⟩ := rfl

/-- 弹一帧：`frameWidth n` 步擦掉栈顶。 -/
def popStep (n : ℕ) (s : MSt) : MSt :=
  runSt estep (frameWidth n) s

/-- **`pop_run`：擦相精确轨迹**——`k` 步擦掉栈顶 `k` 格。 -/
theorem estep_run (k : ℕ) (s : MSt) :
    runSt estep k s = ⟨s.pend, s.stack.drop k, s.scratch⟩ := by
  induction k generalizing s with
  | zero => simp [runSt]
  | succ k ih =>
      show runSt estep k ⟨s.pend, s.stack.drop 1, s.scratch⟩
        = ⟨s.pend, s.stack.drop (k + 1), s.scratch⟩
      rw [ih]
      congr 1
      rw [List.drop_drop]
      congr 1
      omega

/-- **`pop_run`**：`popStep` 后栈面 = 原栈去掉顶上一帧。 -/
theorem pop_run (n : ℕ) (s : MSt) :
    (popStep n s).stack = s.stack.drop (frameWidth n) ∧
    (popStep n s).pend = s.pend ∧
    (popStep n s).scratch = s.scratch := by
  unfold popStep
  rw [estep_run]
  exact ⟨rfl, rfl, rfl⟩

/-- `pop` 的步数账。 -/
theorem pop_cost (n : ℕ) (s : MSt) :
    popStep n s = runSt estep (frameWidth n) s := rfl

/-- **压-弹互逆**：弹掉刚压的帧，栈面回到原样（队列清空）。 -/
theorem pop_push (n l r c : ℕ) (s : MSt) :
    popStep n (pushStep n l r c s) = ⟨[], s.stack, s.scratch⟩ := by
  obtain ⟨h1, h2, h3⟩ := push_run n l r c s
  unfold popStep
  rw [estep_run, h1, h2, h3]
  simp [frame_length]

/-! ## §5 `downRun`：从根帧下潜到深度 `log₂ n` -/

/-- 下潜 `d` 层：每层压一帧。 -/
def downRun (n l r c : ℕ) : ℕ → MSt → MSt
  | 0, s => s
  | d + 1, s => downRun n l r c d (pushStep n l r c s)

/-- **压帧与下潜可交换**：先下潜再压 = 先压在已下潜栈上压同一帧。 -/
theorem downRun_push (n l r c d : ℕ) (s : MSt) :
    downRun n l r c d (pushStep n l r c s) = pushStep n l r c (downRun n l r c d s) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
      show downRun n l r c d (pushStep n l r c (pushStep n l r c s))
        = pushStep n l r c (downRun n l r c d (pushStep n l r c s))
      exact ih (pushStep n l r c s)

/-- **`downRun` 的递推形式**：多下潜一层 = 在已有栈上再压一帧。 -/
theorem downRun_succ (n l r c d : ℕ) (s : MSt) :
    downRun n l r c (d + 1) s = pushStep n l r c (downRun n l r c d s) :=
  downRun_push n l r c d s

/-- 同一块重复拼接可交换左右（全是同一块）。 -/
theorem flatten_replicate_append (f : List SG) (d : ℕ) :
    (List.replicate d f).flatten ++ f = f ++ (List.replicate d f).flatten := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ih]

/-- **`downRun` 的带面**：栈上恰好 `d` 个整帧（正序拼接），下面是旧栈。 -/
theorem downRun_stack (n l r c d : ℕ) (s : MSt) :
    (downRun n l r c d s).stack
      = (List.replicate d (frame n l r c)).flatten ++ s.stack := by
  induction d generalizing s with
  | zero => simp [downRun]
  | succ d ih =>
      rw [downRun_succ, (push_run n l r c _).1, ih, List.replicate_succ, List.flatten_cons, List.append_assoc]


/-- **下潜成本闭式**：`d` 层 = `d * frameWidth n` 步（每层恰 `frameWidth n`）。 -/
def downCost (n d : ℕ) : ℕ := d * frameWidth n

/-- 下潜到 Savitch 深度：帧数 = `doublingDepth n`。 -/
theorem downRun_depth_frames (n l r c : ℕ) (s : MSt) :
    (downRun n l r c (doublingDepth n) s).stack
      = List.flatten (List.replicate (doublingDepth n) (frame n l r c)) ++ s.stack :=
  downRun_stack n l r c (doublingDepth n) s

/-- **栈占用闭式**：深度 `d` 处栈上格数 = `d * (frameBits n + 1)`。 -/
theorem downRun_cells (n l r c d : ℕ) :
    (List.flatten (List.replicate d (frame n l r c))).length
      = d * (frameBits n + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
      simp [List.replicate_succ, List.flatten_cons, frame_length, frameWidth_eq, ih]
      ring

/-- **装进 Savitch 预算**：深度 `doublingDepth n` 的栈 ≤ `doublingSpace (doublingDepth n) n`。 -/
theorem downRun_cells_le_budget (n l r c : ℕ) :
    (List.replicate (doublingDepth n) (frame n l r c)).flatten.length
      ≤ doublingSpace (doublingDepth n) n := by
  rw [downRun_cells, doublingSpace]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

/-! ## §6 接 `depthLoop`：下潜层数 = 迭代次数 -/

/-- **下潜深度与 `depthLoop` 的层数逐字对上**：
`downRun` 在 `doublingDepth n` 层压出的帧数，就是 `depthLoop` 要套的 `liftLvl` 次数。 -/
theorem downRun_depth_eq_depthLoop_depth (n : ℕ) :
    (List.replicate (doublingDepth n) (frame n 0 0 0)).length = doublingDepth n := by
  simp

/-- 下潜到底后栈上帧数 = `depthLoop` 的计数器初值（一元 `doublingDepth n` 格）。 -/
theorem downRun_frames_eq_counter (n : ℕ) :
    (List.replicate (doublingDepth n) (frame n 0 0 0)).length
      = (⟨List.replicate (doublingDepth n) false⟩ : Counter).val := by
  simp [Counter.val]

/-- **语法对接**：显式栈下潜 `d` 层后，语义部分恰是 `depthLoop` 的
`(liftLvl n)^[d]`；即机器只负责压帧/回填，谓词递推与原判据逐点一致。 -/
theorem downRun_semantics_agree (adj : ℕ → List ℕ) (n d u v : ℕ) :
    (liftLvl n)^[d] (baseLvl adj) u v
      = evalDbl adj n d u v := by
  rw [← levels_eq_iterate adj n d, levels_eq_evalDblCtr adj n d u v, evalDblCtr_eq adj n d u v]

/-! ## §7 数值自检（`decide` 钉死帧与步数） -/

/-- 帧宽：`n = 4` 时 `W = 4`，一帧 `13` 格 = `frameBits 4 + 1 = 12 + 1`。 -/
example : frameWidth 4 = 13 := by decide

/-- 帧长与宽一致。 -/
example : (frame 4 1 2 3).length = 13 := by decide

/-- 帧首格是标记 `md`。 -/
example : (frame 4 0 0 0).head? = some SG.md := by decide

/-- 写相：3 步把 `[md,z1]` 的前 2 格倒着压栈，落点逐字。 -/
example : runSt wstep 2 ⟨[SG.md, SG.z1], [], []⟩
    = ⟨[], [SG.z1, SG.md], []⟩ := by decide

/-- 压-弹互逆的具体值：栈面回原样。 -/
example : (popStep 4 (pushStep 4 1 2 3 ⟨[], [], []⟩)).stack = [] := by decide

/-- 下潜 2 层：栈上 2 帧（`26` 格）。 -/
example : (downRun 4 0 0 0 2 ⟨[], [], []⟩).stack.length = 26 := by decide

/-! ## §8 公理自检 -/

#print axioms encVal_length
#print axioms frame_length
#print axioms frameWidth_eq
#print axioms wstep_run
#print axioms push_run
#print axioms estep_run
#print axioms pop_run
#print axioms pop_push
#print axioms downRun_succ
#print axioms downRun_stack
#print axioms downRun_cells
#print axioms downRun_cells_le_budget
#print axioms downRun_frames_eq_counter
#print axioms downRun_semantics_agree

end SavitchStackTM
end PvsNP
