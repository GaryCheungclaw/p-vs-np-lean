/-
# L7ds · Savitch 机器版第一刀：可跑计数器替代 `List.range`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 范围（照卡）

本卡只做三件，且只做第 3 件到底：

1. `Counter`：一台**单带一元计数器**。带面就是 `List Bool`（长度 = 数值，
   读写头固定在左端），每次 `inc` 在带面左侧**写一格**、`dec` 擦一格、
   `zero` 只看带面是否为空。所有操作都是对带面的逐格动作，
   **不使用任何 `List.range` 枚举**。
2. `Counter_run`：`t` 次 `inc` 恰好 `t` 步、落点数值 `val + t`；
   `t` 次 `dec` 落点 `val - t`；`val` 次 `dec` 恰好归零。
3. **替换骨架**：把二分里两处 `List.range` 遍历（候选中点轴、层数轴）
   换成计数器驱动：
   - 候选轴：`scanDown` 从 `n` 减到 `0`，与 `(List.range n).any` **逐点逐位相等**；
   - 层数轴：`depthLoop` 用计数器存储 `k`，每步 `dec` 并套一层提升，
     在 `k = doublingDepth n` 处与 `evalDbl` **逐点相等**。

第 1、2 件（单带解释器的调用栈与写相位、`Cfg.space → doublingSpace` 空间账）
**本卡不做**，只在本文件 §6 写清下一步要什么。

## 诚实声明

- 计数器是**一元**的：值 `t` 占 `t` 格。Savitch 里它的值是 `log₂ n + 1`，
  所以只占 `log n` 格，能塞进 `frameBits n`（§5 有机检）。
- 这不是完整的机器嵌入：`scanDown`/`depthLoop` 是**带计数器的递归骨架**，
  不是 `TM` 转移表。把骨架编译成单带 `TM`（显式栈 + 写相位）仍缺。
-/

import PvsNP.SavitchLift
import Mathlib.Tactic

namespace PvsNP

/-! ## §1 计数器本体：带面即数值

一元编码：带面 `cells : List Bool`，`cells.length` 就是计数值。
读写头约定在最左端；`inc` 往左写一格（新格），`dec` 擦最左一格，
`zero` 只查带面是否为空。三个动作都只碰**一格**。 -/

/-- **单带一元计数器**。带面长度 = 数值；没有别的隐藏寄存器。 -/
structure Counter where
  /-- 带面（一元）：长度即数值。 -/
  cells : List Bool
  deriving DecidableEq, Repr

namespace Counter

/-- 数值 = 带面长度。 -/
def val (c : Counter) : ℕ := c.cells.length

/-- 空计数器（值 `0`）。 -/
def empty : Counter := ⟨[]⟩

/-- `inc`：在最左端写一格（一步、一格）。 -/
def inc (c : Counter) : Counter := ⟨false :: c.cells⟩

/-- `dec`：擦最左一格；已空则不动（饱和减，不越界）。 -/
def dec : Counter → Counter
  | ⟨[]⟩ => ⟨[]⟩
  | ⟨_ :: t⟩ => ⟨t⟩

/-- `zero`：只读判定，不改带面。 -/
def zero (c : Counter) : Bool := c.cells.isEmpty

/-- **机器步进**：`run step t c` = 从 `c` 起连跑 `t` 步 `step`。
每步是一次「单格动作」，所以这就是计数器机的运行关系。 -/
def run (step : Counter → Counter) : ℕ → Counter → Counter
  | 0, c => c
  | t + 1, c => run step t (step c)

/-! ### §2 `Counter_run`：步数与落点 -/

/-- `inc` 一步加一（数值账）。 -/
@[simp] theorem val_inc (c : Counter) : (inc c).val = c.val + 1 := by
  simp [inc, val]

/-- `dec` 一步至多减一（饱和）。 -/
theorem val_dec (c : Counter) : (dec c).val = c.val - 1 := by
  cases c with
  | mk cells =>
    cases cells with
    | nil => simp [dec, val]
    | cons b t => simp [dec, val]

/-- **`run` 的 `inc` 版**：`t` 步 `inc` 恰好落点 `val + t`。 -/
theorem run_inc_val (t : ℕ) (c : Counter) : (run inc t c).val = c.val + t := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      show (run inc t (inc c)).val = c.val + (t + 1)
      rw [ih, val_inc]
      omega

/-- **`run` 的 `dec` 版**：`t` 步 `dec` 恰好落点 `val - t`。 -/
theorem run_dec_val (t : ℕ) (c : Counter) : (run dec t c).val = c.val - t := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      show (run dec t (dec c)).val = c.val - (t + 1)
      rw [ih, val_dec]
      omega

/-- **归零定理**：从值 `v` 起跑 `v` 步 `dec`，恰好落在空计数器上
（不只是数值 `0`，是带面也空）。 -/
theorem run_dec_self (c : Counter) : run dec c.val c = empty := by
  have h : (run dec c.val c).val = 0 := by
    rw [run_dec_val]
    simp
  rcases hrun : run dec c.val c with ⟨cells⟩
  rw [hrun] at h
  have hlen : cells.length = 0 := by simpa [val] using h
  have hnil : cells = [] := List.length_eq_zero_iff.1 hlen
  subst hnil
  rfl

/-- `zero` 的规格：恰好判数值为零。 -/
theorem zero_iff (c : Counter) : zero c = true ↔ c.val = 0 := by
  cases c with
  | mk cells =>
    cases cells with
    | nil => simp [zero, val]
    | cons b t => simp [zero, val]

/-- `inc` 之后 `zero` 必假（一步动作的可观察效果）。 -/
theorem zero_inc (c : Counter) : zero (inc c) = false := by
  simp [zero, inc]

end Counter

/-! ## §3 候选轴：`scanDown` 从 `n` 减到 `0`，与 `List.range n` 的扫描逐点相等

`List.range n` 是自上而下的枚举；这里的 `scanDown p n` 用「计数器还在不在」
驱动：先测 `n-1`，再测剩下的 `n-1` 个。两者只是**顺序相反**，
`Bool` 的 `||` 交换，所以 `any` 结果逐点相等。 -/

/-- **倒数扫描**：先测 `t-1`，再扫 `t-1` 个。结构上就是
「计数器从 `t` 减到 `0`，每个非零值测一次」。 -/
def scanDown (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 => p t || scanDown p t

/-- **逐点一致**：`scanDown p n = (List.range n).any p`。 -/
theorem scanDown_eq_any (p : ℕ → Bool) : ∀ n : ℕ, scanDown p n = (List.range n).any p
  | 0 => by simp [scanDown]
  | t + 1 => by
      show (p t || scanDown p t) = (List.range (t + 1)).any p
      rw [scanDown_eq_any p t, List.range_succ, List.any_append]
      simp [Bool.or_comm]

/-- 真值版：`scanDown` 找到 ⟺ `range` 里存在。 -/
theorem scanDown_eq_true_iff (p : ℕ → Bool) (n : ℕ) :
    scanDown p n = true ↔ ∃ w, w < n ∧ p w = true := by
  rw [scanDown_eq_any, List.any_eq_true]
  exact ⟨fun ⟨w, hw, hp⟩ => ⟨w, List.mem_range.1 hw, hp⟩,
         fun ⟨w, hw, hp⟩ => ⟨w, List.mem_range.2 hw, hp⟩⟩

/-! ## §4 判定器的计数器版：`evalDblCtr = evalDbl`（逐点）

只把 `evalDbl` 里的 `(List.range n).any` 换成 `scanDown ... n`；
其余（`k = 0` 的底、`&&` 短路）一字不改。 -/

/-- `evalDbl` 的计数器候选轴版本。 -/
def evalDblCtr (adj : ℕ → List ℕ) (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, u, v => decide (u = v ∨ v ∈ adj u)
  | k + 1, u, v =>
      scanDown (fun w => evalDblCtr adj n k u w && evalDblCtr adj n k w v) n

/-- **逐点相等**：计数器版就是原版（候选轴换了实现，语义不动）。 -/
theorem evalDblCtr_eq (adj : ℕ → List ℕ) (n : ℕ) :
    ∀ (k u v : ℕ), evalDblCtr adj n k u v = evalDbl adj n k u v
  | 0, u, v => rfl
  | k + 1, u, v => by
      show scanDown (fun w => evalDblCtr adj n k u w && evalDblCtr adj n k w v) n
        = (List.range n).any
            (fun w => evalDbl adj n k u w && evalDbl adj n k w v)
      rw [scanDown_eq_any]
      congr 1
      funext w
      rw [evalDblCtr_eq adj n k u w, evalDblCtr_eq adj n k w v]

/-! ## §5 层数轴：用计数器存 `k`，每步 `dec` 并套一层提升

`evalDbl` 的层数轴是递归的；机器版把它写成「计数器从 `k` 减到 `0`，
每减一次套一层 `liftLvl`」。这是本卡要的「`List.range (log₂ n)` 遍历」
的替代：在 `k = doublingDepth n = log₂ n + 1` 处跑完计数器的全部格子。 -/

/-- **单层提升**：由第 `k` 层谓词造第 `k+1` 层，候选轴用计数器扫描。 -/
def liftLvl (n : ℕ) (g : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  fun u v => scanDown (fun w => g u w && g w v) n

/-- 第 `0` 层（底）。 -/
def baseLvl (adj : ℕ → List ℕ) : ℕ → ℕ → Bool :=
  fun u v => decide (u = v ∨ v ∈ adj u)

/-- 迭代版的层谓词。 -/
def levels (adj : ℕ → List ℕ) (n : ℕ) : ℕ → (ℕ → ℕ → Bool)
  | 0 => baseLvl adj
  | t + 1 => liftLvl n (levels adj n t)

/-- **`levels` 就是 `evalDblCtr`**（同一递归，换个写法）。 -/
theorem levels_eq_evalDblCtr (adj : ℕ → List ℕ) (n : ℕ) :
    ∀ (k u v : ℕ), levels adj n k u v = evalDblCtr adj n k u v
  | 0, u, v => rfl
  | k + 1, u, v => by
      show liftLvl n (levels adj n k) u v
        = scanDown (fun w => evalDblCtr adj n k u w && evalDblCtr adj n k w v) n
      unfold liftLvl
      congr 1
      funext w
      rw [levels_eq_evalDblCtr adj n k u w, levels_eq_evalDblCtr adj n k w v]

/-- **计数器驱动的层循环**：带面每少一格，套一层提升。
跑完 `c.val` 格 ⟺ 迭代 `c.val` 次。 -/
def depthLoop (n : ℕ) : Counter → (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool)
  | ⟨[]⟩, g => g
  | ⟨_ :: t⟩, g => depthLoop n ⟨t⟩ (liftLvl n g)

/-- **`depthLoop` 的语义**：恰好是 `Function.iterate (liftLvl …) c.val`。 -/
theorem depthLoop_eq_iterate (n : ℕ) :
    ∀ (c : Counter) (g : ℕ → ℕ → Bool),
      depthLoop n c g = (liftLvl n)^[c.val] g
  | ⟨[]⟩, g => by simp [depthLoop, Counter.val]
  | ⟨b :: t⟩, g => by
      rw [show depthLoop n (⟨b :: t⟩ : Counter) g = depthLoop n ⟨t⟩ (liftLvl n g) from by
        simp [depthLoop]]
      rw [depthLoop_eq_iterate n ⟨t⟩ (liftLvl n g)]
      simp only [Counter.val, List.length_cons]
      exact (Function.iterate_succ_apply (liftLvl n) t.length g).symm

/-- **`levels` 就是迭代**：`levels k = lift^k base`。 -/
theorem levels_eq_iterate (adj : ℕ → List ℕ) (n k : ℕ) :
    levels adj n k = (liftLvl n)^[k] (baseLvl adj) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show liftLvl n (levels adj n k) = (liftLvl n)^[k + 1] (baseLvl adj)
      rw [ih, Function.iterate_succ_apply']

/-- **主一致定理（层数轴）**：把层数 `k` 放进计数器（一元，`k` 格），
`depthLoop` 跑完后的谓词与 `evalDbl` 第 `k` 层**逐点相等**。 -/
theorem depthLoop_eq_evalDbl (adj : ℕ → List ℕ) (n k u v : ℕ) :
    depthLoop n ⟨List.replicate k false⟩ (baseLvl adj) u v
      = evalDbl adj n k u v := by
  rw [depthLoop_eq_iterate, Counter.val, List.length_replicate,
      ← levels_eq_iterate adj n k]
  rw [levels_eq_evalDblCtr adj n k u v, evalDblCtr_eq adj n k u v]

/-- **验收点**：Savitch 层数 `doublingDepth n = log₂ n + 1` 处，
计数器版与原判定器逐点一致——这就是「`List.range (log₂ n)` 遍历」被
「计数器从 `log₂ n` 减到 `0`」替换后的等价陈述。 -/
theorem depthLoop_at_log_depth (adj : ℕ → List ℕ) (n u v : ℕ) :
    depthLoop n ⟨List.replicate (doublingDepth n) false⟩ (baseLvl adj) u v
      = evalDbl adj n (doublingDepth n) u v :=
  depthLoop_eq_evalDbl adj n (doublingDepth n) u v

/-- 接回可达性：层数轴的计数器版在 Savitch 深度上判的就是 `Reachable`
（前提与 `DblEval.evalDbl_reachable` 完全相同）。 -/
theorem depthLoop_reachable (adj : ℕ → List ℕ) {n : ℕ}
    (hbound : ∀ a b, b ∈ adj a → b < n) {u : ℕ} (hu : u < n) (v : ℕ) :
    depthLoop n ⟨List.replicate (doublingDepth n) false⟩ (baseLvl adj) u v = true
      ↔ Reachable adj u v := by
  rw [depthLoop_at_log_depth]
  exact evalDbl_reachable adj hbound hu v

/-! ### 空间：一元计数器装得进一帧

Savitch 深度上计数器值 `doublingDepth n`，一元就是 `log₂ n + 1` 格；
`frameBits n = 3 (log₂ n + 2)` 装得下。这只是**计数器自己的宽度账**，
不是 `Cfg.space → doublingSpace` 的整机账（§6）。 -/

/-- 深度计数器 ≤ 帧位宽。 -/
theorem ctr_depth_bits_le_frameBits (n : ℕ) :
    doublingDepth n ≤ frameBits n := by
  unfold doublingDepth frameBits
  omega

/-- 深度计数器 ≤ 一帧（`frameBits + 1`），所以层循环不额外撑爆栈帧。 -/
theorem ctr_depth_bits_le_frame (n : ℕ) :
    doublingDepth n ≤ frameBits n + 1 :=
  le_trans (ctr_depth_bits_le_frameBits n) (Nat.le_succ _)

/-! ## §6 边界自检（`decide` 钉死几个具体值） -/

/-- 空计数器：`zero` 真、值 `0`。 -/
example : Counter.zero Counter.empty = true := by decide

/-- 三次 `inc` 落在值 `3`，带面长度 `3`。 -/
example : (Counter.run Counter.inc 3 Counter.empty).val = 3 := by decide

/-- 五步 `inc`：带面逐格是 5 个 `false`（无隐藏状态）。 -/
example : Counter.run Counter.inc 5 Counter.empty = ⟨[false, false, false, false, false]⟩ := by
  decide

/-- 两次 `dec` 从 `1` 起：饱和到 `0`，不越界成怪物。 -/
example : (Counter.run Counter.dec 2 ⟨[false]⟩).val = 0 := by decide

/-- 归零后带面为空（不只数值 0）。 -/
example : Counter.run Counter.dec 1 ⟨[false]⟩ = Counter.empty := by decide

/-- 候选轴：`scanDown` 找到 `w = 2`（`0 < 3`）。 -/
example : scanDown (fun w => decide (w = 2)) 3 = true := by decide

/-- 候选轴：窗口 `2` 里找不到 `w = 2`（边界不错一格）。 -/
example : scanDown (fun w => decide (w = 2)) 2 = false := by decide

/-- 三点线图 `0 → 1 → 2`。 -/
private def adjLine3 : ℕ → List ℕ :=
  fun a => if a = 0 then [1] else if a = 1 then [2] else []

/-- 验收点数值核对：`n = 4`、三点线图，`depthLoop` 在 `doublingDepth 4 = 3`
层判 `0 ⇝ 2` 为真。 -/
example :
    depthLoop 4 ⟨List.replicate (doublingDepth 4) false⟩ (baseLvl adjLine3) 0 2 = true := by
  rw [depthLoop_at_log_depth]
  decide

/-- 反例同图反向判假（有向图）。 -/
example :
    depthLoop 4 ⟨List.replicate (doublingDepth 4) false⟩ (baseLvl adjLine3) 2 0 = false := by
  rw [depthLoop_at_log_depth]
  decide

/-! ## §7 还没做的两件（照卡登记，不假装） -/

/-- **下一步 ①：单带解释器的调用栈与写相位。**

本文件的 `depthLoop` 只是一条**尾递归骨架**：`liftLvl` 内部还要对每个候选
同时保存 `g u w` 与 `g w v` 两个子结果，机器上对应「压帧—下潜—回填」，
且每层帧要写回带面。缺的是：把 `depthLoop + liftLvl` 编译成
`TM (Fin k) (Fin m)` 的显式栈机器，并证逐帧 `runInSpace` 不变式。
（参考点 `SavitchLift.lean:267 SavitchLiftMachineOpen`。） -/
def SavitchStackMachineOpen (adj : ℕ → List ℕ) (encode : ℕ → ℕ → ℕ → List Bool) : Prop :=
  ∃ s : SpaceDecider, ∀ (u v n : ℕ), u < n → v < n →
    (acceptsInSpace s.M (encode u v n) (doublingSpace (doublingDepth n) n) = true
      ↔ Reachable adj u v)

/-- **下一步 ②：`Cfg.space → doublingSpace` 的「位 → 带格」桥。**

现在只有计数器自己的宽度账（§5 末尾），没有「一台 `Cfg` 序列的
`Cfg.space` 逐格局 ≤ 帧位数」的编码函数与不变式。
（参考点 `OpenGaps.lean:69 SavitchSpaceAccountingOpen`。） -/
def SavitchBitsToCellsOpen (spaceOf frameOf : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ d : ℕ, d ≤ doublingDepth n →
    spaceOf d + frameOf d ≤ doublingSpace (doublingDepth n) n

/-- 两条缺口都填上时，本文件的计数器骨架就是那台机器的语义内核：
`depthLoop` 与原判定器逐点一致（已证），所以机器只需实现 `depthLoop`。 -/
theorem stack_skeleton_adequate (adj : ℕ → List ℕ) (n u v : ℕ) :
    depthLoop n ⟨List.replicate (doublingDepth n) false⟩ (baseLvl adj) u v
      = evalDbl adj n (doublingDepth n) u v :=
  depthLoop_at_log_depth adj n u v

/-! ## §8 公理自检 -/

#print axioms Counter.run_inc_val
#print axioms Counter.run_dec_val
#print axioms Counter.run_dec_self
#print axioms Counter.zero_iff
#print axioms scanDown_eq_any
#print axioms scanDown_eq_true_iff
#print axioms evalDblCtr_eq
#print axioms levels_eq_evalDblCtr
#print axioms depthLoop_eq_iterate
#print axioms depthLoop_eq_evalDbl
#print axioms depthLoop_at_log_depth
#print axioms depthLoop_reachable
#print axioms ctr_depth_bits_le_frameBits
#print axioms stack_skeleton_adequate

end PvsNP
