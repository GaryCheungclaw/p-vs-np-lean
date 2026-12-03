/-
A12 · 桥的语义半边：配置编码 + 窗口局部性 + 一步对齐（宽度-3 窗口机）

## 本卡做了什么（3 行）
1. **配置编码**：给宽度-3 窗口机 `WCfg = 状态 bit + 三格` 定义 `enc : WCfg → List Bool`
   （4 位 = 1 状态 + w 格，w = 3），证 `enc` **单射**、长度恒为 4（= w+1，与配置内容无关）。
2. **窗口局部性**（逐位真定理，不是"整个单步只看全窗口"这种废话）：
   位 0 只读 {0}，位 1 只读 {0,2}，位 2 只读 {0,1,3}（三位窗口），位 3 只读 {0,2}。
   另给整步版本：两个赋值在 0..3 上一致 ⇒ `evalDag` 输出一致。
3. **一步对齐**：`evalDag stepDag (encFun c) = some (enc (wstep c))` 对**所有** `c : WCfg`
   真证（case 状态 bit + Bool 化简）；`stepDag` = 4 个子 DAG（每位一个），规模相加。

## δ 的形状（与库里的 `TM.δ` 同形）
`delta : Bool → Bool → Bool × Bool × PvsNP.Dir`，签名就是 `Q → Γ → Q × Γ × Dir`（取 Q = Γ = Bool）。
`wstep` 把这个 δ 落到 3 格窗口里（窗外读空白 `false`）。所以这条对齐是
**"δ 规则 ⇒ 局部布尔规则 ⇒ 一步 DAG"** 的完整样板，而不是拿编号硬凑。

## 诚实边界（重要，不许读成"第二道屏障补完了"）
对齐定理覆盖的是**窗口机的全部配置**（`WCfg` 全称），但窗口机是**无界带的宽度-3 截断**；
从一般 `PvsNP.TM.step`（无界左右带）导出这条局部规则，还差「无界带 → 窗口」的截断引理
（要证：窗口外格子在一格之内不回头、且 `move` 只读左/右第一格）。本卡**没做**这一步，
也不声称做了。A11 已给规模半边（`size = b + t·|S|`），本卡补语义样板的编码/局部性/对齐三件，
**一般化缺口如实保留**。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.DagModel
import PvsNP.DagBridge
import PvsNP.NaturalProofsBridge
import PvsNP.TuringMachine

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.DagSemantics

open PvsNP.DagModel

/-! ## §0 窗口机：宽度-3 的配置与 δ 规则 -/

/-- 宽度-3 窗口配置：一个状态 bit + 三格 tape（头在中间那格 `b1`）。 -/
structure WCfg where
  state : Bool
  b0 : Bool
  b1 : Bool
  b2 : Bool
  deriving DecidableEq, Repr

/-- 转移函数，签名与 `TM.δ : Q → Γ → Q × Γ × Dir` 同形（Q = Γ = Bool）：
新状态 `!s`，写入 `!a`，状态 bit 决定方向（`true` 右、`false` 左）。 -/
def delta (s a : Bool) : Bool × Bool × PvsNP.Dir :=
  (!s, !a, if s then .right else .left)

/-- 一步：应用 δ 于 (状态, 头格 `b1`)，把「写入 + 移动」落进 3 格窗口（窗外读空白 `false`）。 -/
def wstep (c : WCfg) : WCfg :=
  let (s', w, d) := delta c.state c.b1
  match d with
  | .right => ⟨s', w, c.b2, false⟩
  | .left  => ⟨s', false, c.b0, w⟩
  | .stay  => ⟨s', c.b0, w, c.b2⟩

/-! ## §1 配置编码：4 位，单射，长度与内容无关 -/

/-- 配置编码：状态 bit ++ 三格（顺序固定）。 -/
def enc (c : WCfg) : List Bool := [c.state, c.b0, c.b1, c.b2]

/-- 把编码当作 DAG 的输入函数（越界读 `false`）。 -/
def encFun (c : WCfg) (i : ℕ) : Bool := (enc c).getD i false

@[simp] theorem enc_mk (s b0 b1 b2 : Bool) :
    enc ⟨s, b0, b1, b2⟩ = [s, b0, b1, b2] := rfl

@[simp] theorem encFun_zero (c : WCfg) : encFun c 0 = c.state := rfl
@[simp] theorem encFun_one (c : WCfg) : encFun c 1 = c.b0 := rfl
@[simp] theorem encFun_two (c : WCfg) : encFun c 2 = c.b1 := rfl
@[simp] theorem encFun_three (c : WCfg) : encFun c 3 = c.b2 := rfl

/-- **验收 1a：`enc` 单射**。 -/
theorem enc_injective : Function.Injective enc := by
  rintro ⟨s, a, b, d⟩ ⟨s', a', b', d'⟩ h
  simp only [enc, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **验收 1b：长度恒为 4 = w + 1（w = 3）**，与配置内容无关。 -/
theorem enc_length (c : WCfg) : (enc c).length = 2 + 2 := rfl

theorem enc_length_eq_w_add_one (c : WCfg) : (enc c).length = 3 + 1 := rfl

/-- 长度界：显然 `≤ 4`（对窗口机是常数界；一般机才是 `O(n)`）。 -/
theorem enc_length_le (c : WCfg) : (enc c).length ≤ 4 := le_of_eq (enc_length c)

/-! ## §2 单步 DAG：4 个子 DAG，每位一个（规模相加，接 A11 的加法故事） -/

/-- 位 0（新状态 `!s`）：`not`，2 门。 -/
def sDag : Dag := Dag.not (Dag.var 0)

/-- 位 1（新左格：右移 `s ∧ !b1`）：4 门。 -/
def x0Dag : Dag := Dag.and (Dag.var 0) (Dag.not (Dag.var 2))

/-- 位 2（新头格 mux `s ? b2 : b0`）：8 门。 -/
def x1Dag : Dag :=
  Dag.or (Dag.and (Dag.var 0) (Dag.var 3)) (Dag.and (Dag.not (Dag.var 0)) (Dag.var 1))

/-- 位 3（新右格：左移 `!s ∧ !b1`）：5 门。 -/
def x2Dag : Dag := Dag.and (Dag.not (Dag.var 0)) (Dag.not (Dag.var 2))

/-- **单步 DAG**：四位各一个子 DAG，拼成列表。 -/
def stepDag : List Dag := [sDag, x0Dag, x1Dag, x2Dag]

/-- 求值：每个子 DAG 各算一位，全部成功才拼成 `List Bool`。 -/
def evalDag : List Dag → (ℕ → Bool) → Option (List Bool)
  | [], _ => some []
  | D :: Ds, x => (D.eval x).bind (fun v => (evalDag Ds x).map (fun vs => v :: vs))

/-! ### §2.1 逐位求值（真证，不是 `decide` 猜） -/

theorem eval_sDag (x : ℕ → Bool) : sDag.eval x = some (!x 0) := by
  unfold sDag
  exact Dag.eval_not (Dag.var 0) x (Dag.eval_var 0 x)

theorem eval_x0Dag (x : ℕ → Bool) : x0Dag.eval x = some (x 0 && !x 2) := by
  unfold x0Dag
  exact Dag.eval_and (Dag.var 0) (Dag.not (Dag.var 2)) x
    (Dag.eval_var 0 x) (Dag.eval_not (Dag.var 2) x (Dag.eval_var 2 x))

theorem eval_x1Dag (x : ℕ → Bool) :
    x1Dag.eval x = some ((x 0 && x 3) || (!x 0 && x 1)) := by
  unfold x1Dag
  exact Dag.eval_or _ _ x
    (Dag.eval_and (Dag.var 0) (Dag.var 3) x (Dag.eval_var 0 x) (Dag.eval_var 3 x))
    (Dag.eval_and (Dag.not (Dag.var 0)) (Dag.var 1) x
      (Dag.eval_not (Dag.var 0) x (Dag.eval_var 0 x)) (Dag.eval_var 1 x))

theorem eval_x2Dag (x : ℕ → Bool) : x2Dag.eval x = some (!x 0 && !x 2) := by
  unfold x2Dag
  exact Dag.eval_and (Dag.not (Dag.var 0)) (Dag.not (Dag.var 2)) x
    (Dag.eval_not (Dag.var 0) x (Dag.eval_var 0 x))
    (Dag.eval_not (Dag.var 2) x (Dag.eval_var 2 x))

/-- 整个单步 DAG 的求值公式（四位拼起来）。 -/
theorem evalDag_stepDag (x : ℕ → Bool) :
    evalDag stepDag x = some
      [!x 0, x 0 && !x 2, (x 0 && x 3) || (!x 0 && x 1), !x 0 && !x 2] := by
  simp [evalDag, stepDag, eval_sDag, eval_x0Dag, eval_x1Dag, eval_x2Dag]

/-! ## §3 窗口局部性（验收 2）：每一位只依赖窗口里的少数几位 -/

/-- 位 0 只读输入 0。 -/
theorem bit0_reads_one (x y : ℕ → Bool) (h0 : x 0 = y 0) :
    sDag.eval x = sDag.eval y := by
  rw [eval_sDag, eval_sDag, h0]

/-- 位 1 只读 {0, 2}。 -/
theorem bit1_reads_two (x y : ℕ → Bool) (h0 : x 0 = y 0) (h2 : x 2 = y 2) :
    x0Dag.eval x = x0Dag.eval y := by
  rw [eval_x0Dag, eval_x0Dag, h0, h2]

/-- **位 2 只读 {0,1,3}**——这就是宽度 `w = 3` 的窗口（局部性主定理）。 -/
theorem bit2_reads_window_three (x y : ℕ → Bool)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h3 : x 3 = y 3) :
    x1Dag.eval x = x1Dag.eval y := by
  rw [eval_x1Dag, eval_x1Dag, h0, h1, h3]

/-- 位 3 只读 {0, 2}。 -/
theorem bit3_reads_two (x y : ℕ → Bool) (h0 : x 0 = y 0) (h2 : x 2 = y 2) :
    x2Dag.eval x = x2Dag.eval y := by
  rw [eval_x2Dag, eval_x2Dag, h0, h2]

/-- 整步局部性：0..3 上一致 ⇒ 单步 DAG 输出一致（4 位 = 状态 + 3 格窗口）。 -/
theorem step_reads_window (x y : ℕ → Bool) (h : ∀ i, i ≤ 3 → x i = y i) :
    evalDag stepDag x = evalDag stepDag y := by
  rw [evalDag_stepDag, evalDag_stepDag,
    h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-! ## §4 一步对齐（验收 3）：DAG 一步 = 机器的 `wstep` 一步 -/

/-- **验收 3（真定理，覆盖窗口机全部配置）**：
`evalDag stepDag (encFun c) = some (enc (wstep c))`，对任意 `c : WCfg`。
（`encFun c` 读的就是 `enc c` 这 4 位；即「编码进、编码出」，一步不差。） -/
theorem dag_step_agrees (c : WCfg) :
    evalDag stepDag (encFun c) = some (enc (wstep c)) := by
  obtain ⟨s, b0, b1, b2⟩ := c
  cases s
  · simp [evalDag_stepDag, encFun, wstep, delta]
  · simp [evalDag_stepDag, encFun, wstep, delta]

/-! ## §5 数字落地 -/

-- 编码长度（= w+1 = 4）
#eval (enc ⟨true, false, true, false⟩).length
-- 四个子 DAG 各自的规模，以及单步总门数
#eval stepDag.map (fun D => D.size)
#eval ((stepDag.map (fun D => D.size)).sum : ℕ)

/-- 单步总规模 = 2 + 4 + 8 + 5 = 19（四个子 DAG 的加法，不是乘法）。 -/
theorem stepDag_size_total : ((stepDag.map (fun D => D.size)).sum : ℕ) = 19 := by
  simp [stepDag, sDag, x0Dag, x1Dag, x2Dag, Dag.size_not, Dag.size_and, Dag.size_or,
    Dag.size_var]

/-- A11 的单步块 `a = 2·3 - 1 = 5`（宽度无关的那一半已由 A11 落定）。 -/
theorem a11_block_size : PvsNP.DagBridge.stepBlock.size = 5 :=
  PvsNP.DagBridge.stepBlock_size

/-- **`≠`**：块宽 5 ≠ 窗口宽 3（两个数不是一回事，别混用）。 -/
theorem five_ne_three : (5 : ℕ) ≠ 3 := by norm_num

/-- 接 A11 的规模链：`t` 步 = 底座 1 + `t × 5`。 -/
theorem chain_size (t : ℕ) :
    (PvsNP.DagBridge.chainFrom (Dag.var 0) PvsNP.DagBridge.stepBlock (fun _ => 0) t).size
      = 1 + t * 5 := by
  rw [PvsNP.DagBridge.size_chainFrom, PvsNP.DagBridge.stepBlock_size]
  simp [Dag.size_var]

/-! ## §6 公理审计 -/

#print axioms PvsNP.DagSemantics.enc_injective
#print axioms PvsNP.DagSemantics.enc_length
#print axioms PvsNP.DagSemantics.evalDag_stepDag
#print axioms PvsNP.DagSemantics.bit2_reads_window_three
#print axioms PvsNP.DagSemantics.step_reads_window
#print axioms PvsNP.DagSemantics.dag_step_agrees
#print axioms PvsNP.DagSemantics.stepDag_size_total
#print axioms PvsNP.DagSemantics.five_ne_three
#print axioms PvsNP.DagSemantics.chain_size

end PvsNP.DagSemantics
