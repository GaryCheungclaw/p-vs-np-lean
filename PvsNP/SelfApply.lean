/-
# SR1 · 自施加的精确开销（只用已有编码，不造新模拟器）

本文件回答一个纯算术问题：**一台机器写出自己的编码要多少位、多少步？**

## 先说结论（诚实条款，写在前面）

`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/PvsNP/StepSimulator.lean`
里**没有**「模拟 `t` 步 = `c*t + d*|code| + e`，`c d e` 具体」的定理：

* `StepSim.StepSimulatorExists` 是**未证的 `Prop`**（`∃ S : TM (Fin 42) (Fin 2), …`），
  它给的界是 `T ≤ 4*(|code|+|cfg|+1)^2`，且**整条定理以它为前提**（`stepSim_correct`）。
* `UnivTM.UniversalSimulation` 也是未证的 `Prop`，常数是 **`∃ cst`**（存在量化），
  不是具体数。
* `StepSim.stepBits_iterate` 是**纯函数层**的等价，**不含任何步数**。

⇒ 按任务书的判死条件：**「自模拟的上界」不能写成具体常数**，已有定理不够精确。
所以本文件**不冒充**给出 `sim_self_steps = c*t + d*L + e`。

本文件给出的是**仓库里确实已证、且常数是具体数字**的三件事：

1. `codeLen`：机器编码的**精确长度**（定义 + 闭式公式 + 具体上界）。
2. `self_encode_steps_lower`：**已证的步数下界**，常数是具体的（二进制码每位 ≤ 2 步），
   不是 `∃ C`。它说的是「写自己的码至少多少步」。
3. `read_field_cost`：`StepSim.scanTM` 读一段一元字段的**精确步数 = n + 2**（常数 3 状态）。

零 `sorry`/`admit`/新 `axiom`；只新建本文件；不改任何已有文件。
-/
import PvsNP.TuringMachine
import PvsNP.UniversalTM
import PvsNP.StepSimulator
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace PvsNP
namespace SelfApply

open UnivTM

/-! ## §1 机器编码的长度：`codeLen`（用已有 `encodeTM`，不新造编码） -/

/-- 机器编码的长度。`encodeTM` 是 `UnivTM.lean §4` 已有的六字段+表编码，这里只取长度。 -/
def codeLen {k m : ℕ} (hkm : 0 < m) (M : TM (Fin k) (Fin m)) : ℕ :=
  (encodeTM hkm M).length

/-- **精确闭式**：六个一元头字段（各长 `val+1`）加表的长度。 -/
theorem codeLen_eq {k m : ℕ} (hkm : 0 < m) (M : TM (Fin k) (Fin m)) :
    codeLen hkm M
      = M.start.val + M.accept.val + M.reject.val + M.blank.val
        + (M.inp true).val + (M.inp false).val + 6 + (encTable hkm M).length := by
  simp only [codeLen, encodeTM]
  simp [unary]
  omega

/-- **只依赖机器**：`codeLen` 与 `hkm` 的证明项无关（同一个 `M` 同一个数）。 -/
theorem codeLen_congr {k m : ℕ} (h1 h2 : 0 < m) (M : TM (Fin k) (Fin m)) :
    codeLen h1 M = codeLen h2 M := rfl

/-! ## §2 表长上界（具体常数，无 `∃`） -/

/-- 单条转移项：`(q+1)+(a+1)+(dir+1) ≤ k + m + 3`。 -/
theorem encEntry_length_le {k m : ℕ} (e : Entry k m) :
    (encEntry e).length ≤ k + m + 3 := by
  obtain ⟨q, a, d⟩ := e
  have hq : q.val < k := q.isLt
  have ha : a.val < m := a.isLt
  simp only [encEntry]
  simp [unary]
  cases d <;> simp [encDir] <;> omega

/-- 一串项展平后的长度 ≤ 项数 × `(k+m+3)`。 -/
theorem flat_length_le {k m : ℕ} (l : List (Entry k m)) :
    ((l.map encEntry).flatten).length ≤ l.length * (k + m + 3) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have h1 : (encEntry e).length ≤ k + m + 3 := encEntry_length_le e
    have hC : (l.length + 1) * (k + m + 3) = l.length * (k + m + 3) + (k + m + 3) := by
      ring
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    rw [hC]
    omega

/-- 整张表的码长上界：`|表| ≤ (m*k)*(k+m+3)`。 -/
theorem encTable_length_le {k m : ℕ} (hkm : 0 < m) (M : TM (Fin k) (Fin m)) :
    (encTable hkm M).length ≤ (m * k) * (k + m + 3) := by
  unfold encTable
  have hmap : (List.ofFn (fun i : Fin (m * k) => encEntry (tableFun hkm M i)))
      = (List.ofFn (fun i : Fin (m * k) => tableFun hkm M i)).map encEntry := by
    rw [List.map_ofFn]
    rfl
  rw [hmap]
  have h := flat_length_le (k := k) (m := m)
    (List.ofFn (fun i : Fin (m * k) => tableFun hkm M i))
  simpa [List.length_ofFn] using h

/-- **`codeLen` 的具体上界**：`3k + 3m + 6 + (m*k)*(k+m+3)`（头 3 个状态字段 <k、
2 个符号字段 + blank <m）。常数全是写死的。 -/
theorem codeLen_le {k m : ℕ} (hkm : 0 < m) (M : TM (Fin k) (Fin m)) :
    codeLen hkm M ≤ 3 * k + 3 * m + 6 + (m * k) * (k + m + 3) := by
  rw [codeLen_eq hkm M]
  have hT := encTable_length_le hkm M
  have hs : M.start.val < k := M.start.isLt
  have ha : M.accept.val < k := M.accept.isLt
  have hr : M.reject.val < k := M.reject.isLt
  have hb : M.blank.val < m := M.blank.isLt
  have hi1 : (M.inp true).val < m := (M.inp true).isLt
  have hi2 : (M.inp false).val < m := (M.inp false).isLt
  omega

/-! ## §3 自编码的**步数下界**（已证，常数具体：二进制每位 ≤ 2 步） -/

/-- **自编码步数下界**（直接引用已证的 `UnivTM.steps_lower_bound`）：
任意二进制机 `U` 从输入 `x` 出发跑 `t` 步后，带上若出现 `M` 自己的编码，
则 `codeLen M ≤ 2*(|x| + 1 + t)`。
即 **`t ≥ codeLen/2 - 1 - |x|`** —— 这段开销**随 `codeLen` 线性增长**，
常数 `2` 是字母表大小，写死，无 `∃`。 -/
theorem self_encode_steps_lower {k m KU : ℕ} (hkm : 0 < m) (M : TM (Fin k) (Fin m))
    (U : TM (Fin KU) (Fin 2)) (x : List Bool) (t : ℕ)
    (h : TapeContains (U.run t (U.init x)) (encodeTM hkm M)) :
    codeLen hkm M ≤ 2 * (x.length + 1 + t) := by
  have hb := steps_lower_bound (mU := 2) (by norm_num) U x t h
  have hlen : (encodeTM hkm M).length = codeLen hkm M := rfl
  rw [hlen] at hb
  exact hb

/-- 「空输入起步，要在带上摆出 `L` 位码」所需的最小步数（下界取等的形式）：
`⌈L/2⌉ - 1`。这是**由上一条定理反解**出来的具体函数，用于下面的 `#eval`。 -/
def selfEncodeLower (L : ℕ) : ℕ := (L + 1) / 2 - 1

/-- 这个函数确实够用：`L ≤ 2*(1 + selfEncodeLower L)`。 -/
theorem selfEncodeLower_spec (L : ℕ) : L ≤ 2 * (1 + selfEncodeLower L) := by
  unfold selfEncodeLower
  omega

/-! ## §4 读字段的精确开销（引用已证的 `StepSim.scanTM_run`） -/

/-- 读一段长度 `n` 的一元字段，**精确** `n + 2` 步，状态数恒为 3（与 `n` 无关）。
这里把它重述成「读一个长度 `n` 的字段要 `n+2` 步」的开销引理。 -/
theorem read_field_cost (n : ℕ) (l : List (Fin 2)) :
    StepSim.scanTM.run (n + 2) ⟨0, l, 1, List.replicate n 1⟩
      = ⟨1, List.replicate (n + 1) 1 ++ l, 0, []⟩ :=
  StepSim.scanTM_run n l

/-! ## §5 实例：#eval 三个具体数 -/

/-- 3 状态 2 符号小机器（复用 `StepSim.M3`）。 -/
def codeLenM3 : ℕ := codeLen (by norm_num : 0 < 2) StepSim.M3

-- 下界非空真：49 ≤ 2*(1+24)（这才是「下界够用」的实拍）
#eval decide (codeLenM3 ≤ 2 * (1 + selfEncodeLower codeLenM3))

-- (1) 小机器的编码长度
#eval codeLenM3
-- 逐字段核对：6 个头字段之和 + 表长
#eval (StepSim.M3.start.val + StepSim.M3.accept.val + StepSim.M3.reject.val
        + StepSim.M3.blank.val + (StepSim.M3.inp true).val + (StepSim.M3.inp false).val)
#eval (encTable (by norm_num : 0 < 2) StepSim.M3).length
-- (2) 写自己的码的**下界**步数（空输入、二进制）：⌈L/2⌉-1
#eval selfEncodeLower codeLenM3
-- (3) 若「读这段码」要走一元扫描原语：L+2 步
#eval codeLenM3 + 2
-- 上界核对（每项都该是 true）
#eval decide (codeLenM3 ≤ 3 * 3 + 3 * 2 + 6 + (2 * 3) * (3 + 2 + 3))
#eval decide (codeLenM3 = 4 + 6 + (encTable (by norm_num : 0 < 2) StepSim.M3).length)

#print axioms codeLen_eq
#print axioms codeLen_le
#print axioms self_encode_steps_lower
#print axioms selfEncodeLower_spec

end SelfApply
end PvsNP
