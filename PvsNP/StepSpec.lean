import PvsNP.TapeTable
import PvsNP.UnivKernel

/-!
# T4 前置：单步对齐接口

T3 交出来的物理机器应当满足一句话：**它在每个配置上的下一步，等于查表 + 搬头**。
本文件把这句话写成 T3 与 T4 的**会合点**，这样两边可以分头证明、最后直接对接：

* `stepTriple`：表在 `(state, head)` 处给出的三元组 `(q', g', dir)`。
* `stepData_eq_move`：未停机时，`stepData` 就是「用三元组搬头」。
* `stepData_halted`：已停机时，`stepData` 原地不动。
* `step_eq_of_spec`：**会合点**。若一台机器每步都等于「用 `stepTriple d c` 搬头」，
  那它的 `step` 就等于 `stepData d`。
* `run_eq_of_step_eq`：会合点升级成 n 步。

判据：零报错、无 sorryAx。
-/

namespace PvsNP
namespace Step

variable {k m : ℕ}

/-- 表在 `(状态, 格内容)` 处给出的三元组：`(下一状态, 写出符号, 方向)`。 -/
def stepTriple (d : TMData k m) (c : Cfg (Fin k) (Fin m)) : Fin k × Fin m × Dir :=
  d.2.2.2.2.2 c.state c.head

/-- **未停机时 `stepData` 就是搬头**：写 `g'`、按 `dir` 移、换到 `q'`。 -/
theorem stepData_eq_move (d : TMData k m) (c : Cfg (Fin k) (Fin m))
    (h : ¬ haltedData d c) :
    stepData d c =
      moveData d.2.2.2.1 (stepTriple d c).1 c.left (stepTriple d c).2.1 c.right
        (stepTriple d c).2.2 := by
  unfold stepData
  rw [if_neg h]
  simp [stepTriple]

/-- **已停机时 `stepData` 原地不动**。 -/
theorem stepData_halted (d : TMData k m) (c : Cfg (Fin k) (Fin m))
    (h : haltedData d c) : stepData d c = c := by
  unfold stepData
  rw [if_pos h]

/-- **会合点**：每步都等于「按表的三元组搬头」的机器，`step` 就是 `stepData`。
T3 证左边，T4 用右边，谁也不用看对方的内部实现。 -/
theorem step_eq_of_spec (d : TMData k m) (M : TM (Fin k) (Fin m))
    (hspec : ∀ c : Cfg (Fin k) (Fin m),
      M.step c =
        if haltedData d c then c
        else moveData d.2.2.2.1 (stepTriple d c).1 c.left (stepTriple d c).2.1 c.right
          (stepTriple d c).2.2)
    (c : Cfg (Fin k) (Fin m)) : M.step c = stepData d c := by
  rw [hspec c]
  unfold stepData
  by_cases h : haltedData d c
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    simp [stepTriple]

/-- 会合点升级到 n 步：逐步相等 ⇒ 跑 n 步相等。 -/
theorem run_eq_of_step_eq (M M' : TM (Fin k) (Fin m))
    (h : ∀ c : Cfg (Fin k) (Fin m), M.step c = M'.step c) :
    ∀ (n : ℕ) (c : Cfg (Fin k) (Fin m)), M.run n c = M'.run n c
  | 0, c => rfl
  | n + 1, c => by
    show M.run n (M.step c) = M'.run n (M'.step c)
    rw [h c]
    exact run_eq_of_step_eq M M' h n (M'.step c)

end Step
end PvsNP

#print axioms PvsNP.Step.stepData_eq_move
#print axioms PvsNP.Step.step_eq_of_spec
#print axioms PvsNP.Step.run_eq_of_step_eq
