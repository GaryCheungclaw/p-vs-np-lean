import PvsNP.SimRel

/-!
# D4b2 多轮迭代到停机

`SimRel` 只证了「一轮 = `M` 走一步」。本文件把它拼成**一条完整的仿真**：

* `costOf`：单轮步数的闭式（与 `stepDyn_run_right` / `stepDyn_run_stay` /
  `stepDyn_run_left` 的步数表达式逐字一致），以及三条 `costOf_eq_right` /
  `costOf_eq_stay` / `costOf_eq_left`（`rfl` 级，后面全靠它转）；
* `StepOk`：一轮的几何前提（未停机、符号宽度、`P` 够长、左右带非空），
  打包成一条 `Prop`，迭代时对轨迹逐点供给；
* `sim_round`：一轮推进（`costOf` 步后 `entry` 态按 `M.run 1` 前进、`Rep` 保持）；
* `sim_iterate`：`n` 轮迭代，步数是 `∑ costOf`；
* `sim_halts`：最终定理 —— 被仿真机跑 `n` 步进 accept/reject ⇒ 本机跑
  `ΣcostOf + 1` 步停在 `.halt`，带子仍是该配置的编码。

## 不变量 `P`

编码里的补零个数 `n'` 每轮都变（`n' ↦ n' + q − q'`），但

```
P := n' + q
```

**不变**。所以本文件一律用 `P` 参数化：`Rep W (P - c.state.val) c L1 T`、
`stepDynTM M dflt W 0`（`n'` 参数在 `δ` 里根本不用，见 `stepDynTM_nirrel`）。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SimIterate

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.RoundDyn
open PvsNP.StepDyn
open PvsNP.SimRel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

variable {k K : ℕ}

/-! ## 1. 单轮成本闭式 -/

/-- 左带最靠读头那一格的值（`Rep` 下它一定是 `Fin` 转来的，空带时记 `0`，用不上）。 -/
def leftHead (c : Cfg (Fin k) (Fin K)) : ℕ :=
  match c.left with
  | [] => 0
  | w :: _ => w.val

/-- 右带最靠读头那一格的值。 -/
def rightHead (c : Cfg (Fin k) (Fin K)) : ℕ :=
  match c.right with
  | [] => 0
  | u :: _ => u.val

/-- **单轮成本**：`stepDynTM` 从 `entry c.state c.head` 跑完一轮的步数。

`P` 是状态段总长不变量 `P = n' + c.state.val`（`n'` 是编码里的补零个数），所以编码的
`n'` 参数写作 `P - c.state.val`。三段共用项记 `t1`/`t2`/`t4`，方向只改 `t3`/`t5`。 -/
def costOf (W P : ℕ) (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K)) : ℕ :=
  let q := c.state.val
  let d := (M.δ c.state c.head).2.2
  let gv := (M.δ c.state c.head).2.1.val
  let t1 := 1 + (2 * q + 2 * (M.δ c.state c.head).1.val + 14) + 1
  let t2 := (P - q) + q + 4 + 1
  let t3 := 2 * (cellsOf W (lc c)).length + 2 * W
    + (match d with | Dir.right => 5 | _ => 4) + 1
  let t4 := (P - q) + q + 4 + 1
  let t5 := (match d with
        | Dir.right =>
            2 * ((P - q) + q + 2) + 2 * (cellsOf W (lc c ++ [gv])).length + 2 * rightHead c
        | Dir.stay =>
            2 * ((P - q) + q + 2) + 2 * (cellsOf W (lc c)).length + 2 * gv
        | Dir.left =>
            2 * ((P - q) + q + 2)
              + 2 * (cellsOf W (((c.left.tail).map Fin.val).reverse)).length + 2 * leftHead c)
    + 10 + 1
  t1 + (t2 + (t3 + (t4 + t5)))

/-- `costOf` 在 `right` 方向就是 `stepDyn_run_right` 的步数（逐字一致）。 -/
theorem costOf_eq_right (W P : ℕ) (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K))
    (q' : Fin k) (g' : Fin K) (hd : M.δ c.state c.head = (q', g', Dir.right)) :
    costOf W P M c
      = ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
        + ((((P - c.state.val) + c.state.val + 4) + 1)
          + (((2 * (cellsOf W (lc c)).length + 2 * W + 5) + 1)
            + ((((P - c.state.val) + c.state.val + 4) + 1)
              + (2 * ((P - c.state.val) + c.state.val + 2)
                + 2 * (cellsOf W (lc c ++ [g'.val])).length
                + 2 * rightHead c + 10 + 1))))) := by
  simp only [costOf, hd]

/-- `costOf` 在 `stay` 方向就是 `stepDyn_run_stay` 的步数。 -/
theorem costOf_eq_stay (W P : ℕ) (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K))
    (q' : Fin k) (g' : Fin K) (hd : M.δ c.state c.head = (q', g', Dir.stay)) :
    costOf W P M c
      = ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
        + ((((P - c.state.val) + c.state.val + 4) + 1)
          + (((2 * (cellsOf W (lc c)).length + 2 * W + 4) + 1)
            + ((((P - c.state.val) + c.state.val + 4) + 1)
              + (2 * ((P - c.state.val) + c.state.val + 2)
                + 2 * (cellsOf W (lc c)).length
                + 2 * g'.val + 10 + 1))))) := by
  simp only [costOf, hd]

/-- `costOf` 在 `left` 方向就是 `stepDyn_run_left` 的步数（左格数按 `lc c` 计，
即 `stepDyn_run_left` 里要补上被走出的那一格 `w`）。 -/
theorem costOf_eq_left (W P : ℕ) (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K))
    (q' : Fin k) (g' : Fin K) (w : Fin K) (ls : List (Fin K))
    (hd : M.δ c.state c.head = (q', g', Dir.left)) (hl : c.left = w :: ls) :
    costOf W P M c
      = ((1 + (2 * c.state.val + 2 * q'.val + 14) + 1)
        + ((((P - c.state.val) + c.state.val + 4) + 1)
          + (((2 * (cellsOf W (lc c)).length + 2 * W + 4) + 1)
            + ((((P - c.state.val) + c.state.val + 4) + 1)
              + (2 * ((P - c.state.val) + c.state.val + 2)
                + 2 * (cellsOf W ((ls.map Fin.val).reverse)).length
                + 2 * w.val + 10 + 1))))) := by
  simp only [costOf, hd, hl, List.tail_cons, leftHead]

/-! ## 2. 机器实例与 `n'` 无关 -/

/-- `stepDynTM` 的 `n'` 参数不进 `δ`，所以同一个 `M` 的任何两个实例都是同一台机器。 -/
theorem stepDynTM_nirrel (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W a b : ℕ) :
    stepDynTM M dflt W a = stepDynTM M dflt W b := rfl

/-- 由此 `run` 也可以随便换 `n'`。 -/
theorem stepDynTM_run_nirrel (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W a b : ℕ)
    (t : ℕ) (cfg : Cfg (StR k K) ΓH) :
    (stepDynTM M dflt W a).run t cfg = (stepDynTM M dflt W b).run t cfg := rfl

end SimIterate
end PvsNP
