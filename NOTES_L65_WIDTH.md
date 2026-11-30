# L65 · 里程表机器（`odoTM d`）的全程带宽上界

> **一句话**：全程带宽 `∀ i ≤ odoTotalSteps d n, width(i) ≤ d(n+2)+1` 已证（`odoWidth_max_orun`），
> 靠的不是逐相位带形归纳，而是**带宽单调不降**（带子只增不减）——于是「全程 max」= 「**终点**带宽」，
> 而终点带宽恰 `d(n+2)+1`（`odoExitWidth`）。并接出 `SpaceAccount` 的 `hspace` 逐字形状（`odo_space_toTM`）。

文件：`PvsNP/OdoWidthMax.lean`（约 300 行，零 sorry，公理 ⊆ `{propext, Classical.choice, Quot.sound}`）。

## 0. 缺口（`OdoPolyBound` NOTES §5 第 1 条 / `NOTES_L21_ODO.md` §I.3）

原先只有**分段口径**：
- 设置段出口 `d+n+2`、复制段出口 `d(n+2)`、tick 段出口 `d(n+2)+1`（`odo_space`）；
- tick 段内部任一 `tickCfgJ` 形态**恰** `d(n+2)+1`（`tickCfgJ_width` 取等）；
- 移动账：左移带宽不变、右扫进新空白格 +1（`odoWidth_walkR` / `odoWidth_move_left`）。

但「跑到**任意**步 `i` 都不超界」没有逐字陈述。本文件补上它。

## 1. 关键事实：带宽单调不降（把逐相位归纳化掉）

`odoWidth c = c.cfg.space = c.cfg.left.length + 1 + c.cfg.right.length`（`odoWidth_eq_space`，rfl）。

单带 TM 的 `move` **从不删格**：
- `.stay`：不变；`.right` 吃到右端空白 +1，否则左增右减净 0；
- `.left` 吃到左端空白 +1，否则左减右增净 0。

于是 `space c ≤ space (M.step c)`（`SpaceBoundTM.space_le_step_space`）。
`orun` 的一步 `ostep` 三支：停机→恒等；询问→`answer` 只改状态（带子不动）；
否则→单带 TM 一步。三支都**不减**（`space_ostep_le` / `odoWidth_ostep_le`）。
沿 `orun` 归纳即 `i ≤ t ⇒ width(i) ≤ width(t)`（`odoWidth_orun_mono`）。

> **这解释了 `NOTES_L21_ODO.md` 里「最大带宽 = 2d+dn+1，全部等号」**：
> 那些「右扫 +1」都发生在终点**之前**，而带宽全程不减，终点的带宽已经把它们全含进去了。
> 所以逐相位带形归纳是不必要的——**单调性**一步到位。

## 2. 终点带宽恰 `d(n+2)+1`

`odo_run_gen`（`d ≥ 3, |x| ≥ 2`）给出终点 `oQ26` 出口带形
`⟨oQ26 d, X^n ++ tickL d n (d-1), c0, []⟩`。带宽 = `n + (d + (d-1)(n+1) + 1) + 1`
（`tickL_length`）= `d(n+2)+1`（`odoExitWidth`，需 `1 ≤ d`；`d = 0` 时该等式为假，故门槛 `1 ≤ d`）。

## 3. 主交付（全程带宽 max）

```
theorem odoWidth_max_orun {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) (O : List Bool → Bool) :
    ∀ i ≤ odoTotalSteps d n,
      odoWidth ((odoTM d).orun O i ((odoTM d).oinit (List.replicate n true))) ≤ d * (n + 2) + 1
```

证明：`odoWidth_orun_mono` 把「全程 max」压成「终点带宽」，再用 `odo_run_gen` + `odoExitWidth` 认出终点。

## 4. 接 `SpaceAccount`：`hspace` 逐字形状

`TM.acceptsInSpace_of_run` 吃 `hspace : ∀ i ≤ t, (M.run i (M.init x)).space ≤ b`。
`orun` 与 `toTM.run` 在**终点前无询问**时逐步同带（`orun_cfg_eq_toTM_upto`：非询问态一步
`ostep` 的 cfg = `toTM.step`，`ostep_cfg_of_ne_ask`；再配 `step_run` 交换律）。

**终点前确无询问**（`odo_no_ask_before`，本文件最费劲的一段）：
- 若某 `j < t` 进询问态，取**最小**的 `k`（`Nat.find`）；
- 一旦询问就**冻结**（`odo_orun_of_ask`：`answer` 把状态踢到 `oQ27/oQ28` = accept/reject，之后 `orun_halted` 不动）；
- 于是 `orun t` 的状态 ∈ `{oQ27, oQ28}`，与 `odo_run_gen` 给的终点状态 `oQ26` 矛盾（`Fin.val` 26 ≠ 27,28）。

由此得 `SpaceAccount` 逐字形状：

```
theorem odo_space_toTM {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) (O : List Bool → Bool) :
    ∀ i ≤ odoTotalSteps d n,
      ((odoTM d).toTM.run i ((odoTM d).toTM.init (List.replicate n true))).space ≤ d * (n + 2) + 1
```

即取 `M = (odoTM d).toTM`、`x = 1^n`、`b = d(n+2)+1`、`t = odoTotalSteps d n`。
（用 `SpaceBoundTM.init_run_space_le_of_final`：先终点、后单调铺全程。）

⚠️ **只给了「空间」这一半**：`odoTM d` 在 `t` 步停在**询问态**（`oQ26` = ask），**不是停机态**，
所以 `acceptsInSpace_of_run` 的 `hh : M.halted c` 那一半不归本文件——里程表机器是子程序，
询问之后由外层复合/`codeOracle` 续跑，停机归复合机或语义侧。

## 5. 哪段最难

**§4 的 `odo_no_ask_before`**。要证「终点前无询问」，既要
(a)「询问即冻结」（`odo_orun_of_ask` + 本地 `orun_halted`，因 `OTM.orun_of_halted` 未在 import 闭包里），
又要 (b) 用最小反例（`Nat.find`）把它和 `odo_run_gen` 的终点状态 `oQ26` 对撞。
踩的坑：`Nat.find_spec` 返回的是 `p (Nat.find h)`（= `find h < t ∧ state = ask`，**不是** `∃ k`），
错用 `obtain ⟨k, …⟩` 会触发 `Fin` 依赖消去失败；正确做法是 `let k := Nat.find hex` 再拆合取。
另：`simpa` 要补 `Nat.add_assoc` 才能把 `odo_run_gen` 步数式与 `odoTotalSteps` 的括号对齐。

## 6. 交付清单

| 引理 | 内容 |
|---|---|
| `odoWidth_eq_space` | `odoWidth = Cfg.space`（rfl） |
| `space_ostep_le` / `odoWidth_ostep_le` | 单步 `orun` 带宽不减 |
| `orun_addO` / `odoWidth_orun_mono` | `orun` 上带宽单调不降 |
| `odoExitWidth` | `oQ26` 出口带宽**恰** `d(n+2)+1` |
| **`odoWidth_max_orun`** | **全程带宽 ≤ `d(n+2)+1`** |
| `step_run` / `ostep_cfg_of_ne_ask` / `orun_cfg_eq_toTM_upto` | `orun` ↔ `toTM.run` 同步（到首次询问） |
| `orun_halted` / `odo_orun_of_ask` | 询问即冻结 |
| `odo_no_ask_before` | 终点前无询问 |
| **`odo_space_toTM`** | **`SpaceAccount` 的 `hspace` 逐字形状** |

不改任何已存在 `.lean`；只 import `OdoPolyBound`（→`ExactBlockOdo`）与 `SpaceBoundTM`。
