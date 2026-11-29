# NOTES_P31_RUNTIME_D · 方向通用闸门 + `stay`/`left` 主规格（C3 线，2026-11-29）

起点 `5763b0e`（上一棒的 `UniformStepWire`）。仓库 `projects/frontier/p-vs-np-lean`。
**只新增**两个文件：`PvsNP/PhaseNoHaltD.lean`（528 行）、`PvsNP/UniformStepDL.lean`（399 行）。
没有改任何已存在的 `.lean`（`PhaseNoHalt.lean` / `UniformStep.lean` / `UniformStepWire.lean` /
`UniformState.lean` / `StepHTM.lean` 一行都没动）。

## 0. 一句话

`stepRTM` 的三向（`right` / `stay` / `left`）现在**都有**：闭式步数的主规格 + 真证的全程
不停机（闸门）+ 与旧 `patchStateTM` 的逐字一致性。零 `sorry`、零 `admit`；公理只有
`propext / Quot.sound / Classical.choice`。

## 1. `PhaseNoHaltD.lean`：把闸门从 `right` 泛化到任意方向

| 定理 | 内容 |
|---|---|
| `pRegion_bridge` | `pRegion W g' q' d ++ hz :: rest = hw :: regionRight W g' q' d rest`（`d` 通用；上一棒 `UniformStepWire.pRegion_bridge` 只有 `right`） |
| `patchSymFrom_prefix` | `.pre → 读参数区 → back → scan d` 三段（`A+2 + (W+g'+q'+5) + (|pRegion|+1+|A|+2)` 步），方向只在一处分叉（`readRegion_left/right/stay`） |
| `patchSymFrom_run_prev_stay` | 核心段 `scan → wr → 1 步方向步 → home`，`2·|cellsL| + 2W + 3` 步后状态是 `home`（**停机前一步**） |
| `patchSymFrom_run_prev_left` | 同上（含 `seekL (2W)` 与左邻格首写头标）：`2·|cellsL| + 2W + 3` 步后状态是 `home` |
| `patchSymFrom_noHalt_stay` | `NoHaltG`，上界 `2·|格区| + 2(W+g'+q'+5) + 2·|cellsL| + 2W + 9` |
| `patchSymFrom_noHalt_left` | 同上（`cellsL = vsL' ++ [w]`） |

**做法**：不停机 = 「第 `N−1` 步状态还是 `home`」⇒ `noHaltG_of_not_halted_at`（`PhaseNoHalt`
的现成引理，停机是吸收态）。所以核心段只证到**撞 `hs` 前一步**（`walkHomeL_state`），
不去管 `home → halt` 那一格。步数与主规格 `patchSymFrom_stay/_left` **同一个数**（这台机
没有填充步）。

**如实说**：`repH` / `pRegion_bridge` 的三向展开是 `cases d` 各一份 `simp`（`dblk` 是
模式匹配定义，不 `cases` 不会化简）；核心段与 `ApplyTMSafe.applyTM_run_prev_stay/_left`
逐句同构，只是把 `applyTM W g' d` / `St.*` 换成 `patchSymFrom` / `PS.* W g' d`，并把
`dHomeOther/dScanOther/...` 换成 `UniformStep` 的同名件（两套同名件在 `ApplyTM` 与
`UniformStep` 里都有，本文件一律写明 `PvsNP.UniformStep.xxx`）。

## 2. `UniformStepDL.lean`：`stay` / `left` 的整步

| 定理 | 内容 | 步数 |
|---|---|---|
| `gate_stay` | `PS` 相位闸门（上界 `stepsPSD`） | `stepsPSD` |
| `gate_left` | 同上（上界 `stepsPSL`） | `stepsPSL` |
| `stepRTM_run_stay` | 入口带形 → 出口带形逐字 | `stepsPSD + 1 + (2q'+2q+12)` |
| `stepRTM_run_left` | 同上 | `stepsPSL + 1 + (2q'+2q+12)` |
| `stepRTM_noHalt_stay` | 全程不停机 | `stepsPSD + 1 + (2q'+2q+10)` |
| `stepRTM_noHalt_left` | 全程不停机 | `stepsPSL + 1 + (2q'+2q+10)` |
| `agree_patchState_stay` | 旧机同带一步（右带同一表达式） | `2·|cellsL| + 2W + 4 + 1 + (2q+2q'+14)` |
| `agree_patchState_left` | 同上 | `2·|cellsL| + 2W + 4 + 1 + (2q+2q'+14)` |

步数定义：

```
stepsPSD (stay) = 2·|rtCellsIn| + 2(W+g'+q'+5) + 2·|cellsOf vsL|        + 2W + 9
stepsPSL (left) = 2·|rtCellsIn| + 2(W+g'+q'+5) + 2·|cellsOf (vsL'++[w])| + 2W + 9
right（上一棒） = 同上 + 10
```

差的那 1 步就是 `stay` 不右移、`left` 走的是 `seekL` 而 `right` 多一格 `mvRight`——
与 `patchSymFrom_stay/_left` 的步数逐字对上（`PhaseNoHaltD` 的不停机上界也是同一个数）。

**出口载荷（与 `right` 不一样，下游要知道）**：

```
right: cellsOf vsL ++ cell W g'     ++ headcell W u ++ cellsOf vsR   (= rtPayload)
stay : cellsOf vsL ++ headcell W g' ++ cell W u     ++ cellsOf vsR   (= rtPayloadStay)
left : cellsOf vsL' ++ headcell W w ++ cell W g' ++ cell W u ++ cellsOf vsR (= rtPayloadLeft)
```

理由：`right` 的头标挪到**右邻格 `u`**；`stay` 不动位置，所以本格成 `headcell W g'`、
`u` 退回普通格；`left` 头标挪到**左邻格 `w`**、`g'` 写在原格。状态段三向出口都是
`exitL n q q'`（`setStateFrom` 不读 `d`）。

## 3. 前提（没有藏条件）

`1 ≤ n`（`setStateFrom_run` 要）、`2 ≤ W`、`g'+3 ≤ W`、`v+2 ≤ W`、`1 ≤ g'`、`1 ≤ q'`；
`left` 另需 `w+2 ≤ W`、`vsL' ≠ []`（左邻格必须存在）。一致性定理另需 `q'+1 ≤ n`。

## 4. 剩余（从 4 件变 2 件）

| # | 活 | 行数估计 | 备注 |
|---|---|---|---|
| 1 | ~~`stay`/`left` 闸门~~ | —— | **本棒做完**（`PhaseNoHaltD`） |
| 2 | ~~`stay`/`left` 主规格~~ | —— | **本棒做完**（`UniformStepDL`） |
| 3 | 整步 = 「读 `q` 从表」（`fetch3H`）+ `stepRTM` | 150–250 | 本棒**没做**；`fetch3H`/`read3TM` 的现成件在 `CarryBackH`/`S1cTail`/`RearmH` 一线，属另一条线的上下文，本棒不碰 |
| 4 | 与 `stepHTM` 出口对齐（`stepHSteps` / 整步 `run`） | 50–100 | 下一棒：出口已与 `RoundDrv.stateOut` 逐字一致，主要是把 5 件套记账换成 2 件套；`stay`/`left` 的出口载荷要用 §2 的 `rtPayloadStay` / `rtPayloadLeft`，别再拿 `rtPayload` 套 |

## 5. 复现

```bash
cd projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/PhaseNoHaltD.lean   # 零错、零 sorry
lake env lean PvsNP/UniformStepDL.lean  # 零错、零 sorry
```

⚠️ 本棒环境的 `.lake` 里 `PhaseNoHalt.olean` / `UniformStepWire.olean` 比源文件旧
（别的线在改），所以 `UniformStepDL` 的 import 需要先把这两个模块编出 `.olean`：

```bash
lake env lean -o .lake/build/lib/lean/PvsNP/PhaseNoHalt.olean \
  -i .lake/build/lib/lean/PvsNP/PhaseNoHalt.ilean PvsNP/PhaseNoHalt.lean
lake env lean -o .lake/build/lib/lean/PvsNP/UniformStepWire.olean \
  -i .lake/build/lib/lean/PvsNP/UniformStepWire.ilean PvsNP/UniformStepWire.lean
lake env lean -o .lake/build/lib/lean/PvsNP/PhaseNoHaltD.olean \
  -i .lake/build/lib/lean/PvsNP/PhaseNoHaltD.ilean PvsNP/PhaseNoHaltD.lean
```

`PvsNP.lean` 未登记本文件（按分工只加自己的文件）；`lake build` 前需加
`import PvsNP.PhaseNoHaltD` / `import PvsNP.UniformStepDL`。
