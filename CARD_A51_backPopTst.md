# CARD A51 — `back → popTst` 这条入边（A47 明确留下的唯一断点）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/SavitchBackPopTst.lean`（**唯一可写文件**）

## 背景（A47 的收尾报告，硬事实）
A47（`PvsNP/SavitchEdgeClose.lean`，commit `707f487`，598 行）把三条出边都落成真 δ 单步了：
- `popRd→base`（经插相 `popTst`，空栈一步到 `base`，44）
- `depthInc→pushRd`（经 `depthIncGo`，共 2 真步）
- `merge*→depthDec`（经 `mergeGo`，共 2 真步）
- `agree_off_new` 有；插相代价 `extraPerRound w k = w+1+k`（w4k5 → 10，w5k13 → 19）

**A47 明确留下的唯一断点**：`popTst` 的**入边** `back → popTst` 没做。
原因（A47 原话）：`back` 的头在**进位格**，`popTst` 的头在**栈顶**，属于「跨布局搬运桥」，跟之前 `back→merge*`（`4b56c8d`）、`backOpen→readParent`（`fefd656`）同一类。

## 要做
1. 按 `4b56c8d` / `fefd656` 那两张的**现成手法**（右移 ∥ 写回，多相搬运），在 `realTM9`（A47 的定义，直接 import 用）之上建 `realTM10` 或直接给多相链：
   - `back → carryGo... → popTst` 的真 δ 链，**每一跳都必须是真单步**（`step_*` 口径）
   - 目标定理名：`edge_back_popTst`
2. **必须报出相数**：这条边要几相？写成 `backPopTstPhases`（具体数）。并与 `parentAccOffset n = 2W+2` 那次（`fefd656` 用了 ≥ `2W+3` 相）做对比：**给出具体对比数字**（例如 `2W+3` vs 本边的 `N`）。
3. **不动老 δ**：证明 `realTM10` 在所有非新相上与 `realTM9` 逐字相同（照 A47 的 `agree_off_new` 写法，`rfl` 级别）。
4. `#eval`：`w = 4, k = 5` 和 `w = 5, k = 13` 各跑一次这条链，打印「实际相数 / 头最终位置 / 是否等于 `popTst` 头位」，必须全 `true`。
5. 如果**还是搬不过去**（跨布局真的超过单带能做的范围），必须写清「断在第几相、缺的是什么能力」，不许出假定理。

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- **只写 `PvsNP/SavitchBackPopTst.lean`**；不改 `SavitchEdgeClose.lean` / `SavitchRealControl.lean` / `SavitchBackMerge.lean`
- 不要 `ls` 仓库；只读卡片 + `SavitchEdgeClose.lean`（`grep -n "^def\|^theorem"` 找 `realTM9`/`popTst`/`extraPerRound`）+ `SavitchBackMerge.lean` 的手法
- 只 `git add PvsNP/SavitchBackPopTst.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.SavitchBackPopTst`
- 零 sorry / admit / 新 axiom（公理 ⊆ `[propext, Classical.choice, Quot.sound]`）
- 编译过立刻 commit，message：`A51 back->popTst 搬运桥: N相真δ链 + agree_off_new + 与 2W+3 对比; 数字<带≠>; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤10 行）
链成没成｜用了几相（具体数，与 `2W+3` 对比，带 ≠）｜`agree_off_new` 有没有｜两个 `#eval` 结果｜没成的话断在第几相、缺什么｜commit｜行数｜EXIT｜公理表
