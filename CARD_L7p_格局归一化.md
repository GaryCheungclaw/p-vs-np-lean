# CARD L7p · 格局归一化引理（`stepTM` 卡住的根，就这一件）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/CfgNormalize.lean`

## 1. 为什么（L7o 卡点原文）
`stepV0` 九个相位都装上了（`bf42bfd`），但 `stepV0_run` 证不出来。原因：
> 五个原语的 `run` 定理都从「home、left=[]」的 `wcf/zc` 格局出发，
> 串接要先逐段把 left/head/right 搬回 home，九段搬运引理 15 分钟窗口内证不完。
> 没有硬写 sorry 或假定理。

⇒ 缺的是一条**通用**的归一化引理，而不是九条零碎的。

## 2. 任务（150–250 行）

### 2.1 归一化
```lean
-- 任一配置，若读头左侧有 n 格，则「左移 n 格」后 left=[]、head 为原来的最左格
theorem cfg_normalize (c : Cfg Q Γ) :
  ∃ c', (TM.move ...) ...   -- 按 TuringMachine.lean 实际 API 写
```
更实用的形式（照源码实际 API 取其一）：
- `run_move_left_n`：连续左移 n 步的配置形态（left 清空、right 加上被吃的格）
- 对称的 `run_move_right_n`

### 2.2 回 home 的桥
```lean
theorem to_home (c : Cfg Q Γ) : ∃ n, (run n c).left = [] ∧ ...（带子内容守恒）
```
- 若 `TM` 里没有「自动回 home」的概念，就证「左移 k 步后 left=[]」，并给出 `k = c.left.length`

### 2.3 反向（从 home 出发）
`run_from_home_eq`：若两配置带面相同、只是 left 分解不同，则（适当步数后）等价 —— 这条能省掉后面九段重复劳动。

## 3. 判据
- 公式对得上 `TuringMachine.lean` 里 `Cfg` 的真实字段名（先 grep）
- 必须有 `decide` 小测：2 格左移后 left=[]

## 4. 禁止
不引新 axiom；不用 `native_decide`；不改任何已有文件；不许 sorry

## 5. 判据
单文件 `lake env lean` + `lake build PvsNP.CfgNormalize` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 6. 报告（≤ 15 行）
`Cfg` 真实字段名（必答）、归一化定理成没成、能否省掉九段重复、commit、行数、EXIT、公理表。
