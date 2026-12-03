# CARD L7t · `stepV0` v2（相位携带子机状态，接受后进下一相位）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/StepTMV2.lean`

## 1. 上一版的病（`7e891a6` 已机器验证证否）
`stepV0` **永不接受**。根因两条，都是设计错：
1. `relay` 把「原语接受」接到**本相位**（`acc → q` 而 q 就是本相位）⇒ 停在原地
2. 每步都 `M.δ M.start a` ⇒ **丢弃原语内部子状态** ⇒ 子机永远走不完

正确做法：
```lean
-- 相位状态 = 相位标签 × 子机内部状态
inductive Phase | rew1 | readH | readS | writeH | writeS | acc | bad
def St := Phase × (子机状态，按相位选)
-- 转移：子机 accept ⇒ 相位前进 + 子机回到 start
--       子机 reject ⇒ bad
--       子机运行中 ⇒ 相位不变，子机状态更新
```

## 2. 任务（250–400 行）

### 2.1 先证「相位推进」这条通用引理（最值钱）
```lean
theorem phase_run (M …) (a b : Phase) … :
  -- 从 (a, M.start) 跑到子机 accept ⇒ 到达 (b, next.start)
```
有了它，九个相位串起来就是**反复套用**，不用逐段手写。

### 2.2 再装机器
`stepV2`：范围照旧（k=1、单项表、d=0），但这次相位会推进。

### 2.3 主定理
`stepV2_run`：给定初始带面 ⇒ 恰/至多 N 步后带面 = 「头值 a'、状态 q'」的编码，accept，格数不变。

### 2.4 若时间不够
**优先保证 2.1 的通用引理** —— 它比装好的 v2 更有价值。装不完就交引理 + 部分相位。

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改 `StepTMV0.lean` / `StepTMV0Run.lean`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.StepTMV2` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 18 行）
`phase_run` 成没成（首句必答）、`stepV2_run` 成没成、步数、commit、行数、EXIT、公理表、缺口。
