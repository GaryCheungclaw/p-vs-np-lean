# CARD L13c · 接受语义端到端：run 级「接受 vs 拒绝」两例 + 全称版

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchAcceptRun.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchAcceptRun.lean`｜**20 分钟**
- 背景：L12z 让 `halt` 第一次可达（`realTM15s`，9 步停机，链 0→4→16→8→96→64→44→88→95→38）。
  但「停机」不等于「判对」：还要有 run 级的**接受 / 拒绝**两例，以及全称版判据。

## 只读这几个
- `PvsNP/SavitchAcceptEntry.lean`（`realTM15s` / `halt_reachable_15s` / `halt_stable_15s`）
- `PvsNP/SavitchAcceptFace.lean`（四格表：`eval2` 进位 = `andSG c (sgOf g)`）

## 任务（110–150 行）

1. **两例（验收 1、2）**：构造两个输入，跑 `realTM15s` 到 halt，一个进位 `z1`（接受）、一个 `z0`（拒绝）：
   ```lean
   theorem accept_case  : (run N 起1).state.val = 38 ∧ 进位 = z1   -- 具体数值按实测
   theorem reject_case  : (run N 起2).state.val = 38 ∧ 进位 = z0
   ```
   **数值全按 `#eval` 实测**（L12z 已实测落 38，不是 36）。
2. **全称版（验收 3）**：
   ```lean
   theorem halt_carry_iff (…) : 落 halt 时 进位 = z1 ↔ 头格 = symOf z1
   ```
   证不动就降级为 4 格 `decide` 表 + 注明。
3. **与 spec 接口（验收 4）**：注释里写清「本判据 = 规格层 `reachZ` 的哪一步」（如对应 k=0 的 `Adj` 判定）。
4. **数字**：`#eval`：两个 case 的停止步数与进位值；证 `(38:ℕ) ≠ 36`、`accept_case ≠ reject_case` 的实例化。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchAcceptEntry` + `PvsNP.SavitchAcceptFace`
- 不改任何已有文件；数值以实测为准（38 / 95 这类以源码跑出来为准）
- 编译一过立刻 commit

## 判据
两条命令 EXIT=0；接受/拒绝两例；全称版（或 4 格表）；`38 ≠ 36`

## 报告（≤ 9 行）
两例都成没成（首句）｜全称版还是降级｜实测停止步数与进位｜数字｜
commit｜行数｜EXIT｜公理表
