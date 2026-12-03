# CARD L11q · 第二处 run 级：清栈 4 步合成（`popRd → bkJoin`）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchClearStackRun.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchClearStackRun.lean`｜**20 分钟**
- 背景：L11m 已证清栈段 4 条单步（popRd→popMv→back→bkShift→bkJoin）逐条对齐；
  本卡把它们**串成一条 run 定理**（单步对齐 ≠ 跑得起来，这是第一次跑）。

## 只读这几个
- `PvsNP/SavitchClearStackAlign.lean`（四条单步定理名 + 数字）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15`）
- `PvsNP/SavitchBaseAlign.lean`（写法模板）

## 任务（100–150 行）

1. **4 步合成（验收 1）**：
   ```lean
   theorem clear_stack_run (c : SG) (stk : List SG) (scr : List SG) :
       realTM15.run 4 (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩) =
         ⟨st13 (.p11 (.p13 .bkJoin)) (…按源码…) , … , … , …⟩
   ```
   具体落点以 L11m 的四条单步为准（popMv 改动进位、back 写回、bkShift 右移）。
   若 `enc13` 形状让 4 步落点不便书写，就写成非 enc 的显式构型（照 L11m 单步链），报告说明。
2. **`#eval` 具体实例（验收 2）**：`n=4`、`stack=[z1,z0]`、`scratch=[z1]`，
   打 4 步后的状态字与左右带（应为 bkJoin 相，104 + carry）；
   与 `run 0` 对比给 `≠`（如 `104 ≠ 20`）。
3. **回头验 L11d 缺口**：同一测试用 `realTM15`（未修布局）跑 4 步，结果应与 `realTM15p` 的入口段一致——
   说明 **清栈段不受布局修正影响**（布局修正只在 postPush 一臂）。
   给定理或 `#eval` 对比，结论 `≠` 或 `=`（按实测）。
4. **数字**：`popRd=20+c / popMv=24+c' / back=28+c' / bkShift=100+c' / bkJoin=104+c'`；
   证 `20 ≠ 104`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchClearStackAlign` + `PvsNP.SavitchDriverBackFix`
- 不改任何已有文件；合成跑不通就降级为具体实例 + 诚实标注

## 判据
两条命令 EXIT=0；`clear_stack_run` 真证（或具体实例 + 降级标注）；`20 ≠ 104`

## 报告（≤ 8 行）
4 步合成成没成（首句）｜落点构型｜是否降级｜数字｜
commit｜行数｜EXIT｜公理表｜发现
