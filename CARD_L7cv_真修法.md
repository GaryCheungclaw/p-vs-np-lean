# CARD L7cv · 真修法：`step2With` 用 `stepDirDecide_run_*` 的**出口**回写视图

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/TStepReal.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 已确诊（`109deea`，152 行）
> `step2` 幂等：`step2_idem`、`TStepLoop_stabilizes` ⇒ `c079543` 那两条是**死循环**，不含机器进度
> 病根：`buildEntry p` 被丢弃，产出只是把 `recover w` 重新装箱 ⇒ `stepDirDecide` **从未运行**
> 修法：出口参数要**回写**；`step2With_shift_ne` / `TStepLoopWith_shift` 已示范「`v` 每轮 +1，n 轮后 `v+n`」

## 任务（200–300 行）
1. `step2Real : ExitViewFull → ExitViewFull`
   - 按 `dir` 调 `stepDirDecide`，**取出口的真实带面与状态**
   - 从出口构型里抽出下一步的 `(v, s')`，**写回** `entryShape`
   - `view` 用出口的真实带面（不是入口的）
2. `step2Real_ne`：**证它非恒等**（至少一条 `≠`，用小值 `decide`）
3. `TStepReal n`：迭代，证 `n` 轮后参数真的变（照 `TStepLoopWith_shift` 的写法）
4. 若出口参数抽不出来（三条腿出口形态不同），**明说哪条腿抽不出、缺什么**

### 硬要求
- **第 2 条是本卡存在的理由**：不证非恒等就等于没修
- 出口带面必须**逐字**取，不许用「原样」
- 三条腿形态不同是已知的（`411e6b9`），可以分别处理，别硬统一

## 判据
单文件 `lake env lean` + `lake build PvsNP.TStepReal` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
非恒等证了没（首句）、出口参数怎么抽、三条腿哪条抽不出、commit、行数、EXIT、公理表。
