# CARD L7eg · 补拒绝路径：`realTM3` 现在永远接受，`test` 是假的分支

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `34f1028`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchReject.lean`
- 🔴 改 `.lean` 用整文件 `write`
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 病根（`34f1028` 端到端打出来的）
- 🔴 **`realTM3_always_accepts`：任意输入都接受，全真无假**
- 原因：δ 里**没有到 `st2 .halt SG.z0` 的边**；`init` 扫完输入头必落在空白（输入编码无 `md`），`test` 见非 `md` 无条件转 `.halt .z1`
- 结论：`048a80b` 那条「`test` 真分支」是真分支，但**两支都通向接受**，等于没判

**这条是端到端测试唯一打出来的东西，比前面十条绿定理都值钱。**

## 任务（180–260 行）
1. **`test` 加真正的拒绝条件**：读头格内容 + 某个附加状态位，能分到 `.halt z1`（接受）与 `.halt z0`（拒绝）两支。给见证 `reject_branch_ne`
2. **`realTM4`**：状态数写字面（自己算，不许带 n），δ 内容无关
3. **`not_always_accepts`**：给出一个具体输入，跑完落 `z0`（**这条是本卡唯一验收**，且必须是 `realTM4` 本体，不是另造的玩具机）
4. **`accepts_true_case`**：另一个输入落 `z1`

### 硬要求
- **第 3 条必须用本体机器**（`34f1028` 正是因为换了一台 `andTM` 才交的，这次不许换）
- 两个实例都要给 `#eval` 输出
- 若本体机器的输入编码里存在「真假无法分辨」的根本问题，**指出问题在哪一层**（编码？相位？判据？）

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchReject` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
本体机器能判假了没（首句）、状态数、`#eval` 两个输出、根本问题在哪层（若有）、commit、行数、EXIT、公理表。
