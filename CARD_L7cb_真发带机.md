# CARD L7cb · 真发带机（能右走、能写、按相位分段）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/EmitTM.lean`

## 上一线的硬结论（`6c19463`，必须吃透）
1. `phDone` 上 δ **恒左走**（`c0_delta`）⇒ 段 2（右走）在这台机器上**永不发生**，`seg2_not_run` 已证
2. 段 3 是 **0 步自由补带**，`c2 ≠ c3`，也不是 run
3. 所以 L7br 的四段**不是机器运行，是带面改写**
4. 契约 `Seg` 只认 `Cfg` 严格相等，**表达不了带面拼接**

⇒ **发带相位现在只存在于「带面口径」里，没有真机器。** 这是必须补的。

## 任务（250–350 行，分段）
做一台**真的**发带机 `emitTM`，能走能写：
- 相位：`eBack`（左走找首 sep）、`eBackWrite`（改 start）、`eFwd`（右走找项尾）、`eFwdWrite`（插 hd）、`eTail`（补尾）、`eHome`（走回 start）
- 每个相位 δ 明确，**必须能双向走**
- 出口状态 = `accept`

### 分段（每段一 commit）
1. **段 A**：相位定义 + δ 全表 + `wf`（先能编译，不证 run）
2. **段 B**：`eBack` + `eBackWrite` 两条 run（左走 + 改一格）
3. **段 C**：`eFwd` + `eFwdWrite`
4. 段 D/E 留给下一卡

### 硬要求
- **段 A 必须先交**，δ 全表写完就能验
- 写的时候注意：`write` 和 `move` 是两个动作，插格需要 `move` 到空白再 `write`（今天多次栽在「插入 vs 替换」）
- 做不完交 A+B

## 判据
单文件 `lake env lean` + `lake build PvsNP.EmitTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
段到第几（首句）、δ 表几个相位、双向走有没有、commit、行数、EXIT、公理表。
