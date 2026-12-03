# CARD L7br · 读机发带整段（纯线性机械活，拆四小段）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限，**每小段一 commit**
- 新文件 `PvsNP/Read3EmitRun.lean`

## 现状（`3bb1133`，264 行）
- ✅ `read3Emit_q`（段 1，`3k+4` 步，与 `read3Fixed_qa` 逐字同）
- ✅ `emitFrame_flat` = `write_entry_flat` 逐字
- ✅ `emit_gap`：逐字差已列出 —— 首 `sep`→`start`；`cellm na'` 尾 `sep`→`hd`；尾部补 `endCfg·cell s·endSt`；走回左端
- ✅ 影响面已证：读位逻辑不受牵动
- ⬜ **缺**：发带整段 run，约 `2·带长+k+O(1)` 步

## 任务（200–300 行）
按 `emit_gap` 列的四件事**逐个证**，每件一 commit：
1. **左走**到首 `sep`，改写成 `start`
2. **右走到项尾**，把尾 `sep` 改成 `hd`
3. **补尾** `endCfg · cell k s · endSt`
4. **走回** `start`

### 硬要求
- **每小段单独成一节**，别串起来一起证
- 可复用：`CfgNormalize.walkLeft_spec` / `walkRight_spec`（若能用，省一半）
- 每段证完跑一次单文件验证再进下一段
- 交不完就交前两段 + 缺口，**写明第三、四段的入口形态**

## 判据
单文件 `lake env lean` + `lake build PvsNP.Read3EmitRun` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
做到第几小段（首句）、每段步数、commit、行数、EXIT、公理表、缺口。
