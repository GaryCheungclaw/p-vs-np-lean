# CARD L7dv · 适配机：把 3 块数据搬到 `endSt` 之后，接上解释器入口

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `6c6c7f9`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜15 分钟硬限｜新文件 `PvsNP/EmitAdapter.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`6c6c7f9`，329 行）
- 🔴 **接口对不上**：编码机出口 `start·na·nq'·na'·hd·nd·endCfg·s·endSt` 比解释器入口 `start·hd·v·endCfg·s'·endSt` **头前多 3 块**，差 `3(k+1)`，`emitFrame_ne_interpEntry` 已证永不相等
- ✅ **空前缀帧对得上**：`emitFrame k [] h [] s []` 的 left/head/right **逐字等于**解释器入口（`emitFrame_tape_eq_interpEntry`，rfl 级）
- ✅ `universal_run_entry`：从编码帧起步**一条 `TM.run (12k+36)`** 落 `rew5`，无 Chain
- 🔴 缺口：三格左带版本拼不上；`hsafeR` 里「`∀ j < m` 整链无 reject」的打包引理缺失

## 任务（180–260 行）
1. **`queueMove`**：一台机器，把 `start` 头后那 3 块（`na · nq' · na'`，共 `3(k+1)` 符号）搬到 `endSt` 之后，**其余顺序不变**
2. **`queueMove_run`**：步数闭式 + 出口带面**逐字等于** `start·hd·nd·endCfg·s·endSt·na·nq'·na'`（这就是解释器入口加尾部）
3. **`adapter_then_interp`**：搬完就落在解释器入口形态（用 `emitFrame_tape_eq_interpEntry` 那一侧），并说明还差什么才能真正跑
4. 若搬不动（例如 `hd` 位置要求冲突），**写清冲突在哪一格**

### 硬要求
- **第 2 条是验收**：带面逐字，不许「等价」
- 步数必须闭式
- 做不完交第 1、2 条

## 判据
单文件 `lake env lean` + `lake build PvsNP.EmitAdapter` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
搬动成了没（首句）、步数闭式、带面差几格、commit、行数、EXIT、公理表。
