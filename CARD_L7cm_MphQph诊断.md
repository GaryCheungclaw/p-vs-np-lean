# CARD L7cm · 通用 k 最后的硬骨头之一：`Mph`/`Qph` 钉 `1` 能不能松

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/StepTMV2General.lean`

## 依据（`AUDIT_K_GENERAL.md`「难」档 3 组之首）
> `StepTMV2.Mph/Qph` 全钉 `... 1`

## 任务（**先诊断，后动手**）
1. **只读不改**：看 `StepTMV2.lean` 里 `Mph` / `Qph` 的定义，回答：
   - `1` 出现在哪几处？（δ 的关键值？状态个数？带面宽度？）
   - 换成 `k` 之后，**哪些下游定理会崩**？（列出具体名字，别泛泛说「很多」）
2. 判断三档之一：
   - **A 可松**：改成 `k` 只是机械替换 → 在新文件里给通用版定义 + 至少一条转移引理
   - **B 半可松**：定义能改，但下游 N 条要重证 → 只给通用定义 + 一条引理，其余列缺口
   - **C 不可松**：`1` 是语义必需（比如这台机本来就只模拟 k=1 的块）→ **说明为什么**，并指出替代路线
3. 结论写进文件头（**中文，5 行内**）

### 硬要求
- **本卡允许只出诊断，不出证明**，但要落成 `.lean` 文件（定义 + 文件头整数）
- 别改 `StepTMV2.lean`
- 判断必须给证据（行号或定理名）

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepTMV2General` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom

## 报告（≤ 12 行）
A/B/C 哪档（首句 + 一句理由）、`1` 出现在哪几处、下游会崩哪几条、commit、行数、EXIT。
