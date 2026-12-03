# CARD L7dp · 非空性烟雾测试：k = 2 真的能跑（防泛化后定义域空）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `fd7cbba`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/K2Smoke.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 为什么做这个
今天把 k=1 泛化到任意 k，回归验证在 k=1 上逐字对上（`fd7cbba`）。
**但泛化最阴的失败是：定理在 k≥2 上前提永不可满足，于是整个结论空转。**
`hv : v < 2^k`、`hs : s' < 2^k` 这些前提，在 k=2 时到底能不能满足？**必须用具体实例打一枪。**

## 任务（100–180 行）
1. **`k2_witness`**：给一组具体 `v, s'`（都 `< 4`）满足 `fully_closed` 的前提
2. **`k2_runs_60`**：`stepV2_run_general_fully_closed 2 (by decide) v s' hv hs` 实例化到具体值，**总步数 60**（`12*2+36`）
3. **`#eval` 或 `decide` 验一条**：k=2 的出口构型某个可判定的字段（例如落点相位是 `Ph.rew5`）
4. 若 k=2 上发现某前提不可满足（例如 `s' < 4` 与带面只有 2 格冲突），**这就是重大发现，照实写并定位**

### 硬要求
- **第 2 条是唯一验收**：具体数值跑通，不是「存在性」
- 不许用 `by omega` 糊掉前提，前提要**真的给值并核**
- `#eval` 输出要抄进报告（那是证据）

## 判据
单文件 `lake env lean` + `lake build PvsNP.K2Smoke` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
k=2 跑通没（首句 + #eval 输出）、前提能不能满足、commit、行数、EXIT、公理表。
