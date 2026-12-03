# CARD L5y · 定宽覆盖机 `overwriteTM`（把大证明拆小）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 **每完成一小节必须先 `lake env lean` 通过再 commit**；不许「全部写完再验」（上一版就是死在收尾）
- 新文件 `PvsNP/OverwriteTM.lean`

## 1. 背景
上一版 `writeSt` 想做「找 markS + 验证宽度 + 覆盖 + 回滚」，一个文件 800 行，收尾崩了 5 个 error，已移到 `draft/`。
本卡**只做最小的一台**：不找 markS、不验证宽度、不回滚，只做「从当前位置起，把接下来 K 格覆盖成给定串」。

## 2. 任务（200–300 行）

```lean
def overwriteTM (target : List LSym) : TM … 
```
- 前提（作为定理假设）：起点右带前 `target.length` 格存在（不要求是 `st`，任意符号都行）
- 行为：逐格写 `target`，写完 accept；右带剩多少原样保留
- 若中途撞空白 ⇒ reject（此时允许已写的前缀留着，但要在文件头**明确声明**这是「部分写」语义）

### 2.1 定理（每条独立、独立 commit）
1. `overwrite_run`：起点 `⟨acc, L, x, target0 ++ rest⟩` → `target.length` 步后右带 = `target ++ rest`，left 不动
2. `overwrite_tape_len`：cells 完全不变（逐格覆盖，不增不减）
3. `overwrite_blank`：撞空白 reject 且已写前缀 = 已处理的那段（写清形式）
4. `overwrite_wf`：`SeqTM.WF`
5. 小测：`decide` 两条（正常覆盖 / 撞空白）

### 2.2 禁止
不引新 axiom；不用 `native_decide`；**不要**试图证明宽度验证或回滚

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.OverwriteTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每个定理证完立刻验 + commit
- 总时长控制在 15 分钟内；超时就停手，把能过的部分提交，报告写清卡在哪

## 5. 报告（≤ 20 行）
状态数、`overwrite_run` 前提形式、部分写语义怎么声明、commit 列表、行数、EXIT、公理表、卡点。
