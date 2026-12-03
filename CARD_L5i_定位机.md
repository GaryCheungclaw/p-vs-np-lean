# CARD L5i · 第一台真机器：扫到 `markH`（定位机）

## 0. 交接卡

- 目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`dd0913e`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`；缺 olean 用单模块 `lake build PvsNP.xxx`
- 🔴 不许跑全库；🔴 不许通读仓库；🔴 不改已存在文件（`TapeLayout.lean` 已被别的线占用，别碰）；🔴 只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件：`PvsNP/FindHeadTM.lean`

## 1. 依赖（都已机检）

- `PvsNP/TapeL5g.lean`：`LSym`（`data n | markL | markH | markR | markS | st n`）、`encode` 顺序 `markL · 左带 · markH · data head · markR · 右带 · markS · st 状态`
- `PvsNP/TuringMachine.lean`：真 `TM{start accept reject blank inp δ}`、`Cfg` 拉链、`run`
- 试 `import PvsNP.TapeL5g`，import 名字以文件里 `namespace`/模块名为准（先 grep 头部）

## 2. 任务（300–450 行）

造一台**真 TM** `findH`：
- 字母表 `Γ = Option LSym`（`none` = 空白）或等价
- 从**当前读头位置**开始向右扫，遇到 `markH` 停下进入 accept；遇到其它符号继续；遇到 `none`/`markS` 进入 reject（说明布局坏了）
- **带子内容一字不改**（只移动读头）

### 2.1 定理
```lean
theorem findH_run (l : List LSym) (r : List LSym) (d : ℕ)
    -- 读头左边 l（近→远），右边 d 个非 markH 符号后是 markH ++ r
    : (findH.run (d+1) cfg).state = findH.accept
```
- `findH_cells_le`：空间 ≤ 起点 cells + 1
- `findH_tape_preserved`：运行后 `left`/`right` 的符号序列与原来相同（读头移动而已）
- `findH_reject`：右端先撞 `markS`/空白 → reject，且带子不变

### 2.2 组合（若时间够）
用 `PvsNP/SeqTM.lean` 的 `seqTM` 把「从 markL 出发」包一层：`startAtL := seqTM (moveToStart) findH`（可只给 `example` 级接线，不硬证完整界）

### 2.3 不做
- 🔴 不写回、不移动标记（那是下一张卡）
- 🔴 不引新 axiom；不用 `native_decide`（小测用 `decide`）

## 3. 判据
- 单文件 `lake env lean` + `lake build PvsNP.FindHeadTM` 均 EXIT=0，零 error / 零 warning
- 零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每 10 分钟 commit（只 add 自己的文件）

## 5. 报告（≤ 25 行）
`Γ`/`Q` 取值、状态数、`findH_run` 的确切前提形式、步数、空间界、commit、行数、EXIT、公理表。
