# CARD L7j · V3 表区定位机 `seekTableTM`（扫过 endSt，落在第一项首格）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/SeekTableV3TM.lean`

## 1. 背景
带子上配置区和表区的相对位置，需要一台机器从已知点走到表区。
本卡做最简的一步：**从当前位置右扫，越过 `endSt`，停在表区第一格**（即表首 `sep`，或表区起点）。

## 2. 任务（150–250 行）

```lean
def seekTableTM : TM (Fin 4) (Option V3Sym)
```
- 状态：`0` 扫描中、`1` 已过 `endSt`（准备停）、`2` accept、`3` bad
- 在 `0` 上右移，遇 `endSt` 转 `1`（**跨过它**），在 `1` 上停 accept
- 撞 `none` ⇒ reject；带子一字不改

### 2.1 定理
1. `seekTable_run`：距离 d 到 `endSt` ⇒ 恰 `d+2` 步 accept，读头停在 `endSt` 右邻
2. `seekTable_tape_eq`
3. `seekTable_reject`（撞空白）
4. `seekTable_wf`
5. `decide` 小测：d=1

### 2.2 若表区位置与你 grep 到的实际布局不一致
先报告实际布局（`endSt` 之后紧跟什么），再按实际改，不许照卡硬套。

## 3. 禁止
不引新 axiom；不用 `native_decide`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.SeekTableV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 10 行）
`endSt` 之后实际是什么（必答）、步数、commit、行数、EXIT、公理表。
