# CARD L7i · V3 上的回首页机 `rewindV3TM`（小活）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/RewindV3TM.lean`

## 1. 背景
`RewindTM`（`02f779f`）是 V2 符号上的，V3 换了符号层，需重写（`L6o` 审计：只改符号映射即可）。
`TapeV3` 有 `.start` 记号，位置在带子最左。

## 2. 任务（150–250 行）

```lean
def rewindV3TM : TM (Fin 3) (Option V3Sym)
```
- 3 状态 `go/done/bad`：撞 `.start` ⇒ accept（读头停 `start`）；撞 `none` ⇒ reject；否则左移
- **带子一字不改**

### 2.1 定理
1. `rewindV3_run`：距离 d ⇒ 恰 `d+2` 步 accept（`d+2` 的来历写清：走 d+1 步踩上 start，再一步认出）
2. `rewindV3_tape_eq`
3. `rewindV3_steps_le`
4. `rewindV3_reject`：撞空白 1 步 reject、带子不变
5. `rewindV3_wf`
6. `decide` 小测：d=2

### 2.2 禁止
不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.RewindV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 10 行）
步数、commit、行数、EXIT、公理表。
