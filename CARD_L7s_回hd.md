# CARD L7s · 回 `hd` 机 `seekHdV3TM`（相位间的胶水）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/SeekHdV3TM.lean`

## 1. 为什么需要
- `WriteHeadV3TM` 写完后读头停在头值格之后，而 `ShiftRightV3TM` / `ShiftLeftV3TM` 要求**读头在 `hd` 上**
- 所以流水线里需要一台「往左/往右找回 `hd`」的胶水机
- 最稳的形式：**往左扫到 `hd` 就停**（因为 `hd` 一定在头值格左边），本卡只做左向版

## 2. 任务（150–250 行）

```lean
def seekHdLeftTM : TM (Fin 4) (Option V3Sym)
```
- 状态：`0` 扫、`1` accept、`2` bad（可加 `3` 备用位，按需）
- 左扫，遇 `hd` ⇒ accept（读头停在 `hd`）；撞 `none` ⇒ reject；带子一字不改
- 头注写清「只往左找，调用者需保证当前在读头右侧」

### 2.1 定理
1. `seekHdLeft_run`：距离 d ⇒ 恰 `d+2` 步 accept（`d+2` 的来历写清）
2. `seekHdLeft_tape_eq`
3. `seekHdLeft_reject`（撞空白）
4. `seekHdLeft_wf`
5. `decide` 小测：d=2

### 2.2 禁止
不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.SeekHdV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 10 行）
步数、commit、行数、EXIT、公理表。
