# CARD L6b · 有限控制版覆盖机 `owFin`（Q 必须是有限类型）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`OverwriteTM.lean` 保留）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit
- 新文件 `PvsNP/OverwriteFin.lean`

## 1. 背景：上一版有个致命缺陷
`OverwriteTM.lean`（`9ea021f`）用 `Q = Option (List LSym)`，**状态里背着整个剩余串** ⇒ 控制不是有限的。
形式上是 TM，但在 `[Fintype Q]` 的复杂度/空间论证里用不了，等于白证。
本卡重做：**状态用 `Fin (w.length + 2)` 索引**，控制严格有限。

## 2. 任务（250–350 行）

```lean
def owFin (w : List LSym) : TM (Fin (w.length + 2)) LSym
```
- 状态 `0` = 起点，`i+1` = 已写 i 个、下一个要写 `w[i]`，`w.length + 1` = accept
- 起点 `start := 0`，`accept := ⟨w.length + 1, …⟩`，`reject := ⟨w.length + 1, …⟩`（或另设，写清）
- δ：读当前格 → 写 `w[i]` → 右移 → 进 `i+1`；`i = w.length` 时进 accept
- 空白定义要显式：`blank := data 0`（与上一版一致）

### 2.1 定理
1. `owFin_fintype : Fintype (Fin (w.length+2))`（一般实例，一行，但**要写出来**当检查点）
2. `owFin_run`：`pre.length + 1 = w.length`、`pre` 逐格非空白 ⇒ 恰好 `w.length` 步后写完全部并进 accept
3. `owFin_content`：覆盖区逐格 = `w`，其余原样
4. `owFin_blank`：中途撞空白 ⇒ reject，已写前缀保留（部分写语义，照上一版措辞）
5. `owFin_wf`：`SeqTM.WF`
6. `decide` 小测两条

### 2.2 禁止
不引新 axiom；不用 `native_decide`；**状态里不许出现 `List`**

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.OverwriteFin` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
**额外判据**：`#check @owFin` 的状态类型必须是 `Fin _`（在报告里贴一行）

## 4. 报告（≤ 20 行）
状态类型、`owFin_run` 前提、与旧版的差异、commit 列表、行数、EXIT、公理表。
