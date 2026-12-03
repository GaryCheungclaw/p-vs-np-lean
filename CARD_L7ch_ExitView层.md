# CARD L7ch · 把 `ExitView` 做成正式层（三方向的统一出口）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 **15 分钟硬限（上一条跑了 19 分钟，超时）**：先交小件，别一次啃完
- 新文件 `PvsNP/ExitView.lean`

## 上一线的硬结论（`411e6b9`，261 行）
- ✅ 三条腿都包成 `Seg`：d=0 (48)、d=1 (57)、d=2 (57+14)
- 🔴 **出口不能统一成谓词**：三条腿状态类型 `St (…)` 互不相同，连 `a = b` 都写不出
- ✅ 能统一的最小层：**`tapeΓ` + 停机相位标签**（`ExitView`）
- ✅ 关键事实：d=0 与 d=2 **逐字同带**（`exit_tape_zero_eq_two`）；d=1 是「头挪一格」的像

## 任务（100–180 行，小而准）
1. 定义 `ExitView`：`{ tape : Γ 带面, haltLabel : 相位标签, headPos : 相对位置 }`
   （具体字段按三条腿的实际差异定，别硬塞）
2. `toView0` / `toView1` / `toView2`：三条腿的出口各映到 `ExitView`
3. `view0_eq_view2`：d=0 与 d=2 的 view **相等**（已有 `exit_tape_zero_eq_two`，包一层）
4. `view1_eq_view0_shifted`：d=1 的 view 是 d=0 的「挪一格」像
5. `stepDirView`：`stepDir` 跑完后落哪个 `ExitView`（三分支）

### 硬要求
- **先把 `ExitView` 的字段定对**，这一步错了后面全错
- 字段只要能区分三者差异，不多不少
- 做不完交第 1–3 条

## 判据
单文件 `lake env lean` + `lake build PvsNP.ExitView` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`ExitView` 字段（首句，贴定义）、三条腿都映进去了没、两条等式成没成、commit、行数、EXIT、公理表。
