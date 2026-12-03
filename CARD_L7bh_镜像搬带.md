# CARD L7bh · 镜像搬带桥（48 步出口 → 左向挪头入口）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限｜新文件 `PvsNP/TapeMirror.lean`

## 现状（`2b83748`）
- ✅ `StepV2ShiftL.stepV2ShiftL_run`：从 `phShift/go` 入口（`start·b v·sep·hd·E`）起跑 **14 步**，落 `⟨phShift, tm.start⟩`，`hd` 左移
- ❌ 缺口：48 步出口带面是 **`hd` 在前的镜像**，接左向入口需一张翻转/搬带桥
- 参考：`shiftHomeL_eq_rightResult` 给了左右复合的互逆口径

## 任务（150–250 行）
把左右两种入口形态对起来：
1. 读 `StepV2Compose.exit48_home`（右向看到的 48 步出口形态）
2. 读 `StepV2ShiftL` 的左向入口形态
3. 证一条桥：`exit48` ⇒ 左向入口形态
   - 若真差一次「读头在带上的相对位置」翻转，做一台小机或多步引理
   - 若发现可以直接改左向入口吃 `exit48` 形态（不改机器、只证新的入口等式），**优先这条路** —— 比造搬带机便宜
4. 定理：`mirror_bridge`（两侧带面逐字相等）+ 步数

## 判据
单文件 `lake env lean` + `lake build PvsNP.TapeMirror` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
桥通没通（首句）、是造机还是改入口、步数、commit、行数、EXIT、公理表。
