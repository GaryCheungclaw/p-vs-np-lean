# CARD L7bi · 读机变体：发带相位直接吐「写机入口帧」

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`Read3Fixed.lean` 只 import）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限｜新文件 `PvsNP/Read3Emit.lean`

## 上一线的两个硬结论（`61087f6`，直接吃）
1. `seal_from_reader_lb`：任何机器从读机出口走到「左带为空」至少 `3(k+1)+|La|` 步 ⇒ **不存在常数步封口机**，封口 = 整带重扫，代价随带长线性
2. `entry_cfg_ext`：写机入口由（`scanS k` + 左空 + 头 `start` + 右带 = encode 尾）**唯一确定** ⇒ 封口机不必造

**建议（原文）**：改 `Read3Fixed` 发带相位目标为 `start/cells/hd/endCfg/endSt` 形态，这才是真封口。

## 任务（200–300 行）
在**新文件**里做一台读机变体 `read3EmitTM`：
- 读三字段的相位照 `Read3Fixed.read3FixedTM` 抄
- **只改最后发带那一步**：不写 `sep` 链，直接按 `start / cells / hd / endCfg / endSt` 吐
- 目标：出口带面 = `write_entry_flat` 逐字（可直接吃 `WriteRewindShift` 的入口三件套）

### 定理
1. `read3Emit_q`：段 1 出口（先保住一段，别一上来做全）
2. `read3Emit_full`：三段 + 发带，出口 = 写机入口帧
3. 步数按实算，别猜

### 硬要求
- 先看清楚「写机入口帧」到底长什么样（`ReadToWriteBridge.write_entry_flat` 有现成定义）
- 做不完交段 1 + 缺口
- **如果发现改发带相位会牵动前面的读位逻辑**（因为带面形态变了），明说影响面

## 判据
单文件 `lake env lean` + `lake build PvsNP.Read3Emit` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`read3Emit_full` 成没成（首句）、影响面、步数、commit、行数、EXIT、公理表。
