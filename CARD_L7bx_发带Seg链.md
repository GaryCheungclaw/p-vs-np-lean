# CARD L7bx · 把发带四段串成 `Seg` 链 + 末步状态置位

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/Read3EmitSeg.lean`

## 现状（`e51fb85`，255 行，四段全成）
- 段 1 `327bdbd` / 段 2 `0be930b` / 段 3 `cf4944a` / 段 4 `e51fb85`
- ✅ `seg4_flat_eq_emitFrame`：带面逐字 = `emitFrame`
- 口径：段 2 是「项尾 `sep` 保留、`hd` 插入其后」（按带面拼接，同 `L7bl`）
- ⬜ 缺口 1：`c4.state` 仍是读机出口态，离 `accept = accQf` 差最后一步状态置位
- ⬜ 缺口 2：四段是带面拼接，**未串成单机 `run`**（同 `L7bl` 口径）

## 任务（100–180 行）
1. **用 `LayeredSim.Seg` 把四段串成一条链**（这是契约的第一次真实使用，也验证契约好不好用）
   - `emitSeg : List (Seg …)`，`chain` 出来步数相加
2. 末步状态置位：一条 1 步的段，落到 `accept`/`accQf`
3. `read3EmitSeg_steps`：总步数公式（四段相加，写实不化简）
4. 若 `Seg` 在这里不好用（比如接缝类型对不上），**明说哪里不好用** —— 这比硬拼有价值

### 硬要求
- 优先做第 1 条
- 若 `Seg` 需要额外前提（`StepRespects` 之类）才能接，把前提列清

## 判据
单文件 `lake env lean` + `lake build PvsNP.Read3EmitSeg` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
Seg 链串成没成（首句）、Seg 好不好用、总步数、commit、行数、EXIT、公理表。
