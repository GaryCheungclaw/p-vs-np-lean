# CARD A49 — Q18 与 Q24 两条线的语义桥（「数值同、机器不同」变成一条定理）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/TwoLinesBridge.lean`（**唯一可写文件**）

## 背景（P6 改稿时暴露的软点）
`paper_v1.md` §4 被审计抓过一条：**拿 Q18 的 14 圈给 Q24 capstone 背书**。P6 已把措辞改成「数值同、机器不同（Q18 走 `LapCloseable`/`w4_normal_laps`，Q24 走 `RealLap`/`realLap_14`）」。
但「数值同」目前只是**两个数字巧合**，不是定理。这张卡把它变成一条桥。

## 要做
1. 定义/引用两端（只读，不改）：
   - Q18 侧：`PvsNP/ParamBlockMachine.lean`（commit `1dd06fe` 附近的 `LapCloseable` / `w4_normal_laps`）
   - Q24 侧：`PvsNP/Q24VsQ18.lean`（commit `e814a82`，`RealLap` / `realLap_14`）
2. 核心定理（挑能证的写法，证不动就写清断点）：
   `two_lines_agree (w k : ℕ) (hw : w = 4) (hk : k = 13) :` 「两端在同一 `(w,k)` 上跑出的**块读数**相同且都 `= some (k+1)`」，以及**圈数**相同（具体数写进定理结论或 `#eval`）。
3. **不许模糊**：明确写出两端的**状态码可以不同**（给出各自具体码），只对齐「块读数 + 圈数 + 步数」这三件。写一句「所以论文只能说这三件一致，不能说两台机器相同」。
4. `#eval`：`w = 4, k = 5` 与 `w = 4, k = 13` 各打一次，三件逐项对照，必须全 `true`。
5. 步数差：给出两端的步数**具体差数**（Q18 的 `lapCostW` 与 Q24 的实测步数），差是多少必须落成数字（带 ≠）。

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- **只写 `PvsNP/TwoLinesBridge.lean`**；不改 `ParamBlockMachine.lean` / `Q24VsQ18.lean` / `CapstoneW5.lean` / `SavitchK14.lean`
- 不要 `ls` 仓库；只读卡片 + 那两三个文件的 `grep -n "^theorem\|^def\|^structure"` 签名
- 只 `git add PvsNP/TwoLinesBridge.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.TwoLinesBridge`
- 零 sorry / admit / 新 axiom（公理 ⊆ `[propext, Classical.choice, Quot.sound]`）
- 编译过立刻 commit，message：`A49 两线语义桥: 块读数+圈数+步数三件一致(Q18 vs Q24), 状态码可不同; 数字<带≠>; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤10 行）
三件各证成没成（块读数 / 圈数 / 步数）｜两端状态码各是多少（≠ 写出来）｜步数差具体数字｜`#eval` 全 true 没有｜证不动的部分断在哪一句话｜commit｜行数｜EXIT｜公理表
