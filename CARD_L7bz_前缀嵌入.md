# CARD L7bz · 前缀嵌入：48 步（和 57 步）→ `stepV2DecideWire` 的 base 相位

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/StepV2DecideEmbed.lean`

## 现状（`aaeeacf`，209 行）
- ✅ 接线已成（接受侧）：`nextW` 把 `base rew5` 后继接 `phAcc`，`pdeltaW` 加终结相位
- ✅ `wire_step_exit` / `wire_step_phAcc` / `haltAccW_step` / `phase_run_wire`
- ✅ `stepV2Decide_full`：前缀 `n` 步 ⇒ `n+2` 步停机
- ⬜ **缺口（原文）**：48/57 步前缀从 `St (stepV2)` / `St (stepV2Shift)` 到本系统的 base 相位**逐步嵌入未做**

## 任务（150–250 行）
照 `StepV2Shift`（`f6bbe3c`）里做 `PhS` 嵌入的模式，做 `base` 相位的嵌入：
1. 定义状态映射：`St (stepV2)` 的各相位 ↦ `PhD` 的 `base` 半边
2. `base_sim`：**任意步**在 base 相位上逐字模拟（照 `pdeltaD_eq_of_ok` / `run_eq_of_ok` 的写法，那两条已经证过一遍，照抄结构）
3. `stepV2Decide_48`：48 步 ⇒ 出口构型（不再以前提收下）
4. 若 57 步那条要另一套嵌入，说明差异

### 硬要求
- **优先做 base 那条（48 步）**，57 留给孩子
- 用 `run_eq_of_ok` 的现成结构，省一半
- 若嵌入需要 `PhD` 的额外性质（比如 `blank_consistent`），列清

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2DecideEmbed` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`stepV2Decide_48` 成没成（首句）、嵌入是逐字还是等价、57 差异在哪、commit、行数、EXIT、公理表。
