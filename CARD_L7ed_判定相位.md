# CARD L7ed · 补判定相位：让机器真的读公式、判切片（不是恒等相位）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `04ab1c4`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchDecidePhases.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`04ab1c4`，314 行）
- ✅ `savitch36 = ⟨k=36, m=5, M=realTM2, d=15⟩`，`d=15` 是最小值（`m=1` 处是 16 ⇒ `d≥15`，`exp14_fails`；`d=15` 够，`exp15_suffices`）
- ✅ `decider_ok`：停在 `st2 .halt .z1` ⇔ 接受（`z0` 拒绝）
- 🔴 **三条口径差，第二条是硬伤**：
  - ① 图规模 `n` vs 串长 `|x|`，库内无换算
  - ② **`realTM2` 只有 5 相 δ 有内容，`init/test/descend/halt` 是恒等相位，不读公式不判切片**
  - ③ 单带步数界只给 `≤ |x|+1+configCount`，推不出 `≤ S`

## 任务（200–290 行）本卡只攻 ②
1. **`init` 真 δ**：从输入带面读入（把公式编码成带面），落到 `test` 的入口构型。给 `init_run`（步数闭式 + 出口构型逐字）
2. **`test` 真 δ**：判「当前区间长度是否 ≤ 1」，是则转 `halt`，否则转 `descend`。这是二分的地基
3. **`descend` 真 δ**：把区间对半分，读两个中点（这需要读写头来回，给步数闭式）
4. `halt` 若额度不够，做完 1–3 就交

### 硬要求
- **第 2 条是验收**：`test` 必须真的根据带上内容分支（两条路给出不同相位），**恒等相位不算**
- δ 内容无关，状态数字面写死且不随 n 变
- 步数全部闭式

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchDecidePhases` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`test` 真分支成了没（首句）、`init`/`descend` 成没、新状态数、步数闭式、commit、行数、EXIT、公理表。
