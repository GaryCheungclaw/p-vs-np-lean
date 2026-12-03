# CARD L7bo · 段 2：新 `pdelta` 加终结相位完成分支

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`StepV2Decide.lean` 只 import）｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/StepV2DecideDelta.lean`

## 段 1 现状（`f261538`，164 行，已绿）
- ✅ `accP_ne_badP` / `accept_ne_reject` / `haltAcc_ne_haltBad`
- ✅ `haltedD c := c.state = Sum.inl S.accP ∨ c.state = Sum.inl S.badP`，`haltedD_iff` 逐字等于 `TM.halted`
- ✅ `haltAccCfg_halted` / `haltBadCfg_halted` / `haltAccCfg_step`（停机后不动）
- ✅ `PhD = base Ph | phAcc | phBad`，`accP=.phAcc`、`badP=.phBad`，`blank_consistent` 全 rfl

## 段 2 的结构缺口（段 1 原文）
> `pdelta` 现只在子机 accept 时写 `Sum.inr ⟨next p, start⟩`，`Sum.inl` 唯一出口是 reject 支
> ⇒ 必须加「终结相位完成」分支：`if (S.M p).accept = r.1 ∧ p = accP then Sum.inl accP`（bad 同理），
> 且 `nextD` 在终结相位自环可作判据；段 2 改转移表时必须同步改 `phaseTM_step_run` 的 `dsimp [pdelta]` 依赖链。

## 任务（150–250 行）
在新文件里定义 `pdeltaD`（**别改 `StepTMV2.pdelta`**）：
1. 在 `pdelta` 定义上**加一条优先级最高的分支**：子机跑完且当前相位是 `phAcc` ⇒ 写 `Sum.inl accP`；`phBad` 同理
2. 证：`pdeltaD` 在前 57 步与 `pdelta` **逐字相同**（即新分支不影响正常跑）
3. 证：`phAcc` 完成后 `pdeltaD` 自环（真停）
4. 定理：`pdeltaD_reaches_halt`（子机层一步到位，不必 57 步）

### 硬要求
- **先证「前 57 步不变」这一条**（这是保证不破坏已有成果的关键），再做停机
- 若 `dsimp [pdelta]` 依赖链断了，**明说断在哪**，别硬凑

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2DecideDelta` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
「前 57 步不变」成没成（首句）、停机成没成、dsimp 依赖断没断、commit、行数、EXIT、公理表。
