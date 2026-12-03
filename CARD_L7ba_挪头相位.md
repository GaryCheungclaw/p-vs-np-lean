# CARD L7ba · `rew5` 后继相位换成挪头机（PhaseSys 变体）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/StepV2Shift.lean`

## 上一线的铁结论（`d900de1`，别复核，直接吃）
1. `seqTM` 在本层**无解**：`stepV2_run2` 48 步出口停在 `runSt Ph.rew5 RewindV3TM.start`（`inr`），而 `seqTM_run` 要求 `M₁.accept`（`Sum.inl accP`）交接 ⇒ 前提恒假。已证 `stepV2_run2_not_accept`。
2. 带面这侧**没坎**：出口带面 `start,hd,b v,sep,endCfg,b s',sep,endSt` 恰好等于 `encodeV3 1 ⟨[],v,[],s'⟩`。那枚 `sep` 是格终止符，不是多余的。
3. 出路：**新 PhaseSys**，把 `rew5` 的后继相位换成挪头机，并在该相位首步用 `rew5` 出口态直接起跑。

## 任务（200–300 行）
定义 `stepV2Shift`（新相位系统，**别改 `stepV2` 本体**）：
- `Ph` 加一个新相位（`phShift`）
- `rew5` 完成后的转移 ⇒ 进 `phShift`，状态 `ShiftRightV3TM.start`（或左向）
- `phShift` 内的转移直接照搬 `ShiftRightV3TM.δ`
- 目标定理：`stepV2Shift_run`：k=1，从 48 步出口态起跑，挪一格后落 `accept`

### 硬要求
- **先只做右向**。左向留给下一卡
- 出口带面按上一线证的 `encodeV3 1 ⟨[],v,[],s'⟩` 直接用，别再验
- 做不完就交「新相位定义 + 转移接上」+ 缺口

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2Shift` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`stepV2Shift_run` 成没成（首句）、挪头步数、commit、行数、EXIT、公理表。
