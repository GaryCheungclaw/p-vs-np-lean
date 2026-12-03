# CARD L7h · 补 V3 写读往返（小活，接两台现成机器）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/StateRoundTripV3.lean`

## 1. 缺口
- `WriteStateV3TM`（`79f3530`）：写状态，但开工时 `ReadStateV3TM` 还不存在，**align 跳过了**
- `ReadStateV3TM`（`ae19be4`）：读状态，已落盘

⇒ 现在补一条：**写 s 之后再读，读回 s**。

## 2. 任务（80–160 行，只接不重证）

```lean
theorem writeStateV3_align_read
  (k s : ℕ) (hs : s < 2^k) (pre : List V3Sym) :
  -- 带子：pre ++ [endCfg] ++ cell k s' ++ [endSt] ++ tail
  -- 先跑 writeStateV3TM k s，再跑 readStateV3TM k
  -- 结论：读机 accept 且状态值 = s
```
（前提形状按两台机真实的 `run` 定理抄，别自造）

要点：
1. 先引 `writeStateV3_run` 得到写后带面 = `… endCfg · cell k s · endSt …`
2. 再引 `readStateV3_run` 实例化到该带面
3. 步数相加（写 `a + b`，别急着化简成闭式）
4. 若两台的带面表述差一个 `map`/包装层，写一条 bridging lemma 补齐，不要硬套

### 2.1 禁止
不引新 axiom；不用 `native_decide`；不改 `WriteStateV3TM.lean` / `ReadStateV3TM.lean`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.StateRoundTripV3` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 10 行）
往返通没通、需不需要 bridging lemma、commit、行数、EXIT、公理表。
