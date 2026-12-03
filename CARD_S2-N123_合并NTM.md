# CARD S2-N123 · 合并两套 NTM 定义（消除双胞胎模型）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`7972e25`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 问题（这是真隐患）

现在库里**有两套 NTM**：

| 来源 | 位置 | 状态 |
|---|---|---|
| N116 正式版 | `PvsNP/NondetTM.lean`：`NTM`（带 `blank`/`inp`/`start`/`accept`/`stepN`）、`NStep`、`NRun`、`NAccepts`、`cfgAdj`、`AcceptVertex` | 已落盘，`da0ed8e` |
| N117 临时版 | `PvsNP/CfgCode.lean` §7：local `NTM`（只有 `δ`）、`nmove`、`cfgAdj` | 写的时候 N116 还没落盘 |

两套并存 = 以后谁引哪套都说不清，是典型的埋雷。

## 2. 任务

### ① 先把事实核清楚（不许猜）
- `git grep -n "structure NTM" PvsNP/` → 现在应该两处
- 逐条对比两个 `cfgAdj` 的**定义是否等价**（同一个 `δ` 下，后继集合是否逐字相同）
- 若**不等价**（比如 N116 的 `NStep` 有「接受态吸收」的特殊处理），把差异逐条列出来

### ② 合并：删掉 `CfgCode.lean` 的 local 版，改用 `NondetTM`
- `CfgCode.lean` 里 `import PvsNP.NondetTM`
- 删掉 local `structure NTM`、`nmove`、local `cfgAdj`
- 把 §7 的 `cfgAdj_bound` 改写成对 `NondetTM.cfgAdj` 陈述（定理形状允许变，但**结论强度不许降**）
- 若 N116 的 `cfgAdj` 需要额外参数（`enc`/`dec`），按实际签名适配

### ③ 若合并不了（比如两者语义真不同）
**不许硬合并**。照实报告：
- 差异在哪（逐条）
- 建议保留哪套、另一套怎么标成「本地临时，勿引用」
- 在 `SECOND_STEP_STATUS.md` 追加一条缺陷记录

### ④ 全部重编译
`lake env lean PvsNP/CfgCode.lean` 必须 0。
若 `CfgCode` 的下游（`grep -rn "CfgCode" PvsNP/`）受影响，一并修（只改 import 与引用，不改别人的定理陈述）。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 允许改：`PvsNP/CfgCode.lean`、`SECOND_STEP_STATUS.md`
- **不许动**：`NondetTM.lean`、`DblLoop.lean`（N122 在写）、`AlgQueryLower.lean`（N120 在写）、`SavitchBudget.lean`、`SavitchCore.lean`
- 单独一次 commit
- 若删掉了 local 定义导致某些定理要重证，照实说明重证了哪几条

## 4. 汇报格式

1. commit + 改动
2. ① 两套 `cfgAdj` 是否等价（逐条差异，若有）
3. ② 合并后 `cfgAdj_bound` 的新签名；结论强度有没有降
4. ③ 如果没合并成，为什么
5. lean 退出码 + 下游影响
