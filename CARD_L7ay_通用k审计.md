# CARD L7ay · 通用 k 审计（只出表，不证）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库（只按名单 grep）｜不改任何 `.lean`｜只 `git add` 自己的 md
- 🔴 15 分钟硬限
- 产物：`AUDIT_K_GENERAL.md`（**不是代码**）

## 为什么先做这个
块 C（通用 k）是明天整天的主活。**盲目开干会烂尾** —— 得像今天这样先审计。
今晚只出表，不动刀。

## 任务
对本目录下今天新增的 `.lean` 逐个查**主定理签名**，判断是通用 k 还是 k=1 实例。

### 查法（别通读，只 grep 签名）
```bash
grep -n "^theorem\|^def .*TM " PvsNP/<file>.lean | head -40
```
看签名里有没有 `(k : ℕ)` 且结论里 k 是自由的。

### 输出表（三列 + 一列备注）
| 定理 | 是否 k 通用 | 若是实例化，k=? | 推广难点 |
|---|---|---|---|

### 重点名单（今天的主产出）
`StepFinal2` `StepFinal` `Read3Fixed` `Read3Run` `WriteRewindShift` `WriteRewindShiftL` `WriteStateTriple` `WriteStateTripleL` `WriteEntryFull` `ScanTableV3` `ScanMatchV3` `MatchScanOpen` `ScanLoop` `ScanLoopLegs` `ReadFieldFull` `ReadBlkOut` `SpaceLedgerV3`

### 额外一节：推广难度分级
- **易**：签名已通用，只是没写 `k` 显式
- **中**：机器定义通用，定理按 `Fin (2^k+3)` 推但结论钉了 `1`
- **难**：证明中间把 `k=1` 当事实用了（`decide` 或 `norm_num` 藏了实例）

## 完成标准
- 表里 **≥ 20 条定理**
- 单独一节：**明天的推荐开工顺序**（先易后难，哪三条是拦路虎）

## 报告（≤ 10 行）
表多少条、几易几中几难、拦路虎是哪几条、commit（只 add md）。
