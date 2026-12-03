# CARD L15aj — `Q24` 每圈多出来的 22 步，逐步归属

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/Q24Extra22.lean`（唯一可写文件）

## 背景（L15ai 查实的结论）
`PvsNP/Q24VsQ18.lean`（commit `e814a82`，237 行）报出：

- `Q18 = Fin 160`，`Q24 = 421`（`Q21(229) + 160 + 16 + 16`），`421 ≠ 160`
- `lift_commutes`：底座段逐字还原 `δ18b`，唯一缝是圈口 127
- `collapse_not_injective`：16 个清零态全塌到 127；`reset_reachable`：第 200 步真走进清零相（状态码 3000，`3000 ∉ [0,160)`）
- 每圈**多正好 22 步**（`22 = (22 + lapCostW) − lapCostW`）

## 要做（把 22 拆开，不许只报总数）
1. `extra22_decomp`：把 22 拆成至少两段并逐段命名（写回相 / 清零相 / 圈口那一步），给出每段步数，且**步数相加严格 = 22**
2. `loop_with_writeback`：`Q24` 跑一圈的完整步数公式（显式写出 `lapCostW w k + 22` 或等价形式），并证
3. `no_extra_in_q18`：`Q18` 上没有对应相（用状态集合判定：`Q18` 的状态码范围不含清零相，给出具体不等式）
4. `reachable_not_dead`：清零相真跑可达（引用 `reset_reachable` 或自己跑 `#eval` 到那一步），不许只说「定义里有」
5. `paper_claim_exact`：一条定理把论文要说的话钉成可机检形式——「同一张主表、同一条公式 `2^w−2`、不同机器；差 22 步，差值来源是写回相 + 清零相」
6. `#eval`：`w = 4, 5` 各跑一圈，打印「Q24 步数 / Q18 步数 / 差」，两者差必须都是 22

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/Q24Extra22.lean`；不改 `Q24VsQ18` / `SavitchK14` / `CapstoneW5` / 机器定义
- 不要 `ls` 仓库；只读卡片 + `Q24VsQ18.lean` 与机器 `step` 定义
- 只 `git add PvsNP/Q24Extra22.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.Q24Extra22`
- 零 sorry / admit / 新 axiom
- 若 22 拆不成整数段（例如某段依赖 k），**必须报出它随什么变**，不许硬凑成常数
- 编译过立刻 commit，message：`L15aj Q24多22步拆解: <分段>+Q18无对应相+可达性; 数字22≠0; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
22 怎么拆的（各段步数）｜两档 w 实测差值是不是都 22｜Q18 无对应相怎么证的｜是不是真跑可达｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
