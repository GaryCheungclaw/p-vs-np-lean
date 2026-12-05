# 对恶意审稿意见的逐条回应

回应对象：`paper/ADVERSARIAL_REVIEW.md`（commit `89bd018`）
回应时仓库 HEAD：`9137154`
口径：只回应事实与证据链，不争论措辞。每条给「判定 / 已做 / 还缺」。

---

## 1. 贡献是否成立（教科书形式化；24 是 ILP 输出；47 是窄类 1 单位）

**判定：承认（作为研究论文的贡献主张）。**

审稿人三条都成立：§3 的项数界是 Xu (2021) Prop 2.4 的弱半边；§4 的 n=4,5,6 是鸽笼+二阶矩；唯一新常数 24 是 64 变量整数规划秒级可得的解；唯一 bespoke 的 47 是窄类上的上界且真值未知。论文自己已在 §3.4、§4.4、§5 写明「weaker than Xu」「not an improvement of 48」，所以这不是隐瞒，是定位问题：形式化本身不足以撑一篇研究论文。

**已采取的动作：**
- 无新增数学。`paper/manuscript.md` §3.4、§4.4、§5 原有的自我限定保留。
- 本文件把「贡献=形式化」这一定位问题明确记为未解决，不再用「contribution is the formalization」当挡箭牌。

**还缺什么：**
- 换定位（formalization/artifact track）：由主线改标题、摘要与引言，约 0.5–1 天。
- 或补一个真定理。最现实的是把 `cap3(8)` 算准（见第 4 条），或给出一般 `n` 的 definable→packing 严格包含；由主线排期，前者 1–3 天且不保证出结果，后者是开放问题、无工期。
- 审稿人要求的「被外部项目 import 的 API」：本仓库没有第二使用者，短期做不到。

---

## 2. 空真/过度声明台账不可机器验证；无依赖闭包；§6 句子自相矛盾

**判定：部分承认。** 台账的诚实性审稿人自己也认可；「没有偷偷依赖」确实此前只有断言。

**已采取的动作：**
- 新增常量级依赖闭包探针：`PvsNP/DepProbe.lean`（commit `a68f889`，修 `getUsedConstants` 返回类型于 `9137154`）+ 运行脚本 `tools/dep_probe.sh`。它对 6 条关键定理做正向传递闭包，输出闭包常量数、遇到的公理、以及与禁写清单（空真/恒真/过度声明/条件式条目）的交集。
- 修掉 §6 自相矛盾句（本回应同 commit）：原文「only the two admissible statuses are cited … two vacuous, one tautological, eight overclaims」改为「Sections 3/4 只引用两个可采信状态；其余台账条目（2 空真、1 恒真、8 过度声明）列在此处正是为了标明它们都不是本文结果」。

**还缺什么：**
- 探针**尚未运行**：本机禁 `lake`/`lean`，需在 CI 或远程 Lean 环境跑 `tools/dep_probe.sh`，把 6 条定理的闭包输出贴进 `paper/axiom_audit.md`（待生成）。由主线在 CI 侧做，约 0.5 天。
- 全量 `#print axioms` 表（约 25 条 headline，而非现有 19 条）与有向依赖图：同样落在 `paper/axiom_audit.md`，约 1 天。
- 证明项 grep（`fss_step|iterated_kill|restricted_vars_le|badWeight_le_`）：等 `axiom_audit.md` 生成时一并做。

---

## 3. n=7 的 24：覆盖性靠 docstring、归约没写进论文、不如 ILP

**判定：部分承认。** 审稿人逐行核过 `run_case` 并独立复算，枚举本身无洞——这点接受。成立的是证据链问题：四条必要不等式与切片引理只有 docstring 人工证明；§4.3 没写 `packing3_image_projN` + `card_le_of_packing_bound` 的实例化；也没解释为何不用 `scripts/packing_milp.py`。

**已采取的动作：**
- 无（本条不在本轮改动范围）。

**还缺什么：**
- 把四条不等式与切片引理写成 Lean 引理文件（或至少独立可执行的证明脚本）：由主线排期，约 1–2 天。
- §4.3 补一句归约链：`packing3_image_projN`（`PackingBridge.lean:239`，奇点集上 `projN` 单射）+ `card_le_of_packing_bound`（`:313`）⇒ `cap3(7) ≤ L_3(Q_6)`；0.5 天，纯文字。
- 补 HiGHS/LP 对偶旁证并说明「浮点 vs 精确穷举」的分工：0.5 天。
- 删 `Width3Capacity7Witness.lean` 头注「n=7 精确值仍未知」的旧话：5 分钟，需 Lean 侧提交。

---

## 4. n=8：47 对 48 值不值得单独一节

**判定：承认（作为一节结果）。** 47 是「窄类第一次严格小于宽类最优」的一个比特；区间 [36,47] 宽 11；「208 个非成员全失败」是 `cap8_le_47` 的推论，不是独立证据。审稿人建议压成 remark 或算准 `cap3(8)`，接受。

**已采取的动作：**
- 无。

**还缺什么：**
- `cap3(8)` 精确值（或至少 >36 的下界见证）：需新计算，HiGHS/CP-SAT 直接编码 128 点 + definability 约束；由主线做，1–3 天，不保证收敛。出结果前，本节只能降级为 §4.2 末尾 remark（0.5 天文字），并删掉「208 全失败」的独立证据口吻。
- 若保留本节，陈述语言必须避免与 48 形成「改进」暗示；现有 §4.4 已否认改进，但节标题与开头仍会被误读，待改。

---

## 5. PackingBridge：投影丢信息、陈述变弱

**判定：数学部分反驳，定位部分承认。** `projN` 在奇点集上单射，基数不丢，桥本身是干净的；审稿人也承认这点。承认的是：桥对本文任何数值都没有证明支撑（n≥9 被文献支配、n=8 被 47 支配），它的价值是「差 1 = definability 的信息损失」这一解释性观察，不该当第三件交付。另，§2.5「drops the last bit」与脚本「drop bit 6」不一致（最低位 vs 最高位），是事实错误。

**已采取的动作：**
- 无（本轮未改 §2.5 与 §5）。

**还缺什么：**
- 把桥从「结果」降为「观察」，明写「它不支撑本文任何数值」：0.5 天文字，主线。
- 修 bit 描述：`projN x = x / 2` 丢的是 bit 0；`n7_audit.py` 丢 bit 6；二者因立方体对坐标置换对称而等价，需在正文写明。10 分钟。

---

## 6. 复现性：CI 只跑数值、Lean 主产物无绿构建；附录 A 句子为假

**判定：承认。** 数值侧审稿人独立复现 6/8/16/24/48，不是问题。问题是 Lean 侧：最后绿色 `5fde3e2b` 不含 `PackingBridge.lean` 与 `Depth2ParityEndToEnd.lean`，此后 12 连红；附录 A「Every numerical claim … can be re-checked without Lean」对 47/84/152/278/512/944 是假的。

**已采取的动作：**
- 重写 `paper/manuscript.md` 附录 A（本回应同 commit）：改成两类口径——**可无 Lean 复检**（n=4/5/6 回归 6/8/16、n=7 锚点 24、证书六个 SHA-256、`|A|=25` 的 175,744,896 对/644,160 检查/0 命中）；**必须 Lean**（47 与 84/152/278/512/944 的 per-n 上界、6/8/16 精确值、§3 parity 链）。每句后括注依据文件。
- 附录 A 与 §1 的审计入口改为 `paper/axiom_audit.md`（待生成），并写明其应覆盖范围；`paper/citation_audit.md` 降级为「存在性/位置索引」。
- §3.3 加审计脚注：`parity_dnf_terms_lower_bound` 不在 `citation_audit.md` 的 419 条与 19 条公理表内，原因与待补项写明。

**还缺什么：**
- 一个**绿色 lean-build 的 commit SHA**，且该 SHA 含 `PackingBridge.lean`、`Depth2ParityEndToEnd.lean` 及全部被引模块；论文需写死该 SHA。由主线在 CI 修 SIGTERM/OOM（当前 10691 job 全库构建），约 1 天。
- CI 拆窄 target（只建论文模块）：0.5 天。
- `paper/axiom_audit.md` 全量 25 条 `#print axioms`：1 天。

---

## 汇总

| # | 判定 | 本轮动作 | 剩余 |
|---|---|---|---|
| 1 | 承认 | 无（定位问题记录在案） | 改定位或补真定理（0.5–3 天） |
| 2 | 部分承认 | 依赖探针 `DepProbe.lean`/`dep_probe.sh`（`a68f889`+`9137154`）；修 §6 句 | 跑探针、全量 axioms、依赖图（~1.5 天） |
| 3 | 部分承认 | 无 | 不等式 Lean 化、§4.3 归约链、ILP 旁证、删旧注（~2 天） |
| 4 | 承认 | 无 | `cap3(8)` 精确值或降级为 remark（1–3 天） |
| 5 | 部分反驳/部分承认 | 无 | 降级桥、修 bit 描述（~0.5 天） |
| 6 | 承认 | 重写附录 A 为两类；审计入口改 `axiom_audit.md`；§3.3 脚注 | 绿色 SHA、窄 CI、25 条 axioms（~2.5 天） |

数值层面（6/8/16/24/48 与 12 条见证）审稿人已独立复现，无异议；本回应不再重复辩护。
