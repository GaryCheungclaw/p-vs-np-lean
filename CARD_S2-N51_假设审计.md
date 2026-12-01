# CARD_S2-N51 —— 假设账审计：头条定理里的每个前提，到底有没有被用到

日期：2026-12-01 13:04
性质：**审计卡**。不写新定理，只查账。**不许新建 `.lean`**（临时探针文件必须放 `/tmp`，且用完删除）。

---

## 0. 为什么要查

今天已经踩过一次：`hsize` 假设从头到尾没被用过，但 gate 全绿，看起来像证完了。
（还有两次是卡上的定理签名和真实对象形状对不上。）

这一整块（步骤一 + 步骤二）现在有 6 条头条定理，每条带 3 到 6 个前提。
**必须逐条查清楚：哪些前提是承重的，哪些是装饰。**

## 1. 审计对象（6 条）

1. `PvsNP.BridgeClosed.polyTimeBridge_closed`
2. `PvsNP.BridgeClosed.polyTimeBridge_closed_exists`
3. `PvsNP.BridgeClosed.no_natural_property_dag_closed`
4. `PvsNP.Natural.no_natural_property_dag_closed_ge1`（`NaturalNoPatch.lean`）
5. `PvsNP.P_subset_AlgP`（`AlgContainsP.lean`）
6. `PvsNP.AlgP_subset_AlgNP` 与 `PvsNP.Natural.algOracle_congruent`（`AlgClasses.lean`）

## 2. 怎么查（**方法必须写清楚，别人要能复现**）

对每条定理的每个前提 `h`，做一次**扰动试验**：

1. 在 `/tmp/probe_<定理名>.lean` 里复制该定理的签名与证明
2. 把 `h` 换成 `True`（或删掉，让 Lean 报「未绑定变量」），在**不让证明变得平凡**的前提下尽量弱化它
3. `lake env lean /tmp/probe_x.lean`
4. 结果分三类：
   - **编译失败** → `h` 是承重的（记下失败的那一行）
   - **编译通过，警告 unused** → `h` 是装饰（`set_option linter.unusedVariables false` 免得被警告骗）
   - **编译通过** → `h` 可弱化（把弱化后的形状抄下来）

⚠️ **只允许对 6 条头条定理做这个试验**，不许改仓库里任何文件，探针一律放 `/tmp`。
⚠️ 每条探针**必须**用 `-o /tmp/probe.olean` 之外的默认模式，不许写进 `.lake/build`。

## 3. 交付

写 `projects/frontier/p-vs-np-lean/AUDIT_假设账.md`（≤150 行），一个表：

| 定理 | 前提 | 类型 | 证据（失败行 / 可弱化形状） |
|---|---|---|---|

外加三节：

### §A 装饰品清单（如果为空，明确写「为空」）

哪些前提是摆设。**为空也要写清楚：我们检查过了。**

### §B 可弱化的前提

哪些能变弱，弱成什么样。**这是下一步能直接用的改进清单。**

### §C 无法判定的（**诚实区**）

哪些前提的扰动试验做不了（比如涉及 `Fintype` 实例、或删了就语法不合法），
为什么做不了。

## 4. 硬规则

- 只读仓库；探针放 `/tmp`，跑完删
- 不许 `lake build` / `tools/gate.sh` / 全库
- 中文，大白话，证据必须精确到文件:行
- token ≤ 40 万
- **查不确定的就写「不确定」**，不许编

## 5. 汇报

审计文件路径 + **装饰品清单（几条）** + **可弱化清单（几条，各一行）** + token
