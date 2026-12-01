# CARD_S2-N65 —— 相对化屏障：先把它「到底要证什么」钉清楚，再证能证的那一半

日期：2026-12-01 14:48
性质：**侦察 + 第一步**。允许「交一条真定理 + 一份缺口清单」，不允许交空注释。

---

## 0. 背景

三道屏障里，相对化是**唯一还没开始证**的。库里现在有：

- `PSPACE ⊆ OracleP codeOracle2`（`CollapseExactD0Final.lean:388`，昨天收口，无条件）
- `Relativizing` 谓词（`AlgStatement.lean`）
- `OracleMono.otm_congruent`（oracle 一致性）

**没有**：`P^A = NP^A` 存在性、`P^B ≠ NP^B` 存在性。

## 1. 先做的事（**不许跳过**）

读代码，回答四个问题，写进文件头注释：

1. `OracleP` / `OracleNP` 到底怎么定义的？在哪个文件、哪一行？
2. `codeOracle2` 是什么？它对应的语言类是 PSPACE 还是别的？
3. 库里有没有现成的 `OracleP A ⊆ PSPACE` 或 `NP ⊆ PSPACE`？
4. `P^A ⊆ NP^A` 那条（`OracleMono.P_oracle_subset_NP_oracle`）是什么形状？

## 2. 再做（**从下面挑一条真能证的，别贪**）

- **A 档**：`OracleP codeOracle2 ⊆ PSPACE`（模拟：多项式时间确定性机器 + PSPACE oracle ⊆ PSPACE）
- **B 档**：`NP ⊆ OracleNP A`（对任意 `A`，不管 oracle 也能 NP）
- **C 档**：若上面两档都太重，就证**元命题的一个片段**：
  「若 `OracleP A = OracleNP A` 对某 `A` 成立，则 `Relativizing (fun S => …)` 之类的推论」——
  但**必须是真的、有内容的**，不许是把定义展开一遍

**至少要交一条真定理。** 三档都做不了 → 停手回报，写清卡在哪一行。

## 3. 交付的缺口清单（同样重要）

用大白话写清 BGS 两条各需要什么：

- 存在 `A` 使 `P^A = NP^A`：需要什么机器/引理，库里缺哪些
- 存在 `B` 使 `P^B ≠ NP^B`：这条路是**对角化**，需要什么（枚举机器、构造反例输入），库里缺哪些

**估个行数**，别拍脑袋给个整数，说依据。

## 4. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/RelativizationBarrier.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/RelativizationBarrier.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报；永不对 `.lake/packages/` 做 git 操作
6. `git add` 只加新文件。预算 ≤ 350 行。别整文件回读，只看错误行
7. **不许把「定义展开」包装成定理**

## 5. 汇报

行数 + commit + 交的定理（名字 + 行号 + 陈述抄一遍）+ `#print axioms` +
**四问答案各一行** + 缺口清单里两条各估多少行、依据是什么 + token
