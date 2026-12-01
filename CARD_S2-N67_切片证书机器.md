# CARD_S2-N67 —— 相对化屏障最后一格：`SliceGapFor codeOracle2` 的证书搜索机

日期：2026-12-01 15:00
前置：
- `PvsNP/RelativizationBarrier.lean`（`7b0db8b`）：`exists_collapse_of_sliceGap` 已证
  「`SliceGapFor codeOracle2` ⇒ `∃ A, OracleP A = OracleNP A`」
- `PvsNP/TqbfRoute.lean:130`：`SliceGapFor` 定义
- `PvsNP/CertSearch.lean:180`：`CertSearchable` 与 `SliceGapStrictForO` 的换装
- `PvsNP/CodeOracleRoute.lean:99`：`codeOracle2` / `codeQuery`

---

## 0. 现在的准确状态

BGS 两条：

| 方向 | 状态 |
|---|---|
| `∃ B, P^B ≠ NP^B` | ✅ **已证**（`Verifier.lean:75 bgs_separation`）|
| `∃ A, P^A = NP^A` | ⬜ **只剩一格**：`SliceGapFor codeOracle2` |

`PSPACE ⊆ P^{codeOracle2}` 已无条件收口，`exists_collapse_of_sliceGap` 已把「还剩什么」机检过。
所以这一格一旦补上，**相对化屏障的坍缩方向就完整了**。

## 1. 这一格到底要什么

`SliceGapFor A := ∀ j q, ∃ s : SpaceDecider, ∀ x,
  acceptsInSpace s.M x (|x|^s.d + s.d) ↔ x ∈ oracleSliceLang A j q`

即：对每个 `(j, q)`，造一台**不带 oracle 的**机器，用空间 `|x|^d + d` 判定切片。
`A = codeOracle2` 是「代码 + 输入 + 一元预算」的宇宙 oracle，所以判定它要**内联应答**：
在机器里模拟 `acceptsInSpace`。

## 2. 只做一件（**不要贪**）

**§1 证书枚举 + 峰值空间记账**，对**一对固定的 `(j, q)`**。

- 切片成员 ⟺ 存在证书 `W`（`|W| ≤ |x|^q(|x|)` 级别）使 `W` 被 `codeQuery` 认下
- 机器要**枚举所有证书**并记账：证书长度、验证过程的空间峰值、`codeQuery` 解码的开销
- 交付：一个 `SpaceDecider` 的构造 + 「它确实判定该切片」的定理 + **空间界的算术引理**

⚠️ **空间记账是这活唯一的坑**：`codeQuery` 把 `(代码, 输入, 预算)` 打包成一个串再解码，
解码本身要空间。**先把峰值空间的上界算出来**，再写机器。算不出来就别写。

## 3. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/SliceGapCert.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/SliceGapCert.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 450 行。别整文件回读，只看错误行
7. **别试图一次做到全档 `∀ j q`**——先把「一对固定的 `(j,q)`」做出来，把参数化留成 §3（可以做不完）

## 4. 做不到也要交

- 交「空间记账的算术引理」（这些本身就有用，而且不依赖机器实现）
- 交一份**卡点说明**：具体哪一步算不出来 / 哪个引理库里没有 / 估还要多少行

**不许交空注释。**

## 5. 汇报

行数 + commit + 交了什么（定理名/行号/陈述）+ `#print axioms` +
空间上界那个公式抄一遍 + 参数化做到没做到 + 卡点 + token
