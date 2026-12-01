# CARD_S2-N72 —— 把「枚举证书」做成真的 `TM`（不含内联应答）

日期：2026-12-01 15:16
前置：
- `PvsNP/SliceGapCert.lean`（`6238990`）：`InlineCertSearch` 规格 + 空间账 `certPeak_le_pow`
- `PvsNP/UniversalSpaceSim.lean`（`62f8a74`）：模拟机零件（本卡**不用**，只备份）
- 现有零件：`EnumChainTM.chainTM_space_le`、`CertEnum.bitCounter_space`、`EvalPolyTM.lean:27`

---

## 0. 目标（一句话）

`InlineCertSearch` 缺三件：① 算 `m = q.eval |x|` 并 materialize 成一元块 ② 枚举 `{0,1}^m` ③ 内联 `codeQuery` 应答。

**本卡只做 ① 和 ②，做成一等 `TM`，并给出显式空间/步数界。**

## 1. 交付

新建 `PvsNP/CertEnumTM.lean`：

### §1 多项式求值机（`q.eval n`）

```lean
/-- 读入一元 `n`，输出一元 `q.eval n`。 -/
def evalPolyTM (q : ℕ[X]) : TM …
theorem evalPolyTM_correct (q : ℕ[X]) (n : ℕ) : … = q.eval n
theorem evalPolyTM_space (q : ℕ[X]) (n : ℕ) : cellsUsed … ≤ (q.eval n + 1) * (deg q + 1) + …
```

⚠️ **先看 `EvalPolyTM.lean:27` 到底做到哪一步**——它可能已经有一半。先读，别重做（重复劳动是我今天已经犯过的错）。

### §2 证书枚举机（`{0,1}^m` 全枚举）

```lean
/-- 依次输出 `{0,1}^m` 的所有串，跑完停机。 -/
def certEnumTM (m : ℕ) : TM …
theorem certEnumTM_correct : …
theorem certEnumTM_space : cellsUsed … ≤ …
```

### §3 拼起来

```lean
/-- 求值 + 枚举，出 `certPeak` 的那三个量：`b = q.eval n`、`u = b^K + K`、`W = u + 1`。 -/
theorem enumPeak_le_certPeak (q : ℕ[X]) (K n : ℕ) : … ≤ certPeak q K n
```

（`certPeak` 在 `SliceGapCert.lean:129`。这条是**接账的关键**：下游 `certPeak_le_pow` 一接就是 `n^D + D`。）

## 2. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/CertEnumTM.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/CertEnumTM.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 400 行。别整文件回读，只看错误行

## 3. 不许做的事

1. 不做内联 `codeQuery` 应答（那是另一条线）
2. 不追求多项式时间
3. **不许把「空间界」写成 `O(·)` 或带 `∃ C` 的模糊形状**——要显式系数

## 4. 做不到就交

§1 做不出来 → 交 §2（单枚举本身有用）+ 写清卡点。
**不许交空注释。**

## 5. 汇报

行数 + commit + 做到 §几 + 定理名/行号/陈述 + `#print axioms` +
**空间/步数界的显式公式抄一遍** + `EvalPolyTM.lean:27` 现成到哪一步（一句）+ 卡点 + token
