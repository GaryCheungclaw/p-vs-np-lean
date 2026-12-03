# CARD L7a · 全局位序定案（低位在前 vs 高位在前，必须只留一个）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- 🔴 不写 `.lean`、不跑 build、不 commit 代码
- 🔴 只用 `grep -nE '^(def|theorem|abbrev|inductive)'`、`sed -n '1,30p'`、`git log --oneline -20`
- 产出：`BITORDER_DECISION.md`（≤ 90 行）

## 1. 现状（已实测，不是猜）
| 层 | 位序 | 证据 |
|---|---|---|
| `Code.code` | 低位在前 | `code_length` / `code_injective` |
| `StateBlock.stateBlock` | 低位在前 | `stateBlock k n` 定义 |
| `StateBlockR.stateBlockR` | 高位在前 = `(stateBlock k n).reverse` | `362da56` |
| `TapeV3.cell k n` | **低位在前**（= `stateBlock`） | L6u `4ae3606` 实测 |
| `ReadStateTM` | 要求**高位在前**才能 Horner 正向读 | `292856f` |
| `ReadHeadV3TM` | 绕过：扫到 `endCfg` 再左走，靠 `sep` 清零隔离右带格 | `4ae3606` |

⇒ **同一份带子上，两套读法要求相反。** 现在能跑，是因为读头值机绕了一大圈。

## 2. 要回答的四件事

### 2.1 定哪个
低位在前（跟 `Code.code`/`stateBlock` 一致，上游全兼容）还是高位在前（读机省事）。
**给出推荐 + 三条理由。**

### 2.2 定了之后，谁要改
逐项列出受影响的定义与定理（文件:名字），标「改定义 / 重证 / 不用动」。
注意：若留低位在前，则 `ReadStateTM`、`ReadHeadV3TM` 的读法都要改成「向右读得位反转」或「左走」。

### 2.3 代价对比
- 留低位在前：改读机（几台、各自要重证几条）
- 改高位在前：改编码层 + 所有依赖 `stateBlock` 的证明（`TableV3`、`TapeV3`、`BitsRoundTrip`、`WriteState*`）
哪个便宜，说清楚。

### 2.4 防错约定
写一条以后所有卡必须遵守的规则（例如：新机器一律注释声明「本机假定位序 X」；跨位序读取必须有 decide 小测 `k=2, n=1` 这种非回文值）。

## 3. 判据
引用必须 grep 验证存在；不确定写「待核」。

## 4. 报告（≤ 10 行）
推荐位序（首句）、要改的台数、代价对比一行、防错约定一行。
