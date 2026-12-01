# CARD_S2-N74 —— 内联应答机：给一个证书，验证它（不做枚举、不做求值）

日期：2026-12-01 15:21
前置：
- `PvsNP/SliceGapCert.lean`（`6238990`）：`InlineCertSearch` 规格 + `certPeak_le_pow`
- `PvsNP/UniversalSpaceSim.lean`（`62f8a74`）：`MachineCode` / `mkTM` / `simCells_bound`
- `PvsNP/CodeOracleRoute.lean:99`：`codeQuery` / `codeOracle2`

---

## 0. `InlineCertSearch` 缺的三件

| 件 | 状态 |
|---|---|
| ① 算 `m = q.eval \|x\|` | 另一条线（`S2-N72`）在做 |
| ② 枚举 `{0,1}^m` | 同上 |
| ③ **给一个候选证书，验证它** | **本卡** |

## 1. 本卡要交的（只管 ③）

新建 `PvsNP/CertVerifyTM.lean`：

```lean
/-- 内联应答：把 `codeQuery` 的语义（解码 代码+输入+预算，跑被解码机器，看是否接受）
    做成一台固定的机器 / 一个可调用的判定程序。 -/
def certVerify (w : List Bool) : Bool := …        -- 形状按仓库现有接口定
theorem certVerify_spec (w : List Bool) :
    certVerify w = true ↔ …(与 codeQuery 的语义一致)…
```

⚠️ **关键：用 `MachineCode` + `mkTM` 走通，别重新发明解码。**

`codeQuery` 那侧的编码格式先看清楚（`CodeOracleRoute.lean` / `CodeCodec.lean`），
把 `decodeMachine` 解出来的 `MachineCode` 直接喂给 `mkTM`，跑 `t` 步，看接受态。

## 2. 必须交的账

```lean
/-- 验证一个证书 `W` 吃的空间 / 步数，显式系数。 -/
theorem certVerify_cost (W : List Bool) : … ≤ … (W.length, 预算 S …)
```

系数写成 `W.length` 与 `S` 的**显式多项式**，必须能接进 `certPeak q K n`（`SliceGapCert.lean:129`）
里那三项：`(b+1) + (u+1) + W + 8(W+1)²`。

## 3. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/CertVerifyTM.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/CertVerifyTM.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 400 行。别整文件回读，只看错误行

## 4. 明确不做

1. 不枚举证书、不求 `q.eval`
2. 不判定任何具体语言
3. 不追多项式时间

## 5. 做不到就交

交「哪一步解不开」+「需要上游补什么」，**不许交空注释**。

## 6. 汇报

行数 + commit + 定理名/行号/陈述 + `#print axioms` +
**代价界的显式公式抄一遍，并说清它能不能接进 `certPeak`** + 卡点 + token
