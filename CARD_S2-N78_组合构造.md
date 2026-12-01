# CARD_S2-N78 —— 组合式构造：给「枚举器 + 验证器」，造出 `InlineCertSearch` 的判定器

日期：2026-12-01 15:31
前置：
- `PvsNP/SliceGapCert.lean:266` `InlineCertSearch j q`（规格：`k m M d` + `space_le` + `correct`）
- `PvsNP/CertEnumTM.lean`（`bf80280`）：枚举机 `certEnumTM`、求值机 `evalPolyTM`
- `PvsNP/PhaseSpaceFix.lean`（`d0ff580`）：加法记账 `enumPeakAdd`
- `PvsNP/AcceptBridge.lean`（`5be1636`）：`acceptsInSpace_iff_run` / `mkTM_accepts_iff_code` / `space_mono`

---

## 0. 这次做「胶水」，不造新机器

三件零件都有了（求值、枚举、验证），**但它们只是各自能跑，没有人把它们接成一个判定器**。
这张卡就做接：一个**组合式构造**。

## 1. 交付

新建 `PvsNP/CertSearchAssemble.lean`：

### §1 组合器（抽象接口）

```lean
/-- 两相组合：先枚举候选 `W`，对每个 `W` 跑验证，任一接受即接受。 -/
def certSearchTM (enumTM verifyTM : …) (q : ℕ[X]) : TM …

/-- **接受性正确**：组合机接受 ⟺ 存在候选 `W` 使验证机接受它。 -/
theorem certSearchTM_correct (…) :
    (certSearchTM … ).accepts x ↔ ∃ W ∈ candidates (q.eval |x|), verifyAccepts W
```

### §2 空间收口（接加法记账）

```lean
/-- 组合机的空间 ≤ `enumPeakAdd q K n`（**不是 max**，`max` 已被 `twoPhase_space_max_fails` 证伪）。 -/
theorem certSearchTM_space (…) : … ≤ PhaseSpaceFix.enumPeakAdd q K n
```

### §3 接上规格

```lean
/-- 组合机满足 `InlineCertSearch`（除了 `M` 那个字段由具体机器填）。 -/
theorem inlineCertSearch_of_components (hEnum : …) (hVerify : …) : InlineCertSearch j q
```

## 2. 允许的简化

**如果 §1 的组合器写不出来**（比如仓库 `TM` 不支持「调用子机器」这种结构），
那就**交「为什么不支持」**：具体到 `TM` 结构的哪个字段卡住、需要加什么。
这个结论比硬凑一台假机器有价值——**今天已经有三处「看起来成了其实悬空」的案例。**

**不许做的事**：不许用 `sorry` 的 `def`、不许把组合器写成 `abbrev` 再假装它跑起来了。

## 3. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/CertSearchAssemble.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/CertSearchAssemble.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 400 行。别整文件回读，只看错误行

## 4. 汇报

行数 + commit + 做到 §几 + 定理名/行号/陈述 + `#print axioms` +
**§1 的组合器到底能不能写出来（一句话，这是本卡的核心问题）** + 卡点 + token
