# CARD_S2-N77 —— 语义桥：`acceptsInSpace` 与 `mkTM` 跑 `t` 步是不是同一件事

日期：2026-12-01 15:29
前置：
- `PvsNP/CodeOracleRoute.lean`：`acceptsInSpace` / `codeQuery` / `codeOracle2`
- `PvsNP/UniversalSpaceSim.lean`（`62f8a74`）：`MachineCode` / `mkTM` / `project` / `simStep`
- `PvsNP/PhaseSpace.lean`（`ea4b573`）：空间单调性

---

## 0. 为什么需要这座桥

`InlineCertSearch` 拼装的时候，要在一台机器里「跑被解码的机器，看它接不接受」。
左半边用 `acceptsInSpace`（语义定义），右半边用 `mkTM` + `run`（机器定义）。

**这两侧现在没有任何定理把它们连起来。** 拼装时必然卡在这里，不如先做掉。

## 1. 交付

新建 `PvsNP/AcceptBridge.lean`：

### §1 语义 = 运行

```lean
/-- `acceptsInSpace M x s = true` ⟺ 存在 `t`，`run t (init x)` 进入接受态，
    且全程空间 ≤ `s`。 -/
theorem acceptsInSpace_iff_run (M : TM Q Γ) (x : List Bool) (s : ℕ) :
    acceptsInSpace M x s = true ↔ ∃ t, … (接受态 ∧ 全程空间 ≤ s)
```

**形状按 `acceptsInSpace` 的真实定义调**（它可能已经就是这么定义的，那样就是 `rfl`/`Iff.rfl`——**先看清楚**，别硬证）。

### §2 编码机器接上

```lean
/-- 解码出来的机器，跑起来和编码语义一致。 -/
theorem mkTM_accepts_iff_code (c : MachineCode) (hk : 0 < c.k) (hm : 0 < c.m)
    (x : List Bool) (s : ℕ) :
    acceptsInSpace (c.mkTM hk hm) x s = true ↔ …
```

### §3 空间单调（拼装要用）

```lean
/-- 跑到 `t` 步的空间 ≤ 跑到 `t'` 步的空间（`t ≤ t'`），因为 `Cfg.space` 单调不降。 -/
theorem space_mono (M : TM Q Γ) (x : List Bool) (t t' : ℕ) (h : t ≤ t') : …
```

## 2. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/AcceptBridge.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AcceptBridge.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 250 行。别整文件回读，只看错误行

## 3. 特别提醒

**§1 很可能是 `Iff.rfl`**，因为 `acceptsInSpace` 大概率就是那样定义的。
**先读定义，别先写证明。** 如果它是 `rfl`，就在文件头注里明写「这条没有内容，只是把定义翻出来」——

**别包装成成果。** 今天已经有两条被审计打出「装饰前提」，我不想再加第三条。

## 4. 汇报

行数 + commit + 定理名/行号/陈述 + `#print axioms` +
**§1 是不是 `Iff.rfl`（如果是，直说它没有内容）** + 卡点 + token
