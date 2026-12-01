# CARD_S2-N94 —— 把四段拼成**一台**机器（`TM.seq` 链）

日期：2026-12-01 20:50
前置（四段都有自己的真机器了）：
- `PvsNP/InterpStep.lean`（`f2ed7d8` + `dc3dcb9`）：4 状态读机 `interpBase`，`interpStep_read_exact`
- `PvsNP/FixedStateBlock.lean`（`9c7dfd3`）：`carryM`（搬符号，`|left|+3` 步）、`setState_local`（静态，还没机器）
- `PvsNP/SymEncoding.lean`（`17c761b`）：`shiftM`（搬比特，`swidth+2`）
- `PvsNP/Seq.lean`：**`TM.seq`、`seq_run_accept`、`seq_space_run_inr` 已存在**

---

## 0. 缺口（上一张卡自己承认的）

`InterpFull` 的预算 `2|left| + width + 9` 是**两台机器代价相加**，
不是**一台机器跑一遍的时间**。审计也点了：改状态那趟在 `Sym` 布局里根本**没有机器**。

## 1. 本卡要的一个结果

> **存在一台** `TM`，吃「布局好的配置」加编码，跑 `O(|left| + width + |Γ|)` 步，
> 吐出**下一个**布局，且中途不停机、不越界。

## 2. 怎么做（三选一，按可行性）

1. **`TM.seq` 链**：`interpBase ▸ carryM ▸ setStateM ▸ moveM`，用 `seq_run_accept` 逐段接。
   前提：四台机器**同一个字母表**。先查 `Sym` 与它们各自用的 `Γ` 是否一致；不一致就先写嵌入
2. **不交并状态集手写 `δ`**：一次到位，证明「按相位分派」等于逐段跑
3. 若字母表根本不兼容 → **交卡点**：写清哪两台差在哪（符号集、`blank`、`inp`），
   以及归一需要多少代价。**这也是成果**

## 3. 交付（新建 `PvsNP/InterpComposite.lean`）

```lean
/-- 四段合成的一台机器。 -/
def interpAll : TM QAll Sym

/-- **承重**：这台机器跑 `T` 步，出口就是这个布局。 -/
theorem interpAll_run (cfg : SimCfg) (c : MachineCode) :
    ∃ T, T ≤ … ∧ (interpAll.run T (startCfg cfg)).left ++ … = layoutFixed … (c.simStep cfg)

/-- 不停机（中途不误判 accept/reject）。 -/
theorem interpAll_noHalt … 

/-- 空间：不涨。 -/
theorem interpAll_space …
```

## 4. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/InterpComposite.lean`。**不改已存在文件**，**不改 `TM` 结构**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/InterpComposite.lean`
   （全库构建已绿，`lakefile` 有 `globs = ["PvsNP.+"]`，你的新文件会自动进构建）
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. budget ≤ 350 行。别整文件回读，只看错误行
7. **时间纪律**：先只做「两台接起来」（`interpBase ▸ carryM`）就编译一次；
   单次 lean 超 3 分钟没动静换小引理；**交半成品 + 卡点算成功**

## 5. 汇报

行数 + commit + 拼到第几段 + 定理名/行号/陈述 + `#print axioms` +
**是不是真的「一台」机器** + 总步数界 + 卡点 + token
