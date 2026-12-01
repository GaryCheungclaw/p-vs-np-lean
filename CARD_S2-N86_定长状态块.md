# CARD_S2-N86 —— 定长状态块 + 搬符号机（解释器剩下的两块）

日期：2026-12-01 16:50
前置：
- `PvsNP/InterpStep.lean`（`f2ed7d8`）：5 状态机、`interpCtrl_indep`（`rfl`）、往返恰好 `2|left|+5` 步、`layout_grow_counterexample`
- `PvsNP/TapeLayout.lean`（`2feab2a`）：`step_local`、`tapeFwd_length`

---

## 0. 子线已经把「还差多少」量化了

- 读相位：`|left|+3` 步；往返：`2|left|+5` 步（**已机检**）
- **改状态要走到最左端的一元状态块**，且状态块变长 = 整块磁带区搬家（`rev_layout_stepRight_shifts` 那个坑）
- **写符号**：`interp_write_indep` ⇒ `δ` 输出被 `(q,a)` 钉死，要把 `a'` 写到读头下得多跑一趟代码块
- 它给的判断：**每模拟步 ≈ `3|left| + O(log k)`**，差的只是「搬 `a'`」那台机器

## 1. 本卡就做两件

新建 `PvsNP/FixedStateBlock.lean`：

### ① 定长状态块（把「搬家」消掉）

一元状态块 `tick^k` 的问题是**长度随状态变**，改状态就得搬家。
改成 **`k` 位二进制定长**：

```lean
/-- 定长状态块：`k` 的二进制位（高位在前），长度固定 `width`。 -/
def stateBlock (width k : ℕ) : List Sym
theorem stateBlock_length (width k : ℕ) (hk : k < 2^width) : (stateBlock width k).length = width

/-- **改状态是定点改写**：只动 `width` 格，别的整条不动。 -/
theorem setState_local (w : List Sym) (p : ℕ) (k k' : ℕ) : …
```

**这一条是本卡核心**：把 `O(|left|)` 的搬家降成 `O(width)` 定点改写。

### ② 搬符号机

```lean
/-- 把读到的符号 `a'` 从「代码块」搬到「读头下的那一格」。 -/
theorem carrySymbol_exists (… ) : ∃ (t : ℕ) (…), t ≤ C * |left| ∧ …
```

（不要求造出完整 `TM`；给出**存在性 + 步数界**就够，形状按仓库实际接口调。）

## 2. 允许的诚实结论

如果 ① 做不出来（比如二进制读写在单带上有麻烦），
**交「二进制也不行，因为 X」+ 「所以状态块必须放在什么位置才可行」**。

**这个结论比硬凑更值钱。** 今天的教训已经够多：看起来能成的，多半有个被机检打掉的洞。

## 3. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/FixedStateBlock.lean`。**不改已存在文件**，**不改 `TM` 结构**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/FixedStateBlock.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 350 行。别整文件回读，只看错误行

## 4. 汇报

行数 + commit + ① ② 各做没做 + 定理名/行号/陈述 + `#print axioms` +
**每模拟步的开销从 `3|left|` 变成多少（一句话）** + 卡点 + token
