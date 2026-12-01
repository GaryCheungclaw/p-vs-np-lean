# CARD_S2-N12 —— 单步层电路（one-hot 路线，取代 N10 的二进制路线）

日期：2026-12-01 09:48
前置：`PvsNP/CircuitSim.lean`（commit `0cbb4cd`，瓷砖全绿）

---

## 0. 硬规则

1. 只新建 `PvsNP/CircuitOneHot.lean`，**不改任何已存在文件**（N10 的 `CircuitSim.lean` 保持原样）。
2. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/CircuitOneHot.lean`。
   import `PvsNP.CircuitSim` 前先编 olean（**只准 `-o`**）：
   `lake env lean -o .lake/build/lib/lean/PvsNP/CircuitSim.olean PvsNP/CircuitSim.lean`
   同样按需给 `NaturalProofs` 之外的上游编 `-o`。**禁止 `lake build` / `tools/gate.sh` / 全库。**
4. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
5. `git add` 只加新文件。预算 ≤ 900 行。

## 1. 为什么要换编码（读一遍，别自己改回二进制）

N10 走二进制编码，要拼出规模界还差四块算术电路（全加器、常数乘、常数比较、查表树），每块都不小。
**改 one-hot 编码，算术电路全部消失**：格子值、状态、头位置都写成一热（exactly one bit = 1），
「下一格是什么」就退化成**纯查找**——大 `or` 套小 `and`，瓷砖 `bigOr` / `mux` / `litAt` / `hasCircuit_comp` 全都现成。

代价只是输入位数变多（`O(T·m)` 而不是 `O(T·log m)`），规模界照样是 `T` 的多项式，完全够用。

## 2. 编码（精确定义，照抄）

```lean
/-- 窗口内格子的符号：`Γ = Fin m` 加上一个空白符号 `blank`，一热写成 `m+1` 位。 -/
def CellBits (m : ℕ) : ℕ := m + 1

/-- 一格的第 `j` 位（`j < m`：等于 `j`；`j = m`：是空白）。 -/
def cellBit (m : ℕ) : Fin (CellBits m) → Bool

/-- 整行的输入位宽：`2T+1` 个格子 × `m+1`，加状态一热 `k`，加头位置一热 `2T+1`。 -/
def RowW (T k m : ℕ) : ℕ := (2 * T + 1) * (m + 1) + k + (2 * T + 1)
```

位段划分（固定死，后面全靠它）：
- `[0, (2T+1)(m+1))`：格子区，第 `p` 格占 `[p*(m+1), (p+1)*(m+1))`
- 接下来 `k` 位：状态一热
- 最后 `2T+1` 位：头位置一热

```lean
def cellAt (T k m : ℕ) (p : Fin (2 * T + 1)) (j : Fin (m + 1)) : Fin (RowW T k m)
def stateAt (T k m : ℕ) (q : Fin k) : Fin (RowW T k m)
def headAt (T k m : ℕ) (p : Fin (2 * T + 1)) : Fin (RowW T k m)
theorem cellAt_stateAt_headAt_injective_disjoint ...   -- 三段不重叠（要证，靠 `Nat.add_lt_add` 一类算术）
```

## 3. 要交的定理（四条，按顺序）

### §1 读一个格 / 读「头下的符号」

```lean
/-- 「第 `p` 格等于符号 `a`」。 -/
def cellEq (T k m : ℕ) (p : Fin (2*T+1)) (a : Fin (m+1)) : Circuit (RowW T k m)
theorem eval_cellEq ... / size_cellEq ...

/-- 「头下的符号是 `a`」= `OR_c (head_c ∧ cell_{c,a})`。 -/
def headSymEq (T k m : ℕ) (a : Fin (m+1)) : Circuit (RowW T k m)
theorem eval_headSymEq ... / size_headSymEq (≤ C*(T+1)*(m+1)) ...
```

### §2 三个输出段各自的位函数

```lean
/-- 新状态第 `q'` 位：`OR_{(q,a) : δ(q,a).1 = q'} (state_q ∧ headSymEq a)`。 -/
def outStateBit (T k m : ℕ) (M : TM (Fin k) (Fin m)) (q' : Fin k) : Circuit (RowW T k m)

/-- 新格子第 `p` 格第 `j` 位：头在 `p` 时取写入符号，否则保持原值。 -/
def outCellBit (T k m : ℕ) (M : TM (Fin k) (Fin m)) (p : Fin (2*T+1)) (j : Fin (m+1)) : Circuit (RowW T k m)

/-- 新头位置第 `p` 位：`OR_{(q,a)} (state_q ∧ headSymEq a ∧ head_{p-d})`，`d` 是方向。 -/
def outHeadBit (T k m : ℕ) (M : TM (Fin k) (Fin m)) (p : Fin (2*T+1)) : Circuit (RowW T k m)
```

### §3 规模界（**核心交付**）

每条都给**显式多项式上界**，常数可以宽松（只要写死、可证）：

```lean
theorem size_outStateBit_le (T k m : ℕ) (M : TM (Fin k) (Fin m)) (q' : Fin k) :
    (outStateBit T k m M q').size ≤ 40 * (T + 1) * (k + 1) * (m + 1) * (m + 1)
-- 头位置/格子同理，常数随便，关键是 **不随 T 平方以上爆炸**（`T` 一次方即可）
```

### §4 语义正确（**至少交下面这条**）

```lean
/-- one-hot 假设：整行输入恰好每段一个 1。 -/
def IsOneHotRow (T k m : ℕ) (x : Fin (RowW T k m) → Bool) : Prop

/-- `outStateBit` 在合法行上等于 `M` 一步之后的状态位。 -/
theorem eval_outStateBit (T k m : ℕ) (M : TM (Fin k) (Fin m)) (x : Fin (RowW T k m) → Bool)
    (hx : IsOneHotRow T k m x) (q' : Fin k) :
    (outStateBit T k m M q').eval x = (nextStateBit ... )    -- 右侧按 `TM` 实际 API 写
```

`eval_outStateBit` 是「电路真的算对了」的证据，**必须交**。格子和头位置两条有余力再做。

---

## 4. 明确不做

1. 不做 T 层串联（那是下一张卡）
2. 不证「头不出窗」不变量（那是 `TapeWindow` 卡的活，本卡把边界当**未定义/保守取值**并在文档里注明）
3. 不碰 `P` / `PPoly` 定义，不改 `NaturalBarrier` / `NaturalNoGo`

## 5. 汇报

行数 + commit + 每条定理名/行号 + `#print axioms` 全量 + 哪个 §没做完和缺什么（一句话）+ token
