# CARD_S2-N10 —— 时间转电路的第一个可复用组件（P ⊆ P/poly 的地基）

日期：2026-12-01 09:40
主导：一号机（不写 Lean，只验收）
前置：`PvsNP/NaturalBarrier.lean`（commit `4c8250e`）

---

## 0. 硬规则（违反即拒收）

1. **只新建一个文件**：`PvsNP/CircuitSim.lean`。不改任何已存在 `.lean`。
2. 零 `sorry` / `admit` / 新 `axiom`。公理只许 `propext` / `Classical.choice` / `Quot.sound`。
3. gate 只跑单文件：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/CircuitSim.lean`
   **禁止 `lake build`、禁止 `tools/gate.sh`、禁止跑全库**。
4. 看到 `materializing` / `fetching revision` / `checkout` → 立刻停手回报。**永不对 `.lake/packages/` 做 git 操作**。
5. `git add` 只加你这一个文件，**绝不 `git add -A`**；每 3–4 条引理 commit 一次。
6. 不许写假定理、不许放宽陈述凑绿。做不完就写「未完成说明 + 卡在哪」，比留 sorry 好一百倍。
7. macOS **没有 `timeout` 命令**，脚本里别用。
8. 预算：文件 ≤ 1000 行。超了先停手回报。

---

## 1. 这件事在整个项目里的位置

`NaturalBarrier.lean` 的定理有两个诚实假设，其中一个叫 `hsize`：
「性质 `C` 的判定器有 `2^(c·m)` 规模的电路」。

要把这个假设变成推导，需要 **`P ⊆ P/poly`**：多项式时间可算的函数有多项式规模电路。
证明的标准做法是**时间-空间表格（tableau）**：机器跑 `T` 步，把每一步的整条带子摆成一行，
共 `T+1` 行；每一行每个格子只依赖上一行三个相邻格子 ⇒ 每一行是一层电路 ⇒ 总共 `O(T²)` 规模。

本卡只做**第一个可复用组件**：**单层电路**（从一行算下一行），不做整机、不做 `P ⊆ P/poly`
的总装，也不碰复杂性类定义。

---

## 2. 前置事实（先自己 grep 确认签名，别整文件读）

- `PvsNP/NaturalProofs.lean`：`BoolFn n := (Fin n → Bool) → Bool`；`Circuit`（公式树，构造子 `var / const / not / and / or`）；`Circuit.eval`；`Circuit.size`（`var`/`const` 记 1，`not` 加 1，二元加两子树加 1）；`HasCircuitOfSize f s := ∃ c, c.size ≤ s ∧ c.eval = f`
- `PvsNP/RejectDecider.lean` / `PhaseNoHalt.lean` 等：`TM Q Γ`（`step` / `halted` / `δ`）、`Cfg Q Γ`（`state/head/left/right`、`Cfg.width`）
- 这些文件都有大量既有引理，**先 grep 名字再决定要不要用**，不要重复造

---

## 3. 交付清单（按顺序做，每步可独立 gate）

### Stage 1：位级小工具（必做）

假想输入约定：`Fin m` 用 `log2 m` 位二进制表示（LSB-first，与项目里 `Nat.testBit` 的约定一致）。

```lean
/-- `m` 的二进制位数（够放下 `0 … m-1`）。 -/
def bitLen (m : ℕ) : ℕ            -- 建议 `Nat.size m` 或 `Nat.log2 m + 1`，取能证明 `i < 2^bitLen m` 的那个

/-- 把 `Fin m` 解码成 `bitLen m` 位。 -/
def finBits {m : ℕ} (i : Fin m) : Fin (bitLen m) → Bool

/-- 电路版的「第 j 位是否等于真/假」以外的选择器：`sel j b` 在输入第 j 位等于 `b` 时输出 1。 -/
def litAt (N j : ℕ) (h : j < N) (b : Bool) : Circuit N     -- 大小 1（`var j` 或 `not (var j)`）

theorem eval_litAt ...   -- `eval (litAt N j h b) x = (x ⟨j,h⟩ == b)`

/-- 大 `or` / 大 `and` 的折叠（用来把转移表的每个分支拼起来）。 -/
def bigOr {N : ℕ} : List (Circuit N) → Circuit N
theorem eval_bigOr ... / size_bigOr ...
```

### Stage 2：单步的类型级陈述（必做）

对 `Q = Fin k`、`Γ = Fin m` 的机器（项目里的 `TM (Fin k) (Fin m)`）：

```lean
/-- 一行的编码：`2T+1` 个格子（左边 `T` 个、头下 1 个、右边 `T` 个），每个格子 `bitLen m` 位，
外加「状态」`bitLen k` 位与「头位置」`bitLen (2T+1)` 位。 -/
def RowBits (T k m : ℕ) : ℕ := (2 * T + 1) * bitLen m + bitLen k + bitLen (2 * T + 1)

/-- 解码：位串 → `(带子格子函数, 状态, 头位置)`。 -/
noncomputable def decodeRow (T k m : ℕ) (x : Fin (RowBits T k m) → Bool) :
    (Fin (2 * T + 1) → Fin m) × Fin k × Fin (2 * T + 1)

/-- **单步电路**：给定一行，算出下一行（越界位置填空字符）。 -/
noncomputable def stepFn (T k m : ℕ) (M : TM (Fin k) (Fin m)) : BoolFn (RowBits T k m)

/-- **规模界**（核心交付）。 -/
theorem stepFn_hasCircuit (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    HasCircuitOfSize (stepFn T k m M) (someClosedForm k m)   -- 只要求 `someClosedForm` 是 k、m 的**多项式**，
                                                            -- 且不随 T 爆炸（建议 `C * (k+m+1)^3`）
```

### Stage 3（有余力）：与真机对接

```lean
/-- 层电路跑 `T` 步：`T` 层串起来（每层规模 `S`，总数 `T*S`）。 -/
theorem layers_hasCircuit (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    HasCircuitOfSize (runFn T k m M) (T * someClosedForm k m)

/-- 与 `Cfg` 语义对齐：解码后就是 `M.step` 的结果（至少要证到 `RowBits` 与 `Cfg` 的对应）。 -/
```

**Stage 3 做不到就停**，把「还差什么」写清楚（一句话），不要硬凑。

---

## 4. 明确不做

1. 不定义 `P`、`PPoly` 的语义桥，不碰复杂性类。
2. 不做多带机、不碰空间复杂度、不优化到 `O(T log T)`（`O(T²)` 就够）。
3. 不改任何已存在文件，不动 `NaturalBarrier.lean`。

---

## 5. 汇报格式

1. 行数 + 每 commit hash
2. 每条交付定理名 + 行号
3. `#print axioms` 全量输出
4. 哪一步没做完、卡在哪个引理、缺什么（一句话）
5. token 粗估
