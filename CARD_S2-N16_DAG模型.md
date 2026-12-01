# CARD_S2-N16 —— DAG 电路模型（自足、无依赖类型）

日期：2026-12-01 10:10
前置：`PvsNP/NaturalProofs.lean`（`Circuit` = 公式树、`DagCircuit` 只有 `size` 没有 `eval`）

---

## 0. 为什么必须另起一个模型（先读，这决定全卡）

`Circuit` 是**公式树**。N14 用机器检验证明了：公式树的复合规模是**乘积**
（`size_comp_le : ≤ R₂.size * R₁.size`），所以 `T` 层叠起来是 `S^T`，**指数**。

这不是 bug，这是公式（formula）的本质：公式类 = `NC¹`，而 **`P ⊆ NC¹` 是公开问题**。
所以拿公式规模去接「多项式时间 ⇒ 小电路」，**在数学上不可能**。

Razborov–Rudich 用的是 **DAG**（共享子电路），DAG 上复合是**加法**，`T` 层是 `T * S`。

`NaturalProofs.lean` 里的 `DagCircuit` 只有 `size`（`gates.length`），**没有 `eval`**，而且 `Gate` 用
`Fin g` 做依赖下标，往下写会很疼。所以本卡定义**一个新模型**，只依赖 `List`，不玩依赖类型。

---

## 1. 硬规则

1. 只新建 `PvsNP/DagModel.lean`，**不改任何已存在文件**。
2. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/DagModel.lean`。
   **禁止 `lake build` / `tools/gate.sh` / 全库。**
4. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
5. `git add` 只加新文件。预算 ≤ 800 行。

## 2. 模型定义（照这个写）

```lean
/-- 一个门的输入来源：要么是第 `i` 个输入变量，要么是前面第 `j` 个门的输出。 -/
inductive Src where
  | var (i : ℕ)
  | gate (j : ℕ)
  deriving DecidableEq

/-- 门的种类。 -/
inductive GKind where
  | const (b : Bool)
  | not
  | and
  | or
  deriving DecidableEq

/-- 一个门。`l`/`r` 用 `ℕ` 下标，**越界就是非法 DAG**（`eval` 返回 `none`）。 -/
structure DGate where
  kind : GKind
  l : Src
  r : Src
  deriving DecidableEq

/-- DAG = 门表，输出 = 最后一个门的输出。 -/
structure Dag where
  gates : List DGate

/-- 求值：越界返回 `none`（这样不用证明良构性就能定义）。 -/
def Dag.evalAux (x : ℕ → Bool) : List Bool → List DGate → Option Bool
def Dag.eval (D : Dag) (x : Fin n → Bool) : Option Bool
```

规模：

```lean
def Dag.size (D : Dag) : ℕ := D.gates.length

/-- **DAG 口径的「有小电路」**：求值必须对**所有**输入都成立（不是 `some` 里的 `none`）。 -/
def HasDagCircuitOfSize {n : ℕ} (f : BoolFn n) (s : ℕ) : Prop :=
  ∃ D : Dag, D.size ≤ s ∧ ∀ x : Fin n → Bool, D.eval x = some (f x)
```

### §2 基本砖（DAG 版）

```lean
def Dag.var (n i : ℕ) : Dag                     -- 单门，输出 = x_i
def Dag.const (b : Bool) : Dag
def Dag.not (D : Dag) : Dag                     -- 在末尾追加一个 not 门（引用最后一个门）
def Dag.and (D₁ D₂ : Dag) : Dag                 -- 追加 and 门，分别引用两边的最后一个门
def Dag.or  (D₁ D₂ : Dag) : Dag

theorem eval_var / eval_const / eval_not / eval_and / eval_or   -- 语义
theorem size_not / size_and / size_or                            -- **加法**：`≤ D₁.size + D₂.size + 1`
```

**这一条是本卡的意义所在**：`size_and ≤ size₁ + size₂ + 1`（加法），对比公式的乘积。

### §3 复合（DAG 版）—— `T` 层能线性叠的关键

```lean
/-- 把 `D₂` 里所有「输入变量 `i`」换成一个**门下标**：即在 `D₁` 的门表后追加 `D₂` 的门，
    并把 `D₂` 的 `var i` 重定向到 `D₁` 提供的第 `f i` 个门。 -/
def Dag.compose (D₁ : Dag) (f : ℕ → ℕ) (D₂ : Dag) : Dag

theorem eval_compose (D₁ : Dag) (f : ℕ → ℕ) (D₂ : Dag) (x : ℕ → Bool) ... :
    -- `D₂` 在其「输入」被 `D₁` 的输出（第 `f i` 个门）替换后的求值
theorem size_compose (D₁ D₂ : Dag) : (Dag.compose D₁ f D₂).size = D₁.size + D₂.size
```

（如果你觉得 `compose` 的通用形式太绕，可以只做**你需要的那一版**：`Dag.pipe D₁ D₂`，把 `D₂` 的
`var 0 … var (n-1)` 顺序重定向到 `D₁` 的门表位置由一个显式函数给出。**但必须交出 `size = size₁ + size₂`。**）

### §4 与公式对接（可选，但很有用）

```lean
/-- 公式嵌入 DAG，规模不变、语义不变。 -/
def ofCircuit : Circuit n → Dag
theorem eval_ofCircuit : (ofCircuit c).eval x = some (c.eval x)
theorem size_ofCircuit : (ofCircuit c).size = c.size
```

---

## 3. 明确不做

1. 不证 `P ⊆ P/poly`（下一张卡用这个模型去做）
2. 不镜像自然证明屏障（再下一张卡）
3. 不改 `NaturalProofs.lean`，不动 `Circuit`

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**`size_compose` 到底是加法还是别的**（这条必须单独说清楚）+ token
