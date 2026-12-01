# CARD_S2-N29 —— 入口与出口：`x ↦ 初始行` 和 `最终行 ↦ 接受/拒绝`

日期：2026-12-01 10:50
前置：`PvsNP/CfgRowMove.lean`（`dcc90ad`）、`PvsNP/CircuitOneHot.lean`（`579f8fc`）、`PvsNP/DagLayer.lean`（`d4b815c`）、`PvsNP/DagModel.lean`（`d5bddc4`）

---

## 0. 这张卡在桥里的位置

桥（P ⊆ P/poly）的三段：
1. **入口**：输入串 `x` → 初始行的位串（要有电路）
2. 中间：`T` 层电路（别人在做）
3. **出口**：最终行 → 接受/拒绝一位（要有电路）

本卡做 1 和 3。**不碰中间，不碰 `compS`。**

**只新建 `PvsNP/RowIO.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/RowIO.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 800 行。

## 2. 先 grep 清楚（别猜）

`PvsNP/RejectDecider.lean` 里 `TM` 的：
- 初始状态是哪个（`0 : Fin k`？`M.q0`？）
- 初始配置怎么造（有没有 `Cfg.init` 之类）
- 停机判据 `haltsWithin` / `acceptsAt` 用的是**什么状态集合**（接受态是哪些）
- 输入怎么进带子（`x : List Bool` → 符号 `Fin m` 是哪个映射，有没有 `M.input` / `encode`）
- `M.blank` 的类型确认（应该是 `Fin m`）

## 3. 要交的东西

### §1 初始行

```lean
/-- 由输入串 `x` 造初始配置。 -/
def initCfg (x : List Bool) : Cfg (Fin k) (Fin m)   -- 按上游实际 API 写；没有就自己造

/-- 初始行（窗口坐标，头在 0 格 ⇒ 窗口取 `[0, 2T]`）。 -/
noncomputable def initRow (T : ℕ) (x : List Bool) : Fin (RowW T k m) → Bool
-- 就是 `CfgRowMove.toRowB T M ⟨0, …⟩ (initCfg x)`（`h = 0`）

theorem initRow_isOneHot (T : ℕ) (x : List Bool) (hx : x.length ≤ T) :
    IsOneHotRow T k m (initRow T x)
```

### §2 输入电路（**核心交付 1**）

输入是 `x` 的位（`Fin |x|`），输出是 `RowW` 位。要给**每一位**一个电路，规模是 `T, k, m` 的多项式。

```lean
/-- 第 `i` 个输出位的电路（输入 = `x` 的位，`n = x.length`）。 -/
noncomputable def initRowCirc (T k m : ℕ) (n : ℕ) (i : Fin (RowW T k m)) : Circuit n

theorem initRowCirc_eval (T k m : ℕ) (n : ℕ) (x : ∀ _ : Fin n, Bool) (hx : …) (i) :
    (initRowCirc T k m n i).eval x = initRow T (List.ofFn x) i
    -- 形状按 `List.ofFn` / `Cfg` 的实际吃法调

theorem initRowCirc_size_le (T k m n : ℕ) (i : Fin (RowW T k m)) :
    (initRowCirc T k m n i).size ≤ 10 * (T + 1) * (m + 1)
```

### §3 出口（**核心交付 2**）

```lean
/-- 从最终行读出「接受 / 拒绝」一位。 -/
noncomputable def acceptBit (T k m : ℕ) (M : TM (Fin k) (Fin m)) : Circuit (RowW T k m)
-- 就是「状态段落进接受态集合」的 or（`k` 个里挑接受的那些）

theorem acceptBit_eval (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (hx : IsOneHotRow T k m x) :
    (acceptBit T k m M).eval x = true ↔ 行里的状态是接受态

theorem acceptBit_size_le (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    (acceptBit T k m M).size ≤ 10 * (k + 1)
```

### §4 打包成 `DagFamily` 接口

```lean
/-- 入口：`n` 位输入 → `RowW` 位行（每输出位一个 `Dag`）。 -/
noncomputable def initFam (T k m n : ℕ) : DagFamily (RowW T k m)
noncomputable def acceptDag (T k m : ℕ) (M : TM (Fin k) (Fin m)) : Dag
-- 都用 `DagBridge.ofCircuit` 嵌入；规模界顺手给
```

（`DagFamily` 在 `PvsNP.DagLayer`。）

## 4. 做不到怎么办

§2 / §3 若要不动，允许**把「输入位的读法」写成前提**（比如要求 `x.length = n`、`n ≤ T`），
但**必须点名**；不许把「初始行」写成凭空给定的函数而不给电路。

## 5. 明确不做

1. 不做中间层、不碰 `compS`
2. 不改任何已存在文件
3. 不碰自然证明

## 6. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**`TM` 的初始状态/接受态/输入符号映射各自叫什么（照抄）** + 哪条没交 + token
