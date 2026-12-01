# CARD_S2-N17 —— 移动步的格子段对齐（统一空白约定）

日期：2026-12-01 10:12
前置：`PvsNP/CfgRowCodec.lean`（`7ae4167`）、`PvsNP/CircuitOneHot.lean`（`579f8fc`）

---

## 0. 只做一件事

N15 交了三件完全体：`toRow_isOneHot`、`ofRow_toRow`、**状态段** `toRow_step_stateAt`。
没交的是：**左移 / 右移时「格子段」与 `outCellBit` 的逐位对比**，卡在空白约定不一致。

本卡就解决这个。**只新建 `PvsNP/CfgRowMove.lean`，不改任何已存在文件。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/CfgRowMove.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）：`CircuitSim` / `CircuitOneHot` / `TapeWindow` / `CfgRowCodec`。
   **禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 600 行。

## 2. 病根（N15 已经定位）

`CfgRowCodec.toRow` 把「窗口外」写成专用空白位 `blankBit m`（`CircuitOneHot` 的第 `m` 位），
但 `TM.move` 在右带为空、头继续右移时，新头填的是**真符号** `M.blank : Fin m`。
两边在 `p = T` 那格不等 ⇒ 逐位对比做不下去。

## 3. 解法：另立一套「Γ 内空白」的编码（在新文件里）

**窗口内每一格永远是 `Γ = Fin m` 的符号**，窗口外一律填 `M.blank`（真符号，不是第 `m` 位那个标记）。
一热仍用 `m+1` 位，但第 `m` 位**恒为 false**（保留位，不解码成任何东西）。

```lean
/-- 窗口第 `p` 格的符号：头在中心格 `T`。 -/
def cfgCellB (T : ℕ) (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) : Fin m

/-- 与 `CfgRowCodec.toRow` 同构，但窗外 = `M.blank`。 -/
noncomputable def toRowB (T : ℕ) (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    Fin (RowW T k m) → Bool

noncomputable def ofRowB (T : ℕ) (M : TM (Fin k) (Fin m)) (x : Fin (RowW T k m) → Bool) :
    Cfg (Fin k) (Fin m)
```

### 要交的四条

```lean
theorem toRowB_isOneHot ...      -- 必是 one-hot 行（第 m 位恒 false）
theorem ofRowB_toRowB ...        -- 往返恒等（左右各 ≤ T 格）
```

```lean
/-- **格子段逐位对齐（三种方向都要）**：
    `toRowB` 编码的「一步之后那一格」，等于 `outCellBit` 在 `toRowB` 上的求值。 -/
theorem toRowB_step_cell_stay  ...
theorem toRowB_step_cell_left  ...
theorem toRowB_step_cell_right ...
```

对 `.right` 的关键情形：右带为空 + 右移 ⇒ 新头是 `M.blank`、新右带是 `[]`，**这一步必须显式处理**，
不许靠「假设右带非空」绕过去；如果确实绕不过去，就把它作为**显式前提**写进定理并在汇报里点名。

### 有余力

```lean
theorem toRowB_step_stateAt ...   -- 状态段（N15 已有一条，这里是 `toRowB` 版）
```

头位置段**不做**（`eval_outHeadBit` 还没交，是已知缺口，写一句说明就行）。

## 4. 明确不做

1. 不改 `CfgRowCodec.lean` / `CircuitOneHot.lean`
2. 不碰 DAG、不碰 `P` / `PPoly`
3. 不证头的位移语义

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**「右带为空 + 右移」这一步到底怎么处理的**（必须单独说）+ 哪条没交 + token
