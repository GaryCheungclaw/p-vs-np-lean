# CARD_S2-N15 —— `Cfg` ↔ one-hot 行串 的编解码

日期：2026-12-01 10:01
前置：`PvsNP/CircuitOneHot.lean`（`579f8fc`）、`PvsNP/TapeWindow.lean`（`f132490`）

---

## 0. 硬规则

1. 只新建 `PvsNP/CfgCodec.lean`，**不改任何已存在文件**。
2. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/CfgCodec.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）：
   ```
   lake env lean -o .lake/build/lib/lean/PvsNP/CircuitSim.olean PvsNP/CircuitSim.lean
   lake env lean -o .lake/build/lib/lean/PvsNP/CircuitOneHot.olean PvsNP/CircuitOneHot.lean
   lake env lean -o .lake/build/lib/lean/PvsNP/TapeWindow.olean PvsNP/TapeWindow.lean
   ```
   **禁止 `lake build` / `tools/gate.sh` / 全库。**
4. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
5. `git add` 只加新文件。预算 ≤ 700 行。

## 1. 问题在哪

`CircuitOneHot` 已经证明「三段位函数在 one-hot 行上算对了状态/格子」。但那些引理说的是**位**，
不是**机器配置**。要把「真机跑一步」和「电路算一步」对上，必须有：

```
Cfg  ──toRow──▶  位串  ──stepRow(电路)──▶  位串  ──ofRow──▶  Cfg'
```

并且证明 `ofRow (toRow (step c)) = step c`。本卡只做编解码这一半，**不碰 `RowCirc`**（那是 `CircuitLayer` 卡的活）。

## 2. 要交的东西

先 grep 确认 `Cfg` 的实际字段（`PvsNP/RejectDecider.lean`）：项目里是 zipper 形式
（`state` / `left : List Γ` / `right : List Γ`，头在 `right` 头），**按实际字段写，别按记忆写**。

### §1 编：`Cfg → 位串`

窗口固定为「起点左边 `T` 格、头下一格、右边 `T 格」的顺序位置 `Fin (2T+1)`。

```lean
/-- 配置在某格上的符号（窗口内）。 -/
def cfgCell (T : ℕ) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) : Option (Fin m)

/-- `Cfg` 编成 one-hot 行位。 -/
noncomputable def toRow (T : ℕ) (c : Cfg (Fin k) (Fin m)) : Fin (RowW T k m) → Bool

theorem toRow_isOneHot (T : ℕ) (c : Cfg (Fin k) (Fin m)) (hT : 0 < T) :
    IsOneHotRow T k m (toRow T c)          -- 头必须在窗内，按 `Cfg` 的实际表示写成前提
```

### §2 解：`位串 → Cfg`

```lean
/-- 反解（把头固定在窗口中心附近；one-hot 段哪一位是 1 就取哪个）。 -/
noncomputable def ofRow (T : ℕ) (x : Fin (RowW T k m) → Bool) : Cfg (Fin k) (Fin m)
```

### §3 往返（**核心**）

```lean
/-- 合法配置 ⟹ `ofRow ∘ toRow = id`。 -/
theorem ofRow_toRow (T : ℕ) (c : Cfg (Fin k) (Fin m)) (...合法性前提...) :
    ofRow T (toRow T c) = c
```

### §4 与电路对接（**最有价值的一条**）

```lean
/-- 编解码在一步上可换：`toRow (step c) = 电路算出来的位串`。 -/
theorem toRow_step_eq_eval (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h : ¬ M.halted c) (...窗口前提...) :
    toRow T (M.step c) = fun i =>
      (if i = stateAt T k m … then (outStateBit …).eval (toRow T c) else …)
-- 具体形状按 `eval_outStateBit` / `eval_outCellBit` 的实际陈述写；
-- 目标只有一个：**逐位对上**。做不到就退成逐段对上（状态段对、格子段对），
-- 头位置段可以留说明（`eval_outHeadBit` 还没交，这是已知缺口）。
```

---

## 3. 明确不做

1. 不定义 `RowCirc`、不做层串联（`CircuitLayer` 卡的活）
2. 不改 `Circuit` / `TM` / `Cfg` 的定义
3. 不定 `P` / `PPoly`

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 + 哪条没做完和缺什么 + token
