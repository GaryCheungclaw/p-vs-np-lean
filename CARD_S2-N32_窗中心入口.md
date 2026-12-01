# CARD_S2-N32 —— 窗中心版入口（头在 `T`，不是 0）

日期：2026-12-01 11:02
前置：
- `PvsNP/RowIO.lean`（`5fac0f5`）：`initCfg` / `initRow`（头在 0）/ `initRowCirc` / `initRowCirc_eval` / `initFam`
- `PvsNP/StepsEval.lean`（`357768e`）：**`eval_steps_center`**（起点 = 窗中心 `⟨T⟩`、`TB ≤ T`）
- `PvsNP/CfgRowMove.lean`（`dcc90ad`）：`toRowB` / `cfgCellB` / `toRowB_isOneHot`

---

## 0. 问题（一句话）

`RowIO.initRow` 把头发在 **0 格**，而 `StepsEval.eval_steps_center` 要求头发在**窗中心 `T`**。
两者对不上：头在 0 时第一步左移就撞墙。
修法不是改 `RowIO`，而是**再给一套窗中心版**（头在 `T`，窗口覆盖 `[-T, T]`）。

**只新建 `PvsNP/RowCenter.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/RowCenter.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 600 行。

## 2. 做法

`RowIO` 的所有引理都是照 `toRowB` 写的，换成 `⟨T⟩` 后**大部分能照抄**。
先把 `RowIO.lean` 里 `initRow*` / `initRowCirc*` / `initFam*` 那几段读一遍（只读这几段，别整文件），
然后按下面的形状重写一遍。

### §1 行

```lean
noncomputable def initRowC (T k m : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool) :
    Fin (RowW T k m) → Bool :=
  CfgRowMove.toRowB T M ⟨T, by omega⟩ (RowIO.initCfg M x)

theorem initRowC_eq_toRowB …
theorem initRowC_isOneHot …                       -- 应该无条件
theorem initRowC_cellAt (p : Fin (2*T+1)) :
    -- p < T ⇒ 空白；p ≥ T ⇒ 第 (p - T) 个输入位（越界则空白）
theorem initRowC_stateAt / initRowC_headAt        -- 头段只有 T 位为真
```

### §2 输入电路

```lean
noncomputable def initRowCircC (T k m : ℕ) (n : ℕ) (i : Fin (RowW T k m)) : Circuit n
theorem initRowCircC_eval (x : Fin n → Bool) (i) :
    (initRowCircC T k m n i).eval x = initRowC T k m M (List.ofFn x) i   -- 无前提
theorem initRowCircC_size_le : (initRowCircC …).size ≤ 10 * (T + 1) * (m + 1)
```

### §3 族

```lean
noncomputable def initFamC (T k m n : ℕ) (M) : DagFamily (RowW T k m)
theorem initFamC_evalBit / initFamC_size_le
```

### §4 出口不需要新版

`RowIO.acceptBit` 只读状态段，与头位置无关。
**但要交一条桥**，把「状态段」这件事说清楚：

```lean
theorem acceptBit_eval_rowC (T k m : ℕ) (M) (c : Cfg (Fin k) (Fin m)) (h : Fin (2*T+1))
    (hx : IsOneHotRow T k m (toRowB T M h c)) :
    (RowIO.acceptBit T k m M).eval (toRowB T M h c) = some (c.state == M.accept)
```

（`RowIO.acceptBit_eval_toRowB_bool` 应该已经是这个，**能直接引用就引用，别重证**。）

## 3. 明确不做

1. 不改 `RowIO.lean`
2. 不碰 `iterateS` / 总装（`S2-N31` 在做；它要用你的 `initFamC`）
3. 不碰屏障

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**`initRowC_cellAt` 的实际陈述抄一遍**（我要核对「p < T 是空白、p ≥ T 是第 p−T 位」）+
哪条没交 + token
