# CARD_S2-N30 —— T 层 = 真机跑 T 步（桥的最后一块）

日期：2026-12-01 11:00
前置：
- `PvsNP/LayerStep.lean`（`a6f5de7`）：**`eval_dagStepRow`（整行版，一层 = 一步）**
- `PvsNP/DagLayer2.lean`（`1d451b9`）：**`compS` / `eval_compS`（完整语义）/ `iterateS` / `eval_iterateS` / `WF` / `comp_WF` / `WF_iterateS`**
- `PvsNP/TapeWindow.lean`（`f132490`）：`stepHead` / `headTraj` / `head_in_window` / `window_sufficient` / `headTraj_bounds`
- `PvsNP/DagLayer.lean`：`dagStepRow`
- `PvsNP/DagBridge.lean`：`ofCircuit`

---

## 0. 目标

```lean
/-- **T 层电路 = 真机跑 T 步**：从行编码出发，迭代 `T` 层，得到第 `T` 步的行编码。 -/
theorem eval_steps (T k m : ℕ) (M : TM (Fin k) (Fin m)) (TB : ℕ)
    (c : Cfg (Fin k) (Fin m)) (h : Fin (2 * T + 1))
    (hhalt : ∀ t < TB, ¬ M.halted (M.run t c))
    (hguard : ∀ t < TB, HeadBitEval.headGuard (2 * T + 1) (头轨迹 t) (方向 t))  -- 形状按实际写
    :
    ((DagLayer.dagStepRow T k m M).iterateS TB).eval (CfgRowMove.toRowB T M h c)
      = some (CfgRowMove.toRowB T M (头轨迹 TB) (M.run TB c))
```

**头轨迹/方向**：`TapeWindow` 里有 `headTraj` 之类的东西，`grep` 确认它的实际定义，**直接用它**，
别自己另造一套坐标。目标是把 `hguard` 从窗口界推出来（见 §3），而不是当假设塞进去。

**只新建 `PvsNP/StepsEval.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/StepsEval.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 700 行。

## 2. 结构（按这个顺序）

### §1 `dagStepRow` 良构（**先做这个，否则 `eval_iterateS` 用不了**）

```lean
theorem WF_ofCircuit {n : ℕ} (C : Circuit n) : WF (DagBridge.ofCircuit C 的那一族)
theorem WF_dagStepRow (T k m : ℕ) (M : TM (Fin k) (Fin m)) : WF (DagLayer.dagStepRow T k m M)
```

`WF` 在 `PvsNP.DagLayer2`（注意命名空间）。`ofCircuit` 的门表是后序，`.gate` 应该天然指向更早的门；
如果 `ofCircuit` 的编码不是这样，**立刻停手回报**（那是 N16 的模型问题，不该你绕过）。

### §2 单步的 Kleisli 形式

```lean
theorem stepRow_eval_some ... :
    (DagLayer.dagStepRow T k m M).eval (toRowB T M h c)
      = some (toRowB T M (stepHead (2T+1) h d) (M.step c))
```
直接由 `LayerStep.eval_dagStepRow` 转（注意它返回 `= some …`，`Option` 语义下 `bind` 一步就出）。

### §3 头永远不贴边界（**关键前提，要证出来**）

从 `TapeWindow` 的引理推：
```lean
theorem headGuard_all (T : ℕ) (h₀ : Fin (2*T+1)) (hh₀ : h₀.val ≤ T)
    (…轨迹 …) (t : ℕ) (ht : t ≤ T) : headGuard (2*T+1) (轨迹 t) (方向 t)
```
思路：起点 `h₀ ∈ [0, T]`，窗口 `[0, 2T]`，走 `T` 步最多到 `T` 或 `-T` ⇒ 仍在 `[0,2T]` 内，
且**不贴两端**（左移要求 `h ≠ 0`、右移要求 `h + 1 < 2T+1`；只要 `h ∈ (0, 2T)` 就够，起点 `h₀ ≤ T` 走 `t ≤ T` 步不可能到边界）。
用 `TapeWindow.headTraj_bounds` / `head_in_window`，别手推一遍。

### §4 归纳（**主定理**）

对 `TB` 归纳，用 `eval_iterateS` + `stepRow_eval_some` + `§3`。
注意 `iterateS` 的定义方向：`iterateS F (n+1) = compS (iterateS F n) F`（`F` 在前），
所以归纳时 `(iterateS stepFam (n+1)).eval x = (stepFam.eval x).bind ((iterateS stepFam n).eval)`
（按 `eval_compS` 的实际形状写，别凭记忆）。

## 3. 能不能降级

**§1 和 §4 不许降级。** §3 如果只能拿到「头在窗内但不保证不贴边」，允许把
「起点 `h₀ ≤ T` 且 `TB ≤ T`」写成显式前提（这是后面 I/O 的真实情形：头从 0 格出发，跑 `n^k ≤ T` 步），
但必须点名说明差在哪一步。

## 4. 明确不做

1. 不碰 `P` / `PPoly` / 屏障 / 自然证明
2. 不改任何已存在文件
3. 不做入口（`RowIO` 已有）和总装（下一张卡）

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§1 `WF_ofCircuit` 交没交**（必须点名）+ **§3 降级了没** + token
