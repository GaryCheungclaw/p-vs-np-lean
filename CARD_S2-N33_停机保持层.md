# CARD_S2-N33 —— 停机保持层（消掉 `hno` 假设）

日期：2026-12-01 11:15
前置：
- `PvsNP/StepsEval.lean`（`357768e`）：`eval_steps` / `eval_steps_center` / `WF_dagStepRow` / `headGuard_all`
- `PvsNP/LayerStep.lean`（`a6f5de7`）：`eval_dagStepRow`（**要 `¬ M.halted c`**）
- `PvsNP/TuringMachine.lean`：`M.step c = if M.halted c then c else …`、**`step_of_halted`**、`run_of_halted`
- `PvsNP/CircuitSim.lean`：`mux` 三件套
- `PvsNP/RowIO.lean`：`acceptBit`（状态段选接受态的大 or 写法，照它做 `haltBit`）

---

## 0. 为什么必须做这件事

`BridgeAssembly.polyTimeBridge_of_steps` 现在带一个假设：

```
hno : ∀ t < TB, ¬ M.halted (M.run t (M.init …))
```

它**不是**从 `DecidesInTime` 推得出来的（`haltsWithin x t` 说的是「在 t 刻停」，不是「首次停」），
但它又必须有，因为 `eval_dagStepRow` 要求停机前状态。

**正解不是加假设，而是把层电路本身改成「停机即保持」**：真机 `M.step` 在停机时就是恒等
（`step_of_halted` 已在 `TuringMachine` 里）。所以做一层 `mux`：
「这一行是不是停机行」→ 是就原样输出，不是就走步进电路。
这样 `hno` 直接消失，而且与 `M.step` 的语义**逐点一致**。

**只新建 `PvsNP/HaltHold.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/HaltHold.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 800 行。**别整文件回读，只看错误行。**

## 2. 要交的五块

### §1 停机信号

```lean
/-- 行的状态段落在接受态或拒绝态时为真。 -/
noncomputable def haltBit (T k m : ℕ) (M : TM (Fin k) (Fin m)) : Circuit (RowW T k m)
theorem haltBit_eval (hx : IsOneHotRow …) :
    (haltBit T k m M).eval x = true ↔ 行的状态是 M.accept 或 M.reject
theorem haltBit_size_le : … ≤ 10 * (k + 1)
```

（照 `RowIO.acceptBit` 的写法：状态段各位的大 `or`，只是把「= accept」换成「= accept ∨ = reject」。）

### §2 保持层

```lean
/-- 停机就恒等，否则走步进层。 -/
noncomputable def dagStepRowH (T k m : ℕ) (M : TM (Fin k) (Fin m)) : DagFamily (RowW T k m)
-- 每位 i：`mux haltBit (var i) (dagStepRow 的第 i 位)`
theorem WF_dagStepRowH : WF (dagStepRowH T k m M)
```

### §3 语义（**核心**）

```lean
/-- **无前提**：任意配置（含停机）都成立。 -/
theorem eval_dagStepRowH (T k m : ℕ) (M) (c : Cfg (Fin k) (Fin m)) (h : Fin (2*T+1))
    (hg : HeadBitEval.headGuard (2*T+1) h (方向)) :
    (dagStepRowH T k m M).eval (toRowB T M h c)
      = some (toRowB T M (…新头…) (M.step c))
```

停机情形：`M.step c = c`（`step_of_halted`），新头 = 旧头（停机不改头）。
这要求 `mux` 的语义把 `haltBit` 的结果喂对，**注意 `haltBit.eval` 在非 one-hot 行上无意义**，
所以语义定理要吃 `IsOneHotRow (toRowB …)`（`toRowB_isOneHot` 无条件给）。

### §4 重跑 T 层（**不要带 `¬halted`**）

```lean
theorem eval_stepsH (T k m TB : ℕ) (M) (c) (h₀ : Fin (2*T+1))
    (hlo : TB ≤ h₀.val) (hhi : h₀.val + TB ≤ 2*T) :
    (iterateS (dagStepRowH T k m M) TB).eval (toRowB T M h₀ c)
      = some (toRowB T M (headTraj …) (M.run TB c))
theorem eval_stepsH_center (T k m TB) (M) (c) (hTB : TB ≤ T) : … ⟨T⟩ …
```

归纳用 `run` 的递推（`run (n+1) = M.step (run n)`），头轨迹用 `TapeWindow.headTraj`，
`hg` 由 `headGuard_all` 提供（注意：`headGuard_all` 原来是对 `¬halted` 的步给出的？
**先 grep 确认**；若它依赖 `¬halted`，就写一个「停机时头不变 ⇒ 界仍成立」的分支）。

### §5 接回总装

```lean
/-- 把一个 `StepsSimulates`（旧层）换成 `StepsSimulatesH`（保持层）。 -/
def StepsSimulatesH (k m : ℕ) (M : TM (Fin k) (Fin m)) (T : ℕ) : Prop := …
```

**只要定义 + 从 `eval_stepsH_center` 推出的实例**，不改 `BridgeAssembly`。

## 3. 明确不做

1. 不改 `StepsEval.lean` / `BridgeAssembly.lean` / `LayerStep.lean`
2. 不证 `hK` 那条算术（另一张卡）
3. 不碰屏障

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§3 的最终陈述抄一遍** + `headGuard_all` 是否依赖 `¬halted`（必须答）+ token
