# CARD_S2-N13 —— 头不出窗：TM 带子局部性不变量

日期：2026-12-01 09:48
前置：`PvsNP/CircuitSim.lean` / 项目里的 `TM` / `Cfg`

---

## 0. 硬规则

1. 只新建 `PvsNP/TapeWindow.lean`，**不改任何已存在文件**。
2. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/TapeWindow.lean`。
   **禁止 `lake build` / `tools/gate.sh` / 全库。**
4. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
5. `git add` 只加新文件。预算 ≤ 550 行。

## 1. 这件事为什么必须有

「时间转电路」要跑 `T` 步，就得把带子截成 `2T+1` 格的窗口。这个截断只有在
**「跑 `T` 步之内头永远出不了窗」**成立时才是无损的。这条不变量平时被当成显然跳过，
但它一旦不成立，整座桥的语义就变了（读写越界 = 机器行为改变）。所以单独做一张卡。

## 2. 要交的定理

先 grep 确认 `TM` / `Cfg` 的实际字段名与 `step` 的签名（`PvsNP/RejectDecider.lean`）。

### §1 头的位移界

```lean
/-- 一步之内头最多移动一格。 -/
theorem head_step_le (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) (h : ¬ M.halted c) :
    someBound c.head (M.step c).head          -- 按 `Cfg` 的实际表示写：`Nat` 下标就写 `|x-y| ≤ 1`，
                                              -- 是 `List` 就写长度差 ≤ 1
```

### §2 `T` 步之后头仍在窗内

```lean
theorem head_in_window (M : TM (Fin k) (Fin m)) (T : ℕ) (c : Cfg (Fin k) (Fin m))
    (hinit : c.head = initialHead)  :                        -- 起始位置按实际表示写（最左 / 中间）
    (M.run T c).head ≤ T   ∨  (M.run T c).head …            -- 以「离起点偏移 ≤ T」的形式陈述
```

如果 `TM.run` 不存在，就先用 `Nat.iterate M.step`，或自己定义 `run`（**只在新文件里定义**）。

### §3 窗外格子不被改写

```lean
/-- 离起点超过 `T` 的格子，`T` 步内保持不变。 -/
theorem out_of_window_stable (M : TM (Fin k) (Fin m)) (T : ℕ) (c : Cfg (Fin k) (Fin m))
    (p : ℕ) (hp : …远离起点…) : (M.run T c).cell p = c.cell p
```

这条是**窗口截断合法性**的核心，语义上比 §2 更强（§2 可由它推出，但两条都交更保险）。

### §4 接给下一张卡用的口径

```lean
/-- 组合成一句：窗口 `2T+1` 格足够。 -/
theorem window_sufficient (M : TM (Fin k) (Fin m)) (T : ℕ) (c : Cfg (Fin k) (Fin m)) :
    …
```

---

## 3. 如果 `TM` 的现有 API 让 §3 很难写

**允许降级**：先只交 §1 + §2（头的位移界 + 头在窗内），把 §3 写成「未完成 + 缺哪个引理（一句话）」。
**不允许**为了让 §3 变简单去改 `TM` 定义或加公理。

## 4. 明确不做

1. 不碰电路、不碰 one-hot 编码（那是 `CircuitOneHot` 卡）
2. 不改 `P` / `PPoly`，不改 `NaturalBarrier` / `NaturalNoGo`
3. 不做多带机

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 + 降级了哪条（有就写）+ token
