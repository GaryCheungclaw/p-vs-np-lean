# CARD_S2-N22 —— 补最后一块语义：`eval_outHeadBit`（头位置段）

日期：2026-12-01 10:30
前置：`PvsNP/CircuitOneHot.lean`（`579f8fc`）、`PvsNP/TapeWindow.lean`（`f132490`）、`PvsNP/CfgRowMove.lean`（`dcc90ad`）

---

## 0. 缺什么

`CircuitOneHot` 交了 `eval_outStateBit`（状态段）和 `eval_outCellBit`（格子段），
**只有 `eval_outHeadBit`（头位置段）没交**。这是「电路算一步 = 真机走一步」的最后一块。

N17 已经把窗口改成**绝对位置 + 显式头位置 `h`**，所以头段的语义现在是干净的：
「输入行里头的绝对位置是 `h`，方向是 `d`，输出行里头在 `h+d`」。

**只新建 `PvsNP/HeadBitEval.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/HeadBitEval.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 500 行。

## 2. 要交的三条（按顺序）

先 grep 看 `CircuitOneHot` 里 `outHeadBit` / `prevHead` / `headSymEq` / `headSymbolAt` / `IsOneHotRow`
的**实际定义与陈述**，再动手。

### §1 至多一个真

```lean
theorem eval_outHeadBit_atMostOne (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) :
    ∀ p q : Fin (2 * T + 1),
      (outHeadBit T k m M p).eval x = true → (outHeadBit T k m M q).eval x = true → p = q
```

（不需要 `IsOneHotRow`：`prevHead` 给的位置唯一，所以这条应该无条件成立。）

### §2 one-hot 行上恰好一个真

```lean
theorem eval_outHeadBit_exists (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (hx : IsOneHotRow T k m x)
    (hh : ¬ M.halted …)   -- 按 `TM.halted` 的实际签名写；用行里的状态
    (hint : …头不在窗口边界…) :    -- `prevHead` 要求 `h+d` 仍在窗内；用 N13 的 `headTraj_interior` 口径
    ∃ p, (outHeadBit T k m M p).eval x = true
```

### §3 与真机对齐（**最重要**）

```lean
/-- 电路算出来的头位置 = 真机 `step` 之后的头位置（窗口坐标下）。 -/
theorem eval_outHeadBit_eq_stepHead (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h : Fin (2 * T + 1)) (hx : IsOneHotRow T k m (toRowB T M h c)) … :
    ∀ p, (outHeadBit T k m M p).eval (toRowB T M h c) = true ↔
      (… 新头位置 …) = p
```

「新头位置」用 `CircuitSim.stepHead`（N13 已说明它与 `TapeWindow` 用的是同一个函数）。
`toRowB` 在 `PvsNP.CfgRowMove`，它带显式 `h`。

## 3. 做不到怎么办

§3 如果卡在「一行里同时要状态和头位置两条信息」这类 plumbing 上，可以**降级**成：

```lean
/-- 头段的语义只依赖「状态一热 + 头下一格符号」两组位，不依赖格子段的其它位。 -/
theorem eval_outHeadBit_depends ... : ...
```

降级必须在汇报里点名，并写清缺哪个引理。

## 4. 明确不做

1. 不做层串联（`DagLayer` 卡在做）
2. 不改 `CircuitOneHot.lean` / `CfgRowMove.lean`
3. 不碰 DAG

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§3 是完整交还是降级**（必须点名）+ token
