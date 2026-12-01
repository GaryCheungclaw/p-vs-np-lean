# CARD_S2-N23 —— `DagFamily` 复合与迭代的**语义**

日期：2026-12-01 10:33
前置：`PvsNP/DagLayer.lean`（`d4b815c`，结构与规模已交，**语义没交**）、`PvsNP/DagModel.lean`（`d5bddc4`）

---

## 0. 缺什么

N21 交了 `DagFamily` 的结构、`comp`、`iterate` 和全部规模界，但**一条语义都没交**。
没有语义，规模记账再漂亮也接不上真机。本卡补这一块，**不碰真机、不碰 `Cfg`**。

**只新建 `PvsNP/DagLayerEval.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/DagLayerEval.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 500 行。

## 2. 要交的四条

先看 `DagLayer` 里 `toDag` / `offset` / `outIdx` / `comp` / `idFam` / `iterate` 的**实际定义**，
以及 `DagModel` 里 `Dag.eval` / `Dag.evalFin` / `Dag.eval_compose` 的**实际陈述**（`eval_compose` 的右侧要一个 lookup 表，照它的形状喂）。

### §1 `comp` 的语义（**核心**）

```lean
theorem eval_comp (F₂ F₁ : DagFamily N) (x : Fin N → Bool) :
    (F₂.comp F₁).eval x = F₂.eval (F₁.eval x)   -- 形状对不上就写成「两边同时 some 且相等」
```

严格说应该是：`F₁.eval x = some y → (F₂.comp F₁).eval x = F₂.eval y`。
任一边是 `none` 时两边都 `none`。**按 `DagModel.eval_compose` 的实际形状写，别硬套。**

### §2 恒等层的语义

```lean
theorem eval_idFam (x : Fin N → Bool) : (idFam N).eval x = some x
```

### §3 迭代的语义

```lean
theorem eval_iterate (F : DagFamily N) (n : ℕ) (x : Fin N → Bool) :
    (F.iterate n).eval x = (F.eval^[n]) x
```

（`F.eval` 返回 `Option`，所以严格写应是 `(F.eval^[n]) x` 的 `Option` 迭代；按实际类型写。）

### §4 `size` 与 `sum` 的一致性（顺手）

```lean
theorem size_eq_sum_bits (F : DagFamily N) : F.size = ∑ j, (F.bits j).size
```

## 3. 做不到怎么办

`§1` 如果卡在 `Dag.eval_compose` 的 lookup 形状上（`f : ℕ → ℕ` 与 `offset/outIdx` 的对应），
允许**降级**成：

```lean
theorem eval_comp_apply (F₂ F₁ : DagFamily N) (x : Fin N → Bool) (j : Fin N) :
    ((F₂.comp F₁).bits j).eval (extend x) = (F₂.bits j).eval (extend (F₁.eval x 的某个分量))
```

降级必须点名，并写清卡在哪一步。

## 4. 明确不做

1. 不碰真机 `TM` / `Cfg` / `toRowB`（那是下一张卡）
2. 不改 `DagLayer.lean` / `DagModel.lean`
3. 不碰自然证明

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§1 是完整交还是降级**（必须点名）+ token
