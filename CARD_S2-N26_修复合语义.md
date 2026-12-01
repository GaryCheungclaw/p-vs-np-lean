# CARD_S2-N26 —— 修 `DagFamily.comp` 的语义错误（缺门表后移）

日期：2026-12-01 10:40
前置：`PvsNP/DagLayer.lean`（`d4b815c`，**语义有 bug**）、`PvsNP/DagLayerEval.lean`（`7a0faf3`，反例已机检）

---

## 0. bug 是什么（已机检，不许绕过）

`DagLayer.toDag` 把各位门表**直接拼接**（`flatMap`），没有按 `offset i` 做 `DGate.shift`。
于是位内部的 `.gate j` 引用会指到**前面几位**的门上。

反例（`DagLayerEval.eval_comp_counterexample`，`decide` 核验）：
`N = 2`，`F₁ = [const false, not(var 0)]`，拼接后 `not` 读到第 0 门（`false`），
第 1 位输出 `true`（应为 `false`）。**`comp` 求值是错的**，而 gate 全绿。

另外两处：
- `idFam.bits i = Dag.var 0`（不是 `var i.val`）⇒ `(idFam N).eval x` 是常函数 `fun _ => x 0`，
  只有 `N = 1` 才是恒等。
- 缺良构约束：`F₂` 某位的 `.gate j` 越界时，复合后可能「落到前缀门上」得到垃圾值。

**只新建 `PvsNP/DagLayer2.lean`。`DagLayer.lean` 保留不动（作为历史），下游全部改用新文件。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/DagLayer2.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 700 行。

## 2. 修法（三条）

### (a) 拼接时逐位后移

```lean
/-- 把一整族门表拼成一个大 `Dag`，第 `i` 位的门统一加 `offset i` 的偏移。 -/
def toDagS (F : DagFamily N) : Dag
-- 实现：`F.bits i` 的门表逐个 `DGate.shift (F.offset i)` 后拼接。
-- `DGate.shift` / `Src.shift` 在 `DagModel` 里已有。

theorem toDagS_size (F : DagFamily N) : (toDagS F).size = F.size   -- 后移不加门
```

### (b) 恒等层用 `var i.val`

```lean
def idFam2 (N : ℕ) : DagFamily N where bits i := Dag.var i.val
theorem eval_idFam2 (x : Fin N → Bool) : (idFam2 N).eval x = some x
```

### (c) 良构谓词（**关键**）

```lean
/-- 一族的良构：每一位的每个门，其 `.gate j` 都指向**已经写进去的**门。 -/
def WF (F : DagFamily N) : Prop
-- 建议形式：`∀ i, DagModel.WF (F.bits i)`，其中 `DagModel.WF` 你自己在这个文件里补
-- （递归遍历门表，按序号检查 `.gate j` 的 `j < 到目前累计的门数`）。

theorem comp_WF (F₂ F₁ : DagFamily N) (h₂ : WF F₂) (h₁ : WF F₁) : WF (F₂.compS F₁)
```

### (d) 完整语义（这次要的是无条件完整版）

```lean
noncomputable def compS (F₂ F₁ : DagFamily N) : DagFamily N    -- 用 toDagS
theorem size_compS_eq (F₂ F₁ : DagFamily N) : (F₂.compS F₁).size = N * F₁.size + F₂.size

/-- **完整语义**（在良构前提下，不再要接线账）。 -/
theorem eval_compS (F₂ F₁ : DagFamily N) (h₂ : WF F₂) (h₁ : WF F₁) (x : Fin N → Bool) :
    (F₂.compS F₁).eval x = F₂.eval (F₁.eval x)   -- 形状按 `Option` 语义写准

theorem eval_iterateS (F : DagFamily N) (hF : WF F) (n : ℕ) (x : Fin N → Bool) :
    ((compS 迭代 n 次).eval x) = (F.eval^[n] x)
```

### (e) 回归测试（**必须交**）

```lean
/-- 旧 bug 的那个反例，在新 `compS` 上**不再复现**：第 1 位必须算出 `false`。 -/
theorem compS_counterexample_fixed : … = some false
```

## 3. 明确不做

1. 不改 `DagLayer.lean` / `DagModel.lean`
2. 不碰真机 `TM` / `Cfg`
3. 不碰自然证明

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**`eval_compS` 是完整版还是仍带前提（必须点名）** + 回归测试结果 + token
