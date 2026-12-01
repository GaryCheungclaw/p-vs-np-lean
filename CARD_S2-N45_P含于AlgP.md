# CARD_S2-N45 —— `P ⊆ AlgP`：不用 oracle 的机器，换什么 oracle 都一样

日期：2026-12-01 12:37
前置：
- `PvsNP/Relativization.lean`：`OTM extends TM`、`ostep`、`orun`、`oinit`、`unfold`、`asked`
- `PvsNP/Complexity.lean`：`P` 的定义（`TM` + 多项式时间）
- `PvsNP/AlgClasses.lean`（`d1442c8`）：`AlgP`
- `PvsNP/OracleMono.lean`（`6400d9d`）：`otm_congruent`
- `PvsNP/AlphaBridge.lean`：`OTM.mapSym`（换字母表）、`Reindex`（换状态名）——**看看能不能直接复用**

---

## 0. 要证什么

`P ⊆ AlgP`：**不用 oracle 就能算的语言，在代数化世界里照样算得出来。**

这句话听着像废话，但它是「代数世界至少包含原来的 P」的唯一保证。
没有它，后面任何「代数化世界里 P 变小了」的话都没有对照物。

**只新建 `PvsNP/AlgContainsP.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgContainsP.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 450 行。**别整文件回读，只看错误行。**

## 2. 分两步走，**先做第二步**

### §1（先做）oracle 无关性：机器不问，换 oracle 结论不变

```lean
/-- 若一条运行在 `t` 步内**从不进入 `ask` 状态**，那么 oracle 是 `A` 还是 `B` 完全无关。 -/
theorem orun_irrelevant_of_no_ask {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (A B : List Bool → Bool) (t : ℕ) (c : OCfg Q Γ)
    (h : ∀ n ≤ t, ((M.orun A n c).cfg.state ≠ M.ask)) :
    M.orun A t c = M.orun B t c
```

**做法**：对 `t` 归纳。每一步都在 `ostep` 里 `if c.cfg.state = M.ask` 那个分支被 `h` 否掉，
于是 `ostep A c = ostep B c = M.plain c`，两边同步。

> 这条比走 `otm_congruent` 更直接 —— `asked` 为空的前提不好直接给，用状态自证更稳。
> **如果你的归纳需要「A 和 B 同步」这个更强的不变式，就写成双归纳，允许。**

### §2（再做）把任意 `TM` 变成「永不问」的 `OTM`

```lean
/-- 状态加一个新鲜的不问状态：`Q ⊕ Unit`，新的 `ask` 取那个新鲜点，且没有任何转移指向它。 -/
noncomputable def otmOfTM {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (askNew yesNew noNew : Q) : OTM (Q ⊕ Unit) Γ
```

**关键**：把 `ask` 设成 `Sum.inr ()`，`step` 在 `Sum.inr ()` 上是自环（死状态），
正常转移只在 `Sum.inl q` 上跑。于是 `Sum.inr ()` **永远到不了**，§1 的前提成立。

⚠️ 先查 `AlphaBridge.lean` 里有没有现成的「状态重标号」构造（`Reindex`），**有就复用**，别重造。

### §3 结论

```lean
theorem P_subset_AlgP (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool) :
    P ⊆ AlgP p nbits m f
```

**如果 §2 的构造太重**（`TM.step` 的定义要重写一堆转移表，可能几百行），
**允许只交 §1 + 一条「若存在永不问的 `OTM` 计算同一语言，则它属于 `AlgP`」的条件版**，
并在汇报里点名缺口。**但 §1 必须交，且必须是真的状态归纳，不许偷懒。**

## 3. 做不到怎么办

- §2 需要 `TM.step` / `TM.init` 的完整字段访问，先 `grep -n "structure TM" PvsNP/Complexity.lean` 看清楚字段
- 如果 `TM` 的转移是 `δ : Q → Γ → ...` 这种函数形式，重标号可以用 `Sum.elim δ 常数` 一行搞定
- 别为了省事加假设 `h`；`h` 必须是证出来的（§2 的构造保证它）

## 4. 明确不做

1. 不改任何已存在文件
2. 不做 `AlgNP` 那边（`AlgP ⊆ AlgNP` 已经在 `AlgClasses` 里）
3. 不碰屏障

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§2 是复用 `Reindex` 还是重造** + **§3 是完整版还是条件版（必须点名）** + token
