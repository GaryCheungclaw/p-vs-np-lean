# CARD_S2-N48 —— 查询次数的账：`t` 步最多问多少个不同的串

日期：2026-12-01 12:43
前置：`PvsNP/Relativization.lean`：`unfold` / `QTree` / `.asked` / `ostep` / `orun`

---

## 0. 为什么需要

后面所有「两个 oracle 一致 ⇒ 机器行为一致」的论证，实际都要回答同一个问题：
**一次 `t` 步的运行，最多在多少个不同的串上查过 oracle？**

如果这个数是 `poly(t)`，那「在我会问的那 `poly` 个点上两个函数相同」就是一个**有限**的检查；
如果是指数，整个论证就崩了。现在的仓库里没有这个数。

**只新建 `PvsNP/AlgQueryBound.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgQueryBound.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 400 行。**别整文件回读，只看错误行。**

## 2. 要交的三块

### §1 一次运行里 ask 的次数（结构版）

`unfold` 是一棵 `QTree`：`.ask` 节点分两支、`.ret` 是叶子。定义

```lean
/-- 树里 `.ask` 节点的个数（每个 = 一次 oracle 查询）。 -/
def QTree.askCount : QTree → ℕ
```

（先 `grep -n "inductive QTree" -A 20` 看实际构造子，字段名别猜。）

然后：

```lean
/-- `t` 步内最多问 `t` 次。 -/
theorem askCount_unfold_le {Q Γ} [DecidableEq Q] (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ) :
    (M.unfold t c).askCount ≤ t
```

### §2 不同的串 ≤ 询问次数（**核心**）

```lean
/-- 不同的被问串的个数不超过询问次数。 -/
theorem card_asked_le_askCount … : (M.unfold t c).asked A).toFinset.card ≤ (M.unfold t c).askCount
```

（`asked` 现在的类型先查清楚：是 `Set` 还是 `Finset`；如果是 `Set`，用 `Set.Finite` 或
`Finset.image` 的写法。**不追求最强版本，先拿到 `≤ t` 这条**。）

### §3 结论（一句人话）

```lean
/-- `t` 步内最多 `t` 个不同的查询串：多项式时间机器只能看多项式多个点。 -/
theorem distinct_queries_le (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ) :
    -- 按 §2 的实际类型写出「不同查询串个数 ≤ t」
```

外加注释：**这就是 AW 里「oracle 只在多项式多个点上被检查」这句话的全部内容**，
不许写成复杂度定理。

## 3. 做不到怎么办

- 若 `asked` 的现有类型让「去重计数」很难写，**允许只交 §1（`askCount ≤ t`）**，
  并在注释里说明「不同的串 ≤ 询问次数」这一层留给下一步
- §1 不许省

## 4. 明确不做

1. 不改任何已存在文件
2. 不碰代数化那一套（`Alg*` 文件）
3. 不碰自然证明 / 桥

## 5. 汇报

行数 + commit + 定义/定理名 + 行号 + `#print axioms` 全量 +
**§2 交没交（没交说清卡在哪）** + token
