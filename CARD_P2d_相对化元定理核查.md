# CARD P2d · 相对化屏障「元定理」到底证了没有（核 `RelativizationBarrier.lean`）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟，这条是**核对 + 补陈述**，不是从零造
- 新文件 `PvsNP/RelativizationAudit.lean`

## 1. 背景
P2c（`d0262a0`）的 docstring 里写了：
> 「相对化论证不足以解决 P vs NP」这句元语句的展开在 `RelativizationBarrier.lean`，不在本定理内。

**现在要核实这句话是不是真的。** 如果那个文件其实只是把 `bgs_separation` 重述一遍，
那就是我在文档里留了一句没兑现的承诺，必须改。

## 2. 任务
### 2.1 先审计（报告里必答）
grep `RelativizationBarrier.lean`，逐条回答：
1. 它有没有**形式化的「相对化证明」这个概念**？（比如 `RelativizingProof`、`Relativizes`）
2. 有没有「若存在相对化证明则对所有 oracle 成立」这条**全称**定理？
3. 有没有「所以不存在相对化证明」的**逆否结论**？
4. 还是只是把 `bgs_separation` 换个名字？

### 2.2 再动手（按审计结果二选一）
- **若真有元定理**：在新文件里把它与 `barrier_relativization` 的关系写清（alias + docstring），
  并给一条「元定理 ⇒ 无相对化证明」的显式推论。
- **若只是重述**：在新文件里**诚实地**写一个 `RelativizationAudit` 的结论性注释块 + 一条
  **可证的最强结论**（例如：`bgs_separation` 的逆否用法的形式化版本，能证多少证多少），
  并把 `BarrierSummary.lean` 里那句承诺的正确表述**写在报告里**，我据此改文档。

### 2.3 硬要求
- **不许为了圆文档而造定理**
- 若某概念（如「相对化证明」）在库里没有形式化，**明说没有**

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改 `BarrierSummary.lean` / `RelativizationBarrier.lean`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.RelativizationAudit` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 18 行）
首句：`RelativizationBarrier.lean` 到底有没有形式化的元定理（有 / 只是重述）。
然后 2.1 四问逐条答、新文件证了什么、`BarrierSummary` 那句话该怎么改、commit、行数、EXIT。
