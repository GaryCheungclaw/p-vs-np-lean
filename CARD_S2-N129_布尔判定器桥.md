# CARD S2-N129 · `evalDbl` 与 `dblB` 逐点一致（消除第三个双胞胎）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`cd6eeba`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 问题

现在有**两个可执行的布尔判定器**，都在判同一件事：

| 来源 | 定义 |
|---|---|
| `DblLoop.dblB adj n k u v` | k=0 查表，k+1 对 `List.range n` 做 `any` |
| `DblEval.evalDbl adj n k u v` | k=0 `decide (u=v ∨ v∈adj u)`，k+1 `any` |

N126 明确登记：「`evalDbl` 与 `dblB` 的逐点等价留作下一段」。**不补就是第三个双胞胎。**

## 2. 任务：新建 `PvsNP/DblBridge.lean`（100–180 行）

```lean
theorem evalDbl_eq_dblB (adj n k u v) : evalDbl adj n k u v = dblB adj n k u v
```

证明思路：对 `k` 归纳；`k = 0` 两边都是 `decide (u = v ∨ v ∈ adj u)`（先 `#check` 两边定义确认逐字相同或可 `simp`）；
`k+1` 两边 `List.any` 的谓词逐点相等（`IH`）。

### 附加（能证就证，证不出就说）
```lean
theorem evalDbl_iff_dblBdd : evalDbl adj n k u v = true ↔ DblBdd adj n k u v
theorem evalDbl_iff_dblT_of_le : …   -- 有 hbound 时接回 DblT
```

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/DblBridge.lean`；不改任何已存在文件（N127/N128 在写别的）
- 单独一次 commit；只 `git add` 自己那个文件
- 只跑 `~/.elan/bin/lake env lean PvsNP/DblBridge.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- ⚠️ 需要 `import PvsNP.DblEval` + `import PvsNP.DblLoop`。**如果 `import` 报找不到 olean**（别的线可能没落盘），先 `lake build PvsNP.DblEval PvsNP.DblLoop`（**只这两个模块**，这是本卡唯一授权的 build），再编本文件。

## 4. 形状别信我（今天第 23 次）

两边 `k = 0` 分支可能**不完全相同**（一个用 `decide`，一个查表 `if`）。
先 `#print DblLoop.dblB` 和 `#print DblEval.evalDbl` 看清楚，再定证明策略。
若真不一致（比如 `dblB 0` 少了「`u = v` 空游走」这一支），**那就是 bug**，照实报告并说明哪个对。

## 5. 汇报格式

1. commit + 行数
2. ① 逐点一致证了没有
3. `k = 0` 两边定义逐字比对结果（有没有实质差异）
4. 附加定理证了哪条
5. lean 退出码
6. 一句话：现在还有几个「判同一件事的实现」
