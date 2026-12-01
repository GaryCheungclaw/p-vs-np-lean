# CARD_S2-N38 —— oracle 单调性 + `P^A ⊆ NP^A`

日期：2026-12-01 12:20
前置（先读，别通读）：
- `projects/frontier/p-vs-np-lean/SCOUT_代数化.md` §1 Q4（`OTM` 回答硬绑 `Bool`，`.wr` 出现 777 次）
- `PvsNP/Relativization.lean`：`OTM` 及 `.wr`
- 步骤一用过的那套：`grep -rn "OracleP\|codeOracle2" PvsNP/*.lean | head -20`

---

## 0. 为什么这张卡和 N37 完全独立

`S2-N37` 在做**代数**那一侧（多线性扩展、Möbius 反演、位编码接口）。
本卡做**机器**那一侧：oracle 机器的**单调性**和**最平凡的那条包含关系**。

侦察报告说了一句要紧的话：**oracle 单调性这个性质在仓库里 0 命中**。
没有它，代数化那条链上「换个 oracle 结论还在」这类话一句也写不出来。
这是纯地基活，和多项式一点关系都没有，所以可以并行。

**只新建 `PvsNP/OracleMono.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/OracleMono.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 600 行。**别整文件回读，只看错误行。**

## 2. 要交的三块

### §1 行为包含（**核心 1**）

先 grep 清楚 `OTM` 的字段：机器在哪、oracle 怎么被调用（`.wr` 的用法）、
「机器 `M` 在 oracle `A` 下接受 `x`」这件事现在**写成什么**（可能已经有 `accepts` / `run` 之类）。

```lean
/-- `A` 和 `B` 在机器 `M` 实际会问到的所有串上一致 ⇒ 两个 oracle 下 `M` 的行为一样。 -/
theorem otm_congruent ...
```

要点：不做「全域相等」这种强的，做**只在询问串上相等**的版本（弱、但正是有用的那个）。

### §2 `P^A ⊆ NP^A`（**核心 2**）

```lean
/-- 确定性机器是 `NP` 的特例：同一个 oracle 下，`P^A ⊆ NP^A`。 -/
theorem P_oracle_subset_NP_oracle (A : …) : …
```

**注意**：这条在真实数学里是平凡的（见证就是空串、或者唯一路径），但形式化里取决于
`NP` 在你们仓库里是怎么定义的（是否存在「见证」结构、是否 `P ⊆ NP` 已经证过）。
**先 grep `P ⊆ NP` 的实际写法**：
- 如果已有 `P_subset_NP`，直接搬成 oracle 版
- 如果没有，就先看 `NP` 的定义，只要能把「P 的机器」包装成「NP 的机器」，这条路就是对的

**如果 `NP` 在仓库里的定义让 oracle 版写不出来**（比如 `NP` 的定义里硬绑了「无 oracle」的机器），
**立刻停手回报**，别硬造 —— 那说明要改地基，属于要我先拍板的事。

### §3 一个诚实的边界（**必交**）

```lean
/-- 反方向不成立（不许假装）：`NP^A ⊆ P^A` 不是无条件真命题，这只是一个「未证」的陈述。 -/
-- 写成一个 `Prop` 定义，不是定理：
def NP_oracle_subset_P_oracle (A : …) : Prop := …
```

**这条必须写成 `def`（命题），不许写成 `theorem`。** 写不出来就别写，但要说明为什么。

## 3. 明确不做

1. 不碰多项式 / 多线性扩展（那是 N37）
2. 不碰代数化屏障本身
3. 不改任何已存在文件

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**`NP` 在仓库里的实际定义抄一遍** + §2 交没交（若没交，说清卡在哪）+ token
