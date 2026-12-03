# CARD S2-N114 · 第二步收口：三道屏障的总账（一个文件 + 一份状态文档）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`31231a2`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 任务：把第二步收口，两个产出

### 产出 A：`PvsNP/SecondStepLedger.lean`（150–250 行）

这个文件**不证新数学**，只做「总账」：import 三道屏障的代表性模块，把它们的头条定理
用 `#check` 能过的形式并排列出来，并证几条**把它们接起来**的平凡小定理。

必须包含：

```lean
-- ① 相对化
#check @PvsNP.bgs_separation                                   -- ∃ B, P^B ≠ NP^B（无条件）
#check @PvsNP.exists_collapse_of_sliceGap                      -- 有前提
#check @PvsNP.pspace_subset_OracleP_unconditional_final        -- 无条件

-- ② 自然证明
#check @PvsNP.NaturalFinal.natural_barrier_dag_closed
#check @PvsNP.NaturalMinimal.natural_barrier_dag_minimal
#check @PvsNP.NaturalMinimal.strict_weaker_counterexample

-- ③ 代数化
#check @PvsNP.AlgBarrierConditional.algebrization_barrier_of_one_alg_world
#check @PvsNP.AlgWorldSeparation.AlgebrizingPos
#check @PvsNP.AlgWorldSeparation.algebrizing_not_impl_relativizing_trivially
```

再加 3 条**连接定理**（都要真证，不许只 `#check`）：

1. `relativization_gives_alg_collapse_free`：从 `bgs_separation` 直接得「相对化无法分离」（按实际能写出的形状）
2. `natural_barrier_excludes_poly_test`：从 `natural_barrier_dag_minimal` 得「任何一层数据 + 安全 ⇒ 矛盾」的对外版
3. `alg_barrier_needs_alg_world`：把 `AlgCollapseWitness` 的必要性写成一条 `¬` 命题

⚠️ **三条连接定理必须真证**。证不出就照实说，把该条降级成 `#check` + 注释，**不许编**。

### 产出 B：`SECOND_STEP_STATUS.md`（新文件，150–250 行）

内容必须**逐条对应机检结果**，不许写漂亮话。结构：

```
## 第一步（闭合塌缩定理）— 状态
## 第二步 · ① 相对化 — 状态 / 已证 / 缺口（具名）
## 第二步 · ② 自然证明 — 状态 / 已证 / 缺口
## 第二步 · ③ 代数化 — 状态 / 已证 / 缺口
## 今天新发现的缺陷清单（每条带文件:行 + 机检定理性）
## 不许对外说的三句话（虚假声称黑名单）
```

「不许对外说的三句话」至少包括：
- 不能说「证明了代数化屏障」（只有条件式）
- 不能说「解释器总时间多项式」（只有每步多项式，`no_unconditional_polynomial`）
- 不能说「`Algebrizing_not_impl_relativizing` 是成果」（三行可证）

## 2. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/SecondStepLedger.lean` 和 `SECOND_STEP_STATUS.md`；**不改任何已存在文件**
- 单独一次 commit，只含这两个文件
- 先 `ls PvsNP/*.lean | grep -c` 确认你引用的定理名存在；**名字错一个就整条编译失败**，不要靠猜
- 只跑 `~/.elan/bin/lake env lean PvsNP/SecondStepLedger.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- 文档里每个数字/定理名必须来自实际代码，**引不到的就不写**

## 3. 汇报格式

1. commit + 两个文件行数
2. 三条连接定理：证成了哪几条，没证成的那条为什么
3. lean 退出码
4. `SECOND_STEP_STATUS.md` 里「今天新发现的缺陷」几条，分别是什么
5. 一句话：第二步现在是「收口」还是「还差一件」，差哪件
