# CARD A1 · 第三道屏障的关键缺口：`alg_collapse_world_exists`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/AlgCollapseInstance.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/AlgCollapseInstance.lean`｜**25 分钟**
- 这条线跟 Savitch 无关：它攻**步骤 2 的第三道屏障**（代数化）里唯一没证的那条 ——
  `alg_collapse_world_exists`（现在是条件式，所以整个代数化结论是「条件成立时」）。
  目标不是硬证它，而是**把它钉清楚**：要么给出一个真构造（小规模、机检），要么证明它按现在的定义**不可证/为假**（反例或定义漏洞）。

## 先读这几个（按顺序，别通读）
- `PvsNP/AlgStatement.lean`（`alg_collapse_world_exists` 的精确陈述、前提、定义）
- `PvsNP/BarrierSummary.lean`（第三道屏障现在的口径：条件式，写在哪个定理里）
- 需要时 `PvsNP/NaturalFinal.lean`（对照：自然证明那条线怎么处理「存在性」的）

## 任务（120–180 行）

1. **陈述解剖（先做，写进文件头）**：把 `alg_collapse_world_exists` 拆成
   「∃ 世界 / ∃ 代数化算子 / 满足条件 C1..Ck」三块，逐块写清现在有没有实例。
2. **两条路选一条做（验收 1）**：
   - **(A) 构造**：给小规模具体实例（如 2–3 个变量的代数化算子），机检「它确实满足 C」，从而命题有非平凡实例。
   - **(B) 否定**：证明按现在定义「不存在」，或证明「存在」与库内已有定理矛盾（那就是定义漏洞）。
   哪条能走通走哪条；两条都不通就**只做陈述解剖 + 精确列出缺哪块**（也算交付）。
3. **结论形态（验收 2、3）**：
   ```lean
   theorem alg_instance_exists : ∃ w : World, AlgOp w ∧ …      -- (A)
   -- 或
   theorem alg_world_contradiction : ¬ (∃ w, …)                -- (B)
   ```
   都不通就写 `def missing_piece : Prop := …` 并注释说明为什么没证。
4. **数字**：`#eval` 或 `decide`：具体算子在小规模上的值；证至少一个 `≠`（如两个世界的行为不同）。
5. **口径（必须写）**：文件头写清「本卡不改变 `BarrierSummary` 的结论；若走 (B) 且真发现矛盾，需要在报告里点名，不许自己改 BarrierSummary」。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（尤其 `AlgStatement.lean` / `BarrierSummary.lean`）
- 编译一过立刻 commit
- 🔴 对外口径：不许把「条件式」说成「已证」；这条线的结论若仍是条件式，报告第一行必须写「仍是条件式」

## 判据
两条命令 EXIT=0；(A) 实例或 (B) 否定或「解剖 + 缺块清单」三选一；至少一个 `≠`

## 报告（≤ 9 行）
走的哪条路（首句）｜结论是 实例/否定/仍条件式｜缺哪块｜数字｜
commit｜行数｜EXIT｜公理表
