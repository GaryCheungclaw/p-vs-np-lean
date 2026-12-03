# CARD A29 · 自然证明三条件：本构造满足哪两条

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/NaturalProofs.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/NaturalProofs.lean`｜**25 分钟**

## 背景（第二道屏障的骨架）
自然证明（Razborov–Rudich）三条：**constructive**（属性可在 `2^{n^ε}` 内判定）、**useful**（所有大 DAG 都不具有它）、**large**（随机函数以至少 1/2 概率具有它）。缺一条，屏障论证就不成立。

我们手里的东西（已 commit）：
- 门字母表 4 种、每门 12 位（A22）→ 描述长度可数
- 求值机 `n+1` 步（A21）→ 判定可在多项式步内做
- 截断 `2t+1`（A19）→ 只看到「窗口内」，这恰好是 **large 会失败**的地方

## 只读这几个
- `PvsNP/GateAlphabet.lean`（`GateTy` / `descBits`）
- `PvsNP/DagEval.lean`（`evalTM` / `eval_time_le`）
- `PvsNP/SpaceTimeTruncate.lean`（`windowCount` / `truncate_ok`）

## 任务（110–160 行）

1. **定义三条（验收 1）**：
   ```lean
   def Constructive (P : 属性) : Prop := ∃ c, 判定时间 ≤ c * (2^…)  -- 按实际能证的形态写
   def Useful (P : 属性) : Prop := ∀ D, 规模 D ≥ s → ¬ P D
   def Large (P : 属性) : Prop := 随机 DAG 满足 P 的概率 ≥ 1/2
   ```
2. **前两条给出证人（验收 2，核心）**：
   ```lean
   theorem our_constructive : Constructive 我们的属性
   theorem our_useful : Useful 我们的属性
   ```
   `useful` 用 A21 的求值步数 + A22 的描述长度算；**给具体常数**。
3. **第三条必须失败（验收 3）**：
   ```lean
   theorem our_not_large : ¬ Large 我们的属性
   ```
   或给出「随机 DAG 满足它的概率 ≤ 某个 < 1/2 的数」，并说清**为什么会失败**（因为只约束 `2t+1` 个格，随机 DAG 在窗口外随便取）。
4. **数字**：`#eval`：`descBits 1 = 324`、`2t+1` 在 `t=3` 是 7；证 `(324:ℕ) ≠ 0`、`(7:ℕ) ≠ 3`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 **不许把「我们的属性 large」证出来**——真要能证出来，说明我们的属性没在描述「算得快」，那是错的方向
- 🔴 概率部分证不动就退成「组合计数版本」（数满足/不满足的 DAG 个数），报清用了哪种

## 判据
两条命令 EXIT=0；`our_constructive` + `our_useful` + `our_not_large`（或精确的失败原因）

## 报告（≤ 9 行）
三条各是什么状态（首句）｜constructive 常数｜useful 常数｜large 为什么失败｜数字｜
commit｜行数｜EXIT｜公理表
