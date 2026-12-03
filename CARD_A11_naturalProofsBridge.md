# CARD A11 · 第二道屏障的桥：TM 时间 ⇒ DAG 规模

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/NaturalProofsBridge.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/NaturalProofsBridge.lean`｜**25 分钟**
- 背景：第二道屏障目前只有**定量版**，缺的那座桥是：
  「`M` 跑 `t` 步 ⇒ 它的计算 DAG 规模 ≤ poly(t)」，自然证明的规模下界才能对上时间下界。
  这条今天还没人碰过，本卡就做它。

## 只读这几个
- 自然证明相关文件：`grep -rn "natural" PvsNP/*.lean | head -20`，挑**一个**主文件读（只读）
- `PvsNP/BarrierSummary.lean`（第二道屏障现在的口径，只读）
- 若有 `DAG` / `Circuit` 定义的文件，读那一个（`grep -rn "def.*DAG\|structure.*Circuit" PvsNP | head`）

## 任务（110–160 行）

1. **抄陈述**：把「DAG 规模」「时间界」「自然证明的规模下界」在库里的精确定义抄进文件头。
2. **桥的定义（验收 1）**：给出「`M` 跑 `t` 步 ⇒ DAG 顶点数 ≤ `a * t + b`」的陈述，
   常数按库里实际结构定（每步一个顶点？还是每步两三个？**看源码**）。
3. **证明或精确差项（验收 2）**：
   ```lean
   theorem dag_size_of_runtime : … ≤ a * t + b
   -- 或
   theorem dag_size_of_runtime_of (h : …) : …
   ```
   顺手证个具体实例（`t = 10` 时顶点数），让数字落地。
4. **与屏障接（验收 3）**：写出「桥 ⟹ 定量版自然证明能升级成规模版」的条件链条，
   **不假装升级完成**。
5. **数字**：`#eval`：`t = 1..5` 的 DAG 顶点数（按你的构造）；证至少一个 `≠`（例如线性 vs 平方）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 不改任何已有文件
- 编译一过立刻 commit
- 🔴 桥证不出就只给陈述 + 实例 + 精确差项，不许说「第二道屏障已补完」

## 判据
两条命令 EXIT=0；`dag_size_of_runtime`（或精确条件）；至少一个 `≠`

## 报告（≤ 9 行）
桥证到哪（首句）｜常数怎么来的｜与屏障接上没｜数字｜
commit｜行数｜EXIT｜公理表
