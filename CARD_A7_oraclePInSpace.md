# CARD A7 · 攻 `P^PSPACE ⊆ PSPACE`：能不能用库里的模拟器直接做出来

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/OraclePInSpace.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/OraclePInSpace.lean`｜**22 分钟**
- 背景：A6 把两块归约成了三块，其中一块是 `P^PSPACE ⊆ PSPACE`（`OraclePInPSPACE`）。
  这条是「多项式时间带 PSPACE oracle 的机器，可以被 PSPACE 机器模拟」——
  库里已有 `PSPACE ⊆ OracleP` 的反向，正需要的是正向。本卡只攻这一条。

## 只读这几个
- `PvsNP/SavitchRelGap.lean`（`OraclePInPSPACE` 的精确陈述 / `PSPACE = P^PSPACE` 已证的一半）
- `PvsNP/OracleMachine.lean` 或 `OracleP` 定义所在文件（`grep -rn "def OracleP" PvsNP | head`）
- `PvsNP/PSpace.lean` 或 `PSPACE` 定义所在文件（同上，只读）

## 任务（100–150 行）

1. **抄陈述**：`OracleP`、`PSPACE` 的精确定义进文件头（谁带时间界、谁带空间界、oracle 怎么调）。
2. **思路两条，先写清再动手**：
   - **(S)** 模拟法：给 `PSPACE` 机器加「回答 oracle 询问」的能力，每次询问用 PSPACE 递归求解；总空间要算清楚（询问次数 ≤ 多项式时间，每次 ≤ 多项式空间，但**不能相乘**否则爆）。
   - **(T)** 若库里的 `Savitch` 规格侧结论够用（`specSpace_le_budget` 那一族），直接引用出一条链。
   写清选哪条、为什么，再动代码。
3. **验收 1、2**：
   ```lean
   theorem oraclePInPSPACE : OraclePInPSPACE            -- 全证
   -- 或
   theorem oraclePInPSPACE_of (h : …) : OraclePInPSPACE  -- 精确差项
   ```
4. **空间账（验收 3）**：显式给出「询问次数 × 单次空间 ≤ 预算」这一步到底成不成立；
   若不成立（乘积爆），**如实写出爆炸量级**，这是本卡最有价值的输出之一。
5. **数字**：`#eval`：某个具体实例的询问次数与单次空间；证至少一个 `≠`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 不改任何已有文件
- 编译一过立刻 commit
- 🔴 口径：证不出就写「差哪一步」，**不许用「显然」跳过空间账**

## 判据
两条命令 EXIT=0；`oraclePInPSPACE` 或精确差项；至少一个 `≠`

## 报告（≤ 9 行）
走哪条思路（首句）｜成了没｜空间账结论（乘积爆不爆）｜数字｜
commit｜行数｜EXIT｜公理表
