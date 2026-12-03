# CARD A2 · 块③攻坚：`upspaceOracle` 是不是某个 `algOracleBit` 的像？

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/AlgImageUpspace.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/AlgImageUpspace.lean`｜**25 分钟**
- 背景：A1 把缺口收敛成一句话 —— `missing_piece ↔ alg_collapse_world_exists`，
  而 `bgs_collapse` 用的见证是 `upspaceOracle`，**没人证它在 `algOracleBit` 的像里**。
  本卡就攻这一句：`upspaceOracle` 能不能写成某个 `algOracleBit d w f`？

## 只读这几个
- `PvsNP/AlgCollapseInstance.lean`（`algOracleBit` / `AlgCollapseWitness` / `missing_piece_iff`）
- `PvsNP/AlgStatement.lean`（`alg_collapse_world_exists` 原陈述）
- `bgs_collapse` 的定义所在文件（先 `grep -rn "bgs_collapse" PvsNP | head`，只读那一个）

## 任务（110–170 行）

1. **先判断（写进文件头）**：`algOracleBit d w f` 的像有多大？`d/w` 位宽决定它只能表达多少种判定？
   `upspaceOracle` 需要多少位？**先把参数够不够算清楚**，再谈证。
2. **两条路（验收 1）**：
   - **(A) 证在像里**：给出具体 `d w f`，证 `algOracleBit d w f = upspaceOracle`（或至少在给定输入上逐点相等，够用即可，写清限定了什么范围）。
   - **(B) 证不在像里**：若像太小，给出**像的基数上界** + `upspaceOracle` 需要的区分度，得出不可能 → 这说明 `alg_collapse_world_exists` 按现定义**证实不了**，需要扩定义（写明扩哪里）。
3. **结论形态（验收 2、3）**：
   ```lean
   theorem upspace_in_image : ∃ d w f, algOracleBit d w f = upspaceOracle      -- (A)
   theorem upspace_not_in_image (…) : ¬ ∃ d w f, …                              -- (B)
   ```
   都不通就写「像的基数上界」定理 + 缺的引理清单。
4. **数字**：像的基数（如 `2^(d*w)` 具体值）、`upspaceOracle` 在几个点上取不同值；证至少一个 `≠`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（`AlgCollapseInstance.lean` / `AlgStatement.lean` / `BarrierSummary.lean` 一律不动）
- 编译一过立刻 commit
- 🔴 结论若仍是「需要扩定义」，报告第一行写「仍是条件式（+原因）」

## 判据
两条命令 EXIT=0；(A) 或 (B) 或「基数上界 + 缺件清单」；至少一个 `≠`

## 报告（≤ 9 行）
走的哪条（首句）｜像够不够｜结论口径（无条件/仍条件式+为什么）｜数字｜
commit｜行数｜EXIT｜公理表
