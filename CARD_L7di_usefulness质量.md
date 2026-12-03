# CARD L7di · 把 usefulness 从「一个点」升级成「一段质量」：让 RR 链条真正合流

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（HEAD 应含 `f5d50b5`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/UsefulnessMass.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`f5d50b5`，270 行）
- ✅ `IsPRF`：ε = `(1/2)·2^(-c·n)`，非平凡（`prfEps_le_quarter`）
- ✅ `natural_gives_distinguisher`：能给出**一个点** `h ∉ C m` 被分开
- 🔴 **断点（原话）**：usefulness 给**点**，`IsPRF` 只约束 **key 平均**；`two_prfEps_lt_one` 说 2ε<1，故**单 key 逃出与 PRF 相容**
- 🔴 `NaturalAt.large` 字段仍未被消费（B.3 老问题）
- 文件头明写：不声称形式化 RR 屏障

## 任务（180–260 行）
1. **`UsefulDense`**：把 usefulness 从「∃ 一个 h 被分开」升级成「被分开的 h 有质量 ≥ δ」（相对均匀分布）
2. **从 largeness 推出 `UsefulDense`**：这是 `large` 字段第一次真正被消费（若推不出，**明说为什么**，这就是 B.3 的答案）
3. **`usefulDense_beats_prf`**：`UsefulDense`（δ > 2ε）⇒ 与 `IsPRF` 矛盾（这才是 RR 的合流点）
4. 若第 2 条推不出，把缺口写成一条具名假设 `UsefulFromLarge`，并给出「为什么 largeness 本身不够」的反例

### 硬要求
- **第 2 或第 3 条必须成一条**，两头顶空就等于没做
- `large` 字段若这次还是消费不了，**必须给出反例**，不许再留一句「尚未消费」
- δ 与 ε 的关系要显式，不许藏

## 判据
单文件 `lake env lean` + `lake build PvsNP.UsefulnessMass` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
第 2 还是第 3 条成（首句）、`large` 消费了没、δ 与 ε 的关系、commit、行数、EXIT、公理表。
