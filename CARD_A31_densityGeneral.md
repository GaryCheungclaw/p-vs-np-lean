# CARD A31 · large 失败的一般化（从 n=200 单点 → 任意 n）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/NaturalDensityA31.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/NaturalDensityA31.lean`｜**20 分钟**
- ⚠️ **`PvsNP/NaturalProofs.lean` 是旧文件，绝不许动**；A29 的成果在 `NaturalProofsA29.lean`

## 背景（A29 只证了一个点）
- A29：`our_not_large` 在 `n = 200` 这一点上成立（满足数 0，因为 `2·200 = 400 > 324`）。
- 论文里不能写「n=200 时不 large」，得写「**对所有足够大的 n 都不 large**」，否则审稿人一句「你只查了一个点」就废了。

## 只读这几个
- `PvsNP/NaturalProofsA29.lean`（`Fast` / `descBits` / `typeFieldBits` / `our_not_large`）
- `PvsNP/GateAlphabet.lean`（`descBits t = 324` 的来源）

## 任务（90–130 行）

1. **阈值（验收 1）**：
   ```lean
   theorem fast_iff_small (n) : Fast n ↔ 2*n ≤ 324
   def threshold : ℕ := 162   -- 2·162 = 324
   theorem fast_vanishes : ∀ n, 163 ≤ n → ¬ Fast n
   ```
2. **计数上界（验收 2，核心）**：
   ```lean
   theorem fast_count_le (n) : 满足 Fast 的描述数 ≤ if n ≤ 162 then 324 else 0
   ```
   用「满足 Fast 的描述必须落在 `[0, 324]` 这段前缀里」来数；**不许用 `Finset.filter` 加 `decide` 大范围穷举**（`n` 到 200 时枚举不动），要用注入到 `Fin 325` 的显式映射。
3. **任意 n 的 not large（验收 3，核心）**：
   ```lean
   theorem not_large_all : ∀ n, 163 ≤ n → ¬ Large Fast
   ```
   或给出「密度 ≤ 325 / 2^{12n} < 1/2 对一切 n ≥ 1」这条更强的形式。
4. **数字**：`#eval`：`threshold = 162`、`2*162 = 324`、`2*163 = 326`；证 `(162:ℕ) ≠ 163`、`(324:ℕ) ≠ 326`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（`NaturalProofs.lean` 碰都别碰）
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 任意 `n` 证不动就报「卡在计数注入还是不等式」，**不许只写 `n=200`** 冒充一般
- 🔴 不许把 `Large` 的定义改成让结论自动成立

## 判据
两条命令 EXIT=0；`fast_vanishes` + `not_large_all`（或密度界）；`162 ≠ 163`

## 报告（≤ 9 行）
一般化成没成（首句）｜阈值｜计数用什么方法（注入/穷举）｜`not_large_all` 成没成｜数字｜
commit｜行数｜EXIT｜公理表
