# CARD A3 · 扩定义：让代数 oracle 能表达多长度层（最小扩展）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/AlgOracleExt.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/AlgOracleExt.lean`｜**25 分钟**
- 背景：A2 **证否**了 —— `upspace_not_in_image : ¬ ∃ p nbits m inst f, algOracleBit p nbits m f = upspaceOracle`（无条件）。
  原因很实在：`algOracleBit` 的 true 点被锁在单一长度层 `N = (m+1)·nbits`，而 `upspaceOracle` 的 true 点在长度上无界。
  所以 `alg_collapse_world_exists` 按**现定义**证实不了 —— 不是难，是定义太窄。本卡补「最小扩展」。

## 只读这几个
- `PvsNP/AlgImageUpspace.lean`（`upspace_not_in_image` / `algOracle_true_imp_length` / `upspace_true_unbounded`）
- `PvsNP/AlgCollapseInstance.lean`（`algOracleBit` / `AlgCollapseWitness`）
- `PvsNP/AlgStatement.lean`（`alg_collapse_world_exists`）

## 任务（120–170 行）

1. **最小扩展**：定义 `algOracleExt`，允许**一族**代数 oracle（每个长度层一个），
   即 `ℕ → (inst → Bool)` 或等价的「按长度分层」，而不是单一 `N`。
   写清这是**新定义，不改旧定义**（旧的 `algOracleBit` 原封不动，新定义只在不相交处用）。
2. **见证进得来（验收 1、2）**：
   ```lean
   theorem upspace_in_ext : ∃ e : AlgOracleExt, e.toOracle = upspaceOracle
   ```
   能证就证；证不动就给「每个长度层都能表达」的分层引理 + 拼装说明，如实标未完成。
3. **塌缩仍成立（验收 3）**：`alg_collapse_world_exists` 在**新定义**下的版本：
   ```lean
   theorem alg_collapse_world_exists_ext (…) : ∃ e, Collapse e
   ```
   能证就证（用 `bgs_collapse` + 验收 1）；证不动就只证「前提齐了，还差引用 bgs_collapse」并写明。
4. **数字**：`#eval`：分层后每个长度层的真值个数；`N=6` 那层 64 条 vs 旧定义只能一层；证至少一个 `≠`。
5. **口径（必须写）**：文件头写清「这是**扩定义后的新命题**，`BarrierSummary` 的旧口径不变；
   要改旧口径必须 Gary 拍板」。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；**不改任何已有文件**（`BarrierSummary` / `AlgStatement` 一律不动）
- 编译一过立刻 commit
- 🔴 不许把扩定义后的结论说成「原命题已证」；报告第一行必须写「原命题仍条件式，这是扩定义版」

## 判据
两条命令 EXIT=0；`upspace_in_ext`（或分层引理 + 未完成标注）；至少一个 `≠`

## 报告（≤ 9 行）
扩展定义成没成（首句）｜`upspace` 进得来没｜塌缩版证到哪｜数字｜
commit｜行数｜EXIT｜公理表
