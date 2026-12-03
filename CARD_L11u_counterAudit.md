# CARD L11u · 深度计数器机制审计：`depthInc/depthDec` 到底怎么读写 k

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchCounterAudit.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchCounterAudit.lean`｜**25 分钟**
- 背景：L11r 结论——机器没有 k 字段，`descend` 也不读深度；
  但 L11p 发现 `depthInc/depthDec` **确实读带上的二进制计数器**（见 `SavitchRealTQBF2.delta`）。
  下一步要给 `descend` 加「k=0 → 基例」分支，**必须先搞清楚计数器现在的真实编码**。

## 只读这几个
- `PvsNP/SavitchRealTQBF2.lean`（`delta` 里 depthInc/depthDec 支）
- `PvsNP/SavitchDepthAlign.lean`（L11p 的四相单步）
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 对应两相，用于对照）
- `PvsNP/SavitchEnc13Shapes.lean`（enc13 对这两相的 arm）

## 任务（130–190 行）

1. **反推编码**：从 `delta13`（或 `delta`）两相的实际动作，写出计数器在带上的布局假设：
   几位？从哪一格起？`z0/z1` 表示 0/1？进位向左还是向右？`md`/`blankA` 起什么作用？
   用一个具体例子打出来（`#eval`，如 k=2 编码的格子序列）。
2. **行为定理（验收 1）**：
   ```lean
   theorem depthInc_one (…计数器编码 c_k…) : step 后编码 = c_{k+1}
   theorem depthDec_one (…c_k…) : step 后编码 = c_{k-1}（k>0）
   theorem inc_dec_roundtrip (…) : depthDec ∘ depthInc = id（在编码态上）
   ```
   进位传播至少证 1 个 case（如 `11…1 + 1` 的链式进位）。
3. **与 descend 的关系（验收 2）**：`descend` 支一格也不读计数器 → 给定理/`decide`：
   `descend_output_indep_of_counter`（改计数器内容不影响 descend 的转移）。
   这句就是「加分支」的落点：**分支必须放在 descend 或它前面一新相**。
4. **数字（必须有 `≠`）**：`depthInc=56+c / depthDec=60+c`；`#eval` 打；
   再给 `k=0 vs k=1` 的编码差异（格子数或某格值，`0 ≠ 1`）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchDepthAlign` + `PvsNP.SavitchRealTQBF2` + `PvsNP.SavitchEnc13Shapes`
- 不改任何已有文件；编码反推不准就写「编码不明，需 L11v 补」，不硬编

## 判据
两条命令 EXIT=0；inc/dec 各一条 + roundtrip；`descend` 不读计数器有定理；`56 ≠ 60`

## 报告（≤ 9 行）
计数器编码是什么（首句）｜inc/dec/roundtrip 成没成｜descend 独立性｜数字｜
commit｜行数｜EXIT｜公理表｜编码不明处
