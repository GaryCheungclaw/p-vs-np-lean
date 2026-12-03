# CARD A25 · 第三道屏障收口包（主口径 ①：保留无界 upspace）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/RelativizationPackage.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/RelativizationPackage.lean`｜**20 分钟**
- ✅ **Gary 已拍板：主口径保留无界 `upspaceOracle`，`capOracle D` 族只作附录对照**（2026-12-03 13:55）

## 背景
- `bgs_collapse (hSlice : UpspaceSliceGap) : ∃ A, P^A = NP^A` —— 条件塌缩。
- 朴素版不可能：`¬∃ p nbits m inst f, algOracleBit … = upspaceOracle`（定义太窄）。
- 换任何界都救不回：`bounded_not_free : ∀ D, ¬ BoundedPresentation D`。
- 这三条现在是散的，要打成一个可引用的包，作为正文的「屏障」一节。

## 只读这几个（只读声明，不要通读）
- `PvsNP/AlgBarrierConditional.lean`（`bgs_collapse`）
- `PvsNP/AlgAskedVsSoft.lean` 或同族里 `¬∃ … upspaceOracle` 那条
- `PvsNP/AlgAW.lean` 或同族里 `bounded_not_free` 那条

## 任务（100–150 行）

1. **打包（验收 1，核心）**：
   ```lean
   structure RelativizationBarrier where
     collapse : UpspaceSliceGap → ∃ A, P^A = NP^A
     no_naive : ¬ ∃ (p nbits m inst f), algOracleBit p nbits m inst f = upspaceOracle
     no_bounded : ∀ D, ¬ BoundedPresentation D
   def relativizationBarrier : RelativizationBarrier
   ```
   三字段都指向已有定理（**重新证一遍也行，但要短**）。
2. **口径说明写成定理（验收 2）**：
   ```lean
   theorem main_scope : ¬ ∃ D, BoundedPresentation D
   ```
   即「主口径不换族」这句话有形式化对应物，不是嘴上说说。
3. **cap 族对照（验收 3，只写陈述不证强度）**：
   ```lean
   -- cap 族：换族后 PSPACE 半边掉成假设 hPS，强度未知
   theorem cap_family_drops_pspace (D) : ...
   ```
   如果原来的 cap 结果就是这个形态，把它引用进来并注明「附录用」；**不许声称 cap 族强度等于主口径**。
4. **数字**：`#eval`：三条定理的可判定实例各一个；证 `(1:ℕ) ≠ 2`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 三条里有一条引不进来（名字对不上/前提不符），**如实报哪条、差什么前提**，不许换一条弱命题顶替
- 🔴 不许把包写成「已证明 P≠NP」或「已去除该前提」

## 判据
两条命令 EXIT=0；`relativizationBarrier` 三字段齐 + `main_scope`；`1 ≠ 2`

## 报告（≤ 9 行）
包打没打成（首句）｜三条各自状态（引用/重证/引不进）｜`main_scope` 成没成｜数字｜
commit｜行数｜EXIT｜公理表
