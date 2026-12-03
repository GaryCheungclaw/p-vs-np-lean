# CARD A34 · 自然证明屏障的收口包（和 A25 对称）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/NaturalProofsPackage.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/NaturalProofsPackage.lean`｜**18 分钟**
- ⚠️ **不许碰 `PvsNP/NaturalProofs.lean`（旧文件）**

## 背景
- A29（`NaturalProofsA29.lean`）：constructive ✓、useful ✓、**large ✗**
- A31（`NaturalDensityA31.lean`）：`not_large_all` 任意 `n ≥ 163`
- 现在三条散着。第三道屏障已经有 `RelativizationBarrier` 包（A25），第二道也要一个对称的包，论文里两条屏障才能并排写。

## 只读这几个
- `PvsNP/NaturalProofsA29.lean`
- `PvsNP/NaturalDensityA31.lean`
- `PvsNP/RelativizationPackage.lean`（照它的结构写，**但不要 import 它**，避免耦合）

## 任务（90–130 行）

1. **包（验收 1，核心）**：
   ```lean
   structure NaturalProofsBarrier where
     constructive : Constructive Fast
     useful : Useful Fast
     not_large : ∀ n, 163 ≤ n → ¬ LargeAt Fast n
   def naturalProofsBarrier : NaturalProofsBarrier
   ```
   三字段全引用已有定理，**一条都不重证**。
2. **结论句（验收 2）**：
   ```lean
   theorem no_natural_proof_for_Fast : ¬ (Constructive Fast ∧ Useful Fast ∧ Large Fast)
   ```
   由 `not_large` 直接推。注释写明：这说的是「我们的属性不够 large」，**不是**「不存在任何自然证明」。
3. **与主口径的关系（验收 3）**：
   ```lean
   theorem barrier_shape : (Constructive Fast ∧ Useful Fast) ∧ ¬ Large Fast
   ```
   一句话把「两条满足一条不满足」写成命题。
4. **数字**：`#eval`：`(162, 324, 326)`；证 `(162:ℕ) ≠ 163`、`(324:ℕ) ≠ 326`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 三条里有引不进来的，如实报名字和差什么前提，**不许换弱命题顶替**
- 🔴 注释里绝不许写「已证明自然证明方法不可能」——我们只证了**我们这个属性**不 large

## 判据
两条命令 EXIT=0；`naturalProofsBarrier` 三字段齐 + `no_natural_proof_for_Fast`；`162 ≠ 163`

## 报告（≤ 9 行）
包成没成（首句）｜三条各自引用状态｜结论句｜数字｜commit｜行数｜EXIT｜公理表
