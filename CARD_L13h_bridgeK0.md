# CARD L13h · 正确性桥第一颗钉：机器 k=0 判定 ↔ 规格层 `Adj`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBridgeK0.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBridgeK0.lean`｜**25 分钟**
- 背景：规格层有 `reachZ 0 ⟺ Adj`（`SavitchSpecK1`），机器侧有接受判据 `halt_carry_iff`（L13c）
  和输入侧接受例（L13f）。**中间那条桥还没人搭**：机器接受 (u,v) 的进位 ⟺ 规格层 `Adj u v`。
  本卡只做 k=0，且**先做具体两例**，能全称则全称。

## 只读这几个
- `PvsNP/SavitchAcceptInit.lean`（`initAcc` / `acc_from_input` 11 步 39 / `rej_from_input`）
- `PvsNP/SavitchAcceptRun.lean`（`halt_carry_iff`）
- `PvsNP/SavitchSpecK1.lean`（`Adj` / `reachZ` / `reach_zero`）
- `PvsNP/SavitchGraphCode.lean`（如需要输入编码约定）

## 任务（110–170 行）

1. **两例（验收 1、2）**：
   ```lean
   theorem machine_adj_true  : <机器接受某对的进位 = z1> ∧ Adj <对应图> u v
   theorem machine_adj_false : <机器拒绝某对的进位 = z0> ∧ ¬ Adj <对应图> u v
   ```
   具体图/顶点自己定，**但 `Adj` 必须真算出来**（`decide`），不许写 `True`。
2. **桥（验收 3）**：尝试全称版
   ```lean
   theorem k0_bridge (…) : 机器接受 ⟺ Adj u v
   ```
   若全称版需要「输入编码 ↔ 图」的假设，就把它写成**显式前提**（`henc`），不要藏；
   证不动就只保留两例并写明缺什么。
3. **数字**：`#eval`：两例的停止步数（11 / 9）、终值（39 / 38）、`Adj` 布尔值；
   证 `(39:ℕ) ≠ 38`、`true ≠ false` 的实例化。
4. **口径**：文件头写清「本卡是 k=0 的桥，k>0 要走 `reachZ_succ` + 递归，不在此卡」。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面四个模块；不改任何已有文件
- 编译一过立刻 commit
- 不许把 `Adj` 写成恒真/恒假的占位；图必须具体且真算

## 判据
两条命令 EXIT=0；两例真证且 `Adj` 真算；`39 ≠ 38`

## 报告（≤ 9 行）
两例成没成（首句）｜全称版成/降级｜缺口是什么｜数字｜
commit｜行数｜EXIT｜公理表
