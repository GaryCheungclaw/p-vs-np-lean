# CARD L13m · 归纳步骨架：`k` 层的桥 ⇒ `k+1` 层的桥（抽象层）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBridgeStep.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBridgeStep.lean`｜**20 分钟**
- 背景：k=0 的桥已无条件成立（L13k，`k0_bridge_uncond`，0 前提）。要往上走必须有**归纳步**。
  本卡先做抽象骨架：把「每层跑一圈、枚举 n 个中点、每个中点两次子调用」写成一个判定器，
  证它等价于 `reach`——即桥的归纳步是成立的，机器实现细节留到后面。

## 只读这几个
- `PvsNP/SavitchSpecGeneral.lean`（`reach` / `reachZ` / `reachZ_succ` / `reachZ_iff_path`）
- `PvsNP/SavitchBridgeK0Uncond.lean`（k=0 版形状，作基例参考）

## 任务（100–150 行）

1. **层判定器（抽象）**：
   ```lean
   def decideK (sub : Fin n → Fin n → Bool) (G : Fin n → List (Fin n)) (u v : Fin n) : Bool :=
     (List.finRange n).any fun w => sub u w && sub w v
   ```
2. **归纳步（验收 1、2）**：
   ```lean
   theorem decideK_correct {sub} (hsub : ∀ a b, sub a b = true ↔ reach G k a b = true) :
       decideK sub G u v = true ↔ reach G (k+1) u v = true
   ```
   （直接由 `reachZ_succ` 或 `reach` 的展开推；注意区分 `reach` 与 `reachZ`，别混。）
3. **与基例拼接（验收 3）**：
   ```lean
   theorem decideK_one (G u v) : decideK (fun a b => decide (Adj G a b)) G u v = true ↔ reach G 1 u v
   ```
4. **数字**：`#eval`：链 0→1→2 上 `decideK` 对图的两三个值；证 `(1:ℕ) ≠ 0`、`(2:ℕ) ≠ 1`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchSpecGeneral` + `PvsNP.SavitchBridgeK0Uncond`
- 不改任何已有文件；**不碰真机**（纯抽象层）
- 编译一过立刻 commit
- 文件头写清：本卡只证「归纳骨架成立」，机器如何实现 `sub` 是后面的事

## 判据
两条命令 EXIT=0；`decideK_correct` 真证；`decideK_one`

## 报告（≤ 9 行）
归纳步成没成（首句）｜`reach` vs `reachZ` 用哪个｜`decideK_one` 结果｜数字｜
commit｜行数｜EXIT｜公理表
