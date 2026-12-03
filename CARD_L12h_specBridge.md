# CARD L12h · 接口：`evalDbl` ↔ `reachZ 0`（设计基例与递归判定器同口径）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchSpecBridge.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchSpecBridge.lean`｜**20 分钟**
- 背景：L12e 给了 `reachZ`（k=0 认 `u=v ∨ Adj`，与 `evalDbl` 同口径）。
  本卡把设计里的基例判定 `evalDbl` 与它能接上：`evalDbl` 真 ⟺ `reachZ G 0 u v` 真。
  这是「机器基例」与「规格递归」之间第一颗钉子。

## 只读这几个
- `PvsNP/SavitchSpecK1.lean`（`reachZ` / `Adj` / `Path`）
- `PvsNP/DblEval.lean`（`evalDbl` 的定义与类型，`grep -n "def evalDbl"`）

## 任务（90–130 行）

1. **桥定理（验收 1）**：
   ```lean
   theorem evalDbl_iff_reachZ0 (G : Fin n → List (Fin n)) (u v : Fin n) :
       evalDbl G u v = true ↔ reachZ G 0 u v = true
   ```
   （`evalDbl` 的参数形状若不匹配，就写一个适配定义 `evalDbl' : Fin n → List (Fin n) → Fin n → Fin n → Bool`，
   事后再证 `evalDbl' = 原 evalDbl` 或注明「形状不同，需 adapter」。**不许硬编**。）
2. **语义推论（验收 2）**：`evalDbl` 真 ⟺ 路径长度 ≤ 1（`u=v` 或一条边）：
   ```lean
   theorem evalDbl_iff_path1 (…) : evalDbl G u v = true ↔ ∃ k ≤ 1, Path G u v k
   ```
   （由桥定理 + L12e 的 `path_zero_iff` 收。）
3. **例子**：链 0→1→2：`evalDbl 0 0 = true`（零长）、`evalDbl 0 1 = true`、`evalDbl 0 2 = false`；
   `#eval` 打三值 + `≠`。
4. **数字**：`(1:ℕ) ≠ 0`、三值 0/1/2 实例；证 `false ≠ true` 的具体化。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchSpecK1` + `PvsNP.DblEval`
- 不改任何已有文件；形状不匹配就 adapter + 注明

## 判据
两条命令 EXIT=0；桥定理（或 adapter 版）；`evalDbl_iff_path1`

## 报告（≤ 8 行）
桥成没成（首句）｜要不要 adapter｜链图三值｜数字｜
commit｜行数｜EXIT｜公理表
