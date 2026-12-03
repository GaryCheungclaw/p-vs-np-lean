# CARD L12j · 规格层总定理：`reachZ k ⇔ 路径 ≤ 2^k`（一般 k）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchSpecGeneral.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchSpecGeneral.lean`｜**30 分钟**
- 背景：L12e 给了 `reachZ 0`、`reachZ_one`；L12g 给了 `reachZ_two` + `Path.trans` + `path_split`。
  本卡做**一般 k 的归纳**：`reachZ k u v = true ↔ ∃ j ≤ 2^k, Path G u v j`。
  这是规格层的核心定理；做出来「Savitch 判定器 = 可达性」就有真骨架了。

## 只读这几个
- `PvsNP/SavitchSpecK1.lean`、`PvsNP/SavitchSpecK2.lean`（全部引理）
- 归纳策略参考 `reachZ_two_expand` 的写法

## 任务（160–240 行）

1. **展开引理**：
   ```lean
   theorem reachZ_succ (G) (k u v) :
       reachZ G (k+1) u v = true ↔ ∃ w, reachZ G k u w = true ∧ reachZ G k w v = true
   ```
2. **主定理（验收 1、2）**：
   ```lean
   theorem reachZ_iff_path (G : Fin n → List (Fin n)) (k : ℕ) (u v : Fin n) :
       reachZ G k u v = true ↔ ∃ j ≤ 2 ^ k, Path G u v j
   ```
   - →：`reachZ_succ` + 归纳假设 + `Path.trans`，得到 `j1 + j2 ≤ 2^k + 2^k = 2^(k+1)`（`omega`/`pow_succ`）
   - ←：路径长度 `j ≤ 2^(k+1)` 时，取中点 `j/2`（`path_split` 切成两段 ≤ 2^k），套归纳
3. **具体例子**：链 0→1→…→8（n=9），`#eval`：
   - `reachZ 3 0 8 = true`（8 ≤ 2^3）
   - `reachZ 2 0 8 = false`（8 > 4）
   - `reachZ 3 0 0 = true`（零长）
   另给 `≠`：`true ≠ false` 的具体化、`(8:ℕ) ≠ 4`。
4. **数字**：`#eval` 三值 + `2^3 = 8`（`pow` 计算定理）、`(8:ℕ) ≠ 4`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchSpecK2`；不改任何已有文件
- **一般 k 证不动就降级到 k ≤ 4 的枚举版 + 诚实标注**，禁止假定理；不许把→方向写成双向

## 判据
两条命令 EXIT=0；`reachZ_iff_path` 双向（或如实降级）；`8 ≠ 4`

## 报告（≤ 10 行）
一般 k 双向成没成（首句）｜→ / ← 各自怎么过的｜降级与否｜链图三值｜数字｜
commit｜行数｜EXIT｜公理表
