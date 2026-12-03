# CARD A35 · 多项式规模总定理（size + desc + eval 三条常数齐）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/PolySizeTheorem.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/PolySizeTheorem.lean`｜**18 分钟**

## 背景
- 现在三块各自成立但没合：「规模 `9t(2t+1)`」（A30）、「描述 `descBits`」（A22/A32）、「求值 `n+1` 步」（A21）。
- 论文的核心一句是：**存在多项式规模的时空 DAG，且它的描述长度也是多项式、求值步数也是多项式**，三个常数都要写死在定理里。
- 注意：这条**不依赖** A33 的 `layer_inv`（那是语义，这条是规模）。

## 只读这几个
- `PvsNP/SpaceTimeDagFull.lean`（`fullDag_size` / `fullDag_size_eq`）
- `PvsNP/GateAlphabet.lean`（`descBits`）
- `PvsNP/DagEval.lean`（`eval_time_le` / `n+1`）
- `PvsNP/DescLowerBound.lean`（`desc_upper_const` 的常数 3）

## 任务（100–140 行）

1. **三条常数（验收 1，核心）**：
   ```lean
   theorem size_poly (t) : (fullDag t).gates.length ≤ 9 * (t+1)^2
   theorem desc_poly (t) : descBits t ≤ 36 * (t+1)^3        -- 按实际常数写
   theorem eval_poly (t) : ∃ N, N ≤ (fullDag t).gates.length + 1 ∧ 求值 N 步出结果
   ```
   三个常数必须**算出来**再写进定理（先 `#eval` 几个点，再定常数）。
2. **打包（验收 2）**：
   ```lean
   structure PolySpaceTimeDag where
     size_le : ∀ t, (fullDag t).gates.length ≤ 9*(t+1)^2
     desc_le : ∀ t, descBits t ≤ 36*(t+1)^3
     eval_le : ∀ t, ∃ N ≤ (fullDag t).gates.length + 1, True
   def polySpaceTimeDag : PolySpaceTimeDag
   ```
3. **紧性对照（验收 3）**：给出下界方向的一句：`descBits t ≥ (2 + log2 (spaceTimeSize t)) * spaceTimeSize t`（引用 A32），说明上界只是常数倍，**不是浪费**。
4. **数字**：`#eval`：`t=1..4` 的 size/上界、desc/上界 两列；证 `(27:ℕ) ≠ 36`、`(9:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 常数写大了没关系（只要真是多项式），**但不许把常数写成符号 `c` 糊过去**
- 🔴 `desc_poly` 里的 36 如果不是真的，就按实际算出的写，不许保留卡面数字

## 判据
两条命令 EXIT=0；三条 `*_poly` + 打包；`27 ≠ 36`

## 报告（≤ 9 行）
三条常数实际值（首句）｜打包成没成｜紧性引用｜数字｜commit｜行数｜EXIT｜公理表
