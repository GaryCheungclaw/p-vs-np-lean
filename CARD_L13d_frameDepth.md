# CARD L13d · 深度 = 帧里的 `c` 字段（第三种口径，正主）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchFrameDepth.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchFrameDepth.lean`｜**20 分钟**
- 背景：前两次都失败 —— md 的**个数**会被搬栈污染（清栈 +1），md 的**位置**对近端插格不敏感（3→3）。
  正主其实是设计里明写的：**深度就是帧里的 `c` 字段**（`frameC ⊂ frame`，L11s 已裁定）。
  本卡把它定义成带面上的读数，并接上 L12v2 的扫描结论。

## 只读这几个
- `PvsNP/SavitchCounterAudit.lean`（`cField` / `frameC` / `frameC_offset`）
- `PvsNP/SavitchDepthScan.lean`（`scanRun_cField_gen` / `carry_z1_iff_scan` / `scanIsZero`）
- `PvsNP/SavitchBandVerdict.lean`（帧布局：`c` 字段在左带的位置）

## 任务（100–150 行）

1. **定义**：
   ```lean
   def frameDepth (l : List Alph) (w : ℕ) : Option ℕ
     -- 从左带固定偏移 frameC_offset 取 w 位，按 symOf 逆映射回 ℕ；越界返回 none
   ```
2. **正确性（验收 1）**：
   ```lean
   theorem frameDepth_cField (l : List Alph) (w k : ℕ) (hk : k < 2^w) :
       frameDepth (l ++ (cField w k).map symOf ++ rest) w = some k
   ```
   （形态按 `frameC_offset` 实际拼接方式定；证不动就降到具体 w=4 的 `decide` 实例。）
3. **与扫描对齐（验收 2）**：
   ```lean
   theorem frameDepth_zero_iff_carry (…) :
       frameDepth … = some 0 ↔ <L12v2 的扫描进位 = z0>
   ```
   即：读法与扫描机一致 —— 这是「深度语义进 δ」的关键一步（只差把这条边接进 `delta16`）。
4. **数字**：`#eval`：`frameDepth (cField 4 0…) = 0`、`frameDepth (cField 4 5…) = 5`；
   证 `(5:ℕ) ≠ 0`、`(4:ℕ) ≠ 3`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchCounterAudit` + `PvsNP.SavitchDepthScan`
- 不改任何已有文件；偏移/拼接以源码为准
- 编译一过立刻 commit

## 判据
两条命令 EXIT=0；`frameDepth` 定义 + 两条定理；`5 ≠ 0`

## 报告（≤ 9 行）
带面读数成没成（首句）｜偏移实测｜与扫描对齐没对齐｜数字｜
commit｜行数｜EXIT｜公理表
