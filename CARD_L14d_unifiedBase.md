# CARD L14d · 统一基座：把写零段并进整链，让 `107` 时带上真有 `w` 字段

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchUnifiedBase.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchUnifiedBase.lean`｜**25 分钟**
- 背景（**这是结构问题，不是零件问题**）：
  - 写零段只在 `realTM15w` 这一支（L13v/L13x，入口 12+W n，右带前缀 `W n` 个 0）
  - 而整链 `L13z` 的低段用的是 `realTM15t`（Fin 108）那条支
  - 结果：跑到 `107` 时右带是 `[]`，**带面上根本没有 `w` 字段**，L14b 的 `copyWtoC` 无从读
  - 也就是最近这十几张卡分别长在不同底座上，必须先把底座合成一个

## 只读这几个
- `PvsNP/SavitchPadAll.lean`（`realTM15w`，入口已铺 `W n` 个 0）
- `PvsNP/SavitchFullChain.lean`（`delta_full_low` 抬号链 / 38 步 / 断点四字段）
- `PvsNP/SavitchFieldFromBand.lean`（`copyWtoC` / 「107 处右带为空」这条如实报告）

## 任务（120–180 行）

1. **画底座（文件头，先写清再动手）**：一张表，列出 `15t / 15v / 15w / 16y / 17 / 18` 各占什么、差什么、谁在谁的延长线上。
   这张表本身就是本卡一半的价值。
2. **合底座（验收 1）**：以 `realTM15w` 为**唯一底座**，把 16y/17 的段抬号并入（新机 `realTM19`，Fin 192），
   写清号段分配，抬号逐状态。
3. **107 时带上有 w（验收 2）**：
   ```lean
   theorem at107_has_w (n) (x) : ∃ N, let c := run delta19 N (init19 x); 1 + 4*W n ≤ c.right.length
   ```
   这条成立，L14b 的 `copyWtoC` 才接得上；不成立就**报实际长度与差多少格**。
4. **旧边不变（验收 3）**：`delta19_elsewhere` + 差异格数（实测）。
5. **数字**：`#eval`：107 时右带长度、`W 4 = 4`、`1+4*4 = 17`；证 `(17:ℕ) ≠ 0`、`(192:ℕ) ≠ 128`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 🔴 底座合不成也要把那张「谁在谁延长线上」的表交出来，**这是最低交付**

## 判据
两条命令 EXIT=0；底座表（必交）+ `at107_has_w`（或精确差格数）；`17 ≠ 0`

## 报告（≤ 9 行）
底座合没合（首句）｜107 时右带长度｜差多少格｜数字｜
commit｜行数｜EXIT｜公理表
