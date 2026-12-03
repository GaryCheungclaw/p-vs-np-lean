# CARD L14c · 合机：把 `incrTM`(Fin 5) 与 `fullTM`(Fin 4) 搬进主 δ

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchCombined.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchCombined.lean`｜**25 分钟**
- 背景：零件全是**独立小机**：`incrTM`(Fin 5) 能加一、`fullTM`(Fin 4) 能判满，
  但都接不进 `realTM15w` —— 主 δ 是 Fin 128 且没空号（L13y/L14a 两次撞同一堵墙）。
  本卡就做**合机**：新机 `realTM18`（Fin 160，够放），把两台小机按抬号搬进主表，并真有边进出。

## 只读这几个
- `PvsNP/SavitchFullTest.lean`（`fullTM` Fin 4 / 6 步落 qYes、2 步落 qNo）
- `PvsNP/SavitchIncrW.lean`（`incrTM` Fin 5 / 3 步、5 步）
- `PvsNP/SavitchScanEntrySeam.lean`（`delta17` Fin 128，最大已用号，抬号别撞）

## 任务（120–180 行）

1. **抬号（第一步）**：写清三台机的号段分配：`delta17` 占 0..127，`incrTM` → 128..132，`fullTM` → 133..136，
   余 137..159 备用。抬号引理必须**逐状态**，不许只证个数。
2. **进出边（验收 1、2）**：给两条真边（举例，按源码定）：
   ```lean
   theorem enter_incr  : delta18 ⟨128,…⟩ g = (⟨…⟩, …)   -- 主相 → incr 入口
   theorem exit_full   : delta18 ⟨136,…⟩ g = (⟨…⟩, …)   -- full 出 → 主相分支
   ```
   若某条边从语义上接不了（比如需要带面中间态），**如实报差在哪**，别硬造。
3. **联合跑（验收 3）**：给一个实例：`w=4`、`k=0` 起点，走「加一 → 判满 → 不满则回圈」，
   终值读回 `some 1`（加一成功）且 `isFull = false`。
4. **旧边不变（验收 4）**：`delta18_elsewhere`（0..127 段与 `delta17` 逐字相同）+ 差异格数（实测）。
5. **数字**：`#eval`：128 / 133 / 137 / 实例步数；证 `(128:ℕ) ≠ 133`、`(1:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 🔴 边接不上就只交抬号 + 精确差项，不许假装多圈已闭合

## 判据
两条命令 EXIT=0；抬号真证 + 至少一条进出边成立；`128 ≠ 133`

## 报告（≤ 9 行）
合机成没成（首句）｜号段分配｜几条边真接上｜差异格数｜数字｜
commit｜行数｜EXIT｜公理表
