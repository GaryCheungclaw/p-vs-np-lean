# CARD L13t · 入口先写 `W n` 个 0：给 `scratch` 铺计数器草稿

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchScratchPad.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchScratchPad.lean`｜**25 分钟**
- 背景：L13r 用反例把我卡面否了 —— `Cfg` 没有 `scratch` 字段，草稿就是 `c.right`；
  入口跑完右带只是输入的编码（`[2,3]`，长 2），**一格 w 位都没写**。
  它给了诊断：真正修法是**入口必须先往右带写 `W n` 个 0**。本卡做这件事。

## 只读这几个
- `PvsNP/SavitchScratchInit.lean`（`no_pad_after_entry` / `ScratchHoldsW_iff` / 诊断）
- `PvsNP/SavitchEntrySeam.lean`（`realTM15t` 入口 12 步）
- `PvsNP/SavitchScratchW.lean`（`scratchW` / `readScratchW`）

## 任务（110–160 行）

1. **加写零段**：新机 `realTM15v` = `realTM15t` 上，在入口末尾（进圈体前）插一段：
   往右带写 `W n` 个 `symOf z0`，用 1–3 个临时态，写清是**右带追加还是前插**（按 `enc13` 的右带方向定）。
2. **旧边不变（验收 1）**：`delta15v_elsewhere` + 差异格数（按实测）。
3. **不变量成立（验收 2、3）**：
   ```lean
   theorem entry_scratch_pad (x) :
       (run delta15v (入口步数) (init15 x)).right.take (W n) = scratchW (W n) 0
   theorem entry_read_zero (x) : readScratchW ((run … ).right) (W n) = some 0
   ```
   注意：`take` 取的是前缀，若装置在尾部，就改成 `suffix` 或写清位置 —— **按实际布局证**。
4. **代价（验收 4）**：入口步数从 12 变成多少（实测），并写清「多写 `W n` 格 ⇒ 空间账里多出的是**每层都有**还是只在入口一次」。
5. **数字**：`#eval`：`scratchW 4 0 = [2,2,2,2]`、入口后右带前缀/后缀、新步数；
   证 `(4:ℕ) ≠ 2`、`(12:ℕ) ≠ 新步数`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件；`realTM15t` 原封不动
- 编译一过立刻 commit
- 布局取前缀还是后缀必须按源码定，不许猜；对不上就如实报

## 判据
两条命令 EXIT=0；`entry_read_zero`（或如实报位置对不上）；`4 ≠ 2`

## 报告（≤ 9 行）
写零段成没成（首句）｜位置（前缀/后缀）｜入口步数 12→？｜数字｜
commit｜行数｜EXIT｜公理表
