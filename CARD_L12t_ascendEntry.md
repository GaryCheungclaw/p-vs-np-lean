# CARD L12t · 上升入口补边：`bkJoin → base`（一条边打通回程）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchAscendEntry.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchAscendEntry.lean`｜**20 分钟**
- 背景：L12r 实测死点 —— `bkJoin` 的像只有 `mergeAll/mergeAny`，而 `peekGo` 唯一入口是 `backOpen`、
  `backOpen` 唯一入口是 `base`。**`bkJoin → base` 这条控制边根本不存在**，所以上升段永远接不上。
  本卡只动一条边：新机 `realTM15q` = `realTM15p` 的 δ 里把 `bkJoin` 的出口改成 `base`，
  验「上升段从 bkJoin 一步可达」，其余旧边**逐字不变**。

## 只读这几个
- `PvsNP/SavitchPopAlignFix.lean`（`realTM15p` / `bkJoin` 相号）
- `PvsNP/SavitchLoopBodyRun.lean`（`bkJoin` 的实测出口结论）
- `PvsNP/SavitchAscendRun.lean`（`peekGo` / `backOpen` / `base` 的入口链）
- `PvsNP/SavitchLapRun.lean`（L12r 的死点定理 `bkJoin_next_ne_peek`，用 `#check`）

## 任务（100–150 行）

1. **新机**：
   ```lean
   def delta15q (s : Fin 108) (g : Alph) : Fin 108 × Dir × Alph :=
     if bkJoin? s then (base, Dir.stay, g) else delta15p s g
   ```
   （`bkJoin?` 用相号判定；`base` = 状态 44。方向 `.stay` 或按带面需要定，写清理由。）
2. **旧边不变（验收 1）**：
   ```lean
   theorem delta15q_elsewhere (s : Fin 108) (g : Alph) (h : ¬ bkJoin? s) :
       delta15q s g = delta15p s g
   theorem delta15q_only_one_edge : …   -- 差异恰 1 条（相 bkJoin × 任意符号）
   ```
3. **可达性（验收 2）**：
   ```lean
   theorem bkJoin_to_base (c : SG) … : run delta15q 1 ⟨bkJoin 状态, …⟩ = ⟨base 状态, …⟩
   theorem ascend_reachable (c : SG) … : ∃ n, (run delta15q n 起点的相位) = peekGo
   ```
   形态按源码；给 `#eval` 具体状态字（107 → 44 → 84 一路）。
4. **数字（必须有 `≠`）**：`#eval`：`107`、`44`、`84`；证 `(107:ℕ) ≠ 44`、`(108:ℕ) ≠ 107`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchPopAlignFix` + `PvsNP.SavitchAscendRun`（+ `SavitchLapRun` 可选）
- **不改任何已有文件**；`realTM15p` 原封不动
- 文件头写清：这是**候选修法**，改的是控制边，不保证带面语义全对（带面差项单列）

## 判据
两条命令 EXIT=0；`delta15q_elsewhere` 真证；`bkJoin_to_base` 真证；`107 ≠ 44`

## 报告（≤ 9 行）
补边成没成（首句）｜旧边不变怎么证｜可达链实测｜带面还差什么｜数字｜
commit｜行数｜EXIT｜公理表
