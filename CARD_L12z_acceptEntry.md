# CARD L12z · 接受面补边：从 `base`（或 `popTst`）接一条到 `eval1`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchAcceptEntry.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchAcceptEntry.lean`｜**22 分钟**
- 背景：`halt` 只有 `eval2 → halt` 一条入边，而 `eval1` **无入边** → 从入口永远到不了 `halt`
  （`SavitchHaltReach.run15_never_halt`）。本卡补一条控制边：新机 `realTM15s` = `realTM15p` 的 δ 里
  让某个**已经走到的相位**（`base` 优先）多一个出口指向 `eval1`，验 `halt` 变可达。

## 只读这几个
- `PvsNP/SavitchHaltReach.lean`（`halt_no_entry` / `run15_never_halt` / 状态字 halt=36、eval2=92）
- `PvsNP/SavitchBaseAlign.lean`（`base→backOpen` 的现状边）
- `PvsNP/SavitchAcceptFace.lean`（`eval2` 四格表、接受 ⟺ 进位 z1 ∧ 头 = `symOf z1`）

## 任务（110–160 行）

1. **新机**：
   ```lean
   def delta15s (s : Fin 108) (g : Alph) : Fin 108 × Dir × Alph :=
     if basePhase? s ∧ g = <选定符号> then (eval1 号, Dir.stay, g)
     else delta15p s g
   ```
   符号/方向按带面定，文件头写理由。
2. **旧边不变（验收 1）**：`delta15s_elsewhere`（除该分支外与 15p 逐字相等）+ 差异边条数（恰 2 = 相 base 的选定符号 + 其余？按实测写）。
3. **可达性（验收 2、3）**：
   ```lean
   theorem eval1_reachable_15s (…) : ∃ n, (run delta15s n 起点).state.val = 88
   theorem halt_reachable_15s (…) : ∃ n, (run delta15s n 起点).state.val = 36
   ```
   并给 `#eval` 状态链（36 的入口从 92 来，88 → 92 → 36）。
4. **与 L11y 的对照（验收 4）**：注释里写清「15 上 `run15_never_halt` 仍真（本卡没改 15）」，新机才有边。
5. **数字**：`#eval`：36 / 88 / 92；证 `(36:ℕ) ≠ 92`、`(88:ℕ) ≠ 92`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件；`realTM15p` 原封不动
- 文件头写明：这是**候选**，接受语义（进位 z1 ∧ 头 z1）未变，只补入口
- 编译一过立刻 commit

## 判据
两条命令 EXIT=0；`halt_reachable_15s` 真证；`36 ≠ 92`

## 报告（≤ 9 行）
halt 变可达没成（首句）｜补的是哪条边｜状态链实测｜旧边不变怎么证｜数字｜
commit｜行数｜EXIT｜公理表
