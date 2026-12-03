# CARD L12c · 上升段 run 定理：`backOpen → … → readParent → pushRd`（补齐最后一段 run）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchAscendRun.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchAscendRun.lean`｜**25 分钟**
- 背景：L11n 证了上升段四条**单步**；L12a 的台账把「上升段无 run 定理」列为缺口。
  本卡把它补成 run：从 `backOpen` 走 `d` 个空白格碰到 `md`，转 `readParent`，再一步到 `pushRd`。
  步数公式来自 L10 的 `readParentSteps n = 2W+3`（可复用就复用，别重证）。

## 只读这几个
- `PvsNP/SavitchAscendAlign.lean`（四条单步：`backOpen→peekGo`、`peekGo(md)`、`peekGo(空白)`、`readParent→pushRd`）
- `PvsNP/SavitchBaseAlign.lean`（写法模板）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15`）
- 若 `grep -rn "readParentSteps\|run_blanks" PvsNP/*.lean` 有现成引理，直接用

## 任务（120–180 行）

1. **空白走格（验收 1）**：
   ```lean
   theorem peek_walk (d : ℕ) (c : SG) (L R : List Alph) :
       realTM15.run d ⟨st13 (.p11 .peekGo) c, L, blankA, R⟩ =
         ⟨st13 (.p11 .peekGo) c, (List.replicate d blankA) ++ L, blankA, R⟩
   ```
   （方向与累加侧以 L11n 实测为准；若 peekGo 右移，空白进左带。）
2. **撞 md 转移（验收 2）**：
   ```lean
   theorem peek_hit (c : SG) (L R : List Alph) :
       realTM15.run 1 ⟨st13 (.p11 .peekGo) c, L, mdA, R⟩ = ⟨st13 (.p11 (.p10 .readParent)) c, L, mdA, R⟩
   ```
   （`mdA` 用真实记号名，`grep` 确认。）
3. **整段 run（验收 3）**：
   ```lean
   theorem ascend_run (d : ℕ) (c : SG) (L R : List Alph) :
       realTM15.run (d + 2) ⟨st13 (.p11 .peekGo) c, L, blankA, R⟩ =
         ⟨st13 (.p11 (.p10 .pushRd)) …, …⟩
   ```
   落点按 L11n 的单步链写；证不动就拼两段（walk + hit + readParent）+ 降级标注。
4. **数字（必须有 `≠`）**：`#eval` d=3 的步数 5；`peekGo=84 / readParent=40 / pushRd=8`；
   证 `84 ≠ 40`、`(d+2) ≠ d`（即 2 ≠ 0 的算术版，`omega`）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchAscendAlign` + `PvsNP.SavitchDriverBackFix`
- 不改任何已有文件；实际方向与卡面不符以源码为准

## 判据
两条命令 EXIT=0；`ascend_run`（或 walk+hit+readParent 三段合成）；`84 ≠ 40`

## 报告（≤ 9 行）
整段 run 成没成（首句）｜walk 方向｜步数公式｜数字｜
commit｜行数｜EXIT｜公理表｜降级与否
