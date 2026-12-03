# CARD L11f · `realTM15`：把 `back` 边接回 Ph13 的 `bkShift/bkJoin`（修 L11a 的 24 点偏差）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDriverBackFix.lean`，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchDriverBackFix.lean`｜**25 分钟**
- 背景：L11c 实测，`realTM14` 的 `δ` 走 `.p11 p => lift3_13 (delta12 …)`，`back` 被打到 **Ph10 的 bkShift（76+c）**，
  绕开了 L10b/L10i 在 **Ph13 的 bkShift/bkJoin（100+c / 104+c）**，差 24。本卡修这一条。

## 只读这几个
- `PvsNP/SavitchDriverEntry.lean`（`realTM14` / `delta14` / `realTM14.init` / `entry_run`——**只看，不改**）
- `PvsNP/SavitchBackMerge.lean`（`delta13` 的 `.p11 (.p10 .back)` 支 + `st13_bkShift` / `st13_bkJoin`）
- `PvsNP/SavitchDepth2.lean`（`delta12`）

## 任务（150–220 行）

### 1. 新 δ：只把 back 一条接回 Ph13
```lean
def delta15 (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  match phOf13 q with
  | .p11 (.p10 .init) => (st13 (.p11 (.p10 .test)) (sgOf g), g, Dir.stay)
  | .p11 (.p10 .back) => (st13 .bkShift (carryOf13 q), g, Dir.right)
  | .p11 p => lift3_13 (delta12 (st11 p (carryOf13 q)) g)
  | _ => delta13 q g

def realTM15 : TM (Fin 108) Alph where
  start := st13 (.p11 (.p10 .init)) .bl
  accept := st13 (.p11 (.p10 .halt)) .z1
  reject := st13 (.p11 (.p10 .halt)) .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta15
```

### 2. 偏差见证（验收 1，必须有 `≠`）
- `delta15_back`：`delta15 (st13 (.p11 (.p10 .back)) c) g = (st13 .bkShift c, g, Dir.right)`
- `back_target_ph13`：`(st13 .bkShift c).val = 100 + carryIdx c`
- `back_target_ph10`：`(st13 (.p11 (.p10 .bkShift)) c).val = 76 + carryIdx c`（realTM14 的错误落点）
- `back_fix_gap`：`100 + carryIdx c ≠ 76 + carryIdx c`（差 24）

### 3. 其余完全一致（验收 2）
`theorem delta15_eq_delta14_elsewhere (q : Fin 108) (g : Alph)
    (hq : phOf13 q ≠ .p11 (.p10 .back)) : delta15 q g = delta14 q g`（按相位分案，`rfl`/`simp`）

### 4. 入口不受影响（验收 3）
把 L11a 的 `entry_run` 对 `realTM15` 重证一遍（照抄结构即可；入口链不经过 back）：
`theorem entry_run15 (x : List Bool) : realTM15.run (2 * x.length + 5) (realTM15.init x) = …`
（构型照 `SavitchDriverEntry.entry_run` 的终点，`realTM14`→`realTM15`。若 `simpa` 能直接转就用 `simpa`。）

### 5. 非空转具体数
`#eval`：`x=[true]` → 7 步；`x=[true,false]` → 9 步；`x=[]` → 5 步（与 L11a 一致）；
`#eval` 两条 back 落点状态：100 vs 76。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchDriverEntry` + `PvsNP.SavitchBackMerge` + `PvsNP.SavitchDepth2`
- 不改 `SavitchDriverEntry.lean` 一个字符

## 判据
两条命令 EXIT=0；`back_fix_gap`（100≠76）真证；`delta15_eq_delta14_elsewhere` 真证；`entry_run15` 真证

## 报告（≤ 10 行）
back 修没修成（首句）｜100 vs 76 证据｜elsewhere 一致成没成｜entry_run15 成没成｜
commit｜行数｜EXIT｜公理表｜发现
