# CARD L11a · 驱动入口（load）：`realTM14`，init → test → descend → pushRd 全通

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDriverEntry.lean`，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchDriverEntry.lean`｜**40 分钟**
- 先读 `PRESTUDY_20261203_driver.md`（同目录，3 分钟）

## 只读这几个
- `PvsNP/SavitchBackMerge.lean`（`realTM13` / `st13` / `phOf13` / `carryOf13` / `delta13` / `mergeSel13`）
- `PvsNP/SavitchDepth2.lean`（`delta12`：test→descend、descend→pushRd、postPush→popTst 的正确控制边）
- `PvsNP/SavitchRealTM.lean`（`Alph` / `symOf` / `sgOf` / `blankA` / `carryIdx` / `TM.init` 在 `TuringMachine.lean`）
- 参考风格：`PvsNP/SavitchPushExit.lean` §4（单步定理怎么写）

## 任务（180–280 行）

### 1. 新机器 `realTM14`（同 `Fin 108`）
```lean
def delta14 (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  match phOf13 q with
  | .p11 (.p10 .init) => (st13 (.p11 (.p10 .test)) (sgOf g), g, Dir.stay)
  | .p11 p => lift3_13 (delta12 (st11 p (carryOf13 q)) g)
  | _ => delta13 q g        -- bkShift / bkJoin 两支
```
```lean
def realTM14 : TM (Fin 108) Alph where
  start := st13 (.p11 (.p10 .init)) .bl
  accept := st13 (.p11 (.p10 .halt)) .z1
  reject := st13 (.p11 (.p10 .halt)) .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta14
```
另证 `not_halted14`（照抄 `not_halted13` 的写法）。

### 2. 单支 δ 定理（每条一行 `simp` 级）
`delta14_init`（读 g 进 carry → test）、`delta14_test`、`delta14_descend`、
`delta14_postPush`（→ popTst）、`delta14_pushRd_blank`（→ postPush）、`delta14_pushRd_nonblank`（→ pushWr）。

### 3. 主定理：入口闭式（**核心验收**）
先证辅助定义 + 两条引理：
```lean
def lastSym (l : List Alph) : SG := sgOf (l.getLastD blankA)

-- 引理 A：pushRd/pushWr 消费一段输入（全非空白）
theorem consume_run (L : List Alph) (a : Alph) (rest : List Alph)
    (hne : a ≠ blankA) (hne' : ∀ x ∈ rest, x ≠ blankA) (c : SG) :
    realTM14.run (2 * (a :: rest).length)
        ⟨st13 (.p11 (.p10 .pushRd)) c, L, a, rest⟩ =
      ⟨st13 (.p11 (.p10 .pushRd)) (lastSym (a :: rest)),
       ((a :: rest).map sgOf).reverse ++ L, blankA, []⟩

-- 引理 B：入口 3 步落 pushRd
theorem entry_three (x : List Bool) :
    realTM14.run 3 (realTM14.init x) =
      ⟨st13 (.p11 (.p10 .pushRd)) (lastSym (x.map realTM14.inp)),
       [], headSym (x.map realTM14.inp), (x.map realTM14.inp).drop 1⟩

-- 主定理（验收 1）
theorem entry_run (x : List Bool) :
    realTM14.run (2 * x.length + 5) (realTM14.init x) =
      ⟨st13 (.p11 (.p10 .popTst)) (lastSym (x.map realTM14.inp)),
       (x.map realTM14.inp).reverse, blankA, []⟩
```
提示：`consume_run` 对 `rest` 归纳，每符 2 步（pushRd→pushWr→右移）；
`entry_run` 分 `x = []`（5 步）与 `x = b :: bs`（3 + 2(|x|) + 2）两案，用 `run_add`。
若 `headSym (x.map inp)` 写法不顺，可改成 `(x.map inp).headD blankA`，以过得去为准，报告里说明。

### 4. 验收 2：非空转具体数（必须有 `≠`）
- `#eval`：`run 7 (init [true])` 的 state.val = **67**（popTst 16×4+3）、左带 `[3]`、head=4
- `#eval`：`x = [true, false]` 时 `2*2+5 = 9` 步到 popTst，左带 `[2,3]`
- `#eval`：`x = []` 时 5 步到 popTst，左带 `[]`
- 写成 theorem：`entry_run_nil / entry_run_one / entry_run_two` 各一条（具体值）
- 至少一条 `≠` 证据：如 `7 ≠ 5`、`67 ≠ 64`、`9 ≠ 7`（挑两条证进文件）

### 5. 结论定理
`entry_reaches_popTst`：`entry_run` 的构型 state = popTst（`rfl` 或 simp）；
`entry_not_halted`：该构型不是停机态（`phOf13_st` + `st13_inj`，照 `not_halted13`）。
文件头写一句：**realTM14 = realTM13 只换 init 一条边，其余经 delta12 抬到 Fin 108；入口 2|x|+5 步到 popTst。**

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` 关键定理 ⊆ `[propext, Classical.choice, Quot.sound]`
- `lake env lean PvsNP/SavitchDriverEntry.lean` 与 `lake build PvsNP.SavitchDriverEntry` 均 EXIT=0，零 error / 零 warning
- 若某条闭式证不动：**不许摆假定理**，降级为「具体 0/1/2/3 符号 + 诚实标注」，报告里第一行写出降级原因

## 判据
两条命令 EXIT=0；`entry_run` 存在且真证；至少 2 处 `≠`；公理表干净

## 报告（≤ 12 行）
`entry_run` 成没成（首句）｜consume_run 归纳通没通｜具体数值（7/9/5 步、67）｜
`≠` 证据两条｜commit｜行数｜EXIT｜公理表｜卡点｜对 prestudy 的纠正
