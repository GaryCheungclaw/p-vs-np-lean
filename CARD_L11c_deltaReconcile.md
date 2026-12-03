# CARD L11c · 对账：`delta13` vs `delta12` 到底差几条边（60 对 ≠ 证据）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDeltaReconcile.lean`，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchDeltaReconcile.lean`｜**25 分钟**
- 先读 `PRESTUDY_20261203_driver.md`（3 分钟）

## 只读这几个
- `PvsNP/SavitchBackMerge.lean`（`delta13` / `phOf13` / `st13` / `carryOf13` / `lift3_13`）
- `PvsNP/SavitchDepth2.lean`（`delta12` / `st11` / `st11_lift` / `lift3`）
- `PvsNP/SavitchPushExit.lean`（`delta11`，看它跟 delta12 的 4 处差）

## 任务（120–180 行）

### 1. 造对照机 δ：`delta13fix`（同 `Fin 108`，**不叫 realTM14**，只是审计用）
```lean
/-- 把 delta12 的（已修正的）控制边原样抬到 Fin 108；其余照抄 delta13。 -/
def delta13fix (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  match phOf13 q with
  | .p11 p => lift3_13 (delta12 (st11 p (carryOf13 q)) g)
  | _ => delta13 q g
```

### 2. 差异恰好 3 条相位 × 4 进位 × 5 字母 = **60** 对
```lean
def diffCount : ℕ :=
  ((Finset.univ : Finset (Fin 108)).product (Finset.univ : Finset Alph)).filter
    (fun p => delta13fix p.1 p.2 != delta13 p.1 p.2) |>.card
```
- `#eval diffCount` 必须 = **60**
- 定理 `diffCount_eq : diffCount = 60`（`native_decide` 或 `decide`，若慢就给 `#eval` + 诚实标注）
- 全空间对数：`108 * 5 = 540`，所以一致对 = 480（写成定理或 `#eval`）

### 3. 三条差异逐条给见证（每条都要具体数值）
- `diff_test`：`delta13fix` 在 `.test` 上是 `descend`（16+c），`delta13` 是原地（4+c）→ **16+c ≠ 4+c**
- `diff_descend`：`delta13fix` 是 `pushRd`（8+c），`delta13` 原地（16+c）
- `diff_postPush`：`delta13fix` 是 `popTst`（64+c），`delta13` 是 `test`（4+c），差 **60**
- 对照组：`agree_pushRd`（含空白/非空白两支都一致）、`agree_back`、`agree_bkShift`、`agree_bkJoin` 各一条（这几条是「没被改坏」的证据）

### 4. 结论（如实写，别超纲）
- 定理 `delta13fix_init_still_broken`：`delta13fix` 的 `init` 仍是 `eval1`（3 符号求值器，继承自 delta12→delta10），**init 不在这 60 对里**，必须单独一条边修（见 L11a）
- 文件头一句话：**delta13 相对 delta12 丢了 3 条控制边（test/descend/postPush），共 60/540 对（q,g）不一致；init 的 3 符号语义两边一样，是第 4 处、独立的问题。**

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` 关键定理 ⊆ `[propext, Classical.choice, Quot.sound]`
- `lake env lean PvsNP/SavitchDeltaReconcile.lean` 与 `lake build PvsNP.SavitchDeltaReconcile` 均 EXIT=0，零 error / 零 warning
- 别定义叫 `realTM14` 的东西（那是 L11a 的文件，会撞名）

## 判据
两条命令 EXIT=0；`diffCount = 60` 有机器证据；4 条 agree 见证；init 仍是 eval1 有定理

## 报告（≤ 10 行）
diffCount 实测值（首句）｜60 对成没成｜三条差异数值（16/8/64/4+c）｜agree 四条｜
init 仍坏成没成｜commit｜行数｜EXIT｜公理表｜与 prestudy 不符处
