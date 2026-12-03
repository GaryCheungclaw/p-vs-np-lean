# CARD L11e · `enc13`：Fin 108 的相位形状编码（正确性桥的地基）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchEnc13Shapes.lean`，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchEnc13Shapes.lean`｜**25 分钟**
- 先读 `PRESTUDY_20261203_driver.md`（3 分钟）

## 只读这几个
- `PvsNP/SavitchEdgePlan.lean`（`enc8` 全部 13 个 arm + `enc8_*` 形状定理，120–160 行，**照它的形状抄**）
- `PvsNP/SavitchBackMerge.lean`（`Ph13` / `st13` / `phIdx13` / `st13_val`）
- `PvsNP/SavitchRealTM.lean`（`headSym` / `symOf` / `Alph`）

## 任务（150–220 行）

### 1. 结构 + 编码
```lean
structure K13 where
  carry : SG
  ph : Ph13
  stack : List SG
  scratch : List SG
  deriving DecidableEq, Repr

/-- 与 `enc8` 逐字同构，相位抬到 `Ph13`；`Ph13.bkShift/bkJoin` 用默认形状。 -/
def enc13 (n : ℕ) (s : K13) : Cfg (Fin 108) Alph := ...
```
arm 顺序照 `enc8`：`pushWr / pushRd / readParent / base / popTst / popRd / popMv / mergeAll / mergeAny / back / backOpen / depthInc / depthDec / postPush / _`。
（`Ph13` 的 `p11 (p10 ...)` 与 `p11 postPush` 分开匹配；`bkShift/bkJoin` 落默认 arm。）
`pushRd` 的 arm 必须写：`⟨st13 (.p11 (.p10 .pushRd)) c, stack.map symOf, symOf c, scratch.map symOf⟩`（与 `pushWr` 同形）。

### 2. 形状定理（全部 `rfl` 级，至少 7 条）
`enc13_pushWr / enc13_pushRd / enc13_popTst / enc13_popRd / enc13_base / enc13_backOpen / enc13_mergeAll`
逐字写出左/头/右三字段。

### 3. `TM.init` 的像（验收 1）
```lean
theorem init_image_cons (b : Bool) (bs : List Bool) :
    realTM13.init (b :: bs) =
      enc13 n ⟨SG.bl, .p11 (.p10 .init), [],
        bs.map (fun b => sgOf (realTM13.inp b))⟩ := rfl
theorem init_image_nil :
    realTM13.init ([] : List Bool) = enc13 n ⟨SG.bl, .p11 (.p10 .init), [], []⟩ := rfl
```
（`scratch.map symOf` 必须还原成 `bs.map inp`；用 `sgOf_symOf`/`fun b => ...` 收尾，若 `rfl` 不过就 `simp`。）

### 4. 数字（验收 2）
`#eval`/`rfl`：`st13 init .bl = 0`、`st13 pushRd .bl = 8`、`st13 popTst .bl = 64`、
`st13 bkShift .bl = 100`、`st13 bkJoin .bl = 104`；`(enc13 ...).left.length = stack.length`。
至少一条 `≠`：`st13 (.p11 (.p10 .pushRd)) .bl ≠ st13 (.p11 (.p10 .popTst)) .bl`（8 ≠ 64）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0（`lake env lean PvsNP/SavitchEnc13Shapes.lean` / `lake build PvsNP.SavitchEnc13Shapes`），零 error / 零 warning
- **不 import L11a 的 `SavitchDriverEntry`**；只 import `SavitchBackMerge` 与 `SavitchEdgePlan`
- 若 `realTM13.init` 的像和预期不符，以实测为准，报告第一行纠正

## 判据
两条命令 EXIT=0；7 条形状定理；`init_image_cons` 真证；`8 ≠ 64`

## 报告（≤ 10 行）
`enc13` 定义成没成（首句）｜7 条形状过没过｜`init_image_cons` 是不是 `rfl`｜数字表｜
commit｜行数｜EXIT｜公理表｜与卡不符处
