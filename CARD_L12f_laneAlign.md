# CARD L12f · 车道编码全表复验：三条 ❌ + 一个分支 ❌ 逐条重查

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLaneAlign.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLaneAlign.lean`｜**25 分钟**
- 背景：L11x 出 3 ❌ + 1 分支 ❌，根因是 `List SG` 容不下空白；L12d 给了车道 `Lane = List (Option SG)`。
  本卡用车道**逐条重查这四个点**，看几条能翻绿。

## 只读这几个
- `PvsNP/SavitchBlankLane.lean`（`Lane` / `toLane` / `ofLane` / `laneSym` / `pushWr_lane_align`）
- `PvsNP/SavitchAlignTable.lean`（L11x 的表，四个点的原样）
- `PvsNP/SavitchEnc13b.lean`（`enc13b`）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15`）

## 任务（130–200 行）

逐条做，**每条给一个定理 + 判定**：

1. **#6 `pushWr→pushRd`**（已由 L12d 证）→ 直接 `#check` 引用，写 ✅ 并注明「借 L12d」。
2. **#5 `pushRd(空白)→postPush`**：原 ❌ 是「编码下 pushRd 头恒 `symOf c≠4`，空白出口不可达」。
   在车道下，`pushRd` 的空白入口 = 车道该位是 `none`。证：
   ```lean
   theorem pushRd_blank_lane (c : SG) (L R : List Alph) :
       -- 车道视角下，头格 none 时 pushRd 出口可达，落 postPush
       …
   ```
   形态自定，结论写成「✅ 可达」或「仍 ❌ + 为什么」。
3. **#7 `postPush→popTst`**：postPush 左移写回 `blankA` 进右带 → 车道里是 `none :: …`。
   证车道下的落点与编码一致，判定 ✅/❌。
4. **#20 分叉 `readParent(空白头)→pushRd`**：空白头写 `blankA`(4)，车道里该位是 `none`；
   原 ❌ 是「编码要 `symOf bl=0`」。证车道下 4→`none` 对得上，判定 ✅/❌。
5. **汇总表（验收）**：四条各一行「✅/❌ + 依据定理名」；写清翻绿几条、还剩几条。

**数字（必须有 `≠`）**：`#eval`：`none ≠ some SG.z1`、`4 ≠ 0`（blankA vs symOf bl）、
`blankA.val = 4`；证 `4 ≠ 3`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchBlankLane` + `PvsNP.SavitchAlignTable` + `PvsNP.SavitchEnc13b`
- 不改任何已有文件；**不许把 ❌ 写成 ✅**

## 判据
两条命令 EXIT=0；四条各有判定和定理；`4 ≠ 0`

## 报告（≤ 9 行）
四条里几条翻绿（首句）｜哪条还 ❌、为什么｜数字｜
commit｜行数｜EXIT｜公理表｜发现
