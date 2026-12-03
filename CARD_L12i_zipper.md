# CARD L12i · 拉链编码：把「头格」显式化，收掉 #6 的最后一格

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchZipper.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchZipper.lean`｜**22 分钟**
- 背景：L12f 用车道翻绿 3 条，但 #6（`pushWr→pushRd`）仍差一格——车道没有「头在哪」的信息。
  本卡把编码升级成**拉链**（左带 / 头格 / 右带），头格天然可放 `none`，一次性收掉这格偏移。

## 只读这几个
- `PvsNP/SavitchBlankLane.lean`（`Lane` / `laneSym` / `pushWr_lane_align`）
- `PvsNP/SavitchLaneAlign.lean`（L12f 四条判定）
- `PvsNP/TuringMachine.lean`（`TM.move` 的 right/left 行为，66 行附近）

## 任务（110–160 行）

1. **拉链定义**：
   ```lean
   structure Zip where
     left  : List (Option SG)
     head  : Option SG
     right : List (Option SG)
   def toCfg : Zip → Cfg (Fin 108) Alph   -- none → blankA，some s → symOf s
   def ofCfg : Cfg (Fin 108) Alph → Zip   -- 逆向（blankA → none，其余查 symOf）
   ```
2. **往返（验收 1）**：`ofCfg ∘ toCfg = id`（在头格不是非法值的条件下；若 `ofCfg` 需要前提，写成带前提的版本并说明）。
3. **`pushWr` 对齐（验收 2，核心）**：
   ```lean
   theorem pushWr_zip (c : SG) (z : Zip) :
       -- 写 head 为 some c，然后右移：head 变 right 的头（原为空则 none），right 变尾
       step (toCfg (z.write c)) = toCfg (z.writeHeadRight c)
   ```
   具体形态按 `TM.move` 的 right 行为写：**右移后新头 = 原 right 头，若 right 空则 `none`**。
   这条定理成立即 #6 收口（严格等式，不再差一格）。
4. **数字（必须有 `≠`）**：`#eval`：`(Zip.mk [] none []).head = none`；
   证 `none ≠ some SG.z1`；`4 ≠ 3`；`toCfg` 后 head 的 `val`（4 vs 3）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchBlankLane` + `PvsNP.SavitchLaneAlign` + `PvsNP.TuringMachine`
- 不改任何已有文件；`pushWr_zip` 若不成立如实报 ❌ + 差项

## 判据
两条命令 EXIT=0；`pushWr_zip`（严格等式）；`none ≠ some SG.z1`

## 报告（≤ 9 行）
拉链成没成（首句）｜#6 是否真绿（严格等式与否）｜roundtrip｜数字｜
commit｜行数｜EXIT｜公理表｜发现
