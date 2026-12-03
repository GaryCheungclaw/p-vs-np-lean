# CARD L13e · 深度语义进 δ：`depthBr` 按进位二选一（`base` / `pushRd`）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDepthDecide.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDepthDecide.lean`｜**22 分钟**
- 背景：三块砖都齐了 —— `scanIsZero`（spec）、扫描机 `scan_run_carry`（L12v2）、`frameDepth`（L13d，偏移 `1+2w`）。
  缺最后一下：**让 `depthBr` 按进位二选一**（z0 → `base`，z1 → `pushRd`），这样「k=0 走基例」才真进 δ。

## 只读这几个
- `PvsNP/SavitchDepthBranch.lean`（`realTM16` / `depthTst` 108..111 / `depthBr` 112..115）
- `PvsNP/SavitchDepthScan.lean`（`scan_run_carry` / `carry_z1_iff_scan` / `depthBrOf_z0` / `depthBrOf_z1`）
- `PvsNP/SavitchFrameDepth.lean`（`frameDepth` 偏移 `1+2w`）

## 任务（110–160 行）

1. **新机**：
   ```lean
   def delta16u (s : Fin 116) (g : Alph) : Fin 116 × Dir × Alph :=
     if depthBrZ0? s then (base 号, Dir.stay, g)      -- 进位 z0（= k 全零）
     else if depthBrZ1? s then (pushRd 号, Dir.stay, g) -- 进位 z1（= k > 0）
     else delta16s s g
   ```
   方向/落点按带面定，理由写文件头。
2. **旧边不变（验收 1）**：`delta16u_elsewhere`（非 depthBr 格逐字 = `delta16s`）+ 差异格数（8 = 2 相 × 4 进位？按实测）。
3. **二选一（验收 2、3）**：
   ```lean
   theorem depthBr_z0_to_base (…) : (delta16u ⟨114, _⟩ g).1.val = 44
   theorem depthBr_z1_to_pushRd (…) : (delta16u ⟨115, _⟩ g).1.val = 8   -- pushRd 号按实测
   ```
4. **与规格对上（验收 4）**：一条注释/定理：`k = 0 → frameDepth = some 0 → 进位 z0 → base`，链路逐段引用已有定理名。
5. **数字**：`#eval`：114 / 115 / 44 / 8（pushRd 号以源码为准）；证 `(114:ℕ) ≠ 44`、`(115:ℕ) ≠ 8`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件；`realTM16` 原封不动
- 编译一过立刻 commit
- 文件头写明：`descend→depthTst` 仍未进 `delta16`（这是下一步）

## 判据
两条命令 EXIT=0；两条二选一定理；`114 ≠ 44`

## 报告（≤ 9 行）
进 δ 没成（首句）｜差异格数｜二选一实测｜数字｜
commit｜行数｜EXIT｜公理表
