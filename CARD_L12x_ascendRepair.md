# CARD L12x · 上升入口的带面修复：`base` 支回写 `md` 而不是 `symOf bl`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchAscendRepair.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchAscendRepair.lean`｜**22 分钟**
- 背景：L12t 把控制边 `bkJoin → base` 打通了，链实测 107 → 44 → 32 → 84。
  但**带面还差**：`base` 支每步写 `symOf bl = 0` 并右移，三步后右带仍空、`md` 不在带上（`0 ≠ 4`），
  与 `enc13` 的 `peekGo` 入口要求对不上。本卡只修这一处：**回写符号换成 `md`**，验带面。

## 只读这几个
- `PvsNP/SavitchAscendEntry.lean`（`realTM15q` / `delta15q` / 链 107→44→32→84 / `writeback_gap`）
- `PvsNP/SavitchEnc13Shapes.lean`（`peekGo` 入口的带面要求）

## 任务（110–160 行）

1. **新机**：
   ```lean
   def delta15r (s : Fin 108) (g : Alph) : Fin 108 × Dir × Alph :=
     if basePhase? s then (…, Dir.stay, Alph.md)   -- 或按带面需要 right
     else delta15q s g
   ```
   方向/符号按**带面要求**定，文件头写理由。
2. **修复验证（验收 1、2）**：
   ```lean
   theorem base_writes_md (…) : …  -- 落点带上出现 md
   theorem md_on_tape_after_chain (…) : Alph.md ∈ (run 3 起点).left ∨ … ∈ right
   theorem gap_closed (…) : <原 0 ≠ 4 的差项消失的具体陈述>
   ```
   若仍有差，**如实报差在哪一格**。
3. **与 enc13 对上（验收 3）**：给一条「链走完后，带的形态 = `peekGo` 入口要求」的定理，或明确写出还差哪一项。
4. **数字**：`#eval`：链上四个状态字 107 / 44 / 32 / 84；证 `(4:ℕ) ≠ 0`、`(0:ℕ) ≠ 4`（方向不同的两个断言），
   以及「修复前右带空、修复后非空」的 `#eval` 布尔对比。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchAscendEntry` + `PvsNP.SavitchEnc13Shapes`
- 不改任何已有文件；`realTM15q` 原封不动，新机另起
- 文件头写清：仍是候选，`descend→depthTst` 未接（不在本卡范围）

## 判据
两条命令 EXIT=0；`base_writes_md` / `md_on_tape_after_chain`（或如实报差）；`4 ≠ 0`

## 报告（≤ 9 行）
带面修好没成（首句）｜md 上带没上带｜与 enc13 入口差哪项｜数字｜
commit｜行数｜EXIT｜公理表
