# CARD L11v · 落修法 B：`enc13b` 补两条 arm（计数器回到 stack 带）+ 三步复验

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchEnc13b.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchEnc13b.lean`｜**30 分钟**
- 背景：L11s 裁定——**计数器住在 stack 带**；`enc13` 的 `postInc/postMerge` 落默认 arm（把计数器放 scratch），
  导致三步对不上。修法 B：给 `enc13` 补两条显式 arm，得 `enc13b`；δ 支 0 条、设计层 0 条要改。

## 只读这几个
- `PvsNP/SavitchEnc13Shapes.lean`（`enc13` 全文，照抄改两条 arm）
- `PvsNP/SavitchBandVerdict.lean`（裁定依据 + `band_gap_restate`）
- `PvsNP/SavitchDepthAlign.lean`（三条冲突步的单步定理）

## 任务（150–220 行）

1. **`enc13b`**：复制 `enc13`，只把 `postInc` / `postMerge` 两相改成显式 arm（计数器在 **stack 带**，
   如实按 L11s 的裁定形态写：帧内 `c` 字段参与，scratch 保持草稿）。
   其余 arm 逐字与 `enc13` 相同。
2. **等价性（验收 1）**：除这两相外 `enc13b = enc13`：
   ```lean
   theorem enc13b_eq_enc13_elsewhere (…相 ≠ postInc ∧ ≠ postMerge…) : enc13b … = enc13 …
   ```
3. **三步复验（验收 2）**：
   ```lean
   theorem step_depthInc_postInc (…)   : step (enc13b ⟨…depthInc…⟩) = enc13b ⟨…postInc…⟩
   theorem step_depthDec_back (…)      : step (enc13b ⟨…depthDec…⟩) = enc13b ⟨…back…⟩
   theorem step_postMerge_depthDec (…) : step (enc13b ⟨…postMerge…⟩) = enc13b ⟨…depthDec…⟩
   ```
   证不动就把不成立的那条如实报 ❌ + 差项，**不许硬改结论**。
   若源码相位名与我给的顺序不同（如 depthDec 后不是 back），按源码写并在报告说明。
4. **数字（必须有 `≠`）**：修复前后左带长度（`1 vs 0` → 现在两条应相等，用 `decide` 给 `= `）；
   证 `56 ≠ 68` 保留；另给 `enc13b` 与 `enc13` 在 postInc 上的**具体差异**（某字段 1 vs 0）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchBandVerdict` + `PvsNP.SavitchEnc13Shapes` + `PvsNP.SavitchDepthAlign`
- 不改任何已有文件（`enc13` 原样保留；新版叫 `enc13b`）

## 判据
两条命令 EXIT=0；三步里 ✅ 的条数（如实）；`56 ≠ 68`

## 报告（≤ 9 行）
三步里几条 ✅（首句）｜❌ 的差项｜enc13b 与 enc13 差异字段｜数字｜
commit｜行数｜EXIT｜公理表｜发现
