# CARD L11m · 对齐验证（二）：清栈 + back 六条边逐条对照 `enc13`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchClearStackAlign.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchClearStackAlign.lean`｜**25 分钟**
- 背景：L11k 证了 `base→backOpen` 逐字对齐；L11d 证了 `pushRd→popTst` 不对齐。
  本卡把中间六条边一次查完，**一正一负的清单就齐了**。

## 只读这几个
- `PvsNP/SavitchEnc13Shapes.lean`（`enc13` + 各相形状）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15` / `delta15`）
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 的 `popRd/popMv/back/bkShift/bkJoin` 五支）
- `PvsNP/SavitchRealTM.lean`（`carryOfNat` / `carryIdx`）

## 六条边（每条：机器单步 + 期望形状 + `decide` 实例）

| # | 边 | δ 写什么 | 期望落点 |
|---|---|---|---|
| 1 | `popRd → popMv` | 写 `blankA`、stay | `⟨popMv c, stack.tail, blankA, scratch⟩` = `enc13(popMv)` |
| 2 | `popMv → back` | 写 `symOf carry`、stay | `⟨back c, stack, symOf c, scratch⟩` = `enc13(back)` |
| 3 | `back → bkShift`（Ph13） | 写回、`right` | `⟨bkShift c, symOf c :: stack, headSym scratch, tail⟩` |
| 4 | `bkShift → bkJoin`（Ph13） | 原样、stay | 带面不动、状态 104+c |
| 5 | `bkJoin → mergeAll`（τ=z1） | 原样、stay | 48+c |
| 6 | `bkJoin → mergeAny`（τ=z0） | 原样、stay | 52+c |

对每条：
1. 证 `delta15` 的单支（`simp` 级）
2. 证 `realTM15.step` 精确构型（照 `SavitchBaseAlign.step_base_cons` 的写法）
3. **判定对齐**：与 `enc13` 的形状定理逐字比对（`rw` 或 `decide` 具体实例，例如
   `n=4`、`stack=[z1,z0]`、`scratch=[z1]`、`carry=z1`），给出 ✅/❌ 结论；
   不一致的给数值差（哪一字段、差多少）。
4. 数字：`popRd=20+c / popMv=24+c / back=28+c / bkShift=100+c / bkJoin=104+c / mergeAll=48+c / mergeAny=52+c`，
   `#eval` 全打一遍；至少证一条 `≠`（如 `20 ≠ 24`）。

## 结论（文件头 + 末段）
写一张表：**六条边各是 ✅ 还是 ❌**，并与已知两处（`base→backOpen` ✅、`pushRd→popTst` ❌ 差一格）并列。
**不要给假结论**：哪条对不上就写对不上，给差项。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchEnc13Shapes` + `PvsNP.SavitchDriverBackFix` + `PvsNP.SavitchBaseAlign`
- 不改任何已有文件

## 判据
两条命令 EXIT=0；六条单步定理全证；表里每条都有 ✅/❌ + 依据（数值）；`20 ≠ 24`

## 报告（≤ 10 行）
六条里几条 ✅（首句）｜❌ 的是哪条、差什么｜数字表｜`20≠24`｜
commit｜行数｜EXIT｜公理表｜与预期不符处
