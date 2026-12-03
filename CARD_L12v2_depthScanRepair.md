# CARD L12v2 · 修孤儿文件 `PvsNP/SavitchDepthScan.lean`（只许动这一个文件）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 **唯一例外卡**：允许修改 `PvsNP/SavitchDepthScan.lean`（它是上一条线中断留下的孤儿，未提交）
- 🔴 除此之外**不改任何已有文件**；只 `git add PvsNP/SavitchDepthScan.lean`，严禁 `git add -A`
- 限时 **22 分钟**

## 现状（实测）
`lake env lean PvsNP/SavitchDepthScan.lean` → **EXIT=1**，278 行，8 处 error（另有 `if_pos/if_neg` 弃用 warning）：

```
110:55 unsolved goals
164:12 rewrite 找不到匹配
178:12 rewrite 找不到匹配
191:61 rewrite 找不到匹配
194:33 rewrite 找不到匹配
205:37 rfl 失败
206:37 rfl 失败
216:6 No goals to be solved
```

文件结构看起来是对的（`delta16s` / `scanRun` / `scanRun_cField_gen` / `scan_run_carry` / `carry_z1_iff_scan` / `W4_eq` / `scan_k5_val` / `scan_k0_val` / 公理自检）。

## 任务
1. **只修证明**，尽量不改陈述。若某条陈述确实假或证不动：
   - 降级为具体实例（`decide`）**并在报告第一行写清降了哪条**；
   - 绝不许把假陈述留着或改成 `sorry`。
2. 弃用 warning 一并清掉（`if_pos → ite_eq_left`、`if_neg → ite_eq_right`）。
3. 两条命令都必须 EXIT=0、零 error、**零 warning**：
   - `lake env lean PvsNP/SavitchDepthScan.lean`
   - `lake build PvsNP.SavitchDepthScan`
4. 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
5. 留住必须的 `≠`：`112 ≠ 108`、`114 ≠ 115`、`4 ≠ 3`。

## 提交
`git add PvsNP/SavitchDepthScan.lean` → commit message 中文：
`L12v2 修孤儿SavitchDepthScan: 8处error清零+弃用warning清掉+scan_run_carry/carry↔scanIsZero; 数字112≠108/114≠115; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤ 9 行）
修通了几条主定理（首句）｜降级了哪条（如有）｜8 处 error 各怎么过的（一行带过）｜
数字｜commit｜行数｜EXIT｜公理表
