# T9 第九批 · 原地对调机 `segSwap`（开工记录）

日期：2026-11-26
分支：`swap2_261126`，起点 `85774d7`
文件：`PvsNP/T9Loop8.lean`

## 要接的缝（第六批判定：纯置换、格块恒非空）

```
oneStep 出口： hd │ pre │ B │ s │ o^(k+1) z │ R6      （pre = roundMid W m ++ encCellW W m，长 2W）
roundIn 入口： hd │ pre │ s │ o^(k+1) z │ B │ R6
```

两者左文/头逐字相同（`s :: L` / `o`），只有中间那块要对调。

## 做法

区 `Z = B ++ srcSeg k`（`srcSeg k = s :: encU k`，`n = |B| + k + 3`），原地左旋 `|B|` 次：

* `walkR`：home（位置 0）→ 区首（位置 2W）；
* `segRot n |B|`：`sr_loop_run`（`|B|·(2n-1)` 步，全程不停机）；
* `walkL`：区首 → home。

出区 = `srcSeg k ++ B`，正好是 `roundIn` 的 `s │ 源段 │ R₂`（`R₂ = B ++ R6`）。带长逐字不变（置换）。
`y` 只在状态里，**不落带** —— 出口带子的 `y` 个数 = 入口的 `y` 个数（= 0）。

## 开工时先量（不照注释写）

文件头的 `walkR (2W+1) … 总 4W+6` 与第六批笔记的 347 步账都对不上，先 `#eval` 量清楚再写定理。

## 纪律

* 每绿一块立刻 commit；单个证明不超 40 分钟硬冲。
* 零 sorry / 零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`。
* 一次只跑一个 lean 进程。
