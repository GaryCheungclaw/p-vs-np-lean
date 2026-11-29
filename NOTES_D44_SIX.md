# D44 相六：`singleTM5`（翻转 + 成戳并进一台单机）—— 结论与一个「不可能」证明

绿：`lake env lean PvsNP/SingleFull5.lean` EXIT=0。零 sorry/admit；未改任何已存在 `.lean`；
axioms = `[propext, Quot.sound, Classical.choice]`（`#print axioms` 实测）。

## 0. 一句话

* **把 `unparkTM`+`stampTM` 并成一台机、一条 δ 表：做成了**（`singleTM5`）。
* 但要落点**逐字相等**，必须比 `iterStepP` 的翻转多花 **1 步**：`|S|+2` 而不是 `|S|+1`。
  `|S|+1` + 逐字端点 **不是「还没证」，是假命题**（§2 给了证明）。
* 整趟 `singleTM5_run` 只余**一条状态界**（§4 的式 (1)），与相六无关，属相一~五。

## 1. 机器（`PvsNP/SingleFull5.lean`）

`singleδ5` = `singleδ4`（`q < 70+c+n` 逐条相同）+ 两拍：

| 状态 | 读到 | 动作 |
|---|---|---|
| `70+c+n`（= `singleTM4` 的原停机态） | 任意 | 左移，进翻转态 `71+c+n` |
| `71+c+n` | `hz` | **右移一格、状态归零**（本地可辨的终点） |
| `71+c+n` | 非 `hz` | 左移、状态不动（翻转本体） |
| `≥ 72+c+n`（不可达） | 任意 | 归零 |

`singleTM5` = `singleTM4` 换 `δ`，停机态改成 `72+c+n`（本趟永不到达，故整趟不被冻结）。

## 2. 为什么「`|S|+1` 步 + 逐字端点」不可达（真命题不成立）

`singleTM4_exit` 的出口（左带**近端在前**，见 `TuringMachine.move` 的 `.left` 分支）：
读头读到的符号序列是

```
hz ,  hw × n ,  hx ,  hw × (a*n+c-1) ,  hz , hz , ...
```

* 要落到 `roundIn (a*n+c) n (...)`，读头必须**恰好**左移 `|S| = a*n+c+1+n` 格
  （多一格：带面多一个 `hw`；少一格：块尾那格留在左带），而且每步写回的符号
  **被终点逐字钉死**，只能是左移一次；
* 于是整条动作序列被钉成「`|S|` 个 left + 1 个 stay」，唯一自由是「stay 落在第几步」；
* 但 `a` 是运行期数据：取 `a` 与 `a+1`，两条运行的读符号序列前 `n+2` 步**完全一样**
  （`hz, hw^n, hx`），而 δ 只看 `(状态, 当前符号)` ⟹ 状态轨迹也完全一样
  ⟹ 之后每个 `hw` 上的动作一模一样；
* 可两者要求的 stay 位置差 `n` 步（`|S'| = |S| + n`）⟹ 必有一个落点错。

**结论**：任何 `(状态,符号) → (状态,符号,方向)` 的机（δ 在 `q<70+c+n` 与 `singleδ4` 相同）
都不可能做到。想要「一台机 + 逐字端点」，只能多花 1 步。

## 3. 可做的版本（本文件的做法，`singleTM5_flip`）

终点用 **`hz`** 判（块后第一格，唯一的本地可辨信号），多出来的那一步用**「右移一格」抵消**：

1. 步 1：`(70+c+n, hz)` 左移 → 翻转态 `71+c+n`；
2. `|S|-1` 步：`chain_F` 把块 `hw^n ++ hx :: hw^(a*n+c)` 逐格搬回右带
   （写同样的符号、移同样的方向 ⟹ **带面与 `unparkTM` 的出口逐字相同**）；
3. 步 `|S|+1`：读到块尾 `hw`，再左移一格 → 读头到块外第一格 `hz`；
4. 步 `|S|+2`：读到 `hz`，**右移一格 + 归零** —— 把这一格 `hz` 还回左带，
   读头落回块的最后一格 `hw`。

净效果（`singleTM5_flip`，**无条件**）：

```
(singleTM5 n c).run (singleSteps a n c + (a*n + c + 1 + n) + 2) (roundIn a n L)
  = cfH 0 (hz :: hz :: hz^(a+n) ++ L) (hw^(a*n+c) ++ hx :: hw^n ++ [hz])
```

与 `singleTM4 ▸ unparkTM ▸ stampTM`（`IterPhysical.iterStepP`）的端点**逐字相同**，
只多 1 步；`roundSteps5 a n c = singleSteps a n c + (a*n+c+1+n) + 2`。

## 4. 唯一剩余：相一~五的状态界（与相六无关）

`singleTM5_run` / `iterStep_single` 已证，但带一条前提：

```
(1)  ∀ i < singleSteps a n c ,
       ((singleTM4 n c).run i (roundIn a n L)).state < 70 + c + n
```

理由：相一~五的两机同步只用 `δ5 = δ4`（`step_agree45`）+「`TM4` 只在 `70+c+n` 停」，
所以只要 `TM4` 沿途没到 `70+c+n`，两机逐步相同（`run_agree45`，已证）。
**补法（下一步，1 小时量级）**：证 `singleδ4` 在 `[0, 70+c+n]` 内闭合（`≤ 70+c+n`，
纯 `split_ifs + omega`，各分支都 `≤ 70+c+n`）→ `run_state_lt` 得沿途 `≤ 70+c+n`；
再排掉 `= 70+c+n`（唯一入口是 `69+c+n`，只在 `singleSteps-1` 拍到）即可去掉 (1)。
这条与相六**零耦合**，是相一~五的老账。

## 5. 附带结论（给 D 线收口用）

* `iterStepP` 可以整体换成 `roundSteps5` 的**单机**版本：
  `iterStep_single : iterStepS a n c (roundIn a n L) = iterStepP a n c (roundIn a n L)`（mod (1)）。
* `iterStepsKP` 的每拍步数应整体 `+1`（`roundSteps5 = roundSteps + 1`），
  D42/D43 的闭式上界只增 `K`，结论不变。
