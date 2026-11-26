# T9 第十批 · 搬段逆收口（T9Loop10）

日期：2026-11-26
分支：`t9fin_261126`，起点 `afea946`
文件：`PvsNP/T9Loop10.lean`（namespace `PvsNP.T9I`）

## 开工第一件事：先 `#eval` 量，不照注释写

| 量什么 | 第 1 组 W=5, `A=[]`, a=3, k=1 | 第 2 组 W=6, `A=[(1,false)]`, a=4, k=1 |
|---|---|---|
| `seamB` 长（格块） | 10 | 18 |
| `seamN`（区） | 14 | 22 |
| 搬段逆步数 `backSteps` | **134** | **202** |
| 整轮+逆 `loopBackSteps` | **758** | **1360** |

（`backSteps = 4W + 6 + (k+3)·(2n-1)`：区左旋 `k+3` 次就是 `srcSeg k` 的长度。）

## 一、搬段逆接上了（`backTM` = `segSwap` 左旋 `k+3` 次）

`back_run`：从整轮出口 `loopOut`（`roundOutC` 的带子）跑 `backSteps` 步，**全程不停机**，落到

```
roundMid W m │ 镜像格(k) │ B │ s │ encU k │ R6
```

即 `srcSeg k ++ B ↦ B ++ srcSeg k`（纯置换，带长逐字不变）。
做法零新机器：`segSwap_core` 现成，`n = seamN W A a k`，旋转次数换成 `k+3`，
区取 `z0 = s`、`zt = encU k ++ seamB W A a k`（`srcSeg k = s :: encU k` 直接对上）。

`loopBackTM = loopTM ▸ backTM`，`loopBack_run`：从 `oneStepIn` 一路（758 / 1360 步）跑到搬完的出口。

## 二、备用格：机器检查结果 = **不差格数，差旗标**

`#eval` 解 `decCellsAuxW`：

| | 出口格块 `seamB W A a k` | 入口格块 `encCellsW W (A ++ [(a,true),(v,false)])` |
|---|---|---|
| 第 1 组 | `[(3,false),(1,true)]` —— 2 格 | `[(3,true),(2,false)]` —— 2 格 |
| 第 2 组 | `[(1,false),(4,false),(1,true)]` —— 3 格 | `[(1,false),(4,true),(2,false)]` —— 3 格 |

* **格数相同**（两边都是 `|A|+2` 格，长度都 `W·(|A|+2)`；`#eval` 报 10=10）。
  所以第九批笔记里「还差一格」的**形状判断不成立**：不是少一格。
* 真正差的是**末格**：出口末格是「头格 `(k,true)`」（`encHeadW`），
  入口末格是「普通格 `(v',false)`」（`encCellW`），而且入口的 `(a',true)` 在倒数第二位。
  旗标 `true → false`，**永远对不上**。

形式化：`block_tail_ne`（全参数）：
`A ++ [(a,false),(k,true)] ≠ A' ++ [(a',true),(v',false)]`（`List.getLast?` 一比，`true ≠ false`）。

## 三、T9 在 `oneStep` 层**没**闭环，差两条硬账（都是全参数全称）

`backOut_right_ne_oneStepIn`（对 `oneStepIn` 的任何参数都不等，与第九批 `loopOut_right_ne_oneStepIn` 同级）：

* **账 ①（格块）**：上面那条 —— 格块末格旗标。
* **账 ②（镜像格）**：出口镜像格装的是**源值** `encCellW W k`，入口装的是**当前状态** `encCellW W m`。
  `encCellW_val_inj`：`encCellW W k = encCellW W m ⇒ k = m`。
  即搬完段之后还得「源值 = 状态」才有资格进下一轮 `oneStep`；`#eval` 里自然参数（q'=2, m'=2）
  的**第一处不同就在第 7 位**（`encCellW 5 1` 的 `z` vs `encCellW 5 2` 的 `o`），正是镜像格这一格。

证明路子（不靠猜位）：两边前缀都长 `2W`（`eq_of_append_eq_append` 剥掉）→
`seamB W A a k ++ (s :: …) = encCellsW W (A' ++ …) ++ (s :: …)` →
`noS_append_s_inj`（`s`-自由前缀消去，`noS_encCellsW`）得格块相等 →
`encCellsW_inj`（用 `decCellsAuxW` 当左逆 + `encCellsW_length` 定长）得格子串相等 →
`block_tail_ne` 收尾。

## 四、结论一句话

搬段逆接上了（134 / 202 步，整条 758 / 1360 步全程不停机）；**环没闭**，闭不上的是
「格块末格旗标」和「镜像格装源值还是状态」这两条 —— 都是带子内容问题，不是走位问题，
下一批要动的是 `oneStepIn` 的格块形状或 `roundTM` 出口的镜像格取值，`segSwap` 这一层已经没有余量。

## 纪律核对

* 零 `sorry` / 零 `admit`；公理只 `propext` / `Classical.choice` / `Quot.sound`。
* `bash tools/gate.sh` 全绿：构建成功、审计 **465** 条定理、文档核对 OK。
* 只加 `PvsNP/T9Loop10.lean` + `PvsNP.lean` / `Audit.lean` 登记。
