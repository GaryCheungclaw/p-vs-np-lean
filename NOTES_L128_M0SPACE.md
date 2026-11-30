# L128 · `m = 0` 的链空间引理（切片线最后一条真缺口）

**文件**：`PvsNP/SliceFamilyM0Space.lean`（新，零 sorry / 零假定理，不改任何已存在 `.lean`）
**gate**：`lake env lean PvsNP/SliceFamilyM0Space.lean` → **EXIT=0**（见 §6）

---

## 0. 一句话结论

`chainTM_space_zero` **成了**，而且比预期**省得多**：`m = 0` 时**不需要**重做
strip 相 / loop 相 / 内层 B 游走的逐格分析——`encInput 0 tab []` 本身很短
（长 `1 + |tab|`），加上任何 TM「每步最多涨一格空间」这条**通用**事实，直接夹出：

```
space ≤ |input| + 1 + t = K + 1 + t ≤ K + 2 + t
```

`K` 的真实值 = **`1 + (l.sum + l.length)`**（因为 `|tab| = |l.flatMap CodeBits.unary| = l.sum + l.length`）。

## 1. 为什么「通用」就够（关键）

L123 的担心是「`m = 0` 的机器空间引理仓库里没有，需要新做 strip/loop 相分析」。
但下游 `SliceFamilyZeroMNum.space_fix` 只要一条**上界** `space ≤ K + 2 + t`
（再夹 `t ≤ b`、`K + 2 ≤ d` 得 `space ≤ d + b`）。而上界 `K + 2 + t` 对**任何**机器都成立：

| 事实 | 名字（`SpaceBoundTM`，已被 `EnumChainTM` 传递引入） |
|---|---|
| 单步空间 ≤ `+1` | `step_space_le_succ` |
| 跑 `t` 步：`space ≤ 初值 + t` | `run_space_le_add` |
| 从 `init`：`space ≤ |x| + 1 + t` | **`init_run_space_le_linear`** |
| 终点装得下 ⇒ 全程装得下 | `run_space_le_of_final` |

于是 `chainTM`（= `stripTM ▸ closeTM`）不需要拆相——它跟「喂了什么输入、走去哪」无关，
只跟输入长短 + 步数有关。**`hm : 1 ≤ m` 的 `chainTM_space_le*` 提供的是紧得多的多项式终点账
（`2(|x|+1)` 型），这里只要一条线性上界，所以绕开了全部相位分析。**

## 2. 结论逐条

| 名字 | 陈述 | 公理 |
|---|---|---|
| `encInput_zero_length` | `(encInput 0 tab []).length = 1 + tab.length` | `propext, Quot.sound` |
| `chainTM_space_zero_init` | `T` 任意：`chainTM B T` 在 `encInput 0 tab []` 上跑 `t` 步，`∀ i ≤ t`，`space ≤ |input| + 1 + t` | `+Classical.choice` |
| `chainTM_space_zero` | 落地形：`T = l.length`、`tab = l.flatMap CodeBits.unary`，`∀ i ≤ t`，`space ≤ (1 + (Σl + |l|)) + 2 + t` = `K + 2 + t` | `+Classical.choice` |
| `chainTM_space_zero_budget` | 对 `space_fix` 的口：`ht : t ≤ b`、`hK : K + 2 ≤ d` ⇒ `space ≤ d + b` | `+Classical.choice` |

零 `error`、零 `sorryAx`、零 `admit`。

## 3. `K` 的取值

`encInput 0 tab [] = encM 0 ++ tab ++ [] = [false] ++ tab`，长 `1 + |tab|`。
`tab = l.flatMap CodeBits.unary` 时 `|tab| = Σl + |l|`（`encNats_eq_flatMap` + `encNats_length`）。
=> **`K = 1 + (l.sum + l.length)`**，与 L123 `NOTES_L123_ZEROMNUM.md` §2/§3 里 `K = 2 + Σl + |l|`
那版的偏移差 1（那版把「终止符 false」和「候选首格」重复计了一次）。真正能对上
`space_fix` 的是本文件的 `1 + (Σl + |l|)`。

## 4. 卡在哪一相？—— 不卡

任务允许「证不出来就证否 + 说清卡哪相」。**没卡**：`m = 0` 的 strip 相（`encM 0 = [false]`
没有 `true`，`strip_count_run` 的 `m ≥ 1` 形状对不上）和 loop 相（候选区空）确实不能用
`hm : 1 ≤ m` 的老引理，但**整条空间上界不需要进入这些相**，所以既没证否、也不需要。

> 唯一要确认的是 `chainTM` 的**定义**与 `encInput` 的**长度**（`encInput_length`），
> 二者都是 `rfl`/已有 `omega` 级——本文件 `chainTM_space_zero_init` / `encInput_zero_length` 已机检。

## 5. 对 L123 的收口

把 `chainTM_space_zero`（`space ≤ K + 2 + t`，`K = 1 + (Σl+|l|)`）当成 `space_fix` 的机器前提：

```
space ≤ K + 2 + t      (本文件)
t ≤ b                  (CleanHaltsPTB B 0 b 1 给的内层停机界)
K + 2 ≤ d              (dV6b := dV6 + b 里 b 够大时成立)
⇒ space ≤ d + b        (chainTM_space_zero_budget，omega)
```

即：`NOTES_L123_ZEROMNUM.md` §5「剩余义务 = 一条新机器空间引理」**已补齐**，且是
`dV6 → dV6 + b` 方案里的那一条。零分支 `hzeroM` 的两笔账（步数 `step_fix` + 空间本文件）
现在都落到纯算术。

## 6. gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/SliceFamilyM0Space.lean > /tmp/l128.log 2>&1; echo EXIT=$?
EXIT=0

warning: mathlib: repository has local changes:
  /Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/.lake/packages/mathlib
'PvsNP.EnumChainM0.encInput_zero_length' depends on axioms: [propext, Quot.sound]
'PvsNP.EnumChainM0.chainTM_space_zero_init' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChainM0.chainTM_space_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChainM0.chainTM_space_zero_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. 只读清单（定点，未整仓通读）

* `NOTES_L123_ZEROMNUM.md`（全文，209 行结论 + §3/§5）
* `PvsNP/EnumChainTM.lean:53-70`（`chainTM` 定义）、`:247-300`（`chainTM_space_le` 拿到 `hm` 的用法）
* `PvsNP/EnumStrip.lean:255-285`（`stripTM` 定义）、`:570-600`（`strip_init_eq` / `strip_init_run` 的 `hm`）、`:255-340`（`strip_delta_*`）
* `PvsNP/SpaceBoundTM.lean:65-165`（`step_space_le_succ` / `run_space_le_add` / `init_run_space_le_linear` / `run_space_le_of_final` / `run_space_le_run`）——**关键**
* `PvsNP/EnumLoop.lean:1194`（`encInput` 定义）、`:1237`（`encInput_length`）
* `PvsNP/EnumTable.lean:55-70`（`encNats_eq_flatMap` / `encNats_length`）
