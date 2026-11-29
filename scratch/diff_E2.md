# diff_E2 —— 桥走哪条出口（选型记录）

## 三条候选出口

`NOTES_E1_SIMLOOP.md` §3 给了三条把「一步」缝到「下一步」的候选出口：

1. **`phase12Out`**（阶段 1+2 的落点）—— 状态格在左文，需要把整段状态格搬回右文（diff_E1 的 ④）；
2. **`oneStepOut`**（`StepOneStep.oneStepOut`，整步的落点）—— 左文/头符号与 `oneStepIn` **逐字相同**；
3. **自造中间形** —— 需要额外引理把 `oneStepOut` 与中间形互转，又多一份搬段。

## 选 ②：`oneStepOut`

`StepOneStep.oneStepIn` / `oneStepOut` 的带形对比（只差「格区」那一段）：

```
oneStepIn  W q m k a v A L R6 :
  state = Sum.inl (Sum.inl 0)
  left  = s :: L            head = o
  right = (encCfgW W q ((m,false) :: A ++ (a,true)  :: (v,false) :: [])).tail
            ++ (s :: o^(k+1) ++ z :: R6)

oneStepOut W q m k a v A L R6 :
  state = Sum.inr^5 1
  left  = s :: L            head = o                     ← 相同
  right = (encCfgW W m ((m,false) :: A ++ (a,false) :: (k,true) :: [])).tail
            ++ (s :: o^(k+1) ++ z :: R6)
```

两件事当场免费：

- **④「左文状态格搬回右文」免费**：`left` 与 `head` 完全相同（`s :: L` / `o`）；
- **③「挪标记位」只翻两个 `Bool`**：把下一步的参数取成 `q' := m, m' := m, A' := A, a' := a, v' := k`，
  则 `oneStepIn` 的格区 = `(m,false) :: A ++ (a,true) :: (k,false) :: []`，
  与 `oneStepOut` 的 `(m,false) :: A ++ (a,false) :: (k,true) :: []` 差别只有两处标记位；
- **状态格不用改写**：`oneStepOut` 的状态格已经是 `encCellW W m`（= 下一步的 `q'`），
  所以 `fillW`/`fillL` 那套「定宽改写」在这个入口下**一个都用不上**（它们是给阶段 12 出口准备的）。

## 桥剩下的活：两次「扫到目标、翻一格标记位」

编码里一格是 `o^(v+1) (z|x) w^(W-(v+2))`，标记位只差 **一个符号** `z ↔ x`。所以：

| 段 | 机器 | 干什么 | 步数 |
|---|---|---|---|
| P1 | `toX` | 右走撞到 `x`（= `(k,true)` 格的标记位），改 `z`，左退一步 | `|Ys₁|+3` |
| P2 | `toZ` | 左走撞到第一个 `z`（= `(a,false)` 格的标记位），改 `x`，左退一步 | `|Ys₂|+2` |
| P3 | `navLpass` | 左走撞 `s`（状态格与镜像格之间的分隔）再左一步 | `|Xs₃|+2` |
| P4 | `navLthenR` | 左走撞 `s`（配置左文那格）再右一步，头回到状态格第 0 格 | `|Ys₄|+3` |

`navLpass` / `navLthenR` 是 E2 早前已经跑绿的现成机件（`PvsNP/StepBridge.lean` §1），
所以本棒真正新写的只有 `toX` / `toZ` 两台，以及四段的「接线带形」（把 `oneStepOut` 的右文
按 `brY1 / brR1 / brY2 / brX3` 切开，和把四段接缝严格对上）。

## 结论

- 选 ②（`oneStepOut` 入口）比走 ①（`phase12Out` 入口）省掉：状态格改写机（`fillW`）+ 镜像格搬段机 + 一次 `mmInGen` 前置。
- 代价：`oneStepOut` 的编码要求 `a + 2 = W`（已有的 `StepOneStep.oneStepOut_right` 前提 `haW`），
  所以 `bridge_hlink` 会把 `haW : a + 2 = W` 原样当**显式前提**往下传。
- 桥的总步数：`6W + 2W|A| + 2k + 9`（`brT_eq`，Lean 里已证）。
