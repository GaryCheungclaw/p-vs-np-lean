# NOTES_D47_ITERSINGLE — K 拍 · 单机版步数账（D 线收尾）

日期：2026-11-29 · 仓库 frontier/p-vs-np-lean · 起点 HEAD d0ef2b1
新文件：`PvsNP/IterSingle.lean`（不改任何已存在 `.lean`）

## 结论

| 定理 | 内容 |
|---|---|
| `runKSingle` | K 拍**单机**串联：每拍 `singleTM5` 跑 `roundSteps5`，acc `a ↦ a*n+c` |
| `iterStepsSingle` | K 拍单机**总步数**：`roundSteps5 a n c + iterStepsSingle k (a*n+c)` |
| `runKSingle_eq_runKP` ★ | 单机 K 拍 = 三段两台 K 拍（`IterPhysical.runKP`）**落点逐字相等** |
| `iterStepsSingle_run` ★ | 单机 K 拍落点 = 名义 `runK` 终点（`runK_run` 的等号，逐字） |
| `iterStepsSingle_eq` | `iterStepsSingle = iterStepsKP + K`（相六合并：每拍多正好 1 步） |
| `iterStepsSingle_le` | 常数界：`(∀x, roundSteps x n c ≤ Cs) ⟹ iterStepsSingle ≤ K*(Cs+1)` |
| `iterStepsSingle_le'` | 紧界：`(∀x, roundSteps5 x n c ≤ Cs) ⟹ iterStepsSingle ≤ K*Cs` |

## 证明要点

1. **一拍对齐**：`SingleClosed.iterStep_single'`（无条件）给 `iterStepS = iterStepP`；
   `IterPhysical.iterStepP_run` 再把右端化成下一轮 `roundIn (a*n+c) n (hz::hz::hz^(a+n)++L)`。
   注意 `iterStep_single'` 的形参序是 `(n c a)` —— 用命名参数传，别按 `(a n c)` 位置传。
2. **归纳**：`runKSingle_eq_runKP` 对 `K` 归纳（`generalizing a L`），每步 `1 ≤ a*n+c`
   由 `Nat.mul_ne_zero` + `omega` 得。
3. **端点**：`runKP_run` + `(runK_run ...).symm` 收尾。
4. **步账**：`iterStepsSingle_eq` 直接归纳 + `roundSteps5_eq`（`roundSteps5 = roundSteps + 1`）+ `omega`。
5. **界**：宽界走 `InitBridgeWire.iterStepsKP_le_uniform`（`roundSteps ≤ Cs`）+ `K*Cs + K = K*(Cs+1)`
   （`ring`）；紧界直接归纳 `Cs + k*Cs = (k+1)*Cs`。

## 验证

- `lake env lean PvsNP/IterSingle.lean` → EXIT=0（唯一 warning 是 mathlib 本地改动，无关）。
- 零 sorry / 零 admit。
- `#print axioms`（临时 scratch，跑完即删）：
  - `runKSingle_eq_runKP` / `iterStepsSingle_run`：`[propext, Classical.choice, Quot.sound]`
  - `iterStepsSingle_eq` / `iterStepsSingle_le`：`[propext, Quot.sound]`
  - `iterStepsSingle_le'`：`[propext]`
  - 全部 ⊆ 允许集 {propext, Quot.sound, Classical.choice}。
- olean 已补：`.lake/build/lib/lean/PvsNP/IterSingle.olean`。

## 剩余

D 线（单机 step 账）到此**清零**：无条件端点（D46）+ K 拍账（D47）齐了。
下游可直接把 `iterStepsSingle`/`iterStepsSingle_run` 当「一台机器跑 K 拍」的黑盒用。
