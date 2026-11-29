# D41：入口桥串进整趟 + K 拍步数上界（`PvsNP/InitBridgeWire.lean`）

绿：`lake env lean PvsNP/InitBridgeWire.lean` EXIT=0。零 sorry/零新机器/零改旧文件。

## 1. 入口桥串进取数 ✅（复用，不造机）
* `entryTotal a n = (2*(a+n)+3) + (a+1)`（`2*(a+n)+3` = D13 `initTM`，`a+1` = D12 `coeffTM` 读首块）
* `entryWire_run`：`coeffTM.run (a+1) (initTM.run (2*(a+n)+3) (roundIn a n L))`
  `= cfH 2 (hread :: hw^a ++ L) (o^n ++ [hz])`
  —— 就是 `InitBridge.pipeline_run_one` 的原样复用（定理本身 D13 已在，本文件把它
  以「入口桥 = 2(a+n)+3 步 + a+1 步」的步账口径重述，`entryWire_steps` 用 `entryTotal` 写）。
* ⚠️ 仍未闭合的那一格（老账，不是本文件新增）：`hread :: hw^a ++ L` → `addIn a n a L`
  的搬运机仍缺（CoeffPerRound §「语义缺口」）。所以「入口桥 → 取数 → 下一拍 roundIn」
  这条**系数路线**没串完；本文件的整趟仍是 `singleTM4` 物理路线（D40）。

## 2. accK 放大 ✅
* `accK_step_le`：`a*n + c + c ≤ (a+c)*(n+1)`（前提 `1 ≤ n`；`n=0` 时**假**，见下）
* `accK_le_add`：`accK n c K a + c ≤ (a+c)*(n+1)^K`（归纳，`n ≥ 1`）
* `accK_le`：`accK n c K a ≤ (a+c)*(n+1)^K`
* 关键修正：`(a+c)*(n+1)^K` 这个形在 `n = 0` 时**不成立**（`a=0,c=1,n=0`: acc 恒 1，
  界 1*1^K=1 恰好够；但 `a=0,n=0,c=5`: acc=5 > (5)*1？否 —— 真正坏的是中间步
  `a*n+c+c ≤ (a+c)(n+1)` 在 `a=0,n=0,c=1` 处 `2 ≤ 1` 失败）。所以定理带 `hn : 1 ≤ n`，
  与物理侧 `roundSteps` 的前提一致（D40 每拍都要求 `1 ≤ n`）。

## 3. K 拍步数显式 ✅
* `stepAccs n c K a = [a, a*n+c, (a*n+c)*n+c, …]`（长度 `K`）
* `iterStepsKP_eq_sum`：`iterStepsKP n c K a = Σ_{x∈stepAccs} roundSteps x n c`
* `iterStepsKP_eq_sum_len`：同上 + `length = K`

## 4. 常数上界 ✅（一致界版）
* `iterStepsKP_le_uniform`：`(∀ x, roundSteps x n c ≤ Cs) → iterStepsKP n c K a ≤ K * Cs`
* `wholeRun_steps_le`：同上的整趟口径。
* **还没做**：把 `Cs` 落到具体表达式（需要 `roundSteps` 对 `a` 的单调性：`a ≤ b → roundSteps a n c ≤ roundSteps b n c`，
  拆到 `mulSteps / roundMoveSteps / addSteps` 各自的单调性，均是线性式，可做但今晚没做）。

## 5. wholeRun_physical ✅
* `wholeRun K a n c L := runKP n c K a (roundIn a n L)`
* `wholeRun_physical`：端点 `roundIn (accK K a) n (hzPrefixK K a ++ L)`
  ∧ 步账 `= Σ_k roundSteps a_k` ∧ 递推 `iterStepsKP (K+1) a = roundSteps a n c + iterStepsKP K (a*n+c)`

## 6. 剩下的（D42 建议顺序）
1. `roundSteps` 单调性（`a ≤ b → roundSteps a n c ≤ roundSteps b n c`）⇒ 把 §4 的 `Cs`
   落成 `roundSteps ((a+c)*(n+1)^K) n c`，得到**无条件** `K × 常数` 闭式。
2. 「相六」：把 `unparkTM` 翻转 + `stampTM` 成戳并进 `singleδ4`（改 D39 的停机边
   `69+c+n → 70+c+n` 为 → 相六入口），使 `iterStep` 的**名字**也变物理单机。
3. 系数路线闭合：`hread :: hw^a ++ L` 的搬运机（D22 遗留）。
