# D40：`singleTM4` 接进 K 拍迭代（替掉名义 `iterStep`）

仓库 `frontier/p-vs-np-lean`，基线 HEAD `77df81d`（D39）。
新文件：`PvsNP/IterPhysical.lean`（零 sorry/admit；公理 = `propext / Classical.choice / Quot.sound`，无新增）。
**不改任何已存在 `.lean`。**

## 1. 入口对齐：逐字相同（`rfl`）

```
roundIn a n L       = cfH 0 L (hw^a ++ (hx :: (hw^n ++ [hz])))
MulUHsafe.entry a n L = cfH 0 L (hw^a ++ (hx :: (hw^n ++ [hz])))
```
⇒ `roundIn_eq_entry : roundIn a n L = entry a n L := rfl`。

所以「一拍 = acc 块 `a` × `n` 块 + 系数 `c`」就是 `singleTM4 n c` 在 `entry a n L`
上的整趟（`b := n`，乘积 `a*n`）。**入口不需要任何补丁。**

## 2. 出口对齐：差「一次翻转 + 一次状态戳」（机器层，不是带面层）

`singleTM4_run n c a n`（`singleSteps a n c` 步）的终态是

```
⟨70+c+n,  hw^n ++ hx :: hw^(a*n+c) ++ hz :: hz :: hz^(a+n) ++ L,  hz,  []⟩
```

即：**块被 `crossR` 挪到了左带近端**（顺序 `hw^n, hx, hw^(a*n+c)`），读头站在块
右侧的空白 `hz` 上，右带空。而 `roundIn` 要的是**块在右带、读头在块首 `hw`**。
两者是镜像。

关键：左带是「近端在前」存的（`Cfg.left` 注释），所以只要把左带近端逐格搬回右带
（`StreamPark.unparkTM`，`unpark_aux`），次序自动摆正：

```
unparkTM.run (a*n+c+1+n)
  ⟨70+c+n, (hw^n ++ hx :: hw^(a*n+c)) ++ (hz :: hz :: hz^(a+n) ++ L), hz, []⟩
= cfH (70+c+n) (hz :: hz :: hz^(a+n) ++ L) (hw^(a*n+c) ++ hx :: (hw^n ++ [hz]))
```

**带面逐字 = `roundIn (a*n+c) n (hz :: hz^(a+n+1) ++ L)`**
（因为 `hz :: hz :: hz^(a+n) = hz :: hz^(a+n+1)`）。

**唯一剩下的一格：状态 `70+c+n` vs `0`。**

## 3. 那「一格状态」为什么必须用另一台机

`singleTM4` 的 `accept = reject = 70+c+n`（`halted4_iff`），停机配置上 `step` 是恒等
——同一台机**无法**再走一步把状态改回 `0`。且 δ 是以状态索引的，也没有「重定向」
能绕开（下一拍 `entry` 要求状态 `0`）。

最省补法：**一台一转移小机** `stampTM`
```
δ := fun _ g => (0, g, Dir.stay)      -- accept = reject = 0
```
从任何非 `0` 态走 **1 步** → 状态 `0`，带面一格不动（`stay`）：
`stampTM_run_one`。这是唯一的新机器，1 步、1 条转移。

## 4. 交给下一棒的定理

| 定理 | 内容 | 状态 |
|---|---|---|
| `roundIn_eq_entry` | 入口逐字相同 | ✅ `rfl` |
| `singleTM4_exit` | `singleTM4_run` 终态规范化为「左带块 + 读头空白」 | ✅ |
| `singleTM4_flip` | `unparkTM` 翻转后带面 = `roundIn` 形（状态仍 `70+c+n`） | ✅ |
| `stampTM_run_one` | 一步成戳：状态 `→ 0`，带面不动 | ✅ |
| **`iterStep_physical`** | `iterStepP a n c (roundIn a n L) = HornerIter.iterStep a n c (roundIn a n L)` | ✅ |
| **`runKP_run`** | K 拍物理落在 `roundIn (accK K a) n (hzPrefixK K a ++ L)`（= `runK_run` 终点） | ✅ |
| **`iterStepsFK_physical`** | 端点 + K 拍物理账 `iterStepsKP`（每拍 `roundSteps`） | ✅ |
| `decide_*` | `n=c=1` 的翻转/成戳小例 | ✅ |

物理一拍 `roundSteps a n c = singleSteps a n c + (a*n+c+1+n) + 1`
（= `singleTM4` 整趟 `K'+(a*n+c)+n+3` + 翻转 + 成戳）。

## 5. 还剩什么（给 D41+）

1. **`iterStep` 的「名字」还挂着名义复合**：`HornerIter.iterStep` 仍是
   `TmplReemit ∘ AddU ∘ RoundMove ∘ MulU` 的四机串联。若要**名字**也换掉，
   就得把 `roundSteps` 那三段合成**一台**机（把 `unparkTM` 的翻转与 `stampTM`
   的成戳并进 `singleδ4` 的相六）：需求是「相六读带、翻转、末了一步到状态 0」
   —— 但我们这台机在 `70+c+n` 停机，相六必须在**停机之前**接上，即改
   `singleδ4` 的 `69+c+n → 70+c+n` 那条（停机边）为 → 相六入口。这是**改机器**，
   不是加定理，D41 可做，风险低（只动 D39 的 3 条边）。
2. 步数闭式 `K * singleSteps`（任务里那句）在 acc 变化时不成立；实际闭式是
   `Σ_k roundSteps a_k n c`，`a_{k+1} = a_k*n+c`（`iterStepsKP` 就是这个和）。
   若只要常数上界，用 `accK ≤ a*n^K + c*(…)` 后再放大。
