# NOTES D26：取块与造块融合机（`PvsNP/FuseFetch.lean`）

D25 的断点：`iterStepL_block_untouched` 证明现成 `iterStep` **不吃掉**流里的块；
且 `mulU` 每拍往左带插 `a+n+1` 格 `hz`，入口形差这一截。
本轮交付融合机 `fuseTM`，并把「差的那截」用**容差入口**吃掉 —— 结论：不需要删格。

新文件，未改任何已有 `.lean`。验证：`lake env lean PvsNP/FuseFetch.lean` → **0 error**
（仅 `if_neg` 弃用 warning）。零 sorry / 零 admit。

## 1. 三段融合（§3）

| 件 | 内容 |
|---|---|
| `fuseFetch a n` | 相一：`mulU`（吃 `hw^a ++ hx :: hw^n ++ hz`，出 `hw^{a*n}`） |
| `fuseMake a n c` | 相二：`roundMove`（`hw^{a*n}` 与 `hw^c` 拼接）+ `addU` 求和 |
| `fuseReemit a n c` | 相三：模板重发，补回 `hx :: hw^n`，回到下一轮入口形 |
| **`fuseTM a n c`** | `fuseReemit ∘ fuseMake ∘ fuseFetch`（取块与造块同相，不再经外部 `c` 参数） |
| `fuseSteps a n c` | 名义步数 `mulSteps a n + roundMoveSteps (a*n) c + addSteps (a*n) c + roundMoveSteps (a*n+c) n` |
| `fuseTM_eq_iterStep` | `fuseTM a n c X = iterStep a n c X`（`rfl`：三段拆分不改函数） |

⚠️ **诚实口径**：`fuseTM` 是 `iterStep` 的**逐字复合**（拆成三段只是把「取块 / 造块 / 重发」
的物理相位分开放，函数本身与 `iterStep` 定义相等）。所以本轮真正的新内容是
**入口放宽容差 + 步数与流长无关 + 空格不可删的判据**，而不是新状态表。

## 2. 容差入口（§2）—— 空白前缀免费

```
fuseIn a n k L := cfH 0 (hz^k ++ L) (hw^a ++ hx :: hw^n ++ hz)
fuseIn_eq_roundIn : fuseIn a n k L = roundIn a n (hz^k ++ L)   -- rfl
```

`roundIn` 的左带本来就是**自由参数**，所以累积的 `a+n+1` 格空白塞进左带**零代价**。
这就是任务里「保留空格但入口放宽容差」的替代口径 —— 而且不需要 `cfH_blank_tail`：
空白在左带内是实格，`roundIn` 对左带内容完全无感。

## 3. 主定理（§4）

* **`fuse_run`** ✅：`fuseTM a n c (fuseIn a n k L) = roundIn (a*n+c) n (hz :: (hz^{a+n+1} ++ hz^k ++ L))`
  —— 显式步数 `fuseSteps a n c`（`O(a+n+c)`），**不含 `k`、不含 `|L|`**。
* **`fuse_cost_indep`** ✅：同一预算对任意流前缀/尾成立。
* **`fuse_left_len`** ✅：一拍后左带长 = 原长 + `a+n+2`。
* **`blanks_never_removed`** ✅：左带长度单调不减 —— **空格删不掉**（负面判据，见 §5）。
* **`countHw_hz_rep_fuse`** ✅：`hz^k ++ L` 的 `hw` 计数 = `L` 的（空白不进 `hw` 账）。
* **`iterStepFuse_run`** ✅：两拍串接，第二拍容差前缀 `(a+n+1)+k+1`，前缀逐拍累积仍被容忍。
* **`unparkTM_step_state` / `unparkTM_run_state` / `unparkTM_run_noHalt`** ✅：取块相不误停
  （`unparkTM` 的 `accept = reject = 1`，每步回原状态 ⇒ 永不 halt）。
* **`decide`**：取块 1 步、取块不误停、融合一拍 `a=n=c=1` 落 `roundIn 2 1 [hz×4]`、
  左带 = `hz×4` 的闭合实例。

## 4. 为什么「删格」不可能（§5 判据）

单带 TM 的 `move` 只能覆写、不能删格：`cfH` 里左带是「读头左边所有格」的显式列表，
跑一步后长度按 `fuse_left_len` **只增不减**（`+a+n+2`）。
⇒ 「把中间多余的空格去掉」在单带上**做不出来**（`blanks_never_removed` 是形式化判据）。
替代口径已给：容差入口 `fuseIn`（空白当左带前缀，免费）。

## 5. 本轮修的编译错

1. `import PvsNP.LeftStream` 报 `.olean 不存在`（LeftStream 未 build 过）→ 改
   `import PvsNP.StreamPark + PvsNP.CoeffPerRound + PvsNP.HornerIter`（全部有 olean）。
2. `rw [TM.run]` → 「Failed to rewrite … 」⇒ 拆出 `unparkTM_step_state`（`show … from rfl` + `split`）。
3. `roundIn_left` 用 `rfl` 不过（`.left` 要对右带做 match）→ 先证 `cfH_left`（`| [] | _::_` 两支都 `rfl`）。
4. `countHw` 的 `if hz = hw` 需 `if_neg hz_ne_hw`；随后 `0 + n` 要用 `Nat.zero_add`（不是 `rfl`）。
5. 连拍里 `rw [← fuseIn_eq_roundIn]` 误改 RHS → 改 `conv_lhs => rw [...]`。
6. `hz_rep_cons` 的 LHS 要显式加括号（`replicate m ++ (replicate k ++ L)`），否则和
   `replicate (a+n+1) hz ++ (…)` 的 `++` 结合方式对不上。

## 6. 剩下什么（精确）

1. **真状态表**：`fuseTM` 目前是复合（= `iterStep`）。若要一台**单一状态表**的 TM
   把块 `hw^c` 从流的深 `a+n+1` 处搬到右带 `c` 槽，需要新写「左→右跨空白搬块」相
   （现有 `unparkBlock` 只跨 1 格读头，`roundMove` 只做右→左）。
2. `iterStepSteps` / `fuseSteps` 仍是**名义**步数（`mulSteps` 里有 `loopChain` 闭式，
   但未逐步对齐物理步）。
3. 块界标在块之后的入口变体（左带 `hs :: hw^c`）—— D25 已指出。
