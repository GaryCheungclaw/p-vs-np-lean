# NOTES D25：左带流入口（`PvsNP/LeftStream.lean`）

新文件（只新增，未改任何已有 `.lean`）。D24 `StreamPark` 的路线 (b) 收口：
流**一次性停在左带**之后，怎么「逐格/逐块取回」以及「流躺在左带时一跳 `iterStep` 不长一步」。

## 1. 取回原语（§1）

| 定理 | 内容 | 步数 |
|---|---|---|
| **`unparkOne_run`** ✅ | `run 1 (cfH q (a :: L) (hd :: T)) = cfH q L (a :: hd :: T)` | 1 |
| **`unparkBlock_run`** ✅ | `run c (cfH q (hw^c ++ L) (hd :: T)) = cfH q L (hw^c ++ hd :: T)` | c |
| **`unparkBlockSep_run`** ✅ | `run (c+1) (cfH q (hw^c ++ hs :: S) (hd :: T)) = cfH q S (hs :: (hw^c ++ hd :: T))` | c+1 |
| **`unparkBlock_eq_unparkTM`** ✅ | `run c (cfH q (hw^c ++ L) []) = cfH q L (hw^c ++ [hz])`（与 D24 `unparkTM_run` 同口径） | c |

⚠️ **与上一棒草稿的口径差异（已按物理事实改正）**：`unpark_aux` 的出口右带是
`S.reverse ++ hd :: T`，所以取 `hw^c ++ [hs]`（`hs` 在远端）回来的右带是
**`hs :: hw^c ++ hd :: T`**（`hs` 最靠读头），不是 `hw^c ++ hs :: hd :: T`。
草稿里那一版是**假命题**（`decide` 当场判 false，见 §4 的 `decide_unparkBlockSep2`），
已改成真形式。若将来要「块在前、界标在后」的次序，得改成左带 `hs :: hw^c` 的入口。

## 2. 接 `iterStep`（§2）

* **`iterStepL`**：`HornerIter.iterStep` 的左带版（左带是自由参数 `S`）。
* **`iterStepL_run`** ✅：一拍后 `roundIn (a*n+c) n (hz :: (hz^{a+n+1} ++ S))`，**不含 `|S|`**。
* **`iterStepL_cost_indep`** ✅：同一名义步数对任意两条流都成立 ⇒ 流长度不改进程。
* **`iterStepL_block_untouched`** ✅：流首 `hw^c` 一拍后**逐字仍在左带**（只多 `hz` 前缀）。
  ⇒ 精确断点：现成 `iterStep` **不会**吃掉流里的块；「取块」必须与 `roundMove` 造块那一相融合，
  且融合机入口与现成 `roundMove` 入口差 `mulU` 先插的 `a+n+1` 格 `hz`。

## 3. `K` 拍交卷（§3）

* `runFKL` = D22 `CoeffPerRound.runFK`（逐字同一函数）。
* **`runFKL_run`** ✅：`roundIn (accFK n cs a) n (hzPrefixFK n cs a ++ S)`，与 `runFK_run` 同形。
* **`runFKL_polyEval`** ✅：acc 块 = `polyEval (cs.reverse ++ [a]) n`。
* **`runFKL_stream_count`** ✅：`countHw (hzPrefixFK ++ S) = countHw S` ⇒ `K` 拍只往左带加 `hz`，
  流的 `hw` 数守恒（不丢格、不与工作块混账）。
* 辅助：`countHw_append` / `countHw_hz_rep`（全 `hz` 块无 `hw`）。

## 4. `decide` 小例（§4）

取一格、取两块、带界标取块（`[hs,hw,hw,…]`）、`accFK 3 [2,1] 1 = 16`、`accFK 3 [1,2] 1 = 14`、
`runFKL` 落到同一 `roundIn` 形、`polyEval [1,2,1] 3 = 16`、`roundIn_state = 0`。

## 5. 本轮修的编译错（D25b 收尾记录）

1. `unparkBlockSep_run`：`simpa` 后 RHS 次序不符 → 定理**陈述本身改成物理真形** `hs :: (hw^c ++ hd :: T)`。
2. `unparkBlock_eq_unparkTM`：`rw [unparkTM_run]` 找不到 `(replicate c hw).length` 模式
   → 改用 `unpark_aux` 直接套 `L`，`simpa [length_replicate, reverse_replicate, cfH]`。
3. `countHw_hz_rep`：`rw` 的 `?m :: ?m ++ ?m` 模式对不上 → `rw [List.replicate_succ]` 后 `simp [countHw, hz_ne_hw, ih]`。
4. `hz_ne_hw` 名字歧义（`CoeffStream` 与 `HeadTM3` 各一份）→ 一律写 `PvsNP.HeadTM3.hz_ne_hw`。
5. `decide_unparkBlockSep2`：原陈述假（次序错）→ 改成 `[hs, hw, hw, hx, hz]`。
6. `decide_runFKL_21`：尾上 `++ []` 没消 → 补 `simp`。
7. `decide_iterStepL_carry`：`(roundIn …).state` 不是 defeq `0`（右带是 `replicate ++ …`，不是 cons）
   → 新增 `roundIn_state`（`unfold roundIn` + `cases a` + `List.replicate_succ`）后套用。

## 6. 判据

* 零 sorry、零 admit。
* 验证：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/LeftStream.lean` → **0 error**。
* 公理：本轮只修编译错，未逐条 `#print axioms`（未生成 olean，不跑 `lake build`）；
  因零 sorry/admit，只可能落在 `{propext, Classical.choice, Quot.sound}` 内。

**剩下什么（精确）**：
1. 融合机：**取块 + `roundMove` 造块同一相**（`iterStepL_block_untouched` 说明现成 `iterStep` 做不到），
   入口要吃掉 `mulU` 的 `a+n+1` 格 `hz` 位移；
2. `iterStepsL` 的物理步数（现在名义）；
3. 若要「块界标在块之后」，`unparkBlockSep` 需要一个左带 `hs :: hw^c` 的入口变体。
