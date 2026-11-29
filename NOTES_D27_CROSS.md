# NOTES D27：左→右跨空白搬块（`PvsNP/CrossMove.lean`）

D26 的断点：`fuseTM` 是 `iterStep` 的逐字复合，缺一台**真状态表**把 `hw^c` 从
`a+n+1` 格空白深处搬到近端。本轮交出这台机 `crossTM`。

验证：`lake env lean PvsNP/CrossMove.lean` → **0 error**；零 sorry / 零 admit；
未改任何已有 `.lean`。

## 1. 机（5 个相 + 停机态 5）

| 状态 | 语义 | 关键转移 |
|---|---|---|
| 0 | 走近端空白，跳过已交付的 `hk1`，撞第一格 `hz` 就交付 | `hk1→(0,hk1,L)`；`hz→(1,hk1,L)`（写 `hk1` = 交付）；其他 `→(0,g,L)`（回位/入口） |
| 1 | 往深走，跳过 `hz`，撞 `hw` 擦成 `hz` 回头 | `hz→(1,hz,L)`；`hw→(2,hz,R)`（**擦除**，格还在） |
| 2 | 带一格 `hw` 往回走，跳过 `hz`/`hk1`，撞到原位符号落位 | `hz→(2,hz,R)`；`hk1→(2,hk1,R)`；其他 `→(0,g,stay)` |
| 3 | finalize：把 `hk1` 逐格洗成 `hw` | `hk1→(3,hw,L)`；`hz→(4,hz,R)`；其他 `→(3,g,L)` |
| 4 | finalize 收尾回位 | `hw/hz→(4,·,R)`；其他 `→(4,g,stay)` |
| 5 | `accept = reject`（兜底分支，`0..4` 走不到） | — |

**搬法**：每个 ferry 打印一格 —— 去程把一格 `hw` 擦成 `hz`（格数不变），回程把它当
`hk1`（已交付标记）写进最靠近读头的那一格空白。`c` 条 ferry 后左带 = `hk1^c ++ hz^d ++ L`，
再跑一趟 finalize 洗回 `hw^c`。**中间空白一格不删**（`hz` 只是被当"已交付区"的填充）。

## 2. 已证（全部绿）

* 单步引理 13 条（`stepA_hd/hk1/hz`、`stepB_hz/hw`、`stepC_hz/hk1/hd`、`stepD_hk1/hd/hz`、`stepE_hw/hz`）
  + `move_state`（`move` 不改状态）。
* 走带引理 6 条：
  * `walk0`：状态 0 跳过 `hk1^k`（读头在 `hk1`）落到 `y`；
  * `walkB`：状态 1 跳过 `hz^k`（读头在 `hz`）落到块头 `hw`；
  * `walkC_hz` / `walkC_hk1`：状态 2 右行跳过全 `hz` / 全 `hk1` 段；
  * `walkD`：状态 3 把 `hk1^k` 逐格洗成 `hw`（右带累积 `hw^{k+1}`）；
  * `walkE`：状态 4 右行跳过 `hw^k` 回位。
* `delta_lt`（`q<5` ⇒ `δ` 的输出状态 `<5`）+ `run_lt` + **`cross_noHalt`**：不误停。
* `decide` 小例（整趟 = ferry × c + finalize）：
  * `d=2, c=1`：`hz hz hw` → `hw hz hz`（ferry 7 + fin 4 步）
  * `d=3, c=1`：`hz hz hz hw` → `hw hz hz hz`（ferry 9 + fin 4）
  * `d=2, c=2`：`hz hz hw hw` → `hw hw hz hz`（ferry 16 + fin 6）
  * 中途 7 步不停机。

## 3. 步数（诚实口径：`O(c² + c·d)`，不是 `O(c+d)`）

* ferry（`j` = 已交付格数、`d` = 距离）= `2j + 2d + 3`（**两遍**走距离：去 + 回）；
* `c` 条 = `c² + 2cd + 2c`；
* finalize = `2c + 2`；
* **总计 `c² + 2cd + 4c + 2`**。

**为什么 `O(c+d)` 做不到**（这条要写进下一步的正名）：单带 TM 的一趟扫过只能把带面
**移位 1 格**（携带符号只存在有限状态里，一趟移位 `k` 格需要状态里拿 `k` 个符号）。
所以 `c` 格搬过 `d` 格空白必须有 `c` 遍穿越去/回，`Ω(c·d)` 是单带的硬下界。
D26 的 `fuseSteps` 之所以"看起来"是 `O(a+n+c)`，是因为它把造块当复合、没算真搬运。

## 4. 相表（下一棒照此写一般 `ferry` 定理）

记号：`P` = 已交付前缀（全 `hk1`，`|P| = j`）、`K` = 空白段（全 `hz`，`d = |K|+2`）、
`Q` = 块尾 + 流尾（`hw^m ++ L`，`m ≥ 1`）、`T` = 右带尾。

起点：`⟨0, P ++ hz :: hz :: K ++ hw :: Q, hd, T⟩`（`hd ∉ {hk1, hz, hw}`）

| # | 相 | 步数 | 出口 |
|---|---|---|---|
| 1 | `seek_run`（intro + `walk0`） | `j+1` | `⟨0, hz :: K ++ hw :: Q, hz, P.reverse ++ hd :: T⟩` |
| 2 | 交付（`stepA_hz`） | `1` | `⟨1, K ++ hw :: Q, hz, hk1 :: P.reverse ++ hd :: T⟩` |
| 3 | `walkB`（跳 `hz` 到块头） | `\|K\|+1` | `⟨1, Q, hw, K.reverse ++ hz :: hk1 :: P.reverse ++ hd :: T⟩` |
| 4 | `eraseWalk`（擦 + `walkC_hz`，见下） | `\|K\|+2` | `⟨2, hz :: K ++ hz :: Q, hk1, P.reverse ++ hd :: T⟩` |
| 5 | `walkC_hk1`（跳 `hk1^j`） | `j+1` | `⟨2, P.reverse ++ hk1 :: hz :: K ++ hz :: Q, hd, T⟩` |
| 6 | 落位（`stepC_hd`→状态 0） | `1` | `⟨0, hk1^{j+1} ++ hz^{d} ++ hw^{m-1} ++ L, hd, T⟩` |

合计 `2j + 2d + 3`（用 `d = |K|+2`）。

**剩下的唯一障碍**（精确）：第 4 相要把 `stepB_hw`（擦除，`move.right`）接在
`walkB` 的出口上，但那时右带是 `K.reverse ++ hz :: …`，**不是语法上的 cons**，`move.right`
的 match 卡住。修法已定：别把擦除单独做，改成一条合并引理

```
eraseWalk : ∀ (K : List ΓH), (∀ x ∈ K, x = hz) → ∀ (P : List ΓH) (hd : ΓH) (T : List ΓH),
  crossTM.run (K.length + 1) ⟨1, P, hw, K ++ hd :: T⟩ = ⟨2, K.reverse ++ hz :: P, hd, T⟩
```
（`K = []` 时就是擦除一步；`K = a :: K'` 时擦除后读头正好落在 `a = hz` 上，接
`walkC_hz K'`）。这样两处 `move.right` 都在 cons 形式下发生。之后把 6 相用
`TM.run_add` 串起来即可 —— `ferry` 的算术是 `2*(j+1) + 2*(\|K\|+1) + 2` 的线性式，
`omega` 能收。

## 5. 编译错（本轮踩的）

1. `omega` 收不了 `delta_lt` 的 `if`：Fin 10 字面量等式 `simp` 不判定 ⇒ 显式传
   `hw_ne_hk1` / `hz_ne_hk1`（`by decide`），再用 `<;> decide`。
2. `step_lt` 里 `(match δ with | (s,a,d) => move …).state` 不会自动化简 ⇒ 加 `move_state`
   + `generalize`/`obtain` + `rw [...] at h2` + `simpa`。
3. 走带引理**必须按带段列表归纳**（仿 `StreamPark.unpark_aux`）：右行引理写
   `K ++ hd :: T`（K 归纳），左行引理写 `P ++ y :: S`。写 `replicate k` 再 `show k+2`
   会和 `k+1+1` 撞非 defeq。
4. `walkD` 的右带累积是 `hw^{k+1}`（不是 `K.reverse`，因为擦的是 `hk1` 写的是 `hw`）
   ⇒ 要 `rep_append_cons`。
5. `cfH` 在目标里展开成结构字面量后 `rw` 匹配不上 ⇒ 走带引理一律用 `⟨⟩` 结构形式。

## 6. 剩下什么（下一棒）

1. `seek_run` + `eraseWalk` + 6 相拼接 ⇒ 一般位的 `ferry_run`（`j`、`d` 任意，`d ≥ 2`）
   与 `c` 条迭代 `ferryN`（`c ≤ m`），再 `cross_fin_run`，合成 `cross_run`；
2. `singleTM`：把 `fuseTM` 三相（`mulU` / `roundMove`+`addU` / `tmplReemit`）+ 本相
   合成一台单状态表。状态数估计：`mulU` 10（`accept 9 / reject 99`）、`addU` 10、
   `roundMove` ~7（`accept 1 / reject 2`）、`tmplReemit` ~6，加本机 5 ⇒ **约 40–45 个状态**；
   需要先给出**精确分相表**（每相：状态区间、读什么符号、写到哪、进哪个相），再逐相写
   δ 分支把状态区间平移。任务书允许"状态数爆炸就先给估计 + 分相表"，本文件 §4 就是这
   一段的表格骨架。
3. `d = 1` 变体省一步（`2j+4`）；`d = 0` 平凡（块已贴读头）。
