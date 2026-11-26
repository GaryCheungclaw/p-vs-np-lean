# T9 第九批 · 原地对调机 `segSwap`（开工记录）

日期：2026-11-26
分支：`swap2_261126`，起点 `85774d7`
文件：`PvsNP/T9Loop8.lean`

## 要接的缝（第六批判定：纯置换、格块恒非空）

```
oneStep 出口： hd │ pre │ B │ s │ o^(k+1) z │ R6      （pre = roundMid W m ++ encCellW W m，长 2W）
roundIn 入口： hd │ pre │ s │ o^(k+1) z │ B │ R6
```

两者左文/头逐字相同（`s :: L` / `o`），只有中间那块要对调。

## 做法

区 `Z = B ++ srcSeg k`（`srcSeg k = s :: encU k`，`n = |B| + k + 3`），原地左旋 `|B|` 次：

* `walkR`：home（位置 0）→ 区首（位置 2W）；
* `segRot n |B|`：`sr_loop_run`（`|B|·(2n-1)` 步，全程不停机）；
* `walkL`：区首 → home。

出区 = `srcSeg k ++ B`，正好是 `roundIn` 的 `s │ 源段 │ R₂`（`R₂ = B ++ R6`）。带长逐字不变（置换）。
`y` 只在状态里，**不落带** —— 出口带子的 `y` 个数 = 入口的 `y` 个数（= 0）。

## 开工时先量（不照注释写）

文件头的 `walkR (2W+1) … 总 4W+6` 与第六批笔记的 347 步账都对不上，先 `#eval` 量清楚再写定理。

## 纪律

* 每绿一块立刻 commit；单个证明不超 40 分钟硬冲。
* 零 sorry / 零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`。
* 一次只跑一个 lean 进程。

## 结果（2026-11-26 收工）

### 三块都成了（`PvsNP/T9Loop8.lean`）

| 块 | 定理 | 步数 | 内容 |
|---|---|---|---|
| 单次左旋 | `sr_rot` / `sr_rot_Z` | `2n-1` | 区首符号搬到区尾；头回区首 |
| `i` 次左旋 | `sr_loop_run` / `sr_loop_safe` | `i·(2n-1)` | 出口 `Z.rotate i`，**全程不停机** |
| 总装 | `segSwap_core` | `4W + 6 + |B|·(2n-1)` | 出口 `Z.rotate |B|`，**全程不停机** |
| 接缝 | `segSwap_seam` / `segSwap_seam_roundIn` | 同上 | 出口带子逐字 = `roundIn W m k L (B ++ R6)` 的带子 |
| 与 `oneStepOut` 对账 | `oneStepOut_right_eq_seam_entry` / `segSwap_from_oneStep` | 同上 | 入口右文逐字 = `oneStepOut` 出口右文 |

### 步数账：设计 vs 实际

```
设计（第六批笔记）： 4W + 4|B| + 4k + 13 + |B|·(2n-1)
实际（本机，含两次 seq 交接）： 4W + 6      + |B|·(2n-1)
差 = 4|B| + 4k + 7
```

* W=5、`A=[]`、`a=3`、`k=1`：`|B| = 10`、`n = 14`、`2n-1 = 27`
  设计 **347** / 实际 **296**（差 51 = 4·10+4·1+7 ✓，`#eval` 量到 296）
* W=6、`A=[(0,false)]`、`a=4`、`k=3`：`|B| = 18`、`n = 24`、`2n-1 = 47`
  设计 **967** / 实际 **876**（差 91 = 4·18+4·3+7 ✓，`#eval` 量到 876）

即：设计账里那 `4|B| + 4k + 7` 是「进区、出区各自再走一遍」的预算，本方案用
「状态里带计数器、最后一笔即下一次起步」把这一整块省掉了。

### `#eval` 逐字核（两组，都 `true`）

| | 第 1 组 | 第 2 组 |
|---|---|---|
| W / `A` / `a` / `k` | 5 / `[]` / 3 / 1 | 6 / `[(0,false)]` / 4 / 3 |
| `|B|` | 10 | 18 |
| `n = |B|+k+3` | 14 | 24 |
| 步数 | 296 | 876 |
| 入口右文长 = `roundIn` 入口右文长 | 24 = 24 | 36 = 36 |
| 出口 `(left, head, right)` == `roundIn …` | `true` | `true` |
| 带长不变（置换） | `true` | `true` |
| 出口带子里 `y` 个数 | **0** | **0** |

### 接缝怎么对上的（逐字）

```
oneStepOut 右文 = pre │ B │ s │ o^(k+1) z │ R6        （pre = roundMid W m ++ encCellW W m，长 2W）
segSwap 入口    = pre │ B │ srcSeg k │ R6             （srcSeg k = s :: encU k）
segSwap 出口    = pre │ srcSeg k │ B │ R6
roundIn 入口    = pre │ s │ o^(k+1) z │ B │ R6         （左文 s :: L，头 o）
```

`oneStepOut_left = s :: L`、`oneStepOut.head = o`，与 `roundIn_left` / `roundIn_head` 逐字相同。
所以 `oneStep ▸ segSwap ▸ roundTM` 这条链的**带子**已经严丝合缝；状态交接由 `TM.seq`
的过桥步（`M` 停在 accept ➜ 一步换进 `N.start`）自动完成，两边 `blank` 都是 `z`。

### 纪律核对

* 零 `sorry` / 零 `admit`；`#print axioms` 只 `propext` / `Classical.choice` / `Quot.sound`。
* `bash tools/gate.sh` 全绿（406 条定理审计；4 条 `sorryAx` 是 Collapse/Main 老账，与本文无关）。
* 只加新文件 `PvsNP/T9Loop8.lean`，另在 `PvsNP.lean` / `Audit.lean` 加登记。

---

## 收尾（本会话补的两块，接在 85774d7 起的四个提交之后）

| 定理 | 内容 |
|---|---|
| `seam_exit_noY` | 出口右文 `pre │ srcSeg k │ B │ R6` **一个 `y` 都没有**（`R6` 自身无 `y` 时）。`y` 只作状态里的「未拾起」哨兵，不涂格 ⇒ 无需「收尾写回」。 |
| `oneStep_segSwap_roundTM` | **接上 `roundTM`**：`segSwap ▸ roundTM` 从 `oneStepOut` 出口格局跑 `seamSteps + 1 + roundSteps` 步，落到 `roundOutC W m k L (B ++ R6)`。关键：`roundIn` 的状态**就是** `roundTM.start`（`roundInC` 逐字），所以 `seq` 交接是真拼接。 |

## 步数账：实测 296 ≠ 设计账 347（W=5, |B|=10, k=1）

* 实测（本会话独立跑）：`seamSteps 5 [] 3 1 = 4W + 6 + |B|·(2n-1) = 26 + 270 = 296`；
  `M.run 295` 未接受、`M.run 296` 接受，出口三字段逐字 = `roundIn 5 2 1 [] (B++[])`。
* 设计账 347 出自 `NOTES_T9_LOOP6` §4.1，是**带临时记号**的方案（区尾 `z` 涂 `y` 当地标、走回来再写回）：
  `4W + 4|B| + 4k + 13 + |B|(2n-1) = 77 + 270`。差 **51 = 4|B| + 4k + 7** 正是那段记号往返。
* 第八批的 `sr_rot` 改成**符号走状态**，记号一点不需要 ⇒ 外壳只剩 `4W + 6`（两次 `2W+2` 走位 + 两次 `seq` 交接）。
  ⇒ 与设计账**对不上是对的**：机器比设计便宜 51 步。另：§4.1 里 `n = |B| + k + 2` 写错一格，`srcSeg k = s :: encU k` 含 `z`，应为 `n = |B| + k + 3`（它算例里的 14 是对的）。
