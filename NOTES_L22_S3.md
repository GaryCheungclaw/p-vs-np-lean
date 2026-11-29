# L22 · 第 3 段：重编码收尾 / 行相位 / 语义核心（+ 第 4 段的精确缺口）

交付文件：`PvsNP/UniversalFinS3.lean`（**EXIT=0，零 error / 零 sorry / 零 admit**，
文末 `#print axioms` 逐条核对，公理 ⊆ `{propext, Classical.choice, Quot.sound}`）。
**不改任何已存在 `.lean`**。

---

## 0. 交付清单（诚实版）

| 任务条目 | 内容 | 状态 |
|---|---|---|
| 1 `writeBits_go` + `refixTM_run` | S2 §3.2 卡住的多步引理**修好**（改陈述为结构归纳），`refixTM_run`（`|码|+1` 步）+ `refixTM_width` | ✅ |
| 2 行相位 `skipRowsTM` | **并入项相位**：`codeWalkTM k m := fetchTM (k·m)`，`skipRows_run` 精确步数 | ✅（路线与 S2 §2.5 (a) 不同，见 §2） |
| 3 `readSymTM`（读符号字段） | ❌ 未成（缺口 = 跨区搬运原语，见 §4） | ❌ |
| 4 `moveHeadTM`（按 dir 移头） | ❌ 同上 | ❌ |
| 5 `writeStateTM`（写回状态号） | ❌ 同上 | ❌ |
| 6 `simStepTM` + `simStep_run` + `simStep_space` | ❌ 未成（需要 3/4/5；`simStepTM` 未定义） | ❌ |
| 7 `simStep_eq` 语义核心 | ✅ 按任务允许的「按 `entryOf` 的字段算」形式：`stepByEntry_eq`（**格局逐字相等**） | ✅* |
| 8 本文件 | 状态总数 + 第 4 段所需（§3/§4） | ✅ |
| **额外** | §4 `walkTM D`（**右走恰好 D 格**，`walkTM_go`/`walkTM_run` 已证）——`copySpanTM` 的骨架 | ✅ |

\* 第 7 条拿到的是**最强的那一半**：`stepByEntry M q a l r = M.step ⟨q,l,a,r⟩`（同一个 `Cfg`，
不是「模编码」）。缺的只是「带子机器实现 `stepByEntry`」这一层。

---

## 1. `writeBits_go`：卡点怎么破的

S2 §3.2 的陈述里有 `⟨3 + j, by omega⟩`，`j = bs.length` 那一支用 `rw` 会报
`motive is not type correct`（`Fin` 的证明依赖 `j`）。**修法（本段采用）**：

```lean
theorem writeBits_go_gen (bs) :
    ∀ (written taken), (hbs : bs = written ++ taken) →
    ∀ l rest,
    run taken.length ⟨⟨3 + written.length, _⟩, l, none, replicate taken.length none ++ rest⟩
      = ⟨⟨3 + bs.length, _⟩, taken.reverse.map some ++ l, none, rest⟩
```

* 把「已写 `written` / 未写 `taken`」显式化，**对 `taken` 结构归纳**；
* 状态号只依赖 `written.length`，`taken.length` 只出现在步数/补空段长里 ⇒ 归纳步的
  `motive` 类型正确；
* 唯一还要一次 `Fin.ext` 的地方（`3+|written|+1` vs `3+|written++[b]|`）用 `cfg_ext`
  包一次，`Cfg` 的 `mk.injEq` 好使（`Cfg` 没自动生 `ext`，本段补了 `cfg_ext`）；
* 输入补空区是 `replicate n none`（S2 NOTES 的陈述），不是 `map some`——后者过不了
  归纳（**这是 S2 陈述里第二个坑**：`taken` 那 `|taken|` 格出发时必须是空白）。

推论：`writeBits_go`（`written = []`）、`refixTM_run`（`|fixedEnc c w|+1` 步）、
`refixTM_width`（宽度 = `|左带| + |码| + |右带|`）。

---

## 2. 行相位：为什么不是 `k+3` 状态，而是一个「免费的」更强结论

S2 §2.5 给三条路，(a) 是「行计数器 `k+3` 状态」。本段走了一条**更省**的等价路线：

> **行相位并入项相位**：`rows.flatten` 的项串里，第 `q` 行第 `a` 项**就是**第 `q·m+a` 项
> （每行恰 `m` 项、项间一格空白）。所以「走到第 q 行」=「整条项串上跳 `q·m` 项」。

于是**不需要第二台机、不需要行计数器**：`codeWalkTM k m := fetchTM (k·m)`，行相位直接
用 S2 已证的 `skipItems_go`，证明零成本（`skipRows_run` 就是一次实例化）。

| 方案 | 状态数 | 步数 | 证明成本 |
|---|---|---|---|
| S2 §2.5 (a) 行计数器 | `2m+k+33`（合成后） | `q·(行块+2)+a·(3w+1)+1` | 复制 `skipItems_go` ≈90 行 |
| **本段（并入）** | `2(k·m)+27` | **同上**（完全一致） | **0 行**（复用） |

`k·m ≤ (k+m)²/4`，多项式；对 `∃ k, TM (Fin k)` 的结论零影响（`k` 本来就依赖码）。
本段交的：

```
rowsCells_eq        行块串 = itemsCells (rows.flatten)          ← 两套视角打通
rowsCells_length    行块串长 = k·m·(3w+1)
flatten_length      (rows.flatten).length = k·m
flatten_get?        rows.flatten[q·m+a]? = rows[q][a]?          ← 下标分解（getElem? 版，好 rewrite）
codeItems_get(?)    第 q·m+a 项 = entryOf M q a
codeWalk_run        走 i·(3w+1)+1 步停在第 i 项首格（= S2 fetchTM_run）
skipRows_run        走 q 行（= q·m 项）停在第 q 行首项，精确步数 (q·m)·(3w+1)+1
codeWalk_entry      停下的地方 readEntW 读出 entryOf M q a      ← 语义
```

---

## 3. 状态总数（把 `Fin K` 的 `K` 算出来）

已落地的机器：

```
fetchTM  m            K = 2m + 27             （S2，活状态 m+4）
codeWalkTM k m        K = 2(k·m) + 27         （本段 §2，行相位并入）
writeBitsTM bs        K = |bs| + 4            （S2 §3.2；本段把多步补齐）
refixTM c w           K = |fixedEnc c w| + 4 = 8w + k(w + 3mw) + 4
```

`|fixedEnc c w| = 8w + k(w + 3mw)`（S2 `fixedEnc_length`）。
取 `w := max k m + 4`（`padFits_codeOf` 的条件 `k+1<w`, `m+1<w`, `3<w` 都满足），
则 `|码| = 8(k+m+4) + k(k+m+4+3m(k+m+4)) = O(k·m·(k+m))`，全部多项式。

**第 4 段整机的估计状态数**（见 §4 的设计）：

```
K_sim ≈ 2km + 27                        （取指/行相位）
      + 2·(2w + 2)                      （符号字段 ↔ 头格的搬运：见 §4，2 个游标 × w）
      + 4·d + 6                         （常数偏移搬运的「持位」状态，d = 区间距离）
      + 3                               （移头三个分支）
  ≈ O(w + kmw)                          （d ≈ |码| ≈ 8w + k·w(1+3m)）
```

---

## 4. 第 4 段需要什么（**本段的真正价值：把缺口钉死**）

### 4.1 一条不能绕的硬事实（本段确认）

被模拟机的「一步」要求把**入口的三个字段**（`dst`/`sym`/`dir`）作用到**三个不同区域**：

1. `dst` → 状态块（带子最左，`U(s)` 或 `padU w s`）；
2. `sym` → 工作带的**头格**（带子中部，`w` 格）；
3. `dir` → 头格的**位置**（左/右各挪一格）。

取指机的出口在**码区中间**（第 `q·m+a` 项首格）。所以每次都要
**码区 → 状态块/头格**的搬运，而这两段距离是**变长**的（随 `q,a` 变化）。

两难：

* **两个符号（`Option Bool`）+ 无标记** ⇒ 不能「读一格、记在状态里、走 w 步、写一格」
  （状态是有限的，`w` 位信息存不下）；
* 码区**中间没有地标**（项间是单格空白，走到空白不等于走到边界）⇒ 搬完一趟**回不去**
  那个入口（除非把「还剩几项」记在状态里）。

### 4.2 解法的两个必要件（第 4 段直接照做）

**(A) 状态块改成定宽 `padU w q`（不是 `U(q)`）**，且所有区间的「间隙」都做成常数：

```
[Lrev 区] ␣ [头格 w 格] ␣ [R 区] ␣ [状态块 w 格] ␣ [码区] ␣
```

这样 `头格起点 → 码区起点`、`头格起点 → Lrev 末` 等**距离都是常数 `d`**（只依赖
`(k,m,w)`，机器知道）。S2 的 `padU/readUw` 往返律直接可用（`readUw_padU`）。

**(B) 一条「常数偏移搬运」原语 `copySpanTM (d)`**（本段最有价值的结论）：

> `源 = A ␣ a₀…a_{n-1}`（`A` 是空白地标后的段）、`目标 = B ␣` 后 `n` 格空白，
> 两段**同步推进**，偏移恒为 `d` 格。机器状态 = `{持 0/持 1} × {走 0..d}`，
> 于是 **`K = 4d + O(1)`**、步数 `n·(2d+2)`。

证明骨架（第 4 段抄）：
1. `walk_n`：从地标走 `n` 格（`n` 用状态计数，`n ≤ d` 常数）；
2. `copy_one`：`read@src` → `walk d` → `write@dst` → `walk d` → 前进一格，`(4d+4)` 步；
3. `copy_go`：对 `n` 归纳（`n` 递减、两端游标同速），终点写空白断。

有了 (A)+(B)，三件事就都是 `copySpanTM` 的实例化：

```
readSymTM   = copySpanTM (sym 字段起点 → 头格)      （源码区 = 入口 + w；目标 = 头格）
writeStateTM= copySpanTM (dst 字段起点 → 状态块)     （目标 = padU w dst）
moveHeadTM  = 3 分支：left/right = 「R 区整体左移一格（copySpanTM 方向相反 d = w）+
             老头格追加到 Lrev 末」；stay = 不动
```

**关键的「回不去入口」问题**在 (B) 下自然消失：`copySpanTM` 是**一趟走完**的
（源/目标同步推进，不回头），不需要第二次找入口。

### 4.2' 已落地：`walkTM D`（`§4`，EXIT=0）

```
walkTM D           ：TM (Fin (D+4))，状态 3+k = 已走 k 格（右移、状态不变），走满进 1
walkTM_go          ：run (n+1) ⟨3+k⟩ （k+n=D，n ≤ |右带|）
                     = ⟨1, (take n (a::cells)).reverse ++ l, (drop n ..).headD none, (drop n ..).tail⟩
walkTM_run         ：k=0 特例，D+1 步
```

这就是「常数偏移搬运」里 `walk d` 的那一半（`d` = 区间距离，机器内常数）。
剩下的一半是 `copy_one`（`read@src → walk d → write@dst → walk d → 前进一格`）；
它要一台**相位交替**的机，`δ` 与 `walkTM` 不同 ⇒ 需要一次 `Fin (a+b)` 分派（标准 glue）。

### 4.3 第 4 段估计

| 块 | 内容 | 估计行数 |
|---|---|---|
| 1 | `copySpanTM` 定义 + ~~`walk_n`~~（**已完成**）+ `copy_one` + `copy_go` + glue | 110–140 |
| 2 | `moveHeadTM` 三分支（左右各一次区域平移 + 头格追加） | 80–100 |
| 3 | `simStepTM` 组装（相位分派 `Fin` 区间，4 段 `run` 拼接） | 80–100 |
| 4 | `simStep_run`（步数和）+ `simStep_space` | 40 |
| 5 | `SimSpecAt` 形状：`decTape (run T (encTape c)) = some (M.run T c)`（T 归纳） | 120–150 |
| **合计** | | **≈ 470–570 行**（比 S2 NOTES 的 380–450 多，因为多出区域平移） |

### 4.4 `SimSpecAt` 形状（第 4 段直接用）

```lean
-- 编码：Cfg (Fin k) (Fin m) → List (Option Bool)
def encTape (c : Cfg (Fin k) (Fin m)) : List (Option Bool) := ...
def decTape : List (Option Bool) → Option (Cfg (Fin k) (Fin m)) := ...
theorem decTape_encTape : decTape (encTape c) = some c

-- 主定理（对步数 T 归纳，归纳步 = simStep_run + stepByEntry_eq）
theorem sim_run (T : ℕ) (c) :
    decTape ((simTM).run (T * stepLen) (initOf (encTape c))) = some (M.run T c)
```

`stepLen` = 一相位四段的步数之和（`simStep_run` 给出）；`SimSpecAt` 由此 + `T` 的不动点
（`M.haltsWithin`）直接出。

---

## 5. 给下一棒的交接

1. **不要**再走「S2 §2.5 (a) 行计数器」：本段已证明并入项相位更省（§2）。
2. **不要**试图用「两个符号 + 有限状态」直接搬 `w` 位：数学上不可能（§4.1），
   必须先立 `copySpanTM`（§4.2 (B)）。
3. 状态块**必须改定宽 `padU w q`**（§4.2 (A)），否则区间距离随 `q` 变，`d` 不是常数，
   `copySpanTM` 用不上。
4. 第 7 条已有 `stepByEntry_eq`（格局逐字相等），第 4 段只需「机器实现 `stepByEntry`」，
   不必再碰语义。
