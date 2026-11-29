# D16 · 把「尾部多一格空白」收成字面相等（+ 不可能性 + 步数闭式 + 终点 accept）

仓库：`projects/frontier/p-vs-np-lean`，起点 HEAD `062eb0b`（D15）。新文件：`PvsNP/LiteralD16.lean`
（**未改任何已有 `.lean`**）。零 sorry、零 admit；实测公理 ⊆ `{propext, Quot.sound, Classical.choice}`。

## 1. 字面相等：换口径，不换机器

D15 的出口 `cfH 0 W (hw^a ++ hx :: hw^n ++ [hz, hz])` 与 `roundIn` 正规形只差最后一格 `hz`。
**关键发现**：那格空白不是「凑出来的」，而是 D13→D15 整条流水线的**稳定出口形**——`readAll`
落地 `cfH 0 W (blocks ++ [])`，`unflatTM` 从板右空白左扫时必然把这一格压进右带（`blank = hz`）。
所以正确的做法不是改机器去吞它，而是**把入口正规形定成双空白形**：

```
roundInT a n L = cfH 0 L (hw^a ++ hx :: hw^n ++ [hz, hz])        -- 新定义
```

于是 `unflat_run` 的逐字结论直接就是闭环的不动点形：

| 定理 | 内容 |
|---|---|
| `roundInT` | 双空白入口形（`cfH 0 L (hw^a ++ hx :: hw^n ++ [hz,hz])`） |
| **`cycle_run_literal`** | `cycleTM a n c (roundIn a n L) = roundInT (a*n+c) n (hz :: hz^{a+n+1} ++ L)` ——**字面 `=`**，不带 `TailEq` |

（证明是把 D15 `cycle_run` 的最后一步 `tailEq_cfH` 换成 `initBridge` 出口的列表结合律整理，
其余 rw 链一字不改：本来就已经证到了逐字的出口形。）

## 2. 不可能性：一格空白形永远不是双空白形的后继（`cellCount` 单调）

「改机器把空白吞掉」**物理上做不到**，理由是格数只增不减：

```
cellCount c = c.left.length + 1 + c.right.length          -- 左带 + 读头格 + 右带
cellCount_cfH  : cellCount (cfH q L R) = L.length + max 1 R.length
cellCount_step_mono : cellCount c ≤ cellCount (M.step c)   -- 任意 M
cellCount_run_mono  : cellCount c ≤ cellCount (M.run k c)  -- 任意 M、任意 k
```

* `TM.move` 的左行撞左端 / 右行撞右端都只是**写一格新空白**（这是 `blank` 语义，不是删除）；
* 三个方向逐个 case：stay 不动、cons 情形一格换一格、撞端情形格数 +1。

而两个入口形恰差一格：

```
cellCount (roundIn a n L)  = |L| + (a + n + 2)
cellCount (roundInT a n L) = |L| + (a + n + 3)
```

故 **`no_literal_descent`**：`M.run k (roundInT a n L) ≠ roundIn a n L`，对**任意**机器、**任意**步数。
推论 `unflat_no_literal`：`unflatTM` 自己也吞不掉。
⇒ 「`TailEq` 收成字面相等」的**唯一**正确口径就是换正规形（`roundInT`），
`roundIn` 与 `roundInT` 之间只能 `TailEq`（D15 的 `tailEq_cfH` 就是这条），这不是记账口味而是硬事实。

## 3. 步数闭式（分段和，`mulSteps` 保留为唯一二次原子）

```
iterStepSteps a n c = mulSteps a n + 6*(a*n+c) + 2n + 11            -- 四段：mul + roundMove + add + roundMove
fullTakeSteps a n c = mulSteps a n + 9*(a*n+c) + 5n + 18            -- + repack + 两次取数
cycleSteps    a n c = mulSteps a n + 10*(a*n+c) + 6n + 23           -- + 逆转码 (a*n+c+n+5)
cycleKSteps n c K a = iterStepsK n c K a + 3*accK n c K a + 3n + 8  -- K 拍：iterStepsK + 再转码 + 逆转码
iterStepsK_succ     : iterStepsK n c (k+1) a
                      = (mulSteps a n + 6*(a*n+c) + 2n + 11) + iterStepsK n c k (a*n+c)   -- 逐层分段和
```

`mulSteps a n`（MulU 的四状态一元乘法）本身仍是二次量，`MulU` 里没给闭式（只有
`finSteps_eq = 2ab+2a+2b+4`、`roundMoveSteps = 2(m+c)+4`、`addSteps = 2(p+q)+3`），
本文件**不假装**它是单一公式，只把它当原子留在每一项里。

## 4. 终点 accept：一步换相机

```
haltTM : start=0, accept=reject=1, blank=hz, δ _ g = (1, g, stay)
haltTM_not_halted   : 状态 0 ⇒ ¬ halted
haltTM_run_one      : 状态 0 ⇒ run 1 c = ⟨1, c.left, c.head, c.right⟩   -- 只换相，带子逐字不动
haltTM_accepts      : 状态 0 ⇒ halted (run 1 c)
cycle_accepts       : 跑完一拍闭环（经 cycle_run_literal 落在 roundInT，状态 0）⇒ 一步停机
cycleK_state        : cycleKTM 出口状态 = 0（沿 cycleK_run 的 TailEq 取状态位）
cycleK_accepts      : K 拍跑完 ⇒ 一步停机（前提 L = hz :: L'，同 D15）
cycleK_accept_tape  : 换相后左右带逐字保留
```

## 5. 剩下的

- `cycleK_run` 的口径仍是 `TailEq`（D15 原样）：`K` 拍串联要真做到字面，需要把 `iterStep`
  四台机器的规格整体改成 `roundInT` 入口（工作量在规格重写，不在新机器）。
- `mulSteps` 的二次闭式（`O(a*n)` 段求和）没做，留给愿意做 `preSteps/innerChain/resetSteps`
  三段求和的人。
- 终点 accept 只到「状态 0 → 一步停机」；「流读空后自动判 accept」（`hzPrefixK` 长度到界）
  仍未做——`cycleK_accepts` 的前提 `L = hz :: L'` 就是那条边界。
