# D20 · `roundInT` 入口收口（`cycleKTM` T 入口版 + `streamEnd` 接上 + 退化边）

文件：`PvsNP/TEntryD20.lean`（新增；**未改任何已有 `.lean`**）
验证：`lake env lean PvsNP/TEntryD20.lean` → 0 error；
公理：`cycleKTM_runT` / `streamEnd_accepts_after_cycleT` ⊆ {propext, Classical.choice, Quot.sound}；
其余 ⊆ {propext, Quot.sound}。零 sorry、零 admit。

（注：为了让新文件能 import，用 `lean -o .lake/build/lib/lean/PvsNP/StreamEnd.olean PvsNP/StreamEnd.lean`
重建了 `StreamEnd.olean`（原来丢了 olean）；未改 `StreamEnd.lean` 正文。）

## 1. 结论（全绿）

```
cycleKTM_runT (n c K a) (L) (1≤n) (1≤a) :
    Unflat.cycleKTM n c (K+2) a (roundInT a n L)
      = roundInT (accK n c (K+2) a) n (hzPrefixK n c (K+2) a ++ L)          -- 字面

streamEnd_accepts_after_cycleT (n c K a) (L) (1≤n) (1≤a) :
    streamEnd.halted
      (streamEnd.run (accK n c (K+2) a + n + 3)
        (cycleKTM n c (K+2) a (roundInT a n L)))                            -- 自动判 accept

mulU_runT_zeroA_mulOut (b) (L) :
    run (mulSteps 0 b) (roundInT 0 b L)
      = cfH (mulOut 0 b L).state (mulOut 0 b L).left
          (hz :: hz :: (mulOut 0 b L).right)                                -- 读头后多一格
mulU_runT_zeroB_mulOut (a) (L) (1≤a) : 同上（n = 0 边）
mulU_runT_zeroA_ne (b) (L) : run … ≠ mulOut 0 b L                          -- 通式字面假
accK_pos (n c k a) (1≤n) (1≤a) : 1 ≤ accK n c k a                          -- 链上不退化

tentry_spec : 上面五条捆成一个「正形 ∧ 正形下游 ∧ 退化 A ∧ 退化 B」的规格
```

## 2. `cycleKTM_runT` 怎么拼的（= `cycleKT_run` 的 T 入口版）

`cycleKTM n c K` = `runK K ▸ 再转码 ▸ 取数 ▸ 逆转码`。D18 的 `cycleKT_run` 起点写死
`roundIn a n L`（单空白）。T 入口只需把第一段换成 D19 的 `runKT_run_free`：

1. `runK n c (K+2) a (roundInT a n L)` = `runK n c ((K+1)+1)`，直接吃
   `runKT_run_free n c (K+1) a L`（`K+2 = (K+1)+1` 是 rfl，用 `have hK` 把目标先换形）；
2. `repack_run (accK (K+2) a) n` → `cfH 0 (hzPrefixK ++ L) (blocks [A, n] ++ [])`；
3. `readAll_run` → `cfH 0 (wsOf [A, n] (hzPrefixK ++ L)) []`；
4. `unflat_run A n _ W'`（`W' = replicate (accK (K+1) a + n + 1) hz ++ hzPrefixK (K+1) a ++ L`，
   来自 `hzPrefixK` 的定义）→ 出口 `cfH 0 (hzPrefixK (K+2) a ++ L) (hw^A ++ hx :: hw^n ++ [hz,hz])`；
5. `rw [LiteralD16.roundInT]` + `simp only [cons_append, append_assoc]` 收口。

**关键**：没有任何一步需要 `TailEq`，出口就是字面 `roundInT`。

## 3. `streamEnd` 接上（K 拍跑完自动 accept）

`cycleKTM_runT` 的出口是 `roundInT A n W`，即右带以 `… ++ [hz, hz]` 收尾 —— 这正是
`StreamEnd.streamEnd` 的入口形。所以一条 `rw` + `exact streamEnd_accepts_roundInT _ _ _`
就拿到：跑 `A + n + 3` 步（`A = accK (K+2) a`）后 `halted`（状态 9 = accept）。

语义：**K 拍闭环跑完、读头扫到流末双空白 ⇒ 自动判 accept**，不需要外部再判流。

## 4. 退化边（**精确**写法，不假装通式）

⚠️ 这里有个 D19 叙述需要修正的地方：D19 笔记说「出口右带多一格 `hz`」，但在 `cfH` 编码里
`cfH q L R` 的 `head = R.head`、`right = R.tail`。所以 `cfH 9 L' [hz]`（= `mulOut` 出口）与
`cfH 9 L' [hz,hz]`（= 退化出口）差的不是 `.left`/`.right` 的拼接，而是**读头之后再多一格**：

```
x = run (mulSteps 0 b) (roundInT 0 b L) = cfH 9 (hz^{b+1} ++ L) [hz, hz]
mulOut 0 b L                            = cfH 9 (hz^{b+1} ++ L) [hz]
```

于是精确写法用 `.state`/`.left` 原样 + `hz :: hz :: .right`：
`cfH (mulOut).state (mulOut).left (hz :: hz :: (mulOut).right)`（`.right` 在 `a=0`/`n=0` 处是 `[]`）。
`mulU_runT_zeroA_ne` 用 `.right` 长度 `1 ≠ 0` 证通式字面假（比 D19 只给 `decide` 的 `b=1` 反例更一般）。

**下游会不会撞上退化边？不会。** `accK_pos`：入口 `1 ≤ a`、`1 ≤ n` ⇒ 链上每个
`accK n c k a ≥ 1`（`a*n+c ≥ a*n ≥ 1`）。所以 `cycleKTM_runT` 的 `1 ≤ a`、`1 ≤ n` 前提
对整条 K 拍链是**自持**的，不需要额外补丁。

## 5. 还剩什么

1. `streamEnd` 只接了「`roundInT`（双空白）出口」这一支。若要在**单空白** `roundIn` 出口上
   直接判 accept（少跑一拍），需要一条 `scan_list` 的 `R = []` 变体：`cfH 0 L (l ++ [hz])`
   → `9`（`δ 1` 对任何符号都进 9，应该一两行）。本文件没做（任务只要双空白那支）。
2. `iterStepT` 单拍出口（`roundIn`，单空白）没有直接接 `streamEnd`；需要的话先补 5.1 那条。
3. 真机层面「流读空」与 `hzPrefixK` 的累积是否冲突（谁会先读到双空白）没查 —— 那是算法语义，
   不是本文件的定理范围。
