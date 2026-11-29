# D17 · `mulSteps` 显式二次闭式 + 流读空自动判停（`streamEnd`）

仓库：`projects/frontier/p-vs-np-lean`，起点 HEAD `f3fcd31`（D16）。**未改任何已有 `.lean`**。
新文件：`PvsNP/MulStepsClosed.lean`、`PvsNP/StreamEnd.lean`。零 sorry / 零 admit。

## 1. `mulSteps` 不再是原子：显式二次闭式

`MulU.lean` 里 `mulSteps` 是三段右嵌套求和（`preSteps / innerChain / resetSteps`
+ `finSteps`），只到 `O((a*b)^2)`。本棒把每一段都算成显式式子：

```
inTail_length    : |inTail a b k j| = k·a + b + a + j + 1
innerSteps_eq    : innerSteps a b k j = 2ka + 2a + 2b + 2j + 7            (j+2 ≤ a, k+1 ≤ b)
innerChain_eq    : innerChain a b k n = n·(2ka+2a+2b+7) + n(n-1)          (Σ 2j = n(n-1))
preSteps_eq      : preSteps a b k + k = 2ka + a + 2b + 4
resetSteps_eq    : resetSteps a k = 3a + k + 3
roundSteps_eq    : roundSteps a b k = k·2a² + (3a² + 2ab + 6a + 2)
loopChain_eq     : loopChain a b 0 n = a²·n(n-1) + n·(3a² + 2ab + 6a + 2)
```

于是主定理（`a, b ≥ 1`）：

```
mulSteps a b = a²b² + 2a²b + 2ab² + 8ab + 3a + 4b + 6
```

* 归纳都在 `innerChain_eq_int / loopChain_eq_int` 里做（`ℤ` 口径避免 `n-1` 的截断减法），
  `mulSteps_eq` 用 `Nat.cast_injective` 拉回 `ℕ`；一次都不改 `MulU.lean`。
* `decide` 抽查：`mulSteps 1 1 = 26`、`2 2 = 100`、`3 2 = 167`、`2 3 = 168`、`3 3 = 288`
  （与 `mulU_run` 的实际步数一致；`167 ≠ 168` 说明 `a↔b` 不对称是对的）。
* **下游收益**：D16 的 `iterStepSteps / fullTakeSteps / cycleSteps / cycleKSteps`
  现在代入 `mulSteps_eq` 就是**完整多项式**（此前只有「`mulSteps` 原子 + 线性尾」形）。
  本棒没动那些文件，留给下一棒 `rw [mulSteps_eq]` 一步完成。

## 2. 流读空自动判停：`streamEnd`

D16 的边界是 `cycleK_accepts` 的前提 `L = hz :: L'`（「流还没读完」才能换相）。
本棒补一台**自己判停**的小机，不再靠外部 `haltTM`：

机器（`accept = 9`，`blank = hz`）：

| 状态 | 作用 |
|---|---|
| `0` | 扫数据 `hw`（右移）、块分隔 `hx`（右移）；撞第一个 `hz` → `1` 右移 |
| `1` | 再撞 `hz`（第二格空白 = 流真的空）→ `9` accept（`stay`，带子不动） |

核心结论：

```
scan_list            : 扫任意 {hw,hx} 流 l（l.length + 2 步）
                       → cfH 9 (hz :: (l.reverse ++ L)) (hz :: R)
streamEnd_run        : l = hw^a ++ hx :: hw^n（roundInT 的右带）时
                       a+n+3 步 → cfH 9 (hz :: (hw^n ++ (hx :: (hw^a ++ L)))) (hz :: R)
streamEnd_accepts_roundInT : haltTM 不再需要 —— haltTM.halted 换成 streamEnd.halted，
                       (streamEnd).run (a+n+3) (roundInT a n L) 直接 halted
scan_partial / streamEnd_noHalt : 到双空白之前（k ≤ a+n+1）任意步都不 halted
                       （状态恒 0 ⇒ ≠ accept/reject），不会赖在 roundIn 上假停
```

* 出口带子逐字保留：扫过的格子按顺序推进左带（`l.reverse ++ L`），不吞、不改、不复制；
* 双空白是**真实**判据：单格 `hz`（块尾）只把状态推到 `1`，第二格才 accept——
  所以「最后一块后面的空白」和「流空」是两件事，机器区分得开；
* `decide` 小例 4 条（含 `cfH 0 [] [hw,hx,hw,hz,hz]` 六步落到 `cfH 9 [hz,hw,hx,hw] [hz]`）。

## 3. 还剩

- `iterStep` 四台机器的规格整体改成 `roundInT` 入口（`cycleK_run` 现在仍是 `TailEq`）——
  工作量在规格重写，本棒按范围纪律没碰。
- 把 `mulSteps_eq` 代进 `cycleSteps / cycleKSteps` 得到「`a` 与 `n` 的单一多项式」
  （机械替换，但要把 `RoundIterateFit` 那边 `mulSteps a n` 的每次出现都 rewrite，下一棒做）。
- `streamEnd` 只在「双空白」判停；若上游改成单空白流尾，需要再加一相（`1` 撞非 `hz` 时
  退回 `0`），本棒按「双空白正规形」（D16 口径）取定。
