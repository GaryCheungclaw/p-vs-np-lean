# D9 · 轮间搬运机 `roundMove`（`mulOut` → `addIn`，`htr` 变定理）

新增文件（一个 `.lean`，未改任何既有文件）：`PvsNP/RoundMove.lean`

编译口径（同 D8，只编自己）：

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean -o .lake/build/lib/lean/PvsNP/HornerPoly.olean PvsNP/HornerPoly.lean  # 补 D8 的 olean
lake env lean PvsNP/RoundMove.lean
```

## 1. 机器（`c` 参数化）

`roundMove (c : ℕ) : TM ℕ ΓH`，`start = 9`、`accept = 1`、`reject = 2`、`blank = hz`。

形状：入口 `cfH 9 (hz :: P') (hw^m ++ [hz])`（= `mulOut`，`m = a*n`）
→ 出口 `cfH 0 (hz :: P') (hw^m ++ (hx :: hw^c ++ [hz]))`（= `addIn`）。

| 状态 | 作用 |
|---|---|
| `9` | 右行过 `hw`；撞 `hz`（块尾空白）→ 改 `hx`、右移、转 `10` |
| `10 .. 10+c-1` | 每步把当前空白写成 `hw`、右移（`c` 步） |
| `10+c` | `hz` 原样 → 左移、转 `11+c` |
| `11+c` | 左行 `hw`/`hx` 原样；撞 `hz`（块首左邻）→ 右移、终态 `0` |

⚠️ **为什么 `accept/reject` 取 `1/2` 而不是 `0/99`**：本机不靠停机判定结束
（`run K` 跑满，终点状态 `0` 直接交给 `addU` 接住）。若按惯性写 `accept = 0` /
`reject = 99`，则 `c = 88` 时回程状态 `11 + c = 99` 会**误判停机**（`c = 89` 时吐块状态
`10 + c = 99` 同理）。取 `1/2` 与所有工作状态（`9`、`10..10+c`、`11+c`）永不撞号，
并另证 `rmδ_snd_ne_reject`：转移函数永不输出 reject。

## 2. 步数（线性，如实）

`roundMoveSteps m c = 2*(m + c) + 4`

* `m` 步右行过乘积块；
* 1 步把块尾空白改写成 `hx`；
* `c` 步吐 `hw`；
* 回到 `hx` 处：`c ≥ 1` 时 `1 + (c-1) + 1 = c + 1` 步，`c = 0` 时 1 步；
* 跨乘积块回块首并接受：`m + 2` 步。

两分支都正好 `2(m+c) + 4`（`c = 0` 那支由 `approach_zero` + `back_hx_hz` 的 `an = 0` 接上）。

主定理：

```
theorem roundMove_run (an c : ℕ) (P' : List ΓH) :
    (roundMove c).run (roundMoveSteps an c) (cfH 9 (hz :: P') (replicate an hw ++ [hz]))
      = cfH 0 (hz :: P') (replicate an hw ++ (hx :: (replicate c hw ++ [hz])))
```

分相引理：`scan_phase`（`an + 1`）、`emit_gen`/`emit_run`（`c`）、`approach_pos`（`c ≥ 1`，`c+1`）、
`approach_zero`（`c = 0`，1）、`back_hx_hz`（`an + 2`）。走路零件：`walkR_rep`、`walkL_hw`。
`decide` 真跑 9 条：`roundMove_run_{0,1,2}_{0,1,2}`（`an, c ∈ {0,1,2}`）。

## 3. 一轮整规格（`htr` 变定理）

```
theorem roundMove_mulOut (a n c) (L) :
    (roundMove c).run (roundMoveSteps (a*n) c) (HornerPoly.mulOut a n L) = HornerPoly.addIn a n c L

theorem hornerRound_full_run (a n c) (L) :
    AddU.addU.run (AddU.addSteps (a*n) c)
      ((roundMove c).run (roundMoveSteps (a*n) c)
        (MulU.mulU.run (MulU.mulSteps a n) (HornerPoly.roundIn a n L)))
    = HornerPoly.roundOut a n c L
```

整轮步数 = `mulSteps a n + roundMoveSteps (a*n) c + addSteps (a*n) c`
= `O((a*n)^2 + a*n + c)`（仍是乘法那一段二次方主导）。

## 4. 没做 / 下一棒

1. **`n` 模板重发**：`addU` 的出口会把「块尾 `hz` 之后的格子」全部截掉
   （`addU_run` 的右带**恰好**是 `hw^{p+q} ++ [hz]`），所以模板**不能**塞在产物右边，
   必须塞在下一轮 `acc` 块**前面**（下一轮 `roundIn` 是 `hw^{a'} ++ hx ++ hw^n`，
   模板在 acc 与 `hx` **之间**）。那是「下一轮入口装配」机：右行回到块首、左插
   `hx ++ hw^n`、或者干脆在迭代那棒把「块首左插」当作 `polyEval` 步的一部分。
   本棒按范围纪律不碰（D8 剩活清单第 2 条）。
2. **`polyEval` 迭代**：每轮出口左带 `hz :: hz^{a+n+1} ++ L`，逐轮累积 `hz` 前缀，
   迭代规格要把前缀参数化（本文件的 `P'` 就是为此留的口子：`P = hz :: P'`）。
3. 步数闭式 `O(d · (n^d)^2)`：等迭代定理出来再用 `Nat` 归纳 + 单调性证。

## 5. 判据

零 sorry、零 admit。公理实测：

* `roundMove_run` ⊆ `[propext, Quot.sound]`
* `hornerRound_full_run` ⊆ `[propext, Classical.choice, Quot.sound]`
* `roundMove_noHalt` / `rmδ_snd_ne_reject` ⊆ `[propext, Quot.sound]`
* `roundMove_run_2_2` ⊆ `[propext]`
