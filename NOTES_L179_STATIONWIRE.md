# L179 · `mulVar` 收尾：`Station` 契约接线 + 步数多项式界

日期：2026-11-30 · 文件：`PvsNP/MulVarStationWire.lean`（新，不改任何已存在 `.lean`）
gate：`EXIT=0`（只编本文件）；axioms ⊆ `[propext, Classical.choice, Quot.sound]`

---

## 1. 已交付（机检）

| 定理 | 内容 | 公理 |
|---|---|---|
| `station_blockSimFin_p` | `blockSimFin_station` 的「`p` 自由参数」形态：落地点仍 `11*N n + 1`，`p` 从外部给，只需 `hp : ∀n, p n = 11*N n + 1` | propext, choice, Quot.sound |
| `station_of_padded_in` | **入口带加宽不改 `Station`**：`hpad : ∀n, PaddedTape (In n) (In' n)` + `Station M In Out p` ⇒ `Station M In' Out p`（`exit` 走 `run_padded`+`pad_trans`，`safe` 走 `run_padded_safe`） | propext |
| `mulVar_comp_station` | `blockSimFin` 段 ▸ 任意后段 `N` 仍是 `Station`，步数 `p n + 1 + q n`；交接点在 `Sum.inl` 半边 ⇒ **出口不停机，上层可续跑**（`Station.comp`） | propext, Quot.sound |
| `mvSteps_eq` | `mvSteps a b = mulSteps a b + 4ab + 9`（`mvSteps := mulRoundSteps a b 0`） | — |
| `mulSteps_le` | `mulSteps a b ≤ 26 (a+1)² (b+1)²`（三分支：`a=0` ⇒ `b+2`；`b=0` ⇒ `3a+5`；否则吃 `MulU.mulSteps_eq` 闭式） | propext, choice, Quot.sound |
| `mvSteps_le` | `mvSteps a b ≤ 39 (a+1)² (b+1)²` | 同上 |
| `cubic_bound_false` | **三次界是假命题**：`¬ ∃κ ∀a b, mvSteps a b ≤ κ(a+1)(b+1)²` | 同上 |

### 三次界为什么假（任务 3 的口径裁决）

`mvSteps` = 一轮乘法（`mulU ▸ sepU ▸ addU`）的精确步数，闭式

```
mvSteps a b = a²b² + 2a²b + 2ab² + 12ab + 3a + 4b + 15      (a,b ≥ 1)
```

`a²b²` 项就压死三次界。反例族：`a := 4κ+2, b := 1` 时

```
mvSteps (4κ+2) 1 = 48κ² + 116κ + 65  >  4κ(4κ+3) = 16κ² + 12κ.
```

所以本文件给的是**真实次数**（四次，常数 39），并把三次界**证否**（`cubic_bound_false`），
而不是硬写一条假定理。若上层确实需要三次界，必须换算法（例如加前缀和 / 免 `mulU` 的
「按位累加」），不是本路线能给的。

---

## 2. 卡点：任务 1「末轮抹模板」未做（设计已完成，写法在下面）

> ✅ **2026-11-30 已兑现（L183）**：见 `PvsNP/MulVarErase.lean` 与 `NOTES_L183_ERASE.md`。
> `mvErase_run` 机检通过（`EXIT=0`，零 sorry），步数 `2m+2b+4`，出口 `cfH (4+b) (hz::P') (hw^m ++ hz^{b+2})`。
> 与下面设计的唯一差异：相 3 **不需要** `hw` 规则（第 `b+1` 步读的是右带首格 `hz`，见 L183 NOTES §2）。

**为什么要抹**（L172 NOTES §5.2 原话）：末轮出口是
`hw^acc ++ hx :: hw^b ++ [hz]`，模板 `hx :: hw^b` 还留着；目标是 `hw^acc ++ [hz]` 的干净块。

**关键事实**：单带机**不能删格**，只能**改写**。所以「抹模板」= 把 `hx :: hw^b` 覆盖成
空白 `hz`，让 `PaddedTape` 吃尾部空白（`R = Out.right ++ replicate q none`）。
这和 `addU_run` 出口「把块尾之后整段截掉」是同一语义。

### 已完成的设计（`mvErase b : TM ℕ ΓH`，状态全部 ℕ）

`δ`：`start := 0`，`accept := 5+b`，`reject := 6+b`，`blank := hz`（`δ` 输出状态都 ≤ `4+b`，
永不撞停机号）。

| 相 | 状态 | 规则 |
|---|---|---|
| 1 跳累加块 | `0` | `hw → (0,hw,R)`；`hx → (1,hz,R)` |
| 2 抹 `hw^b` | `1` | `hw → (1,hz,R)`；`hz → (2,hz,L)` |
| 3 回走抹掉的 `b+1` 格 | `2 ≤ q < 3+b` | `hz → (q+1,hz,L)`（**b+1 步**） |
| 4 走回块首 | `q = 3+b` | `hw → (3+b,hw,L)`；`hz → (4+b,hz,R)` |
| 末 | `4+b` | 终点态（不停在 accept） |

步数 `mvEraseSteps m b = 2m + 2b + 4`。

### 目标陈述（逐字）

```lean
theorem mvErase_run (m b : ℕ) (P' : List ΓH) :
  (mvErase b).run (2*m + 2*b + 4)
      (cfH 0 (hz :: P') (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))))
    = cfH (4+b) (hz :: P') (List.replicate m hw ++ List.replicate (b+2) hz)
```

**已人工核过 `m=0` 与 `m≥1` 两个分支**（这是唯一容易错的地方：`m=0` 时相 3 多走 1 格到
左垫空白、相 4 一步右移；两条路径的终点都是 `cfH (4+b) (hz::P') (hw^m ++ hz^{b+2})`，
**形状统一**，都已逐步 trace 过 b=0/1/2、m=0/2/3）：

* `m≥1`：相3 后 `head = 块末 hw`、`left = hw^{m-1} ++ hz::P'`；相4 = `m` 次左走 + 1 次右移
  ⇒ `head = 块首 hw`、`right = hw^m ++ hz^{b+2}`。
* `m=0`：相3 后 `head = 左垫 hz`、`left = P'`；相4 = 1 次右移 ⇒ `head = hz`、
  `right = hz^{b+1}`，即 `hw^0 ++ hz^{b+2}`。

### 还需要 4 个相引理（照 `RoundMove.lean` 的 `walkR_rep`/`step_left`/`step_right` 抄）

1. `walkR_hw`：`run m (cfH 0 L (hw^m ++ R)) = cfH 0 (hw^m ++ L) R`（`δ 0 hw = (0,hw,R)`）。
2. `blankR`：`run b (cfH 1 L (hw^b ++ [hz])) = cfH 1 (hz^b ++ L) [hz]`。
3. `walkL_count`：`2 ≤ s → s+k ≤ 3+b → run k (cfH s (hz^k ++ L) (hz :: R)) = cfH (s+k) (L.drop k) (…)`
   —— **坑**：`k` 步后 `head = L[k-1]`、`left = L.drop k`，结论的第三参数必须写成
   `(L[k-1]_?) :: hz^{k+1} ++ R`，**不能**写成 `cfH (s+k) L (hz^{k+1}++R)`（我第一版就是这么错的）。
4. `walkL_hw_pad`：`run (m+1) (cfH (3+b) (hw^m ++ hz::P') (hw :: R)) = cfH (4+b) (hz::P') (hw^{m+1} ++ R)`
   （`m=0` 单独一条：`run 1 (cfH (3+b) P' (hz :: R)) = cfH (4+b) (hz::P') R`）。

估工作量：60–90 行，1–2 轮 gate。**本轮时间用尽**，未开工——上面 trace 是可直接着手的交接。

---

## 3. `Station` 接线的剩余口径（给总装层）

`mulVar` 路线要的三件事现在齐了：

1. **机器侧**：`blockSimFin_station`（L167）给 `Station (blockSimFin …) (tap (bz (padCfg … N N))) Out (11N+1)`；
2. **`p` 自由**：`station_blockSimFin_p`（本文件）；
3. **入口加宽**：`station_of_padded_in`（本文件）——入口若只差远端空白（`bz_entry_content`
   的 `encList` 形 vs `bz (padCfg …)` 形），`Station` 直接搬运，不需要重证；
4. **续跑**：`mulVar_comp_station`（本文件）= `Station.comp`；交接点 `Sum.inl` vs `Sum.inr`，
   **出口不停机**。

## 4. gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"
$ nice -n 10 lake env lean PvsNP/MulVarStationWire.lean > /tmp/l179.log 2>&1; echo EXIT=$?
EXIT=0
（唯一 warning：mathlib 仓库有本地改动，与本次无关）
```

零 sorry、零 admit、零新公理。
