# L42-H：`H` 站（`oneEntry n ↦ 1^{polyEval [c₀,c₁] n}`）笔记

`PvsNP/SliceFamilyH.lean`（1100 行，`lake env lean` **EXIT=0**，零 `sorry`）。

## 1. 接口口径（上一棒留下的二选一，选 ②）

`Station` 的 `oneEntry n = ⟨[], some false, 1^n ++ [none]⟩` 头在**栅栏** `Z` 上；
而 `opnTM` 的入口头在**首个 `1`** 上。本段的选择：**② 把 `mul` 的入口直接定成 `1^n Z`**
（即 `⟨1^n ++ [zz], zz, []⟩`，正是 `mark` 段的出口），不去改 `opn`。
`oneEntry` 与「`1^n Z`」之间的换算由 `mark` 段负责（`markStation : oneEntry n ↦ ⟨1^n++[zz], zz, []⟩`，`n+3` 步）。
好处：每段入口都是上一段的出口，`Station.comp` 直接串，不用搬栅栏。

符号：`oo = some true`（令牌/产物 `1`）、`none`（已消耗 = 空白，可作 padding）、`zz = some false`（栅栏/墙）。

## 2. `mulC c₁`：`1^n Z ↦ B^n Z 1^{c₁·n}`（已完成）

* 机器：`mulTM c1 : TM (MQ c1) (Option Bool)`，`MQ c1 = Fin (c1+1) ⊕ Fin 12`
  （`Fin (c1+1)` = 冲压计数器，`Fin 12` = 控制相位 0..11）。
* 入口 `In n = ⟨replicate n oo ++ [zz], zz, []⟩`；出口
  `Out n = ⟨replicate n none ++ [zz], zz, replicate (c1*n) oo ++ [zz]⟩`（左侧令牌全变空白，积区吐 `c₁n` 个 `1`）。
* 相位：0/1 左行吞令牌 → 3 判定（`oo` 吞、否则收手）→ 4/5 右行到右墙 → 6 + 计数器冲压 `c₁` 个 `1`
  （每格 2 步：先在墙位写 `oo` 右移，再在空白写 `zz` 停）→ 8 左行回 `M`。
* 引理：`mul_push`（`2k` 步推墙）、`mul_head`（回合前半 `2(m+1)+5` 步）、`mul_emit`（回合后半 `2P+3c₁+4` 步）、
  `mul_round`、`mulRounds`/`mul_run_all`（全部回合）、`mul_prologue`（2 步序章）、
  `mul_detect3/4`、`mul_run`（精确步数）、`mulStation`（`exit` + `safe`，`safe` 走
  `safe_of_not_halted_pred` + 一条「倒数第 2 步状态 = `mc 3`」，**没有**做逐步可达性归纳）。
* 步数 `mulSteps c1 n = 2 + mulRounds c1 n 0 + 4`，回合
  `mulRounds c1 (m+1) P = (2(m+1) + 2P + 3c₁ + 9) + mulRounds c1 m (P+c₁)`；
  **次数 Θ(c₁·n²)**（每回合建 `2(m+1)+2P` 步、`P` 每回合涨 `c₁`）。状态数 `c₁ + 13`。

## 3. `addC c₀`：`B^n Z 1^p ↦ B^n Z 1^{p+c₀}`（已完成，保守版）

* 机器：`addTM c0 : TM (MA c0) (Option Bool)`，`MA c0 = Fin (c0+1) ⊕ Fin 6`。
* 入口 = `mul` 的出口；出口 `⟨replicate n none ++ [zz], zz, replicate (p+c0) oo ++ [zz]⟩`。
* 步数 `2*p + 3*c0 + 5`（`p = c₁n`），线性；状态数 `c₀ + 7`。
* `addStation c0 c1 : Station (addTM c0) (mulOut) (…同上…) (fun n => 2*(c1*n) + 3*c0 + 5)`。

## 4. 串起来：`hTM` / `KH` / `hSteps` / `hStation`

```lean
def hTM (c0 c1 : ℕ) : TM (MQ c1 ⊕ MA c0) (Option Bool) := (mulTM c1).seq (addTM c0)
def KH  (c0 c1 : ℕ) : ℕ := (c1 + 13) + (c0 + 7)          -- = c₀ + c₁ + 20
def hSteps (c0 c1 n : ℕ) : ℕ := mulSteps c1 n + 1 + (2*(c1*n) + 3*c0 + 5)
theorem hStation (c0 c1 : ℕ) : Station (hTM c0 c1) (In) (Out) (hSteps c0 c1)
theorem hTM_run  (c0 c1 n : ℕ) : ∃ L a R, run (hSteps c0 c1 n) … = ⟨accept, L, a, R⟩ ∧ PaddedTape (Out n) …
theorem markMulStation (c1 : ℕ) : Station (markTM.seq (mulTM c1)) oneEntry mulOut (fun n => (n+3) + 1 + mulSteps c1 n)
```

`Station.comp` 每接一次 +1 步（所以 `hSteps` 里那个 `+1`）。

**`KH` 没有用 `Fintype.card`/`reindex` 收成 `Fin KH`**：`Station` 对任意 `Q`（只要 `DecidableEq`）都成立，
上层 `frontTM` 的 `QH` 是裸类型参数，不需要 `Fin`。真要用 `Fin KH` 的话
`KH c0 c1 = (c1+13) + (c0+7)`，`Fintype.card_sum` 一步就能算出来（`reindex_run` 搬轨迹）。

## 5. 还缺的一段：`cleanC`（擦墙）—— 这是接到 `polyEntry` 的唯一缺口

现在 `Out n` 的头是 `zz` 但**左侧还留着左墙 `zz`**，右侧还留着右墙 `zz`；
而 `polyEntry coeffs n = oneEntry (polyEval coeffs n) = ⟨[], zz, 1^k ++ [none]⟩`
（左带必须全是空白、右带必须以空白收尾）。所以还要一小段：

**规格** `cleanTM : Station` —
`In n = ⟨B^n ++ [zz], zz, 1^k ++ [zz]⟩`（= 现在的 `Out n`，`k = c₀ + c₁n`）→
`Out n = ⟨[], zz, 1^k ++ [none]⟩`。

**设计（`Fin 8` 够）**：
1. `M` 上左移一格（保留 `M`），
2. 左行过 `B` 区（`run_walkLne`，`Z = zz`；`B` 本来就是 `none`，不用改写）到左墙，
3. 左墙写 `none` 并再左移一格（擦掉左墙），
4. 右行过空白（`run_walkR`，`X = none`）回 `M`，
5. 右移进积区、右行到右墙（`run_walkRne`，`Z = zz`），
6. 右墙写 `none` 并左移，
7. 左行过 `1^k`（`run_walkL`）停在 `M` 上接受。

步数 ≈ `k + n + O(1)`（`n = 0` 与 `n ≥ 1` 的左带形状差一格，需要 `rcases n`，跟 `mul_detect4` 一样处理）。
状态 3 与 6 要用「多一个状态」的写法：`run_walk*ne` 的 `hZ` 只允许 `stay`，
所以进墙状态与擦墙状态要分开（本文件的 `mulTM`/`addTM` 里有现成模板）。

接在最后就得到真正的 `hH : Station H (fun n => oneEntry n) (fun n => oneEntry (polyEval [c₀,c₁] n)) hsteps`，
`H = ((markTM.seq (mulTM c1)).seq (cleanTM …))` 之类（三段 `Station.comp`，两次 `+1` 步）。

## 6. 复杂度小结

| 段 | 步数 | 状态数 |
|---|---|---|
| `mark` | `n + 3` | 4 |
| `mul` | Θ(c₁·n²) | `c₁ + 13` |
| `add` | `2c₁n + 3c₀ + 5` | `c₀ + 7` |
| （缺）`clean` | Θ(c₁n + n) | ≤ 8 |

整链 **poly**：步数 `O(c₁n²)`、状态数 `O(c₀ + c₁)`，满足 `SliceFamilyFront` 对 `H` 的 `hsteps` 增长要求
（`coeffs` 是常数，码里带 `c₀,c₁`）。

## 7. 雷区（本轮踩过的）

* `::` 与 `++` 混写的括号：`zz :: List.replicate P oo ++ [zz]` 解析成 `(zz :: replicate P oo) ++ [zz]`，
  跟 `run_walk*` 产出的 `zz :: (replicate P oo ++ [zz])` **不是同一个项**，`rw` 匹配不上。
  统一写成 `zz :: (List.replicate P oo ++ [zz])`，或在 `rw` 前 `List.cons_append` 归一并随手 `rfl`。
* `TM.run_add` 的嵌套方向：`run (m+n) c = run n (run m c)` —— **第一段在最内层**先跑。
  拆步时 `rw [TM.run_add]` 之后按**正序**（第一段先）`rw`，`run_one` 只在全是 `run 1` 的段里才敢批量用。
* `simp [TM.halted, mulTM]` 会展开整台机器的 `δ`，在有自由变量时炸 `decide`；
  停机判定只 `simp [mc]`/`simp [an]`，先把 `accept/reject` 用 `rfl` 引理换成 `mc 7`/`mc 9` 再 simp。
