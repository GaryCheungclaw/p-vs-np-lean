# D48：系数路线搬运机 `ferryTM`（D22 老账收官）

新文件 `PvsNP/FerryCoef.lean`（只新增，未改任何已有 `.lean`；零 sorry/admit；
axioms ⊆ {propext, Quot.sound, Classical.choice}；`lake env lean PvsNP/FerryCoef.lean` EXIT=0）。

## 1. 缝在哪

* D41 `InitBridgeWire.entryWire_run` 出口：
  `cfH 2 (hread :: hw^a ++ L) (o^n ++ [hz])`（读头在流首块前，`hread :: hw^a` 记账在左带）。
* 系数路线下一拍要的入口：`roundIn a n L = cfH 0 L (hw^a ++ hx :: hw^n ++ [hz])`。

差三样：**状态** `2 → 0`、**记账** `hread ↦ hx`、**记号** `o^n ↦ hw^n`。
关键观察：单带上从左到右恰好是 `hw^a | hread | o^n | hz`，所以三样都是**原地改写**：
`hread` 那格正是 `addIn` 要的 `hx` 分隔符位置，`o ↦ hw` 即模板重发。**无需移位、无需搬符号**
（对比 `MoveBlkH`/`ReencodeD23` 那种要挪块的场景，这里省掉整个移位相）。

## 2. 机器 `ferryTM a`（状态 2 入口 / 0 出口）

| 状态 | 行为 |
|---|---|
| `2` | 左移一格（撞 `hread` 例外）；撞 `hread` ⇒ 写 `hx`、右移、转 `3` |
| `3` | 右扫流块 `o ↦ hw`；撞 `hz` ⇒ 转 `4`、左移 |
| `4` | 左行过重发 `hw`；撞 `hx`：`a = 0` 停在 `hx`（stay 转 `0`），否则左移转 `0` |
| `0` | 左行过系数块 `hw^a`；`a = 0` 时 stay |

`accept = 1`、`reject = 5` 永不进入 ⇒ `ferry_run_noHalt`。
步数 `ferrySteps a n`：`a = 0` 时 `2n+4`；`a ≥ 1` 时 `2n+a+3`（线性、与流长无关）。

## 3. 交了什么

| 定理 | 内容 |
|---|---|
| `run_entry` | 1 步：左移一格把 `hread` 搬到读头下 |
| `run_hx` | 1 步：`hread ↦ hx`，读头右移回流块首 |
| `run_conv` | `n` 步：右扫 `o ↦ hw` |
| `run_turn` / `run_d4hw` / `run_d4hx_pos` / `run_d4hx_zero` | 转身 + 左行四小步 |
| `walk_hw` | `j` 步左行过 `hw^j`（状态不动，含 `rep_append_cons` 归一） |
| **`ferry_run`** ✅ | `cfH 2 (hread :: hw^a ++ L) (o^n ++ [hz])` →（`ferrySteps a n` 步）→ `roundIn a n L` |
| **`ferry_run_noHalt`** ✅ | 出口不误停 |
| **`ferry_to_addIn`** ✅ | ferry ▸ `mulU` ▸ `roundMove c` = `addIn a n c L`（显式三段步数） |
| **`entryWire_ferry_run`** ✅ | `initTM`▸`coeffTM`（D41 入口桥）串 `ferryTM` = 恒等回到 `roundIn a n L` |
| `entryWire_ferry_steps` | 同上，用 `entryTotal` 口径 |
| `decide` 小例 | `(1,1)`、`(0,2)`、`(2,0)` 三组实跑对账 |

## 4. 条目 4：`addIn` 入口形跟前序的**精确差**（没硬拼）

D22 §「还剩什么」1 的原话是「把 `hw^c` 挪到 `hx` 之后」——`addIn` 入口要的右带是
`hw^{a*n} ++ hx :: hw^c ++ [hz]`，其中 `hw^{a*n}` 是**乘积块**。搬运机不可能顺手算乘法
（那是 `mulU` 的活），所以「一台机器直接到 `addIn`」是不可证的伪目标。
最省补法 = 已证三段串：`ferry_run` ▸ `mulPhase_run`（`mulU` 出 `hw^{a*n}`）
▸ `roundMove_run`（写 `hx ++ hw^c`）= `ferry_to_addIn`。
左带也对上了：`mulU` 把消费的两块推进左带得 `hz^{a+n+1} ++ L`，`roundMove` 只再吃/吐一格
`hz`，恰好是 `addIn` 的左带口径（`mulOut_eq_roundMove_entry` 显式对账）。

## 5. 坑（给下一棒）

1. **本仓库 `++` 是左结合**（`List.append_assoc` 非平凡）；`(x :: A) ++ B = x :: (A ++ B)` 是
   rfl，但 `A ++ B ++ C` 与 `A ++ (B ++ C)` **不是** defeq。所有 rw 模式必须与目标
   逐字同结合 —— 做法：`rw [show <目标原文> = <下一相的形状> from rfl/引理]`，LHS 抄目标打印文本。
2. `List.replicate 0 x ++ Y` 在 elaboration 阶段就会缩成 `Y`，所以拿它当 rw 模式会「找不到」；
   用 `simp only [List.replicate_zero, List.nil_append]` 或直接把 `0` 分支的 `show` 写全。
3. `TM.run_add` 的 `M` 是**显式**参数 —— 要写 `TM.run_add (M := ferryTM a) m n`，
   否则 Lean 把 `1` 当机器去合成 `OfNat (TM _ _) 1`。
4. `rw` 的重写不改结合律：`rw [List.replicate_succ]` 之后必须紧跟 `List.cons_append`
   才能让 `(g :: rep k g) ++ Z` 变成 `g :: (rep k g ++ Z)`。

## 6. 判据

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`（已 `#print axioms` 抽验
`ferry_run` / `run_finish_pos` / `run_finish_zero` / `ferry_to_addIn` / `entryWire_ferry_run` /
`ferry_run_noHalt`）；未改任何已存在 `.lean`。

## 7. 剩下什么

系数路线（D22 清单）至此三段硬件全齐：入口桥（D41）、**搬运机（本文件）**、重编码/总装（D23）。
若要「一条 `run N` 从输入跑到 accept 交卷」，还差把 `entryWire_ferry_run` 与 D23 的
`polyEvalArbitrary_run` 接成单条 —— 属总装（D23 已有名义步数式），不在本文件范围。
物理 D 线（`singleTM5`）那边与系数路线互不影响。
