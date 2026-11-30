# L247 · `compactTM` 收尾（1/2）：整轮 `run` 闭式（缺口 1 关闭）

文件：`PvsNP/MvFrontCompactRun.lean`（新增，**未改任何已存在 `.lean`**）
Gate：`lake env lean PvsNP/MvFrontCompactRun.lean` → **EXIT=0**
公理：`scanHead_tail3` 零公理；`scanRight_tail3` = `[propext]`；
`round_row_run` = `[propext, Quot.sound]`；`round_cost2` = `[propext, Classical.choice, Quot.sound]`。
零 `sorry` / 零 `admit`。

## 1. 交付（4 条，全部机检）

1. `scanHead_tail3`：`scanHead (X ++ [d,c,b]) g d0 d1 d2 = d`（延迟线任意）。
   —— 向左扫的**倒数第三格**决定界标格写出的值。
2. `scanRight_tail3`：`scanRight (X ++ [d,c,b]) g d0 d1 d2 r = X.reverse ++ [g,d0,d1,d2] ++ r`。
3. **`round_row_run`（缺口 1 本体）**：行 `a::b::c::d::Y.reverse` 全非空白、读头在行首、相位 `pre`，
   `2·|行|+3` 步 ⇒ `done`（空延迟线 = 定义上的 `accept`）、左带空、读头回行首、
   行首格 = `d`（第 4 格 = 块代表格）、右带 = `Y.reverse ++ [none×4]`。
4. `round_cost2`：`2n+3 ≤ 2(n+4)²`。

## 2. 关键发现（对 L241 的重要修正/明确化）

**单轮压实是「整行左移 3 格」，不是「只搬一块」。** 实测（4/5/6/7/8 格）：
出口右带 = `T ++ [none,none,none,none]`，其中行 = `a::b::c::d::T`。
即一轮之后：行首格 = 第 4 格，其余数据整体前移 3 格，尾部 4 格空白 ⇒ 剩余行 = `T`，
长度每次 **-4**，正好「吃 4 格吐 1 格」。
这也解释了 L241 `core_run` 的 `A.length + 5`：核心入口在**行尾**，行越长步数越多（`O(行)`/轮）。

`Y` 用**反序**参数化是证明的关键：`up_run` 产生 `(c::d::T).reverse`，与 `back` 的 head/tail
正好抵消成 `Y ++ [d,c,b,none]`（`cases Y` 即闭合，无需归纳）。

## 3. 🔴 诚实口径：仍然缺的（按严重度）

1. **`m` 轮串接不能写成单个 `TM.run`**（缺口的真正原因）：`compactTM` 的 `done` **就是** `accept`
   （`reject = accept = ⟨done,none³⟩`），一进入即被 `TM.run_of_halted` 钉死。
   ⇒ 需要一个**驱动/外层机**（每轮末尾把相位重置到 `pre`、读头右移一格、再判剩余行是否为空）。
   本卡**没有**造这个驱动（会改动机器设计，不是纯胶水；且 L241 交的机器里没有「非停机回到 pre」的相位）。
   这是 NOTES_L241 §4 缺口 2 的真形态 —— 不是缺证明，是缺**机器**。
2. **接 `decIn`**（缺口 3）：需要 `encBlk hw` 的 4 格具体值与 `blkCell (encBlk hw) = some true`。
   `round_row_run` 已把「每轮留第 4 格」钉死，所以还差一步：确认 `encBlk` 把代表符号放在**块的第 4 格**。
   （`MulVarBlankNorm.encBlk : ΓH → Blk4`，未读其 4 格布局 —— 这是纯 `decide` 级引理，30 min 可补。）
3. **`Station.safe`**（缺口 4）：`cmp_not_halted` 已给「非 `done` 不停机」；
   但 `round_row_run` 表明**一轮就到 `done`**，所以单轮机的 `safe` 上界非常紧
   （`j < 2n+3` 内不停机可直接由 `cmp_not_halted` + 相位归纳得到，**这本卡也没写**：
   需要「前 `j` 步相位 ≠ done」的归纳，随驱动层一起做才有意义）。
4. 复合 `compactTM ▸ decU_band_run`（任务 5）：依赖上面 1–3，未做。

## 4. 下一步（给 L248 的明确任务）

- 造 **`compactDriver`**：`Q = CPh × Bool`（或加一个 `chk` 相位），
  每轮 scan 停在行首后 → 右移一格 → 若该格空白则 `accept`，否则回 `pre` 继续。
  有了它，`m` 轮 `run` 闭式 = 对 `m` 归纳 + `round_row_run`（本卡已备好单轮形状与成本）。
- 然后 `encBlk` 布局（纯 decide）+ `Station.safe`（相位归纳）+ 复合。
