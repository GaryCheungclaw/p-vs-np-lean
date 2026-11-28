# G3b 报告（40 分钟刹车已触发，停在 21:5x）

commit `ec594a3`：`PvsNP/EvalPolyMachine.lean` 全绿（零真 sorry；公理 `propext/Classical.choice/Quot.sound`）
+ `NOTES_G3B_PLAN.md`。

## 已绿（实在交付）
1. `constTM (c : ℕ) : TM ℕ ΓH`：`hw^n z ↦ hw^c z` 的三相位机（`c = 0` 即 `coeffs = []`，`c` 任意即 `[c]`）。
   相位 1 状态 `3m+1` 右行清 `hw` 并计数 → 相位 2 状态 `3k+2` 左行写 `hw` → 相位 3 状态 `3` 右行跳 `hw` 块。
2. 转移表全绿：`δ_blank / δ_exit / δ_write / δ_done / δ_walk_hw / δ_walk`（含 `mod3_one/two`）、`step_eq`、`rep_succ_cons`。
3. 4 条 `decide` 实例（真跑，`#eval` 逐格对过账）：`c=3,n=5`@14 步、`c=2,n=2`@9、`c=1,n=0`@5、`c=0,n=3`@9。

**实测出来的统一出口公式**（比卡片的写法更准，已写进文件注释）：
`tapeBits = hz^(max 1 (n-c)) ++ hw^c ++ hz :: rest`，`hw` 格数恒 `= c`（`nHw`）
——`c < n` 时前面垫 `n-c` 个空白；`c ≥ n` 时垫 1 个（写穿到格 1 会多生出空格）；`c=0` 时全空白。
步数实测 `n + 2c + 3`（全部四种边界一致）。

## 没绿（卡在哪、判断）
**一般 Horner（≥2 系数）没做**，两个真障碍，都不是「换个名字」能过的：

1. **缺零件（陈述层面）**：`acc*n` 要先在带上摆出 `acc` 段 `o^n z`，而 `mulTM/tabTM` 是**消耗式**读段机。
   需要一台 `expand`（`hw^k` 或计数块 → `k` 份模板块），本仓没有；`DupTM` 只会倍增。
   这是卡片隐含前提，`EvalPolyTM.lean` 里已记录，本次确认仍然成立。
2. **带长是不变量（卡片第 1/5 条陈述要修）**：`TM.move` 只增长写入区，`tapeBits = left.reverse ++ head :: right`
   长度恒为 `|left|+1+|right|`。所以「`hw^n z ↦ z`」「`hw^5 z ↦ hw^1 z`」**字面上不可能**，
   必须允许空白填充（用 `nHw` 陈述段长）。卡片 `[]` 得空段 / `[1,2,3]@0 得 hw^1` 需改成填充形。

## 若继续（下一步配方，按性价比）
1. 先把 **相位引理的组合**（`run_add` 串 14 = n + 1 + c + 1 + (c+2)）证出来 → 拿到 `constTM_run / _steps / _correct(nHw)`；
   我这一轮把相位引理写成 `congr 1` 分字段，字段顺序不稳、`List.replicate` 的 `m+1` 归一化反复打架，
   建议改成「状态写 `3*(k+m)+1` 不展开 + 每个相位单独一条 `Cfg` 分量引理」，或直接仿 `HeadTM4.scanGenAll` 写一条通用扫描件。
2. `noHalt`：状态形态只有 `3k+1 / 3k+2 / 3 / 0`，逐相位给「区间内非零」即可。
3. `expand` 零件（真正缺的）：模板块在右、计数在左，逐格「读一个 `hw` → 右走复制一段模板 → 回位」；步数 O(k·n)，
   空间 O(k·n)，`noHalt` 按段归纳。这是做全 Horner 的唯一正路。
4. **诚实提醒**：`constTM` 把 `n` 数进状态（`3m+1`），与 `tabTM N`（`start = 2N`）同先例，但**非一致**
   （状态数随 n 长，不是真正有限状态机），不能当复杂度结论用；`expand` 那条路也是把 `k` 数进状态。
   要真有限状态就得把计数器放带上（`hw` 块），那才是可交付给 P vs NP 账本的东西。
