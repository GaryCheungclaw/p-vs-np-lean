# G5h（g5h_261127）：表项定位机 `skipTM`（跳到第 n 项，带子一格不改）

## 交付（新文件 `PvsNP/SkipTM.lean`，零 sorry，公理只 propext / Quot.sound）

1. **形态**：`segs tbl`（= `TabTM.segs`，每项一段 `o^v z`）、`skipSteps tbl = tbl.sum + tbl.length`、
   `segs_cons` / `segs_append` / `segs_take_drop`。
2. **机器** `skipTM N`：状态 `2c` = 还要跳 `c` 段，`0` 停机（`accept = reject = 0`，`blank = hz`）。
   读 `o` 写回 `o` 右移（留在 `2c`）；读段尾（非 `o`）原样写回、右移、`2(c-1)`。**不改任何格子**。
   `skipTM_δ_o` / `skipTM_δ_z` 两条转移引理。
3. **主循环** `run_gen n`：对前缀 `pre` 归纳，从 `cfH (2*|pre|) L (segs pre ++ rest)` 出发
   `skipSteps pre` 步后到 `cfH 0 ((segs pre).reverse ++ L) rest`。单段用 `HeadTM4.scanGenAll`
   （`μ = ho`、`σ = hz`、`j = v` 含空段），步数拼 `skipSteps_cons`，拼装 `segs_rev_cons`。
4. **主规格** `skipTM_spec (tbl n hn rest)`（`hn : n ≤ |tbl|`）：`skipSteps (tbl.take n)` 步后
   读头停在第 `n` 项（`tbl.drop n` 第一段）首格；左带 = 原样保留的前 `n` 段（倒序）。零步不改带。
5. **边界** `skipTM_spec_all`：`n = |tbl|` 时读头正好在 `rest` 首格（`rest = []` 在空白格）。
6. **带子不变** `skipTM_tape`（`rest = a :: r`）/ `skipTM_tape_nil`（全跳完、`rest = []`）：
   整条带子 = 输入带子（读头只换位置）；辅助 `tapeBits_cfH_append`。
7. 其他：`skipSteps_take`（闭式 `= (tbl.take n).sum + n`）、`skipTM_final_state`（停在 `0`）、
   `skipTM_zero`（`n = 0` 跑 0 步）。

## 第 2 块（`skipDynTM`：计数器块在左带）——未做，明确卡点

设计已想清（左带 `hx^k ++ hw^{q-k} ++ hz :: L0`，四态：左走找 `hw` / 擦成 `hx` / 右走回项首 /
跳项，`hw` 耗尽时右走回项首后停机），步数 `Σ(v+1) + q² + 4q + 3`。**未实现**：需要
「左走越过 `hx^k` 并回到原位」的双向行走引理（现有库只有 `HeadTM3` 右向 `skipM` 一类），
本轮工具调用预算（15 轮）在把第 1 块做到全绿后耗尽。下一步接手点：
先写 `walkLeftGen` / `walkRightGen`（`replicate k hx` 两侧走），再拼四态机器。

## 工具/预算
- 6 轮写 + 4 轮修编译（`lake env lean` 单跑，只看前几条 error）：三个坑各一处 ——
  ① `segs_cons` 后要 `List.append_assoc` + `List.cons_append` 归一才能喂 `scanGenAll`；
  ② `← segs_take_drop` 有元变量，必须显式 `(tbl n)`，且 `segs` 是本文件的包装 def 要先 `rw [map_inpB_encNats]` 再 `exact (segs_take_drop tbl n).symm`；
  ③ `tapeBits` 只在右带**语法上**是 `a :: r` 时才化简，`x ++ a :: r` 要先证 `tapeBits_cfH_append`。
- 既有文件只追加：`PvsNP.lean` 加 `import PvsNP.SkipTM`、`Audit.lean` 加 11 条 `#print axioms`。
