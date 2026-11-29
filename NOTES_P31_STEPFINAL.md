# P33 C8 交接卡：整步口径最终封口 —— 「容忍深端 `hz^m` 垫片」

- 仓库：`projects/frontier/p-vs-np-lean`，起点 `5827a87`
- 新文件：`PvsNP/UniformStepFinal.lean`（417 行，零 sorry / 零 admit）
- 验证：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/UniformStepFinal.lean`
  → 零 error / 零 warning（只有 mathlib 本地改动的无关提示）
- 公理体检（`#print axioms`，8+ 条已打印）：全部落在 `propext / Quot.sound / Classical.choice`
  （`stepFetch_final_run` 因走 `stepHTM_run` 链带 `Classical.choice`，允许集内）

## 1. 交付

| 名字 | 内容 |
|---|---|
| `TrH` / `tapH` | ΓH 带子三元组（去状态，跨状态类型可比） |
| `PadEq m t t'` | **方向版深端垫片**：`t'.left = t.left ++ hz^m`，读头/右带逐字同 |
| `padEq_refl` / `padEq_trans` / `padEq_length` / `padEq_unique` | 单位 / 合成（`m+k`）/ 长度账 / **格数由长度差唯一确定** |
| `PadEqRel` + `padEqRel_refl/symm/trans` | **两向等价**（`∃ p q, t.left++hz^p = t'.left++hz^q`）——真等价关系 |
| `padEq_to_rel` | 方向版 ⇒ 两向版 |
| **`PadEq_run`** | `PadEq m` 在整段 `run` 下保持（闸门：未垫那条左带全程不空；底层 `DropSegOut3.run_pad`），状态也一致 |
| `exitL_eq` / `exitL_pad` / `exitL_pad_length` | `exitL (n+m) = exitL n ++ hz^m`（深端垫片在出口带上的落地） |
| **`stepFetch_final_run`** | 主定理：新机 `stepFetchTM` 出口 vs 旧机 `StepHSafe.stepHTM_run` 出口 = `PadEq m` |
| `stepHTM_accept_eq/reject_eq/halted_exit`、`stepFetch_halted_exit` | 两侧出口态都是停机态（状态对齐） |
| `out3_landing_decomp` / `out3_landing_cells` | 共享 `hz` 的格数账（见 §3） |
| `landing_eq_srcSeg` / `drop_out3_to_srcSeg` | **删格机出口 = `srcSeg q q' K` ++ 深端 `hz^(p₀+|delBlk|)`**（逐字） |
| `stepFetch_final_pad_tight` | 垫片格数精确 = `|delBlk dcode g'| = dcode + g' + 2`，且 `replicate` 拆分逐字 |
| `PadEq_reindex` | 按算出的格数换名（`m ↦ dcode+g'+2`） |
| decide 小例 | `demo_padEq` / `demo_padEq_not_three` / `demo_padEq_run`（真跑 `demoM` 3 步）/ `demo_exitL_pad` |

### `stepFetch_final_run` 的口径（全是显式前提，不声称无条件）

* 新机：`fetch3HTM.run N₁ c₁ = ⟨fetchHalt, entryL (n+m) q q', hs, …⟩`（落到 `n+m` 格深端空白）；
* 旧机：`BL.length = n + q' + 1`（`exitL_align` 的记账）、尾巴
  `hw :: regionRight W g' q' right rest = (readTrace …).reverse ++ hd :: rest`；
* 结论：`PadEq m (旧出口带) (新出口带)`，即 **新 = 旧 + 深端 `hz^m`**，读头同（`hs`）、右带逐字同；
* 步数：两侧各用已证闭式（`N₁ + 1 + (stepsPS + 1 + stepsSSt)` / `stepHSteps … + 4`），
  **不换算**（口径不同，如实）。

## 2. 缺口 1（逐字版）：确认不存在，本文件不假装

`DropSegOut3.cellCount_run_mono` + `drop_exact_impossible`：单带机 `left.length + right.length`
单调不减 ⇒ 「`out3` 出口逐字跑成 `srcSeg` 入口」（差 `dcode+g'+2` 格）**物理不可能**。
本文件把结论改成「只差深端 `hz^m`」，`m` 显式给、由长度差唯一确定（`padEq_unique`）。

## 3. 缺口 2（共享 `hz` 差一格）：结论 = **读数口径问题，不是真缺一格**

三条事实（都是定理，不是解释）：

1. `out3_split`：`out3 q' g' dcode T = hz :: (delBlk ++ (ho^q' ++ T))` —— 共享的 `hz` 是**左带首格**（离读头最近那格）。
2. `drop_out3_landing` 的入口左带 = `delBlk ++ (ho^q' ++ T ++ hctr :: hz^p₀)` —— **不含**那个首格 `hz`；
   出口左带 = `hz :: (ho^q' ++ T ++ hctr :: hz^(p₀+|delBlk|))` —— **重新长出一个** `hz`。
3. `out3_landing_cells`：出口左带长度 **逐字等于** `out3 q' g' dcode (计数区)` 的长度。

⇒ 总格数守恒：那格 `hz` 既没被吞掉、也没被复制，只在「算进左带首格」与「留给读头/右带侧」之间换了一次记账
（等价于**读头位置差一格**）。所以是**接口/定义口径**问题，不是物理缺格。
要把它接成一条 λ 项，还差一台「`out3` 出口 → 删格机入口」的逐字运输（含读头位置口径）——仓库里仍然没有。

## 4. 缺口 3（深端 `hz^m` 垫片要下游容忍）：本文件给了口径 + 一个新桥

* 口径：`PadEq m`（方向）+ `PadEqRel`（等价）+ `PadEq_run`（run 下保持）；
* 新桥 `drop_out3_to_srcSeg`：删格机出口左带 **逐字** = `srcSeg q q' K ++ hz^(p₀+|delBlk|)`
  （`srcSeg` 的计数器末位就是 `hctr`，深端空白全落在 `hctr` 之后，正是 `segOut3` 扫不到的区）；
* 于是「删格出口 → `segOut3` 入口」的差从「形不匹配」降成「只差深端垫片」。

## 5. 垫片格数（最紧口径）

`stepFetch_final_pad_tight`：`|delBlk dcode g'| = dcode + g' + 2`（C6 `delBlk_length`），
且出口深端空白 `hz^(p₀+|delBlk|) = hz^p₀ ++ hz^(dcode+g'+2)`。
配合 `padEq_unique`（长度差唯一决定 `m`），这是**能收紧到的最紧值**：不能写「常数格」，
也不该写「`O(m)` 上界」——`m` 精确等于 `dcode+g'+2`。

## 6. 还没做的（如实，别当成已证）

1. **`out3` 出口 → 删格机入口**的逐字运输（§3 那个共享 `hz` / 读头位置）——缺。
2. **`segOut3` 在「带深端 pad 的入口」上的运行**（`srcSeg ++ hz^p`）：形已逐字对齐
   （`drop_out3_to_srcSeg`），只差一条「`segOut3` 左带全程不空」的不变式 + `run_pad` 一行——
   本文件没写该不变式（不愿写成假声称）。
3. `stepRTM` 在 `entryL ++ hz^p` 上的运行：同上（同样差左带不空不变式）。
4. **总步数闭式没拼**：fetch 段 / `drop` 的 `iterSteps`（有闭式 `iterSteps_closed`）/
   `segOut3` 的 `2K+2q+2q'+10` / `stepRTM` 闭式，各自都有，但没合成一条整链总账。
5. 两侧步数不换算（`stepFetch_final_run` 如实保留两个闭式）。

## 7. 下游怎么用

* 把「相等」换成「`PadEq m`」即可：读头/右带照旧逐字比，左带只允许深端多 `m` 格空白；
* 需要「同一条带子」的等价陈述时用 `PadEqRel`（自反/对称/传递已证）；
* 需要钉死 `m` 时用 `padEq_unique`（长度差）或 `PadEq_reindex`（换成 `dcode+g'+2`）；
* 深端垫片在后续 `run` 里自动向后传（`PadEq_run`），不需要每步重证。
