# G5e（g5e_261127）：headTM4 = 真实编码口径

## 问题确认（先查后动）
- `CodeBits.unary n = 1^n 0`（`map inpB` 后 = `o^n z`），`n = 0` 时是 `[false]`/`[hz]`。
- `headTM3` 的 `scanGen` 前提是「读头在 `o` 上」⇒ 空段读不了；
  且 `decHead2`/`decHead3` 对 `S/k/m` 与七段都做了 `- 1`，只对 `o^(v+1) z` 口径成立。
- 结论成立：`headTM3` 确实不能直接吃真实查询串。

## 交付（新文件 PvsNP/HeadTM4.lean，零 sorry）
1. `scanGen0`（空段一步走）+ `scanGenAll`（任意 `j : ℕ` 含 0）。
   实现上 `scanGenAll` 的 `j = 0` 支就是 `stepGen_stop`，`j+1` 支复用 `scanGen` + `rep_cons_append`。
2. `decHead4` / `decHead4_spec`：口径 = 段里 `o` 的个数（去掉 `- 1`）。
3. `read3_raw` / `read5_raw` / `read12_raw` + `headTM4_spec_real` / `headTM4_spec_real_nil`
   + `headTM4_decode_real` / `headTM4_decode_real_nil`。
   机器不用改：`headTM3` 每段「非 `o`」分支都写回原符号并右移，空段自动跳过；
   拷贝循环 `loop_main N` 本来就对 `N = 0` 成立（`final_all 0`），所以 `z = []` 也直接过。

## 两处要说清的接口细节
1. **`hrest : ∀ b ∈ rest, b ≠ hm`**：主定理多这条假设。拷贝循环（`loop_main`）要求右带不含
   标记符 `hm`（它靠「撞到第一个非 `hm`」定位）。`inpB` 只产生 `ho`/`hz`，真实表段
   `encNats (tableFlat s)` 同样不含 `hm`，所以这是免费假设，不是新增义务。
2. **`rest = []` 时读头那格是空白**：`tapeBits_nil` 的惯例让这一格照样出现在解码结果里，
   所以空尾版 `headTM4_decode_real_nil` 解出来的 `rest` 是 `[hz]`，不是 `[]`。

## 工具/预算
- 大嵌套项（12 段输入带、停机左带、解码器输入）用 /tmp/gen4.py 生成，未进仓库。
- 公理：全部只用 `propext` / `Quot.sound`（`Classical.choice` 都没用到）。
- 剩余两条 `linter.unusedSimpArgs` 警告（无害），留给下轮顺手清。
