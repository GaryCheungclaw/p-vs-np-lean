# L248 · `land_multi_run` 记账层（交付 + 两个结构性发现）

**文件**：`PvsNP/InterpBTranscribeFin4MultiRun.lean`（新；未改任何已存在 `.lean`）
**commit**：`3c951f0`（带长 + 总账）、`62b3b8e`（回位尾段串接）
**import**：`InterpBTranscribeFin4Multi`

判据：零 `sorry` / 零 `admit`；逐条 `#print axioms` 已跑，公理 ⊆
`[propext, Classical.choice, Quot.sound]`。

## 1. 已证（本文件，6 条）

| 定理 | 内容 | 公理 |
|---|---|---|
| `regSeq_length` | `\|regSeq sep ws\| = 4·\|ws\|` | propext, Quot.sound |
| `expSeq_length` | `\|expSeq mark pad blk ι ds\| = 8·\|ds\|` | propext, Quot.sound |
| `mem_regSeq` | `x ∈ regSeq sep ws ⇒ x ∈ ws ∨ x = sep` | propext |
| `regSeq_all_ne` | `ws` 与 `sep` 都 `≠ pad` ⇒ `regSeq` 每格 `≠ pad`（`hR` 前提） | propext |
| `append_sep_all_ne` | `rest ++ [sep]` 全非空白 | propext |
| **`ret_run`** | `go_run8` → `ins1_run` 串接后的纸带闭式 | propext, Quot.sound |
| **`land_multi_cost16`** | `Σ_{i<L}(8(L−i)+3i+16) ≤ transcribeCost L` | propext, choice, Quot.sound |

`ret_run` 的结论（`allCells` 形式）：

```
J.reverse ++ [▷] ++ [b1,b2,b3,b4] ++ [c1,c2,c3] ++ [▷, s] ++ rest ++ [sep] ++ [pad]
```

即：盲走 8 格到本轮符号 `s`、`ins1` 把 `▷` 插到 `s` 前 ⇒ 不变量尾部 `(ds ++ [s], T ++ [sep])`
的形状**对了**。这是 §2 第 5、6 段，**已是真定理**。

`land_multi_cost16`：每项 `8(L−i)+3i+16 ≤ 11L+16`（`i<L`）⇒ 和 `≤ L(11L+16) = 11L²+16L
≤ 16L²+16L = transcribeCost L`（`nlinarith`）。这条接 `transcribeCost` 直接可用。

## 2. 发现 A（技术）：`TM.run_add` 不能跨机

L240 NOTES §6 说轮引理是「纯 `run_add` + 三个已证 `run` 闭式」——**不成立**。

* `scTM : TM (ScSt Γ) Γ`、`goTM : TM ℕ Γ`、`ins1TM : TM (In1St Γ) Γ`、
  `landStepTM : TM (LxSt Γ) Γ` 是**四台不同的机**（状态类型不同）；
* `TM.run_add` 只在**同一台机**上拼接；跨机必须把配置换状态类型。

本文件加了 `Cfg.castState`（改状态、不动带子）当桥，`ret_run` 就是用它把
`goTM` 的出口接进 `ins1TM` 的入口（`rw [go_run8]; simp only [Cfg.castState]; rw [ins1_run]`）。
后续每段接缝都要这样一句，**这是纯记账，但要逐段写**（每段 ~10 行）。

## 3. 发现 B（几何，**需 L249 处理**）：§2 的 6 段回位几何在第 1 轮之后不成立

L240 §2 写「`sc_run` 到 `▷` 后，`lx` 两步 ⇒ 头在 `s`（本轮符号）」。

实际代入 `lx_scan_to_chk`：`sc_run` 出口是 `⟨done, [], ▷, pre.reverse ++ (sep::[])⟩`，
`lx` 两步（`sc`→`ad`→`ck`）只**右移一格**，头落在 `pre.reverse` 的头 = `▷` 右边第一格。
而纸带是 `J ++ [▷] ++ expSeq ds ++ regSeq ws ++ T`，`▷` 右边第一格是 **`expSeq ds` 的第一格
（块格）**，不是本轮符号 `s`。**只有第 1 轮（`ds = []`）才碰巧对。**

⇒ 第 `k` 轮（已展开 `k` 个）在回到 `▷` 之后，需要**再向右走 `8k` 格**才能到下一个未展开符号。
L240 的 6 段清单漏了这一段。（`lx_reach_next` 每次只走 1 格，不够。）

**代价影响**：多出的 `Σ_{k=0..L−1} 8k = 4L² − 4L`。
原估 `≈ 9.5L²`，加后 `≈ 13.5L² + 14.5L ≤ 16L² + 16L` **仍然闭合**，但总账必须把这项算进去。

**实现难点**：`8k` 的走法需要「走 8 格 × k 次」。若用计数器，状态数随 `L` 增长 ⇒
破坏有限状态（整机状态数必须是常数）。可行的有限状态解法：把 `expSeq` 的每块 8 格做成
**可识别地标**（块头写一个 `mark`，块尾 `▷`），让回扫后的右走变成「走 8 格」的循环 + 计数
marks 累加——但这就不是「无新想法」了，L249 需要先把这一步的机件定型（例如：
`goTM` 改成「走 8 格」的定长循环，用 `expSeq` 里已有的 `▷` 做循环终止判定，
即走到第一个 `▷` 后…），并重新验算每轮步数。

## 4. 结论 / 交接

* 记账层（步数总账 + 带长 + 回位尾段）**已交付且 gate 绿**，可直接被折叠归纳调用。
* `land_multi_run` 本体**仍未写**，且不是「纯记账」：需要
  (a) 四台机之间逐段 `castState` 接缝（发现 A，纯机械，~60 行）；
  (b) 解决 `8k` 右走（发现 B，**要设计**，L249 卡）。
* 建议 L249 先只做 (a)：把「第 1 轮 = ds 空」这一档的完整轮引理证出来（几何成立、无 `8k`），
  拿到 `Inv` 保持的实测形状；再单独攻 `8k`。
* ⚠️ 不要按 L240 §2 的六段清单直接写 `land_multi_run`，会在第 2 轮假证（`ck` 相遇到块格，
  `land_step_run` 的 `hc : c ≠ pad` 虽然成立，但展开的是块格，语义错）。
