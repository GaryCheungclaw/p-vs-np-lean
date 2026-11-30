# L134 · `blockSim`：任意 `M : TM Q Γ` 在定长 4 格块编码带上的通用模拟（内部安全段）

- 文件：`PvsNP/MulVarBlockSim.lean`（**新文件，未改任何已存在 `.lean`**），**475 行**
- gate：`lake env lean PvsNP/MulVarBlockSim.lean` → **EXIT=0**（只有 `if_neg` 弃用 *warning*，与 `MulVarBits.lean` 同款）
- olean 已建：`.lake/build/lib/lean/PvsNP/MulVarBlockSim.olean`
- 公理审计（`#print axioms`）：
  - `bz_run_7` → `[propext]`
  - **`blockSim_run` → `[propext]`**（无 `sorryAx`、无 `Classical.choice`）
  - 零 sorry / 零 admit

## 1. 交了什么（全部机检）

| # | 内容 | 名字 |
|---|---|---|
| 1 | 4 格块类型 `Blk4`、整带/左侧编码 `encList4`（正序）/ `encLeft4`（nearest-cell-first，块内倒序）+ `rfl` 展开引理 | `Blk4`, `encList4`, `encLeft4`, `encList4_cons`, `encLeft4_cons` |
| 2 | 相位 `Ph`（r0,r1,r2,rw,w2,w1,w0,m0..m3,halt）+ 状态 `BState Q Γ` | `Ph`, `BState`, `moveDir` |
| 3 | **块模拟机** `blockSim M e dec : TM (BState Q Γ) (Option Bool)` | `blockSim` |
| 4 | 单步原型（右/左/停，带显式写回） | `bsStepR`, `bsStepL`, `bsStepS` |
| 5 | **读 4 + 写 4 的 7 步主引理**（读 c0,c1,c2 右行，rw 读 c3→解码→`M.δ`→写 w3 左行，再 w2,w1,w0） | `bz_run_7` |
| 6 | **跨块 4 步**（left / right / stay 三向；stay 用「右2左2」凑满 4 步净 0） | `bz_moveL`, `bz_moveR`, `bz_moveS` |
| 7 | 安全谓词（保证 head 块与 `Dir` 目标块存在，不走出已写区） | `Safe` |
| 8 | **一个 `M` 步 = 11 个 `blockSim` 步** | `bz_step`, `bz_step_c` |
| 9 | **主定理**：`n` 个 `M` 步 = `11*n` 个 `blockSim` 步 | `blockSim_run` |

## 2. 主定理的精确陈述

```lean
theorem blockSim_run (hdec : ∀ g, dec (e g) = g) (n : ℕ) (c : Cfg Q Γ)
    (hstep : ∀ k, k < n → ¬ M.halted (M.run k c) ∧ Safe M (M.run k c)) :
    (blockSim M e dec).run (11 * n) (bz M e c) = bz M e (M.run n c)
```

- **`c = 11`，`c' = 0`**（即 `blockSim.run (11·n + 0) (bz c) = bz (M.run n c)`）。
- `bz M e c` 把 `M` 配置 `⟨q,l,a,r⟩` 铺成块机配置：
  `⟨⟨q,r0,blank,stay,none,none,none⟩, encLeft4 e l, (e a).c0, (e a).c1::(e a).c2::(e a).c3::encList4 e r⟩`
- 前提 `hstep`：仿真 `n` 步内 `M` 不停机，且每步**安全**（`Dir.left ⇒ l≠[]`、`Dir.right ⇒ r≠[]`），
  即 head 不会走出已写区 → 不会触发「右端补空白块」。

## 3. 一个 `M` 步 = 11 步的相位账（块边界不可见，靠状态相位数格）

```
r0  读 c0 右行       │ rw 读 c3，解码 a，算 M.δ，写 w3，左行
r1  读 c1 右行       │ w2 写 w2 左行
r2  读 c2 右行       │ w1 写 w1 左行
                     │ w0 写 w0 停（块首）
---- 7 步（bz_run_7，head 回到块首，块已改成 enc a'）----
m0..m3  沿 Dir 走一整块（4 步）：right→4右；left→4左；stay→右2左2（净 0）
```
`m3` 同时把状态清成 `⟨q', r0, blank, stay, none,none,none⟩`，所以输出状态 = `st0 (M.run k c)` 规范形 → 可逐段复合。
总计 **11 = 7 + 4**。

## 4. 只做到「内部」——为什么，以及还差什么

本文件**故意**只证「内部安全」版。绕不过的真实障碍（写进下游契约）：

1. **右端补空白块**：`M` 向 right 走出最后一个块时，块带上 `move right` 只用 `none` 补 1 格，
   而一个空白块应是 4 格；物理上得再走/写 3 格才凑满整块。若要求
   **`enc M.blank = ⟨none,none,none,none⟩`**（空白块 = 4 个 `none`），则「右端多出的 3 个 `none`」
   与「隐式空白」在义上相等——但**语法**上 `right = []` vs `right = [none,none,none]` 不相等。
   因此需引入「右端可带任意多 `none`」的**模拟关系**（`∃ fr, head::right = encList a ++ encList r ++ fr`, `fr` 全 `none`），
   或对 `right` 做**去尾 `none` 规范化**（`normR`）。这段是 L134 未做、留给下游的 **S2' 段**（估 80–150 行）。
2. 左端补空白块**没有**这个问题：`move left` 天然把当前 head 符号推到右侧，4 步后右列表正好是
   `[none,none,none] ++ enc a' ++ …`，与 `encLeft` 形态一致（`bz_moveL` 里已机检）。
3. `k=4` 的二进制 some/some 编码（如 `enc10`）**不满足** `enc M.blank = none⁴`（它把 `hz` 编成 `some false ×4`），
   所以 `blockSim` 用 `enc10` 实例化时仍只能走「内部安全」版；要全通用须换「空白↦none⁴ / 非空白↦some-only」的编码器。

**结论（诚实）**：整个「一个 `M` 步 = 11 个二值步、读→δ→写→跨块」的硬骨头**全部机检通过、零 sorry**；
唯一缺口是右端补空白块的**语法规范化**（不在本段范围，需新的模拟关系 + `enc blank = none⁴`）。

## 5. 能否泛化到任意 `k`？

能，常数清楚：设编码块长 `k`。
- 读：`k-1` 个右行读（r0..r_{k-2}）+ 1 个 `rw`（读最后一格、解码、`M.δ`、写、左行）= `k` 步；
- 写：`rw` 已写最后一格，再 `k-1` 个左行写（w_{k-2}..w0）= `k-1` 步；
- 跨块：沿 `Dir` 走 `k` 步（stay 用交替右/左凑满 `k` 步净 0）。
- 总计 **每个 `M` 步 = `k + (k-1) + k = 3k-1` 步**；`k=4 ⇒ 11`（本文件）。
- 状态需存 `k-1` 个已读格（`c0..c_{k-2}`）+ 当前 `cell`；相位 `2k+3` 个左右。`k` 固定时全有限，`O(1)` 倍放慢。
- 本文件的做法（`rfl` 展开 + `bsStepR/L/S` + `run` 折叠 + `run_add` 归纳）逐字可搬到任意 `k`，只是相位表和 `have` 步数变多。

## 6. 复现

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/MulVarBlockSim.lean    # EXIT=0
lake env lean -o .lake/build/lib/lean/PvsNP/MulVarBlockSim.olean PvsNP/MulVarBlockSim.lean  # olean 已建
```
