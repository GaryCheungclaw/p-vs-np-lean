# L141 · 空白块规范化：`blockSim` 全通用（不需要改编码）

**结论先说**：路 A、路 B **都不用走**。存在更省的第三条路，而且已机检通过。

- 交付：`PvsNP/MulVarBlankNorm.lean`（254 行，`lake env lean` **EXIT=0**，零 sorry / 零 admit，
  `#print axioms` 只有 `propext` / `Quot.sound`）
- `blockSim_run_full`：**成了**，且**不需要**任何 `Safe` / 「内部安全」前提
- `enc10`：**一个字都不用改**

---

## 1. 为什么 L134 §4 的两条路都多余

L134 的缺口描述是：`M` 向 right 走出最后一个块时，块带上 `move right` 只补 1 格 `none`，
而空白块应是 4 格；于是要么 (A) `enc blank = none⁴`，要么 (B) 证一个「右端可带任意多 `none`」的模拟关系。

这两条都建立在同一个隐含前提上：**补白要由 `blockSim` 自己在块带上一格格「长」出来**。
但物理上根本不必：`M` 的带子两端的未写区**本来就是空白符号 `M.blank`**。
把补白放在**被模拟机 `M` 自己的配置**里（而不是块带上），等价性就是白送的，
块带上的每一格都仍然是某个 `e g` 的块内格，`blockSim` 一步都不用改。

## 2. 路 C（本文件）：`padCfg` + `pad_step` + 归纳

```lean
def padCfg (M : TM Q Γ) (c : Cfg Q Γ) (i j : ℕ) : Cfg Q Γ :=
  ⟨c.state, c.left ++ List.replicate i M.blank, c.head,
   c.right ++ List.replicate j M.blank⟩
```

**关键技术点（踩过坑）**：`c.left` 是「最近格在前」，所以左侧补白必须接在 `left` 的**尾**。
接在头部会在 `move right`（把旧 head 压到 `left` 的近端）时破坏补白形态，`pad_step` 就假了。

三条主结果：

| 定理 | 陈述 | 作用 |
|---|---|---|
| `pad_step` | `M.step (padCfg c i j) = padCfg (M.step c) i' j'`，且 `i' ≤ i`、`j' ≤ j`、`i ≤ i'+1`、`j ≤ j'+1` | 补白每步最多吃 1 格，形态保持 |
| `safe_padCfg` | `1 ≤ i → 1 ≤ j → Safe M (padCfg c i j)` | `Safe` 由补白白送（`left`/`right` 非空） |
| `bz_step_pad` | 补白各 ≥1 时 `run 11 (bz (padCfg c i j)) = bz (padCfg (M.step c) i' j')` | 直接调 L134 的 `bz_step_c` |
| **`blockSim_run_full`** | 起点两侧各补 `n` 格空白 ⟹ `run (11n) (bz (padCfg c n n)) = bz (padCfg (M.run n c) i' j')`，`i' ≤ n`、`j' ≤ n` | 全通用模拟，无 `Safe` 前提 |

归纳不变式：`∃ i j, i ≤ n ∧ j ≤ n ∧ i + k ≥ n ∧ j + k ≥ n ∧ run (11k) ... = bz (padCfg (M.run k c) i j)`
（`k < n` 时 `i ≥ n-k ≥ 1`，所以 `Safe` 永远成立）。

## 3. 对 `enc10` 的影响：零

`enc10` 把 `hz`（= `M.blank` = `Fin` 值 0）编成 `some false ×4`，确实**不是** `none⁴`——
但本路线从没要求它是。§6 给了实例化：

```lean
def encBlk (g : ΓH) : Blk4 := match enc10 g with | [c0,c1,c2,c3] => ⟨c0,c1,c2,c3⟩ | _ => blankBlk
def decBlk (b : Blk4) : ΓH := (dec10 [b.c0,b.c1,b.c2,b.c3]).getD hz
theorem decBlk_encBlk (g : ΓH) : decBlk (encBlk g) = g        -- by decide
theorem encBlk_injective : Function.Injective encBlk
theorem encBlk_hz : encBlk hz = ⟨some false, some false, some false, some false⟩
theorem mulU_blockSim_full ...                                 -- 主定理在 mulU 上的实例
```

解码忠实性的关键就一条：`dec (e M.blank) = M.blank`——这正是 `hdec` 取 `g := M.blank`，
不需要任何「空白块 = 4 个 none」的假设。块带尾巴上那些 `some false` 的解码结果就是 `hz`，
与物理带子那里本来是空白完全一致。

## 4. 对 S3/S4 的影响（下游契约）

1. **起点要带补白**：`blockSim_run_full` 的起点是 `bz (padCfg c n n)`，即块带上要有
   `n` 格 `M.blank` 的块在两侧（块机带上各多 `4n` 格）。这在物理上不额外要求——
   带子两端本来就是空白；但要把它写进启动配置的显式列表（`replicate n M.blank`）。
2. **终点也带补白**：结论是 `bz (padCfg (M.run n c) i' j')`，`i', j' ≤ n`。
   若下游要「零补白」形态，不要再走「去尾 normR」，直接**把 `i', j'` 当参数继续传**即可：
   它们只会单调减小，且在解码层（`decBlk`）上是透明的。
3. **不再需要** `enc M.blank = none⁴`，也**不再需要** `∃fr, …` 的模拟关系或 `normR`。
   L134 §4 的 S2' 段（估 80–150 行）**可以取消**。
4. 步数账不变：仍是 **1 个 `M` 步 = 11 个块机步**。

## 5. 复现

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/MulVarBlankNorm.lean; echo EXIT=$?
# EXIT=0，无 error，无 sorry；仅 if_pos/if_neg 的 deprecation warning（与 L134 同风格）
```
