# L278 · `land_multi_run` 折叠（`fold_spec` + 总账）

**文件**：`PvsNP/InterpBTranscribeFin4Fold.lean`（新；未改任何已存在 `.lean`）
**import**：`PvsNP.InterpBTranscribeFin4Induct`（L263，`5280b96`/`c4518fc`）

判据：零 `sorry`/`admit`；`lake env lean PvsNP/InterpBTranscribeFin4Fold.lean` → **EXIT=0**（零警告）；`#print axioms` 实测：
- `land_round_step` → `[propext, Quot.sound]`
- `fold_spec` → `[propext, Quot.sound]`
- `land_multi_sum_closed` → `[propext, Classical.choice, Quot.sound]`
- `land_multi_run` → `[propext, Classical.choice, Quot.sound]`

（都 ⊆ `{propext, Classical.choice, Quot.sound}`。）

---

## 0. 本轮交付

| 定理/定义 | 内容 |
|---|---|
| `roundStep c blk ι mark pad sep B s g rest T` | **`roundNest` 的参数化版**：最内层 `sc_run_lastmark_cfg` 的入口（原本是字面 `seedCfg`）换成任意 `Cfg c`。其余 6 段与各段步数一字不改 ⇒ `c = seedCfg …` 时**定义上等于** `roundNest`。`B` 形参保留（与 `foldRun` 调用形状统一）但已被内联进 `c`，故用 `_B` 静默。 |
| `land_round_step` | 入口对齐：`hc : c = seedCfg …` ⟹ `roundStep c … = seedCfg (g::rest) (T++[sep,sep]) (Bstep s B)`。证法：`subst hc` 后 `simpa only [roundStep, roundNest, seedCfg] using land_round_run …`（`seedCfg` 展开即字面量，故 `roundStep` 与 `roundNest` 定义相等）。 |
| `Bacc blk ι mark pad sep k ws B` | `B` 的累积（与 `foldRun` 同递归），出口 `B`。 |
| `foldRun blk ι mark pad sep k ws T B c` | **折叠执行**：`k` 轮逐轮把 `roundStep` 叠上去（**入口 `c` 作最后一个参数**）。 |
| **`fold_spec`** | `k` 上归纳：`foldRun k ws T B c = seedCfg (ws.drop k) (T ++ replicate (2k) sep) (Bacc k ws B)`，前提 `c = seedCfg …`、`k+2 ≤ ws.length` 及各 `≠mark/≠pad` 前提。 |
| `land_multi_sum_closed` | 精确闭式 `Σ_{i<L}(16(L−i)+8i+17) = 12L²+21L`（`L` 上归纳；每轮多一个 `+16`，末项 `8L+33`）。 |
| **`land_multi_run`** | `L ≥ 2` ⟹ `Σ_{i<L}(16(L−i)+8i+17) = 12L²+21L ≤ transcribeCost L = 16L²+16L`（`⟺ 5L ≤ 4L²`，`nlinarith`）。 |

## 1. 折叠为什么能直接 `rw` 衔接

`land_round_run` 的出口刻意写成 `seedCfg 同形状`（L263 §1），于是：

- `roundStep` 只是把入口参数化；`land_round_step` 一条 `simpa` 就把「上一轮出口」证成「下一轮入口」。
- `foldRun` 每步 `(ws, T, B) := (g::rest, T++[sep,sep], Bstep s B)`，与 `seedCfg` 的 `drop/replicate/Bacc` 递推一致，`fold_spec` 归纳闭合。

`fold_spec` 的 `k=0` 基例：`drop 0 = id`、`replicate 0 = []`、`Bacc 0 = id`，`simp` 即闭。
`k+1` 步：`rw [foldRun]` 展开一格 → `land_round_step` 得 `hc'` → `ih` → 归一化
（`Bacc` 递推、`List.drop_succ_cons`、`T` 累积的 `[sep,sep] ++ replicate (2k) = replicate (2(k+1))`）。

## 2. 总账（真实每轮步数，L263 §3）

每轮 `= 16|ws| + 4|T| + 17`，第 `i` 轮 `|ws| = L−i`、`|T| = 2i`：

```
Σ_{i<L} [16(L−i) + 8i + 17] = 12L² + 21L
transcribeCost L = 16L² + 16L
12L²+21L ≤ 16L²+16L ⟺ 5L ≤ 4L² ⟺ L ≥ 2
```

⚠️ `L = 0`：空折叠平凡（`transcribeCost 0 = 0`）。`L = 1`：`16+0+17 = 33 > transcribeCost 1 = 32`，**确实不闭合**；
且 `L = 1`（`ws = [s]`）本就是退化情形（段 2/3 的 `s::sep::sep::sep::…` 前提不成立，属 `land_round_last`，junk 尾，交给 L251 `compact8TM`压）。
故 `land_multi_run` 把 **`2 ≤ L` 写进前提**（任务允许）。

## 3. 坑（复现记录）

1. **L263 那份 `InterpBTranscribeFin4Induct.olean` 当时没落盘** —— 先 `lake env lean -o .lake/build/lib/lean/PvsNP/InterpBTranscribeFin4Induct.olean PvsNP/InterpBTranscribeFin4Induct.lean` 编出来再 import。
2. **`rw [show A = B from by ring]` 又踩了一次**（NOTES §5 坑 2 的变体）：把 `by ring` 塞进 `rw [ … ]` 列表里，`ring` 在类型 metavariable 未定时失败，连带方括号没闭合，把下一个 `/-!` 段注释吞掉，报 “unexpected token `/-!`”。
   **改法**：把算术等式单独 `have harith : … := by ring`（类型已定），再 `rw [harith]`。
3. **`nsmul_eq_mul` 会引入 `↑L` 强制转换**（`Finset.sum_const` 的后手），使 `ring` 把 `↑L` 与 `L` 当两个原子 → 收不了。
   **改法**：常数和改用 `Finset.sum_const_nat (m := 16) (fun _ _ => rfl)` 直接得 `L * 16`（纯 ℕ，无 cast）。
4. 大嵌套陈述仍须包 `def`（`roundNest` / `roundStep`），且本文件沿用 `maxHeartbeats 4000000`。

## 4. 下一步（未做，本卡范围外）

- `land_round_last`（`ws = [s]`）：junk 尾，出口 = `… ++ [mark, sep, …]`，交给 L251 `compact8TM` 压。
- 把 `fold_spec` + `land_multi_run` 接进上层的 `TranscribeSpec`/整体步数界（需要「程序成本」的量词，目前落到纯算术账）。
