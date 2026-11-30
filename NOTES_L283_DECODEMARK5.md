# L283 · 5 符号解码机 `CollapseDecodeMark5.lean`

配套：`PvsNP/CollapseDecodeMark5.lean`（1312 行、71 条 `theorem`、**零 sorry**）
上游：`PvsNP/CollapseDecodeMark.lean`（L271，4 符号版）、`PvsNP/CollapseDecodeMark2.lean`（L277，4 符号 run 定理）、`NOTES_L277_DECODEMARK2.md`

---

## 0. 为什么要有 5 符号版

4 符号字母表 `{d0=0, d1=1, dBlank=2, dMark=3}` 里**终止符 `dBlank` 和数据位 `false` 撞车**：
`z` 段里的 `false` 和 `S` 段尾的终止符是同一个符号。后果是复原/扫描相读到 `dBlank` 时
无法区分「这是数据 `false`」还是「这是终止符」，于是 L277 必须写一条卡点定理
（`zero_never_data`：若左前缀含 `0`，复原相会提前转向）来**排除**这种输入，
把结论限制在「z 段不含 `false`」的窄子集上。

5 符号版用**两套符号**把这件事拆开：

| 符号 | 值 | 用途 |
|---|---|---|
| `dB` | 0 | 空白（唯一终止符/已吃标记） |
| `dS` | 1 | 段分隔符（z 段 / 计数段边界） |
| `dC` | 2 | 计数器单元（待填） |
| `dT` | 3 | 数据位 `true` |
| `dF` | 4 | 数据位 `false` |

于是「扫相可以放心穿过 z 段的 `false`」——`dF ≠ dB` 让它不会被误当终止符。
`zero_never_data` 那条卡点在 5 符号下**消失**（不再需要假设 z 段无 `false`）。

代价（必须重写的部分）：

1. **所有单步引理**（`step_*`）全部重写：状态数从 6 涨到 10、字母从 4 涨到 5。
2. **`dT` / `dF` 两条分支不能合并**：`dF` 走的是**拒绝路径** `qCf1`——`qCf1 ≠ qCt1`
   在 Lean 里不可证（`⊢ qCf1 = qCt1` 直接失败），所以「吃 `b`」这一步必须按
   `b = dT` / `b = dF` 拆成两条独立链，不能像 4 符号版那样一次做完。
3. **写回相分两个终点**：`qCt2 → qL`（`dT`）与 `qCf2 → qL`（`dF`），末轮/整轮的
   「压实写入」引理都要各留一份（`step_ct2_blank_cons` / `step_cf2_blank_cons`）。

---

## 1. 机器定义（本文件 §1–§2）

- 字母表：`dB=0, dS=1, dC=2, dT=3, dF=4`（`Fin 5`）
- 状态：`qScan=0, qGo1=1, qGo2=2, qCt1=3, qCf1=4, qCt2=5, qCf2=6, qL=7, qAcc=8, qRej=9`（`Fin 10`）
- `sweepMark5 : TM (Fin 10) (Fin 5)`，`deltaM5` 是显式转移表
- `in5 : Bool → Fin 5`（`true ↦ dT`, `false ↦ dF`）
- **边界（重要）**：`decodeMarkTM5_run` 的起点是**格式化输入带**
  `⟨qScan, [], dC, replicate (m-1) dC ++ (dS :: (map in5 Z ++ (dS :: tl)))⟩`，
  它**不能由 `TM.init` 产生**——`TM.init` 只写 `dT`/`dF`，造不出计数块 `dC` 与终止符 `dS`。
  4 符号版的 `TM.init` 定理见 L271/L277 的 `decodeMarkTM_run2`。
  这是 5 符号方案的结构性代价：符号集变大后，输入带必须由外部「格式化」。

## 2. 单步引理（§2，19 条）

`step_scan_blank/T/F/C`、`step_go1_C`、`step_go1_S`、`step_go2_T/F/blank`、
`step_ct1_blank_cons`、`step_ct1_S`、`step_cf1_blank_cons`、`step_cf1_S`、
`step_ct2_C`、`step_ct2_blank_cons`、`step_cf2_C`、`step_cf2_blank_cons`、
`step_L_T/F/blank`、`step_ct2_blank_nil`、`step_cf2_blank_nil`、`step_L_blank_gen`。

## 3. 相位级行走（§3，通用引理 + 两支实例）

关键设计：**通用引理把「读到的符号」参数化**（`bb : Fin 5`），`dT`/`dF` 两支只差
实例化时传哪条单步引理。

| 相位 | 引理 | 步数 |
|---|---|---|
| A 扫前缀 + 吃 `dC` | `run_scan_cons` / `run_scan_dB` | `\|P\|+1` |
| B 跳剩余 `dC` 并跨 `dS` | `run_go1_cons` | `\|T\|+2` |
| C 跳 `dB^Zp` 并吃 `b` | `run_go2_gen` / `run_go2_cons_T/F` | `\|Z\|+2` |
| D 左行跨 `Zp ++ dS` | `run_ct1_gen` / `run_ct1_cons_T/F` | `\|Z\|+2` |
| E 左行跨 `T''` 并压实写入 | `run_ct2_gen` / `run_ct2_cons_T/F` / `run_ct2_nil_T/F` | `\|T\|+2` |
| F 穿前缀回哨兵 | `run_L_gen` / `step_L_blank_gen` | `\|P\|+2` |

## 4. 整轮（§4）

- `round5_step_T` / `round5_step_F`（中间轮）：
  `4|P| + 2(|T|+1) + 8` 步，其中 `|P| = |Zp|`、`T = t :: Tr` 非空。
- `round5_last_T` / `round5_last_F`（末轮，`T = []`，计数段只剩一个 `dC`）：
  `4|P| + 8` 步——**它把最后一个 `dC` 也吃掉**（输出里计数段消失），
  这正是「接受扫只看得到数据位 + `dS`」的前提。
- `round5_first`（首轮，`k = 0`，无压实前缀、无已吃 z 位）：
  `2|Tr| + 9` 步；`dT`/`dF` 两支由 `cases bz` 在一条引理里合并。

## 5. 整机（§5–§6）

- `accept5_gen`：数据前缀 `P`（全是 `dT`/`dF`）→ `qAcc`，`|P|+2` 步。
- **`decode5_gen`**（核心归纳，按剩余计数量 `m` 归纳，**不做 `take`/`drop` 切片**）：

  ```
  run (3m² + 4m|P| + 6m + |P| + 2)
    ⟨qScan, [], dB, P ++ (replicate m dC ++ (dS :: (Zp ++ (map in5 Z ++ (dS :: tl)))))⟩
    = ⟨qAcc, (P ++ map in5 (Z.take m)).reverse ++ [dB], dS,
        replicate (|P|+m) dB ++ (map in5 (Z.drop m) ++ (dS :: tl))⟩
  ```
  假设：`|P| = |Zp|`、`P ≠ []`、`Zp` 全 `dB`、`P` 全 `dT`/`dF`、`m ≤ |Z|`。
  归纳一步：整轮代价 `4|P| + 2m' + 6`（`m = m'+1`；`m' = 0` 时同式退化为末轮 `4|P|+8`），
  闭式 `3m² + 4m|P| + 6m + |P| + 2` 由 `ring` 收尾。
- **`decodeMarkTM5_run`**（整机）：

  ```
  run (3m² + 6m + 1) (initCfg5 m Z tl)
    = ⟨qAcc, (map in5 (Z.take m)).reverse ++ [dB], dS,
        replicate m dB ++ (map in5 (Z.drop m) ++ (dS :: tl))⟩      -- m ≥ 2, m ≤ |Z|
  ```
  分解：首轮 `2(m-2)+9` + `decode5_gen` 于 `(m-1, |P|=1)` + 收尾接受。
- **`decodeMarkTM5_run_budget`**（整词步界，`C = 8`、`d = 2`）：

  ```
  m + 2 ≤ L  ⇒  ∃ s ≤ 8L², run s (initCfg5 m Z tl) = ⟨qAcc, ...⟩
  ```
  其中 `3m²+6m+1 ≤ 3(m+2)² ≤ 8(m+2)² ≤ 8L²`。

## 6. 配对预算（§5，对应 L277 `pairing_budget` / `pairing_budget_two`）

- `pairing_budget5 (n m L) (n ≤ L) (m+2 ≤ L) : n·(4m+8) ≤ 4L²`
- `pairing_budget5_two` ：两段相加 `≤ 8L²`
- `decode_budget5 (m L) (2 ≤ m) (m+2 ≤ L) : (2m+5) + (m-2)(4m+8) + (m+2) ≤ 8L²`
- `upto5_succ`：`(k²+2mk+5k-1) + (2k+2m+6) = (k+1)²+2m(k+1)+5(k+1)-1`
- `total5`：`(m-1)²+2m(m-1)+5(m-1)-1 + (m+2) = 3m²+2m-3`（`round5_last` 版分解）

机器侧每轮的 `4|P|+2|T|+8` 由 `round5_step_T/F` 给出，预算部分**与机器解耦**。

## 7. 与 4 符号版对照：哪些引理必须重写

| 4 符号版（L271/L277） | 5 符号版（L283） | 是否可复用 |
|---|---|---|
| `d0/d1/dBlank/dMark` | `dB/dS/dC/dT/dF` | ❌ 全换 |
| `sweepMarkTM`、`deltaM` | `sweepMark5`、`deltaM5` | ❌ 重写 |
| `step_scan_one` / `step_scan_zero_marks` | `step_scan_T/F/blank/C` | ❌ 重写（分支变多） |
| `step_back1_*` / `step_unmark_mark` / `step_back2_blank` | `run_ct1_gen` / `run_ct2_gen` / `run_go2_gen` 系列 | ❌ 重写 |
| `sweep_round_aux`（4 符号整轮） | `round5_step_*` / `round5_last_*` / `round5_first` | ❌ 重写 |
| `map_dIn_seg` | — | 不需要（`dS`/`dC` 分离后无需映射） |
| `unmark_zero_turn` / `zero_never_data` | **删除** | ✅ 卡点消失（`dF ≠ dB`） |
| `pairing_budget` / `pairing_budget_two` | `pairing_budget5` / `_two` | ✅ 算术同形，照抄 |
| `decodeMarkTM_run2`（`TM.init`） | `decodeMarkTM5_run`（格式化带） | ⚠️ 形态不同（见 §1 边界） |

## 8. 公理审计

```
decodeMarkTM5_run        : [propext, Classical.choice, Quot.sound]
decodeMarkTM5_run_budget : [propext, Classical.choice, Quot.sound]
decode5_gen              : [propext, Classical.choice, Quot.sound]
pairing_budget5          : [propext]
decode_budget5           : [propext, Classical.choice, Quot.sound]
```

零 `sorry` / `admit` / `native_decide`；`#print axioms` 全部落在允许集内。

## 9. 未闭合 / 后续

1. `decodeMarkTM5_run` 只覆盖 `m ≥ 2`：`m = 0`（无计数单元）与 `m = 1` 是两个退化小例，
   目前未单独成条（`decode5_gen` 的 `m = 0` 基线可覆盖 `m = 1` 之后的所有情形）。
2. 起点不能由 `TM.init` 产生（§1）。若需要「真 `TM.init` → 接受」的整机定理，
   要么在 L284 的嵌入模拟里补一条「格式化带初始化」引理，要么改用 4 符号版结论。
3. 「压缩」方向（把格式化的长带压回 `≤ 8|w|²` 的等价形式）尚未形式化。

## 10. 空间界（批 9，线性 `O(|w|)`）

- `step_space_ge`：任意一步后带子格数不减（`Clock.lean` 的 `step_space_le` 的对偶；本文件
  不 import `Clock`，故本地重证）。`Cfg.space = left.length + 1 + right.length`。
- `space_run_ge`：`c.space ≤ (M.run n c).space`（沿运行单调不减）。
- **`decodeMarkTM5_space`**（整机空间界）：

  ```
  i ≤ 3m²+6m+1  ⇒  (run i (initCfg5 m Z tl)).space ≤ |Z| + m + |tl| + 3
  ```

  证法（不需要逐步相位分析）：格数单调不减 ⇒ 第 `i` 步格数 `≤` **接受态**格数
  （`run T c = run (T-i) (run i c)`，同一台机继续跑）；接受态格数由 `decodeMarkTM5_run`
  右端逐字算得 = `(|Z|+m+|tl|+3)`。即：**空间界与步数无关**，`O(|w|)`。
- 注：这只是**上界**（格数从不下降，所以峰值 = 终点值）；未证明「峰值恰等于
  `|Z|+m+|tl|+3`」的紧性，也未证明「每轮只新开 1 格」的更细账。
