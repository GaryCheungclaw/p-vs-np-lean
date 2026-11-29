# L49 / 通用机第 6 段 · 第五符号 `mk5`：布局自带锚 + 偏移鲁棒解码

> 文件：`PvsNP/UniversalFinS8.lean`（**EXIT=0**，零 sorry / 零 admit / 零新 axiom；`import PvsNP.UniversalFinS7`，不改任何已存在 `.lean`）
> 前段：S7 证否了「4 符号、现有定宽绝对下标解码下全 `dir` 的机器级一步」，缺的是布局内第二处边界锚（`layOf_map_f3_no_mk4`）。

## §0 出口判词

| 任务条目 | 状态 | 名字 |
|---|---|---|
| 1. `Sym5` + `f3`/`f4` 到 `Sym5` 的嵌入 | ✅ | `Sym5` `mk5` `emb4`（`: Sym4 → Sym5`，`mk4 ↦ mk5`）`dec54` `emb4_injective` `dec54_emb4` `f5` `dec5` `dec5_f5` |
| 2. `layOf5`：每段两侧各 `mk5` 锚 | ✅ | `layOf5`（`[入口 5w][间隙] mk5 [目标 5w] mk5 [R] mk5 [L] mk5`）`ent5b` `seek5_layOf5` |
| 3. `decLay5`：**偏移鲁棒**解码 + 正确性 | ✅ **本段核心** | `decLay5`（先 `seek5` 找锚，再按锚 `upTo` 分段，**不用任何绝对下标**）/ `decLay5_layOf5` / `decLay5_cons`（左延伸不变） |
| 4. `simStepTM5 : TM (Fin K5)`（全 `dir`，逐字回正） | ⚠️ **机器级「变长移位」这一段成**；**整步复合机未建**（见 §3） | `shiftTM5` / `rshiftTM5` / `shiftLeft5_run` / `shiftRight5_run`（`mk5` 锚下，逐字） |
| 5. 解码 = `stepByEntry`（全 `dir`） | ✅ **布局级**全 `dir` | `layStep5` / `decLay5_layStep5` |
| 6. 步数 / `K5` / 空间代价 | ✅ 本文件 | §2 |

**一句话**：第五符号把「布局自带边界标记」这一步做到了——`decLay5` 完全偏移鲁棒（按锚分段、不用绝对下标），
S7 卡死的「布局内无锚」没了：`layOf5` 里 `R`/`L` 段两侧各一个 `mk5`，S6 的变长移位机沿 `emb4` 搬成
`shiftTM5`/`rshiftTM5`（`mk5` 作锚），`shiftLeft5_run`/`shiftRight5_run` 逐字成立。
**但**「`copySpan`（五趟）∘ 移位（`shiftTM5`/`rshiftTM5`）∘ 有界改写」这**一台**整步机**本文件没拼**
（缺口在 §3，非原理缺口但也非一行：整步对 `R` 减长 / `L` 增头、长度块同步、头位对齐都要各自的机器段与 run 证明）。

## §1 表示层：为什么第五符号 + 偏移鲁棒解码能过 S7 的墙

S7 的墙（`NOTES_L46_SIMSPEC.md` §5）：`decLay`（S5b）用**绝对下标**读
`d, d+5w, d+6w+|R|, …`；在布局里插 `mk4` 当第二锚会把所有下标整体平移 → 等于改 `decLay`（禁改）。

本段的解法分两层：

1. **加第五符号 `mk5`**（`Fin 5` 的 `⟨4⟩`），把 `Sym4` 沿 `emb4`（`0/1/2↦0/1/2`、`3↦4`）嵌入 `Sym5`——
   旧机器（`Sym4`）原样可嵌入（`dec54_emb4 : dec54 (emb4 i) = i`），`f5 = emb4 ∘ f3`、`dec5 = dec4 ∘ dec54`。
2. **解码改成锚相对**（`decLay5`）：`seek5` 找第一个 `mk5`，之后用 `upTo`（取到下一个 `mk5` 前）逐段剥出
   `[目标][R][L]`。段的位置全靠「上一个锚 + 相对偏移」，**段长变化不影响**（`R`/`L` 段无长度块，
   靠 `mk5` 定界）。这正是「锚在变长移位时会平移 → 按找锚 + 相对偏移解」的落地。

## §2 `K5` 与空间 / 步数账（诚实）

### §2.1 状态数

- 本文件真建的机器：`shiftTM5`、`rshiftTM5` 都 = `mapTM` 推进 S6 的 `shiftTM`/`rshiftTM`，
  `mapTM` **不改状态数** ⇒ **各 `8` 状态**（`shiftTM5_states : card (Fin 8) = 8`）。
- **整步机**（未建）若按 §3 的拼法，状态数 `K5`：
  - 省着拼（有界改写复用搬运机）：`K5(d) = (3d + 5) + 8 + O(1) = 3d + O(1)`；
  - 最坏拼（搬运 + 改写各一台）：`K5(d) = 2(3d + 5) + 8 + O(1) = 6d + O(1)`。
  - 因 `d = O(w)`、`w = 3k + 21` ⇒ `K5 = O(d) = O(w)`，仍多项式。**第五符号 / 变长移位只加常数 `+8`**（加相位控制）。

### §2.2 空间（格数口径）与锚点代价

- 第五符号是**格中的取值**（不是额外一格），`dec5 mk5 = none` 让被模拟机看不到它 ⇒ 每格仍是 `Fin 5`
  （比特口径 `log₂5 ≈ 2.32`，本仓库用格数，故常量因子 1）。
- **锚点对空间的代价**：`layOf5` 里 `T`、`R`、`L` 三段共享 4 个 `mk5` 边界（`mk5 T mk5 R mk5 L mk5`）
  ⇒ 布局**固定多 4 格**（不随 `T`/段长增长；共享边界比「每块两侧各 2 个」省：任务是 `+2/块`，
  共享后共 4 个）。布局总长 `5w + (d-5w) + (5w+1) + (|R|+1) + (|L|+1) = 10w + d + |R| + |L| + 3`
  ——与 S6 定宽版同阶 `O(w·S + d)`，锚只加常数。

### §2.3 步数

- 单次变长移位：`2|bs| + 4`（S6 `shiftLeft_run`，本文件原样搬到 `Sym5`）。`|bs| < w` ⇒ `≤ 2w+4`。
- 整步（若拼成）：`5·roundSteps w d + (2|bs|+4) + c = O(w·d)`；逐 `T` 步 `O(T·w·d)`，`d=O(w)` ⇒ `O(T·w²)`（多项式）。

## §3 还差什么：把三步拼成**一台**整步机（`UniversalSpaceSimFin` 的最后一段）

`decLay5_layStep5` 已是**全 `dir`** 的布局级一步（解码 = `stepByEntry`）；`shiftLeft5_run`/`shiftRight5_run`
是 `mk5` 锚下**机器级**的变长移位（逐字）。要接成**一台** `simStepTM5`（真 `run`、带子逐字 = 下一步 `layOf5` 像），还差：

1. **左延伸版移位** `shiftLeft5_gen`：`shiftLeft5_run` 起手左带恰为 `[mk5]`；放进整条布局时左带是
   `mk5 :: prefix.reverse`（`prefix` = 入口/间隙/目标/…）。机器左搬只停在**第一处** `mk5`，故 `prefix` 不受影响，
   但需把 S6 的 `back_run` 对任意 `l₀`（= `prefix.reverse`）重推一遍（`carry_run` 已对 `l₀` 一般，`back_run` 只用了 `l₀=[]`）——**机械改写，约 60–90 行**。
2. **长度块 / 段界同步**：`dir = right` 时 `R` 少一格、`L` 多一格。用 `shiftLeft` 把 `R` 左移一格会在尾补 `sym0`
   （块长不变），真「少一格」需同步把 `R` 的右 `mk5` 左挪一格（或改回定宽 + `|R|` 长度块）。同理 `L` 增头需
   在 `L` 段首写 `entry.sym`（bounded 写）+ 右锚右挪。这一步是「段界随长度平移」的机器实现。
3. **头位对齐**：`seqTM`（`UniversalFinS5.seqTM`）交接时带子不动、头留在原处；`copySpanTM` 跑完头在某处，
   要接 `shiftTM5` 需先把头走到 `R`/`L` 段块首（一个「走到位置」的机器段，变长 → 靠 unary 计数走）。

这三步都**不是新原理**（左延伸是 `back_run` 改写、段界同步是 bounded 写、头位对齐是走动），但**都是实打实的机器段 + run 证明**，
不是一行拼接。本文件按诚实分界**只交到「机器级变长移位 + 布局级全 `dir` 解码」**，不谎称整步机已成。

## §4 判据

- 零 sorry / 零 admit / 零新 axiom（公理 ⊆ `{propext, Classical.choice, Quot.sound}`）。
- 不改任何已存在 `.lean`；仅新增 `PvsNP/UniversalFinS8.lean` + 本 NOTES。
- gate：`lake env lean PvsNP/UniversalFinS8.lean` → **EXIT=0**。
