# L51 / 通用机第 7 段 · 整步复合机 `copySpan5 ▸ 移位 ▸ 有界改写`（诚实分界版）

> 文件：`PvsNP/UniversalFinS9.lean`（**EXIT=0**，零 sorry / 零 admit / 零新 axiom；`import PvsNP.UniversalFinS8` + `PvsNP.Seq`，不改任何已存在 `.lean`）
> 前段：L49（`UniversalFinS8.lean`，EXIT=0）交了 `Sym5`/`mk5` 锚、偏移鲁棒解码 `decLay5`、`mk5` 锚下变长移位 `shiftLeft5_run`/`shiftRight5_run`、布局级全 `dir` 解码 `decLay5_layStep5`。
> 本段任务：把 `copySpan`∘移位∘有界改写拼成**一台** `step5TM` 并证 `step5TM_run` / `step5TM_decode`。

## §0 出口判词（先说实话）

| 任务条目 | 状态 | 名字 |
|---|---|---|
| 1. `copySpan5 := mapTM emb4 dec54 (copySpan4)` + 它的 `run` | ✅ | `copySpan5` / `copySpan5_states` / `copySpan5_run` / `cfgSym_f5_eq` |
| 3. 段界引理之一：**任意左上下文**的左移推广 | ✅ | `back_run_gen` / `shiftLeft_gen` / `shiftLeft5_gen`（`back_run` 只对 `l₀=[]` 证过，此处对任意 `p0` 重推） |
| 2. 三段串接 `step5TM = copySpan5.seq (shiftTM5/rshiftTM5).seq rewrite5` | ❌ **未拼** | —— |
| 4. `step5TM_run`（整步带子逐字 = `layOf5` 像） | ❌ **未成** | —— |
| 5. `step5TM_decode`（`decLay5` = `stepByEntry`，全 `dir`） | ❌ **未成**（布局级已有 `decLay5_layStep5`，但缺机器落盘） | —— |
| 6. `step5TM_states` / `step5TM_space` | ❌ 机器未建，无从谈 | —— |

**一句话**：本文件把整步机的**两块真支撑**证了（搬运段 `copySpan5` 在 `Sym5` 上落盘 + 移位段对任意左上下文的推广），
但**没有**把 `copySpan5 ▸ 移位 ▸ 有界改写` 拼成一台机器，`step5TM_run` / `step5TM_decode` **没成**。
下面 §3 写清卡在哪、为什么不是一行拼接——**不写假陈述**。

## §1 `copySpan5`（搬运段，已在 `Sym5` 上成）

- `copySpan4 d = mapTM f3 dec4 (copySpanTM d)`（S6）。
- `copySpan5 d := mapTM emb4 dec54 (copySpan4 d)`：再沿 `emb4 : Sym4 ↪ Sym5`（`mk4 ↦ mk5`）推进。
  等价于 `mapTM f5 dec5 (copySpanTM d)`（`f5 = emb4∘f3`，`dec5 = dec4∘dec54`）。
- `copySpan5_run`：S6 `copySpan4_run` 沿 `emb4` **逐字搬过来**——五趟 `p·roundSteps w d` 后，
  目标区逐字 = 入口块的 `f5` 像。这是整步机**第一段**，已交付。

## §2 移位段：任意左上下文版（`back_run_gen` / `shiftLeft5_gen`）

L49 的 `shiftLeft5_run` 只覆盖「块左侧恰为空（`l₀ = []`）」的起手格局。
把移位接进整条 `layOf5` 布局时，块左侧是 `mk5 :: prefix.reverse`（`p0 = prefix.reverse ≠ []`）。
本段：

- `back_run_gen`：`back_run` 对**任意 `p0`** 重推（`carry_run` 本就对 `l₀` 一般，只有 `back_run` 的
  `s1/s2` 与收尾把 `l₀=[]` 写死了）。结论
  `tapeOf (run (|bs|+3) ⟨0, bs.reverse ++ (b::(mk4::p0)), mk4, rest⟩) = p0.reverse ++ mk4 :: ((bs++[sym0]) ++ (mk4::rest))`。
- `shiftLeft_gen` = `scan_run` 前接 `back_run_gen`（左上下文 `mk4 :: p0`），`2|bs|+4` 步。
- `shiftLeft5_gen`：`shiftLeft_gen` 沿 `emb4` 抬到 `Sym5`（`mk5` 锚），结论是 `emb4` 像的逐字陈述。

**这是拼整步机的第二块真支撑**，但仍只是「移位一段」，不是整步机。

## §3 为什么整步机不是一行拼接（诚实清单）

`decLay5` 只读锚后结构 `mk5 [T] mk5 [R] mk5 [L] mk5`（`T`=目标=入口，`R`/`L`=被模拟左右带）。
整步要把它换成 `mk5 [T'] mk5 [R'] mk5 [L'] mk5`，其中 `T'`=下一入口、`R'`/`L'`=`stepByEntry` 的新左右带。
三处硬骨头：

1. **段界随长度平移**（`dir=right`：`R` 减首、`L` 增头 `a`）。这不是「跑一遍 `shiftLeft5`」：
   `layOf5` 里 `R` 与 `L` **共享同一个 `mk5` 锚** `B`。`dir=right` 的正确变换要求**同一段机器**同时做到
   (i) `R` 内容左移一格（尾补 `sym0`）、(ii) 把共享锚 `B` 左挪一格以切掉那个补的 `sym0`、
   (iii) `B` 让出的那一格变成 `L` 的新首格，且必须写成 `a`（`entry.sym`）使 `L' = a :: L`。
   三步耦合在**同一个共享锚**上：`shiftLeft5_gen` 的 run 引理把 `B` 钉死，跑完后再接一个「挪锚」段
   就没有现成 run 引理，且「挪锚」会**同时改 `R` 与 `L` 两条段界**——不能拆成两次独立的段操作再用 `seq` 拼。
   （`dir=left` 是镜像：`L` 减首、`R` 增头，用 `rshift` 侧同理。）**这一条是可实现但非一行**：它是一台
   新的「挪共享锚 + 写新首格」机器段 + 其 run 证明，`shiftLeft5_gen` 只覆盖了其中 (i)。
2. **新头符号改写**（`T'` 的 `sym` 字段）。`stepByEntry` 的新头 = 移动后头所落格上的**带符号**
   （来自 `R`/`L` 首格，或空边时 `␣`），要写进 `T` 的 `sym` 一元字段（绝对位置 `w..2w`，宽 `w`）。
   这是「有界一元写」。难点：该值是在**移位段读到的带符号**，`TM.seq` 只靠共享带子传状态，
   读到的值必须在移位段被携带到改写段——两段之间要约定「临时记在哪一列」，这不是把两台现成机 `seq` 就能接的。
3. **头位对齐**。`copySpan5` 跑完头落在目标区的 `none` 头处，要进 `shiftTM5` 必须先把头走到 `R` 段的块首。
   `seq` 交接时带子不动、头留原处 ⇒ 需要一个「走到位置」的导航段（变长，靠 unary 计数走）。

**结论**：整步机**确实可实现**（不是不可能），但上面每条都是一段**真机器 + run 证明**，
还有段间的数据携带（§3.2）与头位对齐（§3.3）的胶水。L49 的 NOTES 也是这个判断，本文件没有推翻它，
只是把「移位段」这一块从「只对 `l₀=[]`」补成了「任意 `l₀`」（`shiftLeft5_gen`）。

## §4 若建成，`K5` 与空间账（沿用 L49，未变）

- 三段串接（`TM.seq` 状态取和）：`K5(d) = (3d + 5) + 8 + |rewrite段|`。
  `copySpan5` 有 `3d+5` 态，`shiftTM5` 有 `8` 态，改写/挪锚段设为 `R` 态 ⇒ **`K5 = 3d + 13 + R`**。
- `d = O(w)`、`w = 3k + 21` ⇒ `K5 = O(d) = O(w)`，仍多项式。第五符号/变长移位只加常数 `+8`。
- 空间：`layOf5` 锚 4 格常数（共享边界），段长随被模拟带子（≤ `w`）⇒ 同阶 `O(w·S + d)`。

## §5 判据

- 零 sorry / 零 admit / 零新 axiom（`copySpan5_run` / `shiftLeft5_gen` / `back_run_gen` 公理 ⊆ `{propext, Classical.choice, Quot.sound}`）。
- 不改任何已存在 `.lean`；仅新增 `PvsNP/UniversalFinS9.lean` + 本 NOTES。
- gate：`lake env lean PvsNP/UniversalFinS9.lean` → **EXIT=0**（仅 mathlib 本地改动 warning）。
