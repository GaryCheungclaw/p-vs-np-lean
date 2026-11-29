# L53 / 通用机第 7 段 · 第六符号 `mkA`/`mkB`：把 `R` 段左界与 `L` 段右界拆成两个不同符号

> 文件：`PvsNP/UniversalFinS10.lean`（**EXIT=0**，零 sorry / 零 admit / 零新 axiom；`import PvsNP.UniversalFinS9` + `PvsNP.Seq`，**不改任何已存在 `.lean`**）
> 前段：L51（`UniversalFinS9.lean`）交了 `copySpan5` + `shiftLeft5_gen`（任意左上下文），并诚实指出 §3.1 卡点：
> `layOf5 = mk5 [T] mk5 [R] mk5 [L] mk5` 里 **`R` 与 `L` 共享同一个 `mk5` 锚**，`dir=right` 的三件事耦合在这一个格上，不能拆段 `seq`。
> 本段：第六符号，把共享锚拆成 `mkA`（`R` 左界）/ `mkB`（`L` 右界）。

## §0 出口判词（先说实话）

| 任务条目 | 状态 | 名字 |
|---|---|---|
| 1. `Sym6` + `mkA`/`mkB` + `emb5 : Sym5 ↪ Sym6` | ✅ | `Sym6` / `mkA` / `mkB` / `emb5` / `dec65` / `dec65_emb5` / `emb5_injective` / `emb5_mk5` / `emb5_ne_mkA` / `emb5_ne_mkB` / `f6` / `dec6` / `dec6_f6` |
| 2. `layOf6`（`R` 左界与 `L` 右界**不同符号**） | ✅ | `layOf6 = [入口5w][间隙] mkA [T] mkA [R] mkB [L] mkB`；`ent6b`/`ent6b_no_mkA`/`ent6b_no_mkB`/`deOption6_ent6b` |
| 3. 偏移鲁棒解码 + 左延伸不变 + 三段独立剥离 | ✅ | `seekAt`/`upToAt`（锚作参数，一套引理服两个锚）、`decLay6`、`decLay6_cons`、`decLay6_append_prefix`、`seekAt_layOf6`、`upTo_target6`/`upTo_right6`/`upTo_left6`、**`decLay6_parts`**（三段解耦）、`decLay6_layOf6` |
| 4. 三段解耦的**真机** | ⚠️ **部分** | ✅ `copySpan6`+`copySpan6_run`（五趟搬运，真机逐字）；✅ `shiftTM6`+`shiftLeft6_gen`（`mkA` 锚、**任意左上下文**变长左移，真机）；❌ `navTo`/`rewriteT`/`shiftR6`/`shiftL6` **未建**（见 §3） |
| 5. `step6TM` + `step6TM_run` + `step6TM_decode` | ❌ **机器级未成**（**解码那一半 ✅**） | ✅ `layStep6`、`decLay6_layStep6`（**全 `dir`**）、`decLay6_layStep6_step`、`step6_decode_of_tape`（接口：落点逐字 = `layStep6` ⇒ 解码 = `stepByEntry`）；❌ `step6TM_run`（缺 δ 引擎，见 §3） |
| 6. 本 NOTES（`K6` + 新头符号携带） | ✅ | §2 / §3 |

**一句话**：第六符号把 L51 §3.1 的**表示层**卡点解掉了（`decLay6_parts`：`R` 由「第二个 `mkA` 之后、
第一个 `mkB` 之前」剥、`L` 由「第一个 `mkB` 之后、尾 `mkB` 之前」剥，**两段不同锚、互不看对方段界**），
整步机的**语义一半**（全 `dir` 的 `decLay6(layStep6) = stepByEntry`）也落了盘；
但整步机的**机器一半**（`step6TM_run`）**没成**——缺的不是符号，是一台 **δ 引擎**（§3），
**不是第七符号能补的**。

## §1 第六符号买到的东西（形式内容 = `decLay6_parts`）

L51 §3.1 的耦合：三件事（`R` 左移补 `sym0` / 锚左挪一格 / 让出的格写 `a` 使 `L' = a::L`）
钉在**同一个** `mk5` 上。拆成 `mkA`/`mkB` 后：

```
layOf6 = ent6b w e ++ gap ++ mkA :: ( T ++ mkA :: ( R ++ mkB :: ( L ++ [mkB] )))
                                   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
                        R 段：左界 mkA、右界 mkB；L 段：左界 mkB、右界尾 mkB
```

- **解码按锚分段**（`seekAt`/`upToAt`），三段各自被**一对**锚夹住：
  `R` = `upToAt mkB`（第二个 `mkA` 之后），`L` = `upToAt mkB`（第一个 `mkB` 之后）。
  `decLay6_parts` 的逐字内容：解码 = `(T 段, R 段, L 段)` 的**独立**函数——只改 `R` 段
  （保持段内无 `mkB`）不动 `left` 字段、只改 `right`；反之亦然。**这就是「三段能各自用 `seq`」的表示层前提。**
- `decLay6_cons` / `decLay6_append_prefix`：`mkA` 之前的任意前缀（不含 `mkA`）不改解码 ⇒
  搬运段/导航段把「左端」搞花也不坏事——偏移鲁棒，和 L49 的 `seek5`/`upTo` 同一手法。

## §2 `K6` 状态账（**目标账，不是定理**；段未全建）

| 段 | 谁 | 状态数 |
|---|---|---|
| 五趟搬运 | `copySpan6`（§5 已建，`copySpan6_states`） | `3d + 5` |
| 变长移位（`mkA` 锚） | `shiftTM6`（§6 已建，`shiftTM6_states`） | `8` |
| 非均匀锚移位（左 `mkA` 右 `mkB`，`R` 用） | 未建 | 估 `≈ 8 + 4`（两处终止判据不同符号） |
| δ 引擎（查表 + 一元重编码） | **未建** | `3k`（表）+ `2w + 8`（解码/编码计数器） |
| 导航（头位对齐） | **未建** | `O(d)`（按 `d` 计数） |

`K6(k,w,d) := (3d+5) + 8 + (3k + (2w+8)) + 2`（文件里是 `def K6`）。
`w = 3k + 21`、`k` 固定 ⇒ **`K6 = O(d)`**，仍多项式（与 L49 §4 的 `K5` 同阶）。
空间：`layOf6` 锚 4 格常数、段长随被模拟带子 `≤ w` ⇒ 同阶 `O(w·S + d)`。

## §3 缺的到底是什么（**诚实清单**：为什么 `step6TM_run` 没成、且为什么不是第七符号）

### §3.1 新头符号/新状态号**从哪来**（L51 §3.2 那个坑的正式答案）

按 `layStep6`（= S6/S8 `layStep` 的原式）逐字段看清楚一步的输入输出（`e` = 当前 `T` 段入口，
`⟨q, L, a, R⟩` = `decLay6` 解出的配置，`(q', s, dir) := U.δ q a`）：

| 字段 | 输入入口 `e` | 输出入口 `e'` | 等价于 |
|---|---|---|---|
| `dst` | `q`（= 当前状态） | `q' = δ.dst` | `stepByEntry_state`：`(stepByEntry).state = (entryOf U q a).dst` |
| `sym` | `a`（= 当前头符号） | 移位后落到头下的那一格：`dir=right` → `R` 首格/`␣`；`dir=left` → `L` 首格/`␣`；`dir=stay` → `s` | `(stepByEntry).head` |
| `dir` | 不看 | 不看（解码不读） | —— |

而 **`dir=right` 时 `L` 的新首格要写的是 `s = δ.sym`（被写符号）、`R` 的旧首格成为新头**；
`dir=left` 镜像（`R` 新首格 = `δ.sym`）；`dir` 本身决定选哪台移位机。

**所以三个 δ 输出都得由机器算出来**：`q'` 写成 `T` 的 `dst` 一元字段、`s` 写成 `L` 的新首格、
`dir` 决定选 `shiftR6` / `shiftL6`。这不是「值在移位段读到、携带到改写段」的问题——
`q'`/`s`/`dir` **根本不在带子上任何一格**（它们是 `U` 转移表的输出），
**`TM.seq` 的共享带子传不了，任何「携带」也补不了**（L51 §3.2 的判断在这里要**修正**：

> **修正 L51 §3.2**：新头符号（新 `T.sym`）确实可以从带子上**再读**（`R` 首格）——这一半不需要携带；
> 但**新状态号 `δ.dst`、被写符号 `δ.sym`、方向 `δ.dir` 不在带子上**，必须由机器**求值** `U.δ`。
> 若顺序要改成「先移位、后写 `T`」也**不解决问题**：δ 还是得算。

⇒ 缺的是**一台 δ 引擎**：读 `T.dst` 的一元字段（`≤ w` 格）+ `T.sym` 的一元字段 ⇒ 计数器得 `(q,a)`
⇒ 按 `U` 硬连线的表（`k·3` 支）取 `(q', s, dir)` ⇒ 写 `T.dst` 一元、写 `L` 首格、
`dir` 分派移位。**这正是** `FINAL_STATUS.md` §三.3 记的「`UniversalSpaceSimFin`（真 UTM、状态有限）仍无形式化」——
本段把它的**表示层**和**语义层**做完了，**求值层**（δ 引擎）没做。

### §3.2 为什么**不是**第七符号（证否「需再加符号」这个假设）

1. **解码不需要新符号**：`decLay6` 只用 `mkA`/`mkB` 两个锚就把 `T`/`R`/`L` 三段分开（`decLay6_parts`），
   且 `decLay6_cons`/`decLay6_append_prefix` 证明前缀无关 ⇒ 机器手术改左端不影响解码。
2. **值不需要新符号携带**：`e'.sym` 的值在带子上（`R` 首格），机器**再读一次**即可（不需要「寄存器」）；
   而 `q'`/`s`/`dir` 来自 `U.δ` 的**求值**，是「机器要有 δ 引擎」，不是「带子要第十个符号」。
3. **段界不需要新符号**：`R` 段左界（`mkA`）与 `L` 段右界（`mkB`）已不同；`R` 的**右**界与
   `L` 的**左**界同为 `mkB`，但那正是「共享边界」——移动 `mkB` 就是**同时**切 `R` 尾、开 `L` 头，
   即 `dir=right` 的第 (ii)+(iii) 步，本来就是**一步**。若要把它也拆开（让 `R` 右界独立于 `L` 左界），
   那才需要第七符号——但**不必**拆：它是一步局部动作（`[sym0][mkB] ↦ [mkB][a]`），
   由 δ 引擎那趟在该位置顺手写掉。

**结论**：六符号够。缺的是 δ 引擎（新机器 + run 引理，`BREAKPOINT.md` 同量级件估 600–900 行），
不是符号数。**本段没有写任何「`step6TM` 已建成」的假陈述**：
`step6_decode_of_tape` 把「缺的那半边」变成一条**显式接口**（落点逐字 = `layStep6` ⇒ 解码 = `stepByEntry`），
所以未来 δ 引擎一旦落盘，`step6TM_decode` 一行接上。

## §4 空间/时间口径（同 L49/L51，未变）

- 状态：`K6 = (3d+5) + 8 + (3k + 2w+8) + 2 = O(d)`（§2，**目标账**）。
- 空间：`layOf6` 常数锚 4 格，段长 `≤ w` ⇒ `O(w·S + d)`。
- 时间：搬运 `5·roundSteps w d`、移位 `2|bs|+4`、δ 引擎 `O(w)`、导航 `O(d)`。

## §4.1 数值验算（`#eval`，不进 `.lean`）

- `w=4, d=21, e=⟨0,0,1⟩, L=[some true], R=[none, some false]`：`layOf6` 长 **48**，
  `decLay6` = `some (0, [some true], none, [none, some false])`（= `⟨e.dst, L, decSym e.sym, R⟩` ✓）。
- 左侧拼 `[f6 none, f6 (some false)]` 后解码**不变**（`decLay6_cons` 实证）。
- 用三段拼出同一条带子，解码仍同值（`decLay6_parts` 实证）。
- `U1 := (δ ≡ dst 0, sym 2, right)`、`l=[0], r=[1,2]`：`decLay6 (layStep6 U1 …) = cfgSym e3 (stepByEntry U1 …)
  = some (0, [some true, none], some false, [some true])`——**`L` 增 `δ.sym`、`R` 减首**逐字兑现 §3.1 的表。

## §5 判据

- 零 sorry / 零 admit / 零新 axiom。`#print axioms` 实测：
  `decLay6_layOf6` / `decLay6_layStep6` / `decLay6_layStep6_step` / `copySpan6_run` /
  `shiftLeft6_gen` / `step6_decode_of_tape` ⊆ `{propext, Classical.choice, Quot.sound}`；
  `decLay6_cons` / `decLay6_append_prefix` / `decLay6_parts` ⊆ `{propext, Quot.sound}`。
- 不改任何已存在 `.lean`；仅新增 `PvsNP/UniversalFinS10.lean` + 本 NOTES。
- gate：`lake env lean PvsNP/UniversalFinS10.lean` → **EXIT=0**（9 条 warning：`dif_pos`/`if_neg` 弃用提示、
  两个未用变量提示，均可忽略；无 error）。
