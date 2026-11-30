# L252 · 第 `k` 轮定位：`8k` 右走**不需要计数器**，也不存在

**文件**：`PvsNP/InterpBSeek8k.lean`（新；未改任何已存在 `.lean`）
**commit**：`ec911c1`
**import**：`InterpBTranscribeFin4Multi`（只用 `scTM` / `regSeq`，不用 `MultiRun` 的记账件）

判据：零 `sorry` / 零 `admit`；逐条 `#print axioms`：`[propext]` / `[propext, Quot.sound]` /
`[…, Classical.choice]`，全部 ⊆ 白名单。单文件 `lake env lean` 已实测绿。

## 0. 结论（一句话）

**L248 的「发现 B」诊断错了一半。** 机器本来就不需要走 `8k`：`scTM` 左扫遇到**最近的**
`mark` 就停（`sc_step_go_mark`），从纸带最右端出发，扫过 `T` 与 `regSeq ws` 后停下的那个
`mark` **就是最新块右端的地标**（离下一未展开符号只差 1 格），而不是最左边那个 `▷`。
真正的缺口是 **`sc_run` 的闭式前提太强**：它要求 `pre` 全非地标，而第 `k ≥ 1` 轮的 `pre`
里全是地标。补法：把地标左侧的旧区做成**不透明尾段 `B`**，改造出一条泛化闭式（本卡已证）。
⇒ **零新机件、零计数器、零标记插入、零已证件回改。**

## 1. 候选方案与各自的「怎么死」

### 候选 A：状态里放计数器（状态 = 已展开数 `k`）
每轮 `k ↦ k+1`，走 `8k` 格。
**死因**：状态集合 `{0,…,L}` 依赖输入长度 `L` ⇒ 整机不是**常数状态**单带 TM。
（`goTM` 用 `ℕ` 状态是合法的，因为它的 `ℕ` 只在 `0..8` 上活，`8` 是常数；`k` 没有常数上界。）

### 候选 B：每 8 格插一个额外标记，靠「数标记」定位
**死因（双重）**：
1. **几何上没有空位**：`expSeq` 每块已经占满 8 格（块 4 + `⊥⊥⊥` + `mark`），
   标记要么占格 ⇒ 每块变 9 格，`expSeq` 偏移变成 `9k`，`go_run8`（定长 8）当场失效，
   整张步数总账与 `expSeq` 定义全要重写；要么覆盖块格 ⇒ 破坏块内容。
2. 即使腾出格，「数到第 `k` 个标记」仍需计数（回到候选 A）。

### 候选 C（**选定**）：从最右端左扫，锚定**最近的地标**
不新增任何机件。`scTM` 的 `go` 相位本来就是「`g ≠ mark` ⇒ 左走，`g = mark` ⇒ 停」
（`sc_step_go_left` / `sc_step_go_mark`）。从「尾部 `pad`」出发往左：
先过 `T`（`sep` 沉积），再过 `regSeq ws`（符号 + `sep`，全非地标），
撞到的第一个 `mark` 就是**最新块右端**那个。停在那儿以后 `lx` 两步右移 1 格 ⇒ 正是本轮要展开的符号 `s`。
**扫过的长度 = `|regSeq ws| + |T|`，与 `k` 无关。** 需要证明的只是这条闭式（见 §2）。

### 候选 D：别回头 —— 让上一轮把游标停在下一符号上
**死因**：`exStep_run` / `ins1_run` 的出口形状是「头在尾部空白、右带空」（L240 §2 障碍 2），
下一轮的 `fix`（`pad → sep`）正是靠这个形状闭合不变量。要让出口直接停在 `s`，
就得改 `exStep`/`ins1` 的出口 ⇒ **要回头改 L234–L240 已证的件**（`ex_step_run`、`land_step_run`、
`ins1_run` 三个出口全动），代价远大于本方案。且尾部 `pad` 仍是问题，`fix` 还得留。

**选 C。** 理由：不动机器、不动已证件、只补一条泛化闭式；顺带把 L240 里一个**隐藏前提错误**修好（见 §2.3）。

## 2. 选定方案的机件与已证引理

### 2.1 关键洞察：不是几何坏了，是闭式的前提假了
`sc_run` 的陈述是

```
（pre 全非地标、全非空白）  头格空白, 左 = pre ++ [▷]  ⇒  |pre|+3 步后头在 ▷
```

「左 = `pre ++ [mark]`」意味着 `mark` 是**最左**那个地标，`pre` 是它与头之间的全部格子。
第 `k` 轮时中间那段是 `expSeq ds`（`k` 个地标！）⇒ 前提 `∀ x ∈ pre, x ≠ mark` **假**。
所以 L240 §2 step 1 那句话在 `k ≥ 1` 时不成立 —— 但**机器没错**，它照样停在最近的地标上，
只是 `sc_run` 没有描述这个行为。

### 2.2 本卡证的（`PvsNP/InterpBSeek8k.lean`，5 条）

| 定理 | 内容 |
|---|---|
| `sc_go_run_gen` | 左扫 `pre` 后停在 `mark`，**其左的任意 `B` 原样留在左带**：`⟨go, pre ++ (mark::B), g, R⟩` → `⟨done, B, mark, pre.reverse ++ (g::R)⟩` |
| **`sc_run_gen`** | 同上 + 前置 `fix` 一步 → `⟨done, B, mark, pre.reverse ++ (sep::R)⟩`；**`pre` 只要求全非地标** |
| **`sc_run_lastmark`** | 纸带层：`B.reverse ++ [mark] ++ regSeq sep ws ++ T ++ [pad]` ⇒ `B.reverse ++ [mark] ++ regSeq sep ws ++ T ++ [sep]`，头在 `mark`；步数 `= |regSeq sep ws| + |T| + 3`（写成左带长度，见陈述） |
| `mem_regSeq8` | 局部成员账：`x ∈ regSeq sep ws ⇒ x ∈ ws ∨ x = sep` |
| `sum8_closed` / `sum8_closed_sub` | `Σ_{k<L} 8k + 4L = 4L²` ⇒ `Σ_{k<L} 8k = 4L² − 4L`（L248 那笔账的**闭式**） |

### 2.3 顺带修掉的一处隐藏问题：`hblank` 是**没用的前提**
`sc_run` 的 `hblank : ∀ x ∈ pre, x ≠ blank` 在它的证明里**一次都没被用到**。
而在正确的几何里它必然**假**：第 2 次回位（`exStep` 之后回扫）时，`pre` 里含新块的
`⊥⊥⊥`（`pad`）。`sc_run_gen` 直接把 `hblank` 删掉 ⇒ 是 `sc_run` 的严格泛化，
下游可用于两次回位（第一次 `pre = T.reverse ++ regSeq.reverse`，第二次再多 7 格 `块 + ⊥⊥⊥`）。

### 2.4 一个命名坑（下游要注意）
L240/L248 的 NOTES 把每块末尾的地标叫 `▷`，而 code 里它是 `mark`（`expSeq` 每块写
`[pad,pad,pad,mark]`）。L240 §3 的不变量约束 `▷ ∉ range ι` 必须读作 **`mark ∉ range ι`**
（块格 ≠ 地标），否则左扫会在块内提前停。

## 3. 第 `k` 轮的精确几何（`ds` = 已展开，`ws = s :: rest`）

**轮首纸带**（`m` = 最新地标，`J` = 旧区，`T` 全非空白且全非地标）：

```
J ++ [m] ++ expSeq(mark,pad,blk,ι) ds ++ regSeq sep ws ++ T ++ [pad]
                                                    ↑ 头（右带空）
```

`expSeq ds` 的**最右端**是最后一个 `mark`（= `m`）；从 `m` 往左数 `8|ds|` 格才到最左那个 `▷`。
**这就是「`8k`」所在的那一段 —— 本方案从右往左走，压根不进这一段。**

| 段 | 动作 | 出口纸带 / 头位 |
|---|---|---|
| 1 | `sc_run_lastmark`（`B := expSeq ds` 的镜像 ++ 旧区） | 头在 `m`，尾 `pad` 被写成 `sep` |
| 2 | `lx` 两步（`sc→ad→ck`，`lx_scan_to_chk` 的形状） | 头在 `s`，左 = `[m]` |
| 3 | `land_step_run` | `… [m] ++ 块(s) ++ [⊥,⊥,⊥] ++ regSeq rest ++ T ++ [sep]`，头在尾 `pad` |
| 4 | `sc_run_lastmark`（`pre` 多含 `块+⊥⊥⊥`，`hblank` 已删故可过） | 头在 `m`（仍在块**左**），左/右不变 |
| 5 | `go_run8` | 头 = 下一未展开符号（或 `rest=[]` 时 `T` 的头 `sep`） |
| 6 | `ins1_run (a := m)` | 新 `m'` 插到该符号前 ⇒ `… 块(s) ⊥⊥⊥ [m', 下一符号] …` |

**轮末纸带**（不变量恢复，`ds ↦ ds ++ [s]`、`T ↦ T ++ [sep]`、`J ↦ J ++ [m] ++ 块(s) ++ ⊥⊥⊥`）：

```
J' ++ [m'] ++ expSeq ds' ++ regSeq rest ++ T' ++ [pad]
```

⇒ 第 `k` 轮与第 1 轮**同一个形状**，归纳时不需要任何 `k` 参数化状态。

## 4. 总账核对

* **`Σ_{k=0..L-1} 8k = 4L² − 4L`** —— 确认（`sum8_closed_sub`，Lean 真定理）。
  这正是 L248 记的那笔「多出」量，**本方案是省掉它**，不是加上它。
* 逐轮步数（照 L240 §4 的段表，用 §3 的正确几何重算；`s = |ws|`、`k = |T|`）：
  `sc(4s+k) + lx(2) + land_step(4s+k) + sc(4s+k) + go(8) + ins1(4s+k) + 常数`
  ⇒ 形状 **`16s + 4k + 常数`**。
* 求和（`s = L−i`、`k = i`）：`16·L(L+1)/2 + 4·L(L−1)/2 + c·L = 10L² + (10+c)L` 量级；
  `≤ 16L² + 16L = transcribeCost L` ⟺ 大致 `L ≥ 3`（`nlinarith` 可验）。**闭合。**
  L248 说的「加 4L²−4L 后 ≈13.5L² 仍闭合」也对，但那一项**不存在**。

### ⚠️ 新发现 C：L248 的 `land_multi_cost16` 不能当总账用
`land_multi_cost16` 证的是 `Σ_{i<L}(8(L−i)+3i+16) ≤ transcribeCost L`。定理本身为真，
但每项 `8(L−i)+3i+16` **不支配**真实每轮成本 `16(L−i)+4i+c`（`16s ≫ 8s`）。
L248 NOTES 里「每轮 ≤ 16s+3k+c，取保守形式 8(L−i)+3i+16」那句是把 **16s 写成 8s**，
数学上不成立（`s ≥ 1` 时 `16s > 8s + 16 − c`）。
⇒ 写轮引理时需要一条**按真实形状**的新账引理（`16(L−i)+4i+c` 的 `Finset.sum` 上界），
`land_multi_cost16` 只能当「量级参考」，不能直接接。

## 5. 要不要回头改 L234–L240？

**不要改任何已证定理。** 具体：

| 件 | 结论 |
|---|---|
| `sc_run` | 仍然真（`sc_run_gen` 严格泛化它）。**但下游不许用它**（前提在第 `k≥1` 轮为假），一律用 `sc_run_gen` |
| `lx_scan_run` / `lx_reach_next` / `lx_scan_to_chk` | 只用，不改。第 2 步的入口正是 `⟨m :: 左, s, …⟩` |
| `go_run8` / `ins1_run` / `ret_run` | 只用，不改（`ret_run` 的接缝示范照样有效） |
| `exStep` / `land_step_run` | 只用，不改 |
| `regSeq` / `expSeq` 定义 | 不改。**不需要**改格式（候选 B 才需要，已否决） |
| L240 §2 step 1 的**说明文字** | 应改成「扫到**最近**的地标」；这是文档勘误，不动 code |
| L248「发现 B」 | 诊断修正为「`sc_run` 前提太强」；`4L²−4L` 从「必须加」改为「已省掉」 |

## 6. 下一步（写 `land_multi_round` 的清单）

1. `sc_run_lastmark` 的两个实例（第 1、2 次回位）—— 本卡已给通用形，实例化只需 `B` 的拼接。
2. 四台机接缝 `Cfg.castState`：`scTM → landStepTM → landStepTM → scTM → goTM → ins1TM`（5 处，各 ~10 行）。
3. 新账引理 `Σ_{i<L}(16(L−i)+4i+c) ≤ 16L²+16L`（`nlinarith`）+ 小 `L`（1,2）单独核对常数。
4. 归纳：`expSeq_append` + `Inv`（L240 §3 那份，`▷` 读作 `mark`）。
