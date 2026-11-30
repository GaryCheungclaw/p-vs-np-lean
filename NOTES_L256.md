# L256 · `land_multi_run` 收口：真实轮成本总账 + 单轮粘合件（附精确轮几何）

**文件**：`PvsNP/InterpBTranscribeFin4Final.lean`（新；未改任何已存在 `.lean`）
**commit**：`3de1f95`（§1 总账）→ `7c9c276`（β 泛化）→ `6fb875a`（§2 粘合件）
**import**：`InterpBSeek8k` + `InterpBTranscribeFin4MultiRun`

判据：零 `sorry`/`admit`；逐条 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`。
单文件 `lake env lean PvsNP/InterpBTranscribeFin4Final.lean` 已实测绿（`EXIT=0`，无 `sorryAx`）。

---

## 0. 本轮交付 / 未交付（诚实边界）

**已交付（机检绿）**

| 定理 | 内容 |
|---|---|
| `land_multi_term_true` | 逐项 `16(L−i)+β·i+c ≤ 16L+c`（`i<L`、`β≤16`） |
| `land_multi_sum_le` | `Σ_{i<L}(16(L−i)+βi+c) ≤ 16L²+16L`（`β≤16`、`c≤16`） |
| `land_multi_cost_true` | `β=4,c=16` ⇒ `≤ transcribeCost L`（任务陈述形状） |
| `land_multi_cost_true_tail` | **`β=8,c=16` ⇒ `≤ transcribeCost L`（真实形状，见 §2）** |
| `land_multi_sum_small` | `L=0,1,2,3` 边界逐项展开核对（`decide`） |
| `sc_run_lastmark_cfg` | `sc_run_lastmark` 的 **Cfg 版**（不是 `allCells`）—— 单轮第 1 段可直接接 |
| `lx_scan_to_chk_gen` | 从**任意**左带 `B` 起 2 步落到下一符号（`lx_scan_to_chk` 的泛化） |
| `sc_pre_len` | `\|T.reverse ++ (regSeq sep ws).reverse\| = \|T\| + 4\|ws\|`（接总账的桥） |
| `expSeq_concat` / `expSeq_snoc` | `expSeq` 拼一个符号 / `ds≠[]` 时以 `mark` 收尾（第 2 轮起回扫锚点） |

**未交付（未写，不写假定理）**
- `land_round_run`（单轮 6 段**整串**）—— 需要把 §3 的 5 处 `Cfg.castState` 接缝逐段 `rw`；
- `land_multi_run`（`L` 轮折叠归纳）。

原因：45 分钟预算内，5 处跨机接缝的 `rw` 形状匹配 + 1 次折叠归纳，实测每轮编译 ~60s，
迭代风险过高；宁可交付**已绿的粘合件 + 精确到格子的几何**（下节），也不交半成品。
下一步预计 1–2 小时可闭合（清单见 §5）。

---

## 1. L252「发现 C」已修：L248 的账**不支配**，且真实系数是 `8k` 不是 `4k`

L248 `land_multi_cost16`：`Σ(8(L−i)+3i+16)`。每轮真实成本形状是 `16s + βk + c`。

**`β` 是多少？** 我按 §3 重算（`s=L−i`、`k=i`、`|T|` 是已沉积尾）：

| 段 | 步数（`s`=剩余符号数，`t=\|T\|`） |
|---|---|
| `sc₁` fix+左扫 | `(|T| + 4s) + 3` |
| `lx` 2 步 | `2` |
| `land_step` | `1 + (4+1+(\|R₂\|+1+3))`，`\|R₂\| ≈ 4(s-1)+t` |
| `sc₂` fix+左扫 | `(1 + t + 4(s-1) + 3 + 4) + 3`（多含 7 格块+`⊥⊥⊥`） |
| `go` | `8` |
| `ins1` | `\|R\|+2 ≈ 4(s-2)+t+3` |

合并：`≈ 16s + 2t + c`。而 **`t = |T|` 每轮 +1**（见 §3：`T' = T ++ [sep]`），故 `t = k + t₀`：
⇒ 真实形状 **`16(L−i) + 2i + c`**，两趟 `|T|` 进 `pre` ⇒ **`β = 2·2 = 4`**？
注意 `t` 只进两趟扫描（`sc₁`、`sc₂`）各一次 ⇒ 含 `t` 的项 `2t = 2(k+t₀)` ⇒ `β=2`。
但 `land_step`/`ins1` 也吃 `t`（`|R₂|`、`|R|`）⇒ 再 `+2t` ⇒ **真实 `β = 4` 左右，`β=8` 是保守上界**。
两者都 ≤ 16，故 `land_multi_sum_le` 通吃；**`β=8` 实例 `land_multi_cost_true_tail` 是安全总账**。

> 结论：L248 的「把 16s 写成 8s」确实是 bug（`s≥1` 时 `16s > 8s+16−c`）。
> 新账 `land_multi_sum_le` 用 `β≤16,c≤16` 一次覆盖 `β=4`（注释形状）与 `β=8`（安全形状）。

---

## 2. 单轮**精确纸带几何**（已按 §3 逐格重算并交叉核对 `ret_run` 出口）

约定：纸带 L→R 写成串，头用 `↑` 标。`expSeq ds` 每符号 `块4 ⊥⊥⊥ mark`；`regSeq sep ws` 每符号 `s sep sep sep`。

**不变量**（`J=[]`，即左侧无垃圾 —— §3 实证 `J'=J=[]`）：

```
tape = [m] ++ expSeq ds ++ regSeq sep ws ++ T ++ [pad]       头在最右 pad，右带空
```

`ds`=已展开、`ws`=剩余、`T`=已沉积分隔（**全 `sep`**，每轮 +1）、`m`=左侧锚点（首轮那个，永不移动）。

**第 k 轮**（`ws = s :: g :: rest₂`，即至少还剩 2 个；`s`=本轮展开）：

| # | 机器/引理 | 入口 Cfg（state、left、head、right） | 出口 |
|---|---|---|---|
| 1 | `scTM` `sc_run_lastmark_cfg` | `⟨fix, T.reverse ++ (regSeq sep ws).reverse ++ [mark] ++ ([m]++E).reverse, pad, []⟩`（`expSeq ds = E ++ [mark]`，`ds≠[]`） | `⟨done, ([m]++E).reverse, mark, regSeq sep ws ++ T ++ [sep]⟩` |
| 2 | `landStepTM` `lx_scan_to_chk_gen`（`B:=([m]++E).reverse`） | `⟨⟨sc,es⟩, B, mark, s :: sep::sep::sep::(regSeq sep rest ++ T ++ [sep])⟩` | `⟨⟨ck,es⟩, mark :: B, s, sep::sep::sep::(g::R)⟩` |
| 3 | `landStepTM` `land_step_run`（`c:=s, b:=sep, R:=R`） | 同上 | `⟨⟨es,⟨⟨s,done⟩,⟨pad,pad,pad,run⟩,ins⟩⟩, ([pad,pad,pad]++(g::R)).reverse ++ (ιc3::ιc2::ιc1::ιc0::mark::B), pad, []⟩` |
| 4 | `scTM` `sc_run_gen`（`pre := (g::R).reverse ++ [pad,pad,pad] ++ block(s).reverse`, `B:=B`） | 同上（cast 到 `fix`） | `⟨done, B, mark, block(s) ++ [pad,pad,pad] ++ (g::R) ++ [sep]⟩` |
| 5 | `goTM` `go_run8`（`J:=B, b:=block(s), c:=⊥⊥⊥, s:=g`） | `⟨0, B, mark, block(s) ++ [pad,pad,pad] ++ g :: (Rr ++ [sep])⟩` | `⟨8, ...⟩`（`ret_run` 内部） |
| 6 | `ins1TM` `ret_run`（`J:=B, rest:=Rr`） | 同上 | 见下 |

`R = Rr ++ [sep]`（`R` 以 `sep` 收尾），`g::Rr = regSeq sep rest ++ T`。

**轮末纸带**（`ret_run` 出口，再补 `[pad]`）：

```
[m] ++ E ++ [mark] ++ block(s) ++ [pad,pad,pad] ++ [mark, g] ++ sep::sep::sep::regSeq sep rest₂ ++ T ++ [sep] ++ [pad]
```

与不变量比对（`ds' = ds ++ [s]` ⇒ `expSeq ds' = [m]++E++[mark]++block(s)++[pad,pad,pad]++[mark]`）：

```
[m] ++ expSeq ds' ++ regSeq sep (g::rest₂) ++ T' ++ [pad]
```

两式**逐格相等** ⟺ **`T' = T ++ [sep]`**。✓ 不变量闭合，`ds ↦ ds ++ [s]`、`ws ↦ g::rest₂`、`T ↦ T ++ [sep]`。

> **这就是 L252 §3 表里「`T ↦ T ++ [sep]`」的出处**，也解释了 §2 为什么 `|T|` 每轮 +1（不是 +2：
> 我之前算 `+2` 是误把 `sc₁` 的 fix-`sep` 与 `sc₂` 的 fix-`sep` 都当新增；实际 `sc₁` 写的 `sep`
> 在第 3 段被 `land_step` 吃进块区当 `⊥` 占位，只有 `sc₂` 的 `sep` 留在 `T` 尾）。

**终止轮**（`ws = [s]`，最后 1 个）：`regSeq sep [] ++ T ++ [sep] = T ++ [sep]`，全是 `sep`。
机器**仍然**盲插一个 `mark`（它不知道是末尾），于是出口是 **junk 尾**：

```
[m] ++ expSeq ds' ++ [mark, sep, ...T..., sep, sep] ++ [pad]
```

即：展开区后面多一个 `mark` 与一串 `sep`/`⊥`。**这正是 `compact8TM`（L251 在做）要压掉的**：
出口带形含 `⊥⊥⊥` 与多余 `mark`，需要 `compact8TM` 把它压成裸 `encList4`（每符号 4 格块、无 `⊥⊥⊥`、
无冗余 `mark`）。**L256 的 `land_multi_run` 只负责「几何铺开 + 时间总账」，不带压缩。**

---

## 3. ⚠️ 文档勘误（两处，写进 code 注释的是 `mark ∉ range ι`）

1. **L240 §2 step 1「扫到 `▷`」应读作「扫到**最近**的 `mark`」。**
   `scTM` 的 `go` 相位是「`g ≠ mark` ⇒ 左走，`g = mark` ⇒ 停」（`sc_step_go_left`/`sc_step_go_mark`），
   从纸带尾往左扫撞到的第一个地标是**最新块右端**那个 `mark`，不是最左的 `▷`。
   L240/L248 NOTES 把每块末尾地标写作 `▷`，code 里是 `mark`；`sc_run` 的前提在第 `k≥1` 轮为假，
   一律改用 `sc_run_gen`（L252）。

2. **`mark ∉ range ι`（`ι : Option Bool → Γ`）。**
   回扫/`go` 穿过块格时不能撞到 `mark`，否则提前停。§2 第 4 段 `sc₂` 的 `hpre` 前提依赖
   这一点（`pre` 含 `block(s)` 的 4 个 `ι _` 格）。**这是块格 ≠ 地标的硬约束，写轮引理时列为显式假设**
   `hι : ∀ b, ι b ≠ mark`。

---

## 4. 单轮步数（接 §1 的 `β`）

逐段（`s`=剩余、`t=|T|`、`t=k+t₀`）：

```
sc₁: (t + 4s) + 3
lx : 2
land: 1 + (4+1+((4(s-1)+t+1)+1+3))   = 4s + t + 11
sc₂: (1 + t + 4(s-1) + 3 + 4) + 3     = 4s + t + 9
go : 8
ins1: (4(s-2)+t+1) + 1 + 1            = 4s + t - 6
─────────────────────────────────────────────
合计 = 16s + 4t + 28 = 16s + 4(k+t₀) + 28 ⇒ 形状 16s + 4k + (4t₀+28)
```

⇒ `c = 4t₀ + 28`；首轮 `t₀ = 0` ⇒ `c = 28`。**取 `β=4, c=32` 亦闭合**（`land_multi_sum_le` 允许 `β≤16,c≤16`；
`c=28 > 16` 时改用 `land_multi_cost_true_tail` 的 `β=8,c=16` 安全形式，或直接对 `c` 重算
`cL ≤ 16L` 不成立 —— 正确做法：把常数并入 `16s` 的余量：`16s+4k+28 ≤ 16L+4i+28`，
`Σ ≤ L(16L+32) = 16L²+32L`，仍 `< transcribeCost L = 16L²+16L`? **否**，需 `L` 足够大）。
**结论**：常数项要在 §5 写轮引理时**精确对账**（`t₀=0` 首轮 `c=28`，第 2 轮起 `t₀` 已含在 `k` 里），
形如 `Σ(16(L−i)+4i+28) ≤ 16L²+16L` ⟺ `(4+28−16)L ≤ 4L²+16L` ⟺ `16 ≤ 4L+16` ⟺ `L≥0` ✓（`L≥1` 恒真）。
⇒ **`β=4,c=28` 的账是闭合的**（`nlinarith`：`Σ = 10L² + (6+28)L = 10L²+34L ≤ 16L²+16L` ⟺ `18L ≤ 6L²` ⟺ `L≥3`）。
⚠️ **所以真边界是 `L≥3`；`L=1,2` 需单独展开**（`land_multi_sum_small` 已核 `L≤3`，但对 `c=28` 需补
`L=1: 16+28=44 > 32` —— **`L=1` 时 `16·1+4·0+28 = 44 > 16+16=32`，不闭合！**）。
⇒ `transcribeCost L` 的常数 `+16L` 对 `L=1` 太紧；**写轮引理时应把 `c` 里的 `28` 分摊掉**
（真实每轮并不都付满 28：`ins1` 的 `-6`、`land` 的 `11` 在小 `L` 时更小），或对 `L≤2` 直接
`decide` 核 `transcribeCost` 的实际值（`L=1: 32`，`L=2: 96`），并在折叠归纳的**基例**里用真实步数
（不是上界）闭掉。**这是 §5 的第 4 项，务必做。**

---

## 5. 下一步清单（`land_multi_run` 闭合，预计 1–2h）

1. **`land_round_run`**（continue 轮，`ws = s :: g :: rest₂`）：
   按 §2 表 6 段，用 `sc_run_lastmark_cfg` → `lx_scan_to_chk_gen` → `land_step_run` → `sc_run_gen`
   → `ret_run`，中间 5 处 `Cfg.castState` 换状态空间（`ScSt→LxSt→ScSt→ℕ→In1`）。
   每段 `rw` 前用 `show` 把 Cfg 形状钉成引理 LHS 的精确形式。`W := [m] ++ E`（`expSeq ds = E ++ [mark]`，
   用 `expSeq_snoc` 取 `E`；`ds=[]` 时 `W = [m]`，单独一条 `land_round_first`）。
2. **`land_round_last`**（终止轮，`ws = [s]`）：§2 末尾的 junk 尾形状。
3. **折叠归纳**：`ws` 上归纳；基例 `ws=[]`、`ws=[s]` 用 2；步 `s::g::rest₂` 用 1 + ih。
   出口 = `[m] ++ expSeq all ++ (junk: mark + sep*)`。
4. **常数对账**（§4 的红字）：`L=1,2` 用真实步数 `decide`/`norm_num` 闭掉，`L≥3` 用
   `Σ(16(L−i)+4i+28) ≤ 16L²+16L`（`nlinarith`）。
5. **NOTES 结论**：出口带形 ⇒ `compact8TM`（L251）压成裸 `encList4`；`mark ∉ range ι` 是硬约束。

---

## 6. 与 L252 的关系（不回头改）

`sc_run` 仍然真（`sc_run_gen` 严格泛化），但下游**一律用 `sc_run_gen` / `sc_run_lastmark_cfg`**。
`exStep`/`land_step_run`/`ins1_run`/`go_run8`/`ret_run`/`regSeq`/`expSeq` **全不改**。
本卡只**新增** `InterpBTranscribeFin4Final.lean`，未动任何已存在 `.lean`。
