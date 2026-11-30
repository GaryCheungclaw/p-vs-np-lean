# L67 · 零预算链的机器层定理：`hchain0` 证到底（判据 = `RejB B []`）

日期：2026-11-30 · 文件：`PvsNP/SliceFamilyChain0.lean`（848 行，零 sorry）· commits `feat(L67)`

## 0. 一句话结论

**零预算链（`q.eval |x| = 0`）接受 ⟺ `RejB B []`**（`B` 干净拒绝空串）。

于是：

| 命题 | 真假 |
|---|---|
| `hchain0 : ∀ q x, q.eval |x| = 0 → ¬∃T0, chain 到接受态`（`SliceFamilyZero` 里的原始槽） | **假**（`RejB B []` 为真时反例） |
| `hchain0 ⟸ ¬RejB B []` | **真**（`chain0_no_accept_of_not_rejB` / `chainFront0_no_accept`） |
| `¬hchain0 ⟸ RejB B []` | **真**（`chain0_accept_of_rejB` / `chainFront0_decides` 的反向） |

跟语言半对不对得上：**对得上，而且是同一个条件**。
`SliceFamilyZero.hzero_fst_imp_not_rejB_nil` 已证「语言半 ⇒ `¬RejB B []`」，
本文件补上「机器半）⟺ `¬RejB B []`」。所以 `hzero` 的两半是**同一个谓词**，
`hzero` 整体 ⟺ `[] ∉ W`（经 `hbr` 取 `m = 0`）。

这**确认**（而不是否证）L62b 笔记 §1 的「推测（未证）」：机器半只等价于 `¬RejB B []`，
不是「零预算 ⇒ 链必然拒绝」。

## 1. 为什么 `m = 0` 要单开（L62b 的硬卡点及其解法）

`m = 0` 时带形是 `ctContent l 0 = [false] ++ tabOf l`：**tab 之后没有候选**。
现有机器层定理都要求 tab 后跟 `c :: cs`（`strip_segs_run` / `strip_encInput_run`）。

解法：写「末尾无候选」变体 —— 走到 tab 末端的那个 `false` 之后，右移落到**空白**上：

| 名字 | 内容 |
|---|---|
| `strip_scan_step_nil` | 右文为空时的右移一步：`⟨q,L,x,[]⟩ → ⟨q'/nxt, none::L, none, []⟩` |
| `strip_seg_nil` | 吃掉一段 `1^n 0` 且**后面没东西**：`n+1` 步后头在空白 |
| `strip_segs_run_nil` | 吃掉整张表、末尾无候选：落接受态 `fidx T 0`、头在空白 |
| `strip_zero_run` | `1 + (Σl + |l|)` 步后：`⟨fidx T 0, 0^{K} , 空白⟩`（候选区已抹空） |
| `strip_zero_nonhalt` | 期间不停机（照抄 `strip_nonhalt` 的「左文长度 ≤ 步数」论证，`m` 无关） |
| `strip_zero_init` | `encInput 0 tab [] = [false] ++ tab` 的入口逐字形状 |

## 2. 枚举相（`loopTM`）在唯一候选 `[]` 上

`m = 0` ⇒ 候选表 `replicate 0 false = []`，唯一候选就是空串。枚举相的语义：

* 内层机 `B` 在 `[]` 上**干净拒绝** ⇒ 状态 `1` 读到空白 → `Sum.inr 4`（本机接受）；
* 内层机干净**接受** ⇒ 状态 `1` 要进位，但候选表空（无 `1` 可言）⇒ 直接落
  `Sum.inr 2`（本机拒绝），且从此**冻结**（`run_of_halted`），永不接受；
* 两支都用「`tail = 1` 的干净停机数据搬到 `tail = 0`」（`zero_tail_data` + `Padded`）。

主定理 `loop_zero_decides`：
`(∃K, loopTM 到 Sum.inr 4) ⟺ RejB B []`
（`loopZero_not_of_accept` / `loopZero_accept_of_reject` 两支各自正反双向，
含「清理接受时 `RejB` 为假」——用 `run_of_halted` 冻结 + 安全前提排除早停）。

## 3. 整链 `chainTM` 的零预算判定

`chainTM B T = stripTM T ▸ (padBlankTM ▸ loopTM B)`。相位账：

```
K := 1 + (l.sum + l.length)
0 … K           剥段相（strip_zero_run / strip_zero_nonhalt）
K+1             strip 接受 → 交棒 closeTM（Sum.inr (Sum.inl 0)）
K+2, K+3        padBlankTM 在空候选区「走 + 回」（pad_empty_step1/2）
K+4             交给枚举相（Sum.inr (Sum.inr (Sum.inl B.start))）
K+4+N           枚举相跑 N 步（chain0_phase / chain0_phase_close / closeTM_phase）
```

| 名字 | 内容 |
|---|---|
| `chain0_init` | 整链入口逐字形状 `⟨Sum.inl (fidx T 2), [], some false, some a :: pack as⟩` |
| `chain0_strip_run` | 剥段相 `K` 步 → `⟨Sum.inl (fidx T 0), 0^K, 空白⟩` |
| `chain0_handoff` | `Sum.inl (fidx 0)` → `Sum.inr (Sum.inl 0)` |
| `close0_run` | 空候选区补空白 3 步（走/回/交棒），带子逐字不变 |
| `chain0_phase` | `K+4+N` 步后状态 = `Sum.inr (Sum.inr (loopTM 跑 N 步))` |
| `loopZero_pad_state` | 实际入口（空候选 + `K` 格左文）与 `loopZero` 状态逐位相同（`Padded`） |
| **`chain0_accept_of_rejB`** | `RejB B [] ⇒ ∃T0` 接受 |
| **`chain0_no_accept_of_not_rejB`** | `¬RejB B [] ⇒ ∀T0` 不接受（`K+4` 前用「接受即冻死」反推） |
| **`chain0_decides`** | 双向：接受 ⟺ `RejB B []` |

## 4. 前端接口（`m = 0` 的 `ChainFront`）与装配

`SliceFamilyZero` 的 `hchain0` 是 `chainOf = frontTM ▸ chainTM` 上的命题，
所以机器层结论要经前端交接接口搬过去：

| 名字 | 内容 |
|---|---|
| `chainFront0_decides` | `ChainFront B l mOf dom P p` + `mOf ≡ 0` + `dom x` ⇒ `P ▸ chainTM` 接受 ⟺ `RejB B []` |
| `chainFront0_no_accept` | 同上 + `¬RejB B []` ⇒ 永不接受（**这就是 `hchain0` 的正确填法**） |
| **`sliceFamilyCorrect_all_pigeon_zero_chain0`** | 与 `sliceFamilyCorrect_all_pigeon_zero` 同结论，但前提里**去掉 `hchain0`**，换成 `pq` + `hfront0 : ∀ q, ChainFront B l (fun _ => 0) (fun x => q.eval x.length = 0) (frontTM (Hof (coeffsOf q)) CT) (pq q)` |

装配逻辑：`hnil : [] ∉ W` + `hbr`（取 `m = 0, y = []`）⇒ `¬RejB B []` ⇒ `hchain0`。

## 5. 诚实残余（说清楚，不藏）

1. **`hchain0` 按原样是假命题**，本文件没有「证」它，而是证了它**真正的判据**
   `¬RejB B []`，并给出双向。要用原槽就把 `¬RejB B []` 塞进去
   （= `hnil` + `hbr`），零额外假设。
2. **前端接口 `ChainFront … (mOf ≡ 0)` 仍是假设**：本文件证的是「接口 ⇒ 判定」，
   与 `EnumChainFull.chainFront_accept_iff` 的关系完全同构（那边也是假设 `1 ≤ m` 的接口）。
   真前端机（`frontTM H CT`）**在 `m = 0` 上满足该接口**这一条，仍需在
   `SliceFamilyFront` 侧证（与 `1 ≤ m` 版同构，但没做，不在本任务范围）。
3. `hspace`（空间账）未动。

## 6. gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/SliceFamilyChain0.lean; echo EXIT=$?
（仅 mathlib 本地改动警告）
EXIT=0
'PvsNP.SliceFamilyChain0.strip_zero_run' depends on axioms: [propext, Quot.sound]
'PvsNP.SliceFamilyChain0.loop_zero_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyChain0.chain0_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyChain0.chainFront0_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyChain0.chainFront0_no_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyChain0.sliceFamilyCorrect_all_pigeon_zero_chain0' depends on axioms: [propext, Classical.choice, Quot.sound]
```
