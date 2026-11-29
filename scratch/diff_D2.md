# diff_D2 · `ChainFront` 逐字段翻译 + 现成算术件清单（D2 线第一段后半，2026-11-29）

> 目的：把 D1 留的接口 `ChainFront` 的**每个字段**翻成「要造什么机 / 要什么带形 / 要什么前提」，
> 再把仓库里**现成可复用**的算术件列出来（每条 `文件:行`），最后标出这半段真正交了什么。

## 1. `ChainFront` 逐字段翻译

接口（`PvsNP/EnumChainFull.lean:190`）：

```lean
def ChainFront (B l mOf dom P p) : Prop :=
  P.blank = none ∧
  ∀ x, dom x → ∃ L a R,
      P.run (p x) (P.init x) = ⟨P.accept, L, a, R⟩ ∧
      PaddedTape (entryTape B l (mOf x)) ⟨L, a, R⟩ ∧
      ∀ j < p x, (P.run j (P.init x)).state ≠ P.accept ∧ ≠ P.reject
```

| 字段 | 翻译成「要造什么机 / 什么带形 / 什么前提」 | 本段做了没 |
|---|---|---|
| `P : TM QP (Option Bool)` | 前端机自己；字母表必须 `Option Bool`（`none` 空白、`some false` 记号 `0`、`some true` 记号 `1`），`inp = some`（否则入口带形不是输入原文） | ✅ `unaryTM`（`inp = some`、`blank = none`） |
| `P.blank = none` | 空白符号对上链的 `none`；**必须**，否则 `TM.seq` 的 `hbl` 接不上（`chainTM_blank`） | ✅ `unaryTM_blank` |
| `p x`（步数） | 必须给**闭式**（`p x = 2*|x| + 4` 这种），不能用存在量；D1 主定理里 `p x + 1 + N` 直接吃它 | ✅ `unarySteps x = 2*|x| + 4`（前半段） |
| `P.run (p x) (P.init x) = ⟨P.accept, L, a, R⟩` | 出口**必须落接受态**（`Sum.inl`→`Sum.inr` 的交接靠 `seq_step_accept`，它要求左机在 accept 态）；带形三元组 `L,a,R` 由机器自己交 | ✅ 逐字（`unaryTM_run`） |
| `PaddedTape (entryTape …) ⟨L,a,R⟩` | 只要求「读头符号一致 + 左/右各只差**远端**空白」；`entryTape = tap ((chainTM B |l|).init (encInput m tab (0^m)))`，而 `TM.init` 在非空输入上给出 `⟨start, [], some true, (1^{m-1} 0 tab 0^m)⟩`（因为 `encInput = 1^m ++ [0] ++ tab ++ 0^m` 且 `chainTM.inp = some`） | 🟡 半：本段出口 `⟨accept, [], some false, 1^{|x|} ++ [none]⟩` 与「一元块入口」`UnaryEntry` 之间已证 `PaddedTape`；**到 `entryTape` 还差 m 与 tab**（见 §3） |
| `∀ j < p x, state ≠ accept/reject` | 交接前**不许提前停机**（否则 `seq_run_inl` 的 `hPsafe` 拿不到，左段状态就不是 `Sum.inl`） | 🟡 半：`nil`/`cons` 的相位状态引理已给；收尾在 `unaryTM_noHalt`（见交接卡） |
| `mOf : List Bool → ℕ` | 真实例是 `fun x => q.eval |x|`（Horner）；本段只用到 `x.length` 这一个数 | ❌ 不在本段（Horner 乘法链的活） |
| `dom` | 真实前端机填 `fun _ => True`；D1 的 `dom` 只是为了让零步直通机成立 | 🔵 本段按 `True` 交付 |

## 2. 出口带形的「下一站」精确要求

链入口要的逐字带形（`entryTape` 展开，`m = mOf x ≥ 1`）：

```
⟨chainTM.start, [], some true, 1^{m-1} ++ [some false] ++ tab ++ 0^m⟩
```

即：**头在一元块 `1^m` 的第一个 `1` 上**，后面紧跟 `0`、表段 `tab = l.flatMap unary`、再 `0^m`。
本段交的出口是 `⟨accept, [], some false, 1^{|x|} ++ [none]⟩`（标记 `0` 在头、`1^{|x|}` 在右、远端一格空白）。
两者之间的落差**只剩三件事**（都不改本段的定理）：

1. `m` ← `q.eval |x|`（Horner：`1^{|x|}` → `1^m`）；
2. `0^m` 计数器铺设（`1^m` → 再铺 `m` 个 `0`）；
3. 表段 `tab` 抄写 + 头挪到块首（`some false` 标记 → 第一个 `1`）。

## 3. 仓库现成可复用的算术件（一律只 import、不改）

| 零件 | 位置 | 能干什么 | 复用判断 |
|---|---|---|---|
| `incTM` / `incTM_carry` / `incTM_overflow` | `PvsNP/Counter.lean:23/101/123` | `Option Bool` 上的二进制加一（不涨空间） | **同字母表**，直接可串 |
| `replicate_append_cons` / `replicate_succ_append` | `PvsNP/Counter.lean:83/90` | `replicate n a ++ a :: l = a :: (replicate n a ++ l)` | 本段直接吃这两个 |
| `dupTM`（`Γ₄`） | `PvsNP/DupTM.lean:32` | `1^a ↦ 2a`（标记-复制循环） | 字母表不同（`Fin 4`），要移植到 `Option Bool`（≈120 行）；本段的 `unaryTM` 就是同一族的「顺序改写循环」 |
| `dupTM2`（`Γ₅`） | `PvsNP/DupTM2.lean:37` | `Γ₅` 版加倍 | 同上，不可直接接 |
| `unary` | `PvsNP/CodeOracle.lean:50`（`replicate n true ++ [false]`）/ `PvsNP/Verifier.lean:17`（`replicate n true`） | 一元编码 | 表段 `tab` 用它 |
| `encNats` | `PvsNP/ArithTM.lean:29`（`open PvsNP.CodeBits`） | 一元「多段」编码 `b` 段 × `a` | 表段拼装 |
| `mulTM_spec` / `tabTM` | `PvsNP/ArithTM.lean`（`mulTM`/`tabTM`，见 `:111/:129`） | `a` 段 `o^b z` → `hw^(a*b)`（**消耗式**：读掉 `o` 段） | Horner 的乘法相就用它（前提是先有 `o^acc z`） |
| `mulTape` | `PvsNP/CntRefill3H.lean`（`MulOnTapeH`） | 带上做 `q*m` 的一元乘法 | Horner 乘法链的正主，**但它自己要输入 `hw^q ho hw^m ho hw^g ho T`** |
| `addG_run` | `PvsNP/CntRefill3H.lean:237` | `hw^Q hx hw^q ho hw^m ho hw^g ho T` → `hw^(Q+g)`（含清场） | 「加常数相」 |
| `polyEval` / `polyEvalSteps` | `PvsNP/EvalPolyTM.lean:51/86` | Horner **语义**（`foldr`）+ 三相位步数闭式 | `mOf x := polyEval coeffs |x|` 的**语义侧**已有 |
| `routeBd` | `PvsNP/PolyRouteB.lean`（§4） | 用 4 个系数算时间/空间指数 `d` | 合成步数账时用 |
| `scanTM` / `scanTM_run` | `PvsNP/Scan.lean:26/56` | 「右扫到某符号」参数化机 + 主引理（`ΓL = Fin 7`） | 形状模板（本段 `unaryTM` 的扫相就是它的 `Option Bool` 版） |

## 4. 本段交了什么（`PvsNP/ChainFrontUnary.lean`）

`unaryTM`：`Option Bool`、6 状态（0 走左到空白、1 写标记 `0`、2 右扫改写、3 回扫、4 接受、5 拒绝）：

```
TM.init x  --(2*|x|+4 步)-->  ⟨accept, [], some false, 1^{|x|} ++ [none]⟩
```

- `unaryTM_run`：逐字出口（`x = []` / `x = b::bs` 两支都证）；
- `unaryTM_steps`：`unarySteps x = 2*|x| + 4`；
- `rewrite_run` / `return_run` / `rewrite_state` / `return_state`：两个相位的整段真跑 + 状态轨迹（不停机的原料）；
- `unaryTM_noHalt`：交接前不停机（见交接卡里「证到哪」）；
- `unaryTM_front`：出口与 `UnaryEntry (|x|)` 之间的 `PaddedTape`（接下一站乘法链的入口）；
- `decide` 实例：`|x| = 0,1,2` 三条真跑。

**没做**（精确，交接卡里写行数）：Horner 乘法链 `1^n ↦ 1^{q.eval n}`（400–700）、计数器铺设 `1^m ↦ 0^m`（300–500）、
表段抄写（250–400）、合成空间账（60–120）。
