# NOTES_L26_SLICEFAM — 切片家族装配（`SliceFamilyCorrect`）

出口规格要求：第 2 条要么成，要么交「语言半成 + 预算半缺什么」。本文就是那份账。

- 交付文件：`PvsNP/SliceFamilyAssembly.lean`（326 行）
- 判据：`export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/SliceFamilyAssembly.lean` → **EXIT=0**，
  零 `sorry` / 零 `admit`，`#print axioms` 只有 `propext` / `Classical.choice` / `Quot.sound`
  （即 `Lean.ofReduceBool` 级别的标准三公理，与仓库其余文件同口径）
- commit：`74e8294`（§1–§3）、其后一条（§5 `St_infinite`）
- 未改任何既有 `.lean`；未跑 `lake build` / `tools/gate.sh`；未开子代理。
  （为了让 `lake env lean` 能 import，手工补编了 `EnumChain/UnaryPrinter/CertEnum/FinalBGS` 四个
  `.olean` 到 `.lake/build`，未动源文件。）

---

## 1. 结论速览

| 项 | 结论 |
|---|---|
| `SliceFamilyCorrect` 拆分 | **成**：`sliceFamilyCorrect_of_lang_space`（语言半 + 空间半 ⇒ 全件），并附**不对称性**说明（见 §3） |
| **语言半** | **定 `m` 的复合机：成**（`sliceChain_accepts_iff`）。**一般 `q`：不成**，且有**机检必要性见证**（`no_fixed_m_slice_chain_for_nil_slice`） |
| **空间/步数半（`d`）** | **`d` 能算出来**：`enum_budget_fits` 给出**单一显式 `d`**，同时盖住 `2^{q.eval n}` 步枚举与 `space ≤ n^d+d` |
| `selOf` 本体 | **不可交**（两条独立的硬理由，都机检/结构性），见 §4 |

---

## 2. 语言半：成了什么、没成什么

### 2.1 成了：固定 `m` 的整机复合

`sliceChainTM B l m = encInputTM m tab ▸ chainTM B l.length`（`tab = l.flatMap CodeBits.unary`），
逐字复述 `UnaryPrinter.unaryPrinter_chain_accept_iff`：

```
sliceChain_accepts_iff :
  (∃ T, (sliceChainTM B l m).run T ((sliceChainTM B l m).init x)).state = accept
    ↔ x ∈ rejectedCandLang B m
rejectedCandLang B m = {_ | ∃ t s, s.length = m ∧ B.run t (homeBlanks B.start s 1)
                          = homeBlanks B.reject s 1}
```

右端**不含 `x`** —— 这是下面那条负结果的来源。

### 2.2 没成：`m` 必须是 `q.eval |x|`，而现有零件把 `m` 当常数

`encInputTM m tab` 的 `m` 是**显式常数参数**。而 `SliceFamilyCorrect` 要对**每个 `x`**
用 `m = q.eval x.length` 的候选长。机检的必要性：

```
sliceChain_accept_indep : 接受与否与 x 无关
no_fixed_m_slice_chain_for_nil_slice :
  ¬ ∀ x, x ∈ sliceOf {[]} X ↔ 存在 T 使复合机接受
```
（`mem_sliceOf_nil_X : x ∈ sliceOf {[]} X ↔ x = []` 给出具体非常数切片：`[]` 进、`[true]` 不进。）

**⇒ 缺口 G-F（前端机）是结构性的，不是遗漏。** `EnumChainFull` 已把它钉成单点接口 `ChainFront`
（机器 + 步数 + 出口带形 + 交接前不停机），仓库里只有 `unaryPrinter_ready` 这个「`m` 显式常数」的实例。
真正要的是 `x ↦ encInput (q.eval |x|) tab (0^{q.eval |x|})` 的「一元物化 + 多项式取值落带」机。

### 2.3 还缺一层：内层验证器要**查 oracle**（G-O）

`W ∈ OracleP A` 的验证器是 `OTM`，它判 `y ∈ W` 要问 `A`。但 `EnumLoop.loopTM : TM Qb (Option Bool)`
是**纯** `TM`（`B.run` 不含 `ask` 语义）。所以「枚举 `2^m` 个候选、每个跑一次 oracle 验证器」
在本仓库**没有机器对象**：需要 `loopTM` 的 **OTM 版**（语义把 `Rejects B y` 换成
`∃ t, (B.orun A t (homeAt B.start y)).cfg.state = B.reject`）。

这条与 G-F 独立：G-F 是「谁决定 `m`」，G-O 是「内层能不能问 `A`」。两条都得补，
`SliceFamilyCorrect` 才可能在**不带任何假设**的情况下造出来。

---

## 3. `SliceFamilyCorrect` 的分解（顺带纠正一处直觉）

我第一版写的是 `SliceFamilyCorrect ⟺ 语言半 ∧ 空间半`，**这是错的**，原因值得记下来：

`OAcceptsInSpace M A x S T` 是 `(T 步停在接受) ∧ (∀ t ≤ T, space ≤ S)` 的**合取**，
而 `SliceFamilyCorrect` 把它与 `x ∈ sliceOf W q` 用 `↔` 绑在一起。所以：

* `x ∈` 给得出「停机接受 + 空间」两件（`accepts_and_space_of_mem`）；
* `x ∉` 只保证「不是两件同时成立」，**不**保证空间 —— `acc` 真而空间爆掉时依然 `x ∉`。

⇒ 正确的结论形状是：
* **充分条件**（装配用这个）：`SliceFamilyLang`（`x∈ ↔ 停接受`）+ `SliceFamilySpace`
  （**无条件**全程空间）⇒ `SliceFamilyCorrect`（`sliceFamilyCorrect_of_lang_space`）；
* 从 `SliceFamilyCorrect` 只拿得出**单向语言**：`x ∈ ⇒ 停接受`（`accepts_of_mem`）。

这也是为什么 §2 的语言半要按「停接受 ⟺ 属于语言」来交，而不是「停接受 ⇒ 属于语言」。

---

## 4. 为什么 `selOf` 本体交不出来（两条独立理由）

任务书要求 `(sel W q).M` 与 `.d` 的**具体构造**（`encInputTM ▸ certEnumTM` 经 `AlphaBridge` 重标定）。

1. **G-F + G-O**（§2.2、§2.3）：机器体本身不存在。
2. **G-K：状态空间无限，`Fin k` 装不下。** `SliceMachine.M : OTM (Fin k) (Fin m)`。
   - 整链那一侧没问题：`chainTM B T` 的状态是 `Fin (T+6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))`，
     `Qb` 有限时有限，`CollapseFinal.exists_fin_form` 的 `reindex` + `optBoolToFin` + `TM.toOTM`
     那条路对它成立。
   - **打印机那一侧不行**：`UnaryPrinter.St` 带 `writeR (r : List Bool)`，`St_infinite`
     （`Infinite.of_injective St.writeR St.writeR.inj`）。`Fintype.equivFin` 路线直接失效。
   - 要救只能把 `writeR` 的**深度有界化**（例如 `r : Fin D → Bool`，`D` 由输入长多项式给出），
     那是**改那台机的状态空间** = 造机器，不在本轮预算。

⇒ 本轮不交 `selOf`，改交三条能机检的事实：`St_infinite`（G-K 的铁证）、
`no_fixed_m_slice_chain_for_nil_slice`（G-F 的铁证）、`enum_budget_fits`（`d` 的铁证）。

**AlphaBridge 在本装配里其实用不上**：`embAB` 要在 `m ≤ 3` 的**工作字母表**上做单射编码；
枚举机用的是 `Option Bool`（3 符号）**原生**字母表，末端只需 `Option Bool → Fin 3`
（`Instantiate.optBoolToFin`，`le_refl 3`）这一支。所以「经 AlphaBridge 重标定」这一步，
在真装配里应替换成 `optBoolToFin`（G-K 那一层），而不是 `embAB`。

---

## 5. 预算半：`d` 能算出来（本轮实证）

`SliceMachine.T n = configCount k m (n^d + d)`，而 `Budget.two_pow_le_configCount`：
`2^S ≤ configCount k mw S`（`1 ≤ k`，`1 ≤ mw`）。于是**只要 `d` 让「枚举步数的指数」和
「空间」都 ≤ `n^d+d`，时间预算自动够** —— 这正是 `PolyInterface` 抬头点名的 G4。

本轮的机检链（全部零 sorry）：

```
two_pow_le_configCount_of_le : 1 ≤ k → 1 ≤ mw → m ≤ S → 2^m ≤ configCount k mw S
enum_steps_le_two_pow b m :
  2^m * (b + 2*m + 7) + (b + m + 2) ≤ 2^(3*m + b + 8)     -- 多项式因子塞进指数
exists_d_le_of_polyStep : PolyStep f → ∃ d, ∀ n, f n ≤ n^d + d
polyStep_eval q : PolyStep (fun n => q.eval n)
enum_budget_fits b k mw (hk) (hmw) q :
  ∃ d, ∀ n, (q.eval n + 2 ≤ n^d + d)
        ∧ (2^(q.eval n) * (b + 2*q.eval n + 7) + (b + q.eval n + 2) ≤ configCount k mw (n^d + d))
```

读法：
* 第一项 = `certEnum_halts_space` 的空间账 `m + 2`（`m = q.eval n`）被 `n^d+d` 盖住；
* 第二项 = 同一条定理的**步数账** `2^m(b+2m+7)+b+m+2` 被 `configCount` 盖住
  —— 这正说明 `2^m` **不必**是多项式（`not_polyStep_enum_loop`），只要指数进得去。
* `d` 的来源是**显式**的：`d = D`，其中 `D` 来自 `PolyBound.exists_plan_two`，
  输入多项式是 `3q + C b + C 8`（`polyStep_to_poly` 之后）。给定 `q`、`b` 就能写出 `d`。

**所以「`d` 算不出来」不是问题**：真正卡预算的只有两条
（a）前端机与 OTM 枚举机**不存在**，所以没有它们的步数/空间函数可代入；
（b）一旦它们存在，只要有 `PolyStep` 界（`q.eval`、`b`、前端步数/空间），
`d` 由本节的 `exists_d_le_of_polyStep` 直接给出，**不需要新的算术**。

一个诚实的边界：本节说的是「**若**机器体按时停机且空间如 spec，则 `d` 存在且可算」。
机器体存在性仍是 §4 那两条缺口，本轮没有绕过去。

---

## 6. 下一步建议（按性价比排序）

1. **G-O 优先**：把 `EnumLoop.loopTM` 抬成 OTM（`otm` 语义里 `ask` 走 `M.answer`），
   语义结论改成 `∃ t, (B.orun A t (homeAt B.start y)).cfg.state = B.reject`。
   这是纯机器层活，与 `W ∈ OracleP A` 直接对接，且**不依赖** G-F。
2. **G-F**：`ChainFront` 的 `mOf = q.eval` 实例。`EnumChainFull` 的接口已经写死成单点，
   接上就自动拿到 `chainFront_accept_iff`（不需要重证语言）。
3. **G-K**：`UnaryPrinter.St` 的 `writeR` 有界深度化（把 `List Bool` 换成 `Fin D → Bool`），
   再把 `Fintype.equivFin` + `optBoolToFin` + `TM.toOTM` 接上 —— 拿到真正的
   `SliceMachine` 形态，`d` 直接用 §5 的。
4. 三条都到，`SliceFamilyCorrect A sel` 由 §3 的 `sliceFamilyCorrect_of_lang_space` 收口，
   §5 的 `enum_budget_fits` 提供 `(sel W q).d`。
