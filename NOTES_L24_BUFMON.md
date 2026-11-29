# NOTES · L24 —— 监视机 `BufMon`（`PSPACEWith A ⊆ PSPACEWithB A` 这一条）

判据：`lake env lean PvsNP/BufMon.lean` **EXIT=0**，零 sorry / 零 admit，
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文件尾 `#print axioms` 全表）。
本文件不改任何已存在的 `.lean`。

---

## 0. 一句话结论

**第 5 条 `spaceWith_subset_spaceWithB`（无条件 `PSPACEWith A ⊆ PSPACEWithB A`）没有拿到，
而且按本仓库这套模型它很可能为假。** 拿到的是：

1. 监视机的完整规格 + 全部组合引理（条目 1–4），**机检**；
2. 条目 5 的**可证形式**（机器参数显式的两个版本，见 §3）；
3. 两个**机检的见证**说明为什么「无条件」那一条不成立（§4）。

---

## 1. 交付清单（对应任务条目）

| 任务条目 | 交付名 | 状态 |
|---|---|---|
| 1. `monCfg` + 字母表方案 | `MonCfg k m`（`inner : OCfg`、`cnt : ℕ`、`ovf : Bool`）、`monInit` | ✅ |
| 2. `monStep` | `monStep M A S σ`（四闸门；`ask` 清零；超预算进 `ovf` 吸收态）、`monAcc`、`monLang` | ✅ |
| 3. `mon_run` | `mon_run` + `monRun_inv` + `monRun_noOver` + `orun_succ_comm` | ✅（常数 **C = 1**） |
| 4. `mon_space` | `mon_space`（`≤ 2S`）、`mon_space_poly`（`∃ e, 2(n^d+d) ≤ n^e+e`）、`mon_space_budget` | ✅ |
| 5. `spaceWith_subset_spaceWithB` | ❌ 无条件版**没交付**；见 §3 的两个可证形式 | ⚠️ 见 §4 |
| — 额外的桥接类 | `PSPACEWithBdd A`、`bdd_eq_spaceWithB`、`bdd_subset_spaceWith` | ✅ 无条件 |
| — 见证 | `mon_rejects_accepted_witness`、`not_bufBudgetRun_spamOTM` | ✅ 无条件 |

---

## 2. 字母表方案（条目 1 要求写清）

监视机的带子**就是**被监视机的带子（`inner : OCfg (Fin k) (Fin m)`，不做编码）。
额外的状态只有两项：

* `cnt : ℕ` —— 「自上次 `ask` 以来往 `buf` 写了几位」；
* `ovf : Bool` —— 溢出旗，`true` 是**吸收态**（`monStep_over_true`），`monAcc` 永不成立
  —— 规格里的「拒绝死循环」。

`cnt` 的**物理**代价（两种都可以，文件里按贵的算）：

* **unary 刻度**：`cnt` 格额外刻度，记账 `space + cnt`（`mon_space` 用的口径）；
* **二进制**：`⌈log₂(cnt+1)⌉ ≤ cnt` 格 —— **永不比 unary 贵**。

因为 `cnt = buf.length`（`monRun_inv`），而预算是 `S`，所以两种实现都 ≤ `S` 格。

---

## 3. 第 5 条：拿到的两个**可证形式**

### 3.1 单机级（`mem_spaceWithB_of_bufBudget`，机器参数显式）

```
BufBudgetRun M A d                                   -- 显式参数 M, d：全程 space+buf ≤ |x|^d+d
+ (∀ x, x ∈ L ↔ OAcceptsInSpace M A x (|x|^d+d) (configCount k m (|x|^d+d)))
⇒ L ∈ PSPACEWithB A
```

证：**同一台机**，`PSPACEWithB` 的语言条件只要「`T` 步时 state = `accept`」，
空间条件由 `BufBudgetRun` 供给（`space ≤ space+buf ≤ S`）。零额外假设。

### 3.2 类级（`PSPACEWithBdd`）

```
PSPACEWithBdd A := PSPACEWith 的定义体 + BufBudgetRun
bdd_eq_spaceWithB  : PSPACEWithBdd A = PSPACEWithB A     -- 无条件（两条包含都机检）
bdd_subset_spaceWith : PSPACEWithBdd A ⊆ PSPACEWith A    -- 无条件
```

**缺的正好一条**：`PSPACEWith A ⊆ PSPACEWithBdd A`（即「监视机能造出来且预算不爆」）。

### 3.3 监视机自己的语言定理（`monLang_eq`，条目 5 的语义版）

```
(∀ x, x ∈ L ↔ orun 在 T x 步时 accept)
+ (∀ x ∈ L, 全程 space+buf ≤ S x)                       -- 只要求「接受的那次运行」
⇒ monLang M A S T = L
```

这是监视机能做到的最好。**`x ∉ L` 方向不需要任何预算**：溢出只导致拒绝，本来就对。

---

## 4. 为什么无条件那一条拿不到（两条机检见证）

### 4.1 闸门会改变语言（`mon_rejects_accepted_witness`）

`spamAcceptOTM`（L20：一步写一位 `buf` 就进接受态）在输入 `[]` 上：

* 机器本身：1 步接受（`spamAccept_orun_one`）；
* 它**预算 `0`** 的监视机：计数 `0 + 1 > 0` → `ovf := true` → **拒绝** `[]`。

所以「监视机 + 任意预算」**不**是原语言。**无条件的桥接必须额外知道「接受运行不超预算」**，
否则闸门一响语言就变。

### 4.2 `BufBudgetRun` 不由定义白送（`not_bufBudgetRun_spamOTM`）

L19b 的 `spamOTM`：空间恒 `|x|+1`、`buf` 每步 +1；步数预算 `configCount ≥ 2^S` 内
`buf` 就顶穿 `S`。于是 `BufBudgetRun spamOTM A d` 对**任何** `d` 都假
（由 `not_queryBoundedRun_spamOTM` + `queryBoundedRun_of_bufBudget` 直接转来）。

### 4.3 为什么这暗示无条件版**是假的**（不是「没证」）

旧口径的机器可以在空间 `n+1` 里把 `buf` 写到长度 `2^{n}`（`spam_peak_statement`），
即**问一个指数长的查询**并读一位答案。考虑

```
L_A := { x | A (0^{2^{|x|}}) = true }
```

* `L_A ∈ PSPACEWith A`（`d = 1`：空间 `n+1`、步数够写 `2^n` 位）；
* 但新口径的机器全程 `buf ≤ |x|^d + d`（多项式），它**连命名** `0^{2^{|x|}}` 都做不到。
  对「难」的 `A`，`L_A` 应不 ∈ `PSPACEWithB A`。

要把这句变成定理，需要对**每台带预算的机器 × 每个 `d`** 做对抗论证（对角化）——
那是一整个证明，不是本文件的活。**判断：前提 3 的原文（无条件）在这套模型里不可证，
很可能为假；L23 `FinalBGS` 的 `hB` 应当改成 §3.1/§3.2 的形式。**

---

## 5. 空间估计（条目 4 的账）

设被监视机全程 `space + buf ≤ S = |x|^d + d`。监视机：

* 带格 = 被监视机带格（零开销）；
* 缓冲 = 被监视机缓冲（`mon_run`：一步对一步，`C = 1`）；
* 计数器 ≤ `buf.length ≤ S` 格（unary；二进制 `log` 更省）。

所以 `space + buf.length + cnt ≤ 2S`（`mon_space`），而
`∃ e, ∀ n, 2(n^d+d) ≤ n^e + e`（`mon_space_poly`，用 `Growth.exists_pow_add_bound`
取多项式 `C 2 * (X^d + C d)`），故 `mon_space_budget`：**全程 ≤ `|x|^e + e`**。

`e` 是显式存在的数（`mon_space_poly` 的 `∃ e`），没有常数隐藏在大 O 里。

---

## 6. 还剩什么

1. **机器层**：把 `monStep` 落成一台真正的 `OTM`（带子两轨 / 计数器写在带上）。
   难点与 `DeciderExists.UniversalSpaceSim` 同一个：单带一步模拟 + 计数器搬运，
   要么 `C = 1` 但字母表要带计数器轨，要么扫带则 `C = O(S)`。本文件给的是**规格层**
   （`MonCfg`/`monStep`/`monRun`），不是 `OTM` 实体。
2. **模型层（更根本）**：即使机器造出来，§3.3 的预算前提仍然必须；而 §4.3 说明
   这个前提在旧口径的机器上**可以合法地失败**。所以 `hB` 只能以 §3.1 的形式出现
   （「L16 的见证机恰好是多项式带子」），或者改 `Cfg.space` 把 `buf` 记进去
   （动 `SpaceSim.lean:26`，不在本棒范围）。

---

## 7. 文件尾公理表（与 `#print axioms` 一致）

`wrBits_le_one`、`plain_buf_length`、`monStep_over_true`、`monStep_over_iff`、
`monStep_spec`、`monRun_zero/one/succ'/succ`、`orun_succ_comm`、`monRun_over_persist`、
`monRun_inv`、`monRun_noOver`、`mon_run`、`mon_space`、`mon_space_poly`、
`mon_space_budget`、`monLang_eq`、`bdd_subset_spaceWithB`、`spaceWithB_subset_bdd`、
`bdd_eq_spaceWithB`、`bdd_subset_spaceWith`、`mem_spaceWithB_of_bufBudget`、
`mon_rejects_accepted_witness`、`not_bufBudgetRun_spamOTM`
—— 全部 ⊆ `{propext, Classical.choice, Quot.sound}`。
