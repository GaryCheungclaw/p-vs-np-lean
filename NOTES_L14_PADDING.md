# L14 · 填充引理 `PSPACE ⊆ P^A ⇒ PSPACE^A ⊆ P^A` —— 交付与终审

仓库：`projects/frontier/p-vs-np-lean`；新文件：**`PvsNP/Padding.lean`**（唯一新增 `.lean`）。
gate：`export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/Padding.lean` → **EXIT=0**，
零 error、零 sorry/admit，`#print axioms` 全在 `{propext, Classical.choice, Quot.sound}` 内。
前置：跑了 `lake build PvsNP.OracleInPSPACE`（**只此一个模块**，为了拿到它缺席的 `.olean`；
未跑全量 `lake build`）。

---

## 0. 一句话结论（先看这个）

**装配是真的；「只要 `PSPACE ⊆ P^A`」是假的。**
第 3、4 条的**逻辑骨架**已机检成立（证明体只用 `hPS`），但骨架上有两条**机器义务**
（`PadLift`、`PadReduce`）；而 `PadLift` 需要的正是仓库既有的嵌套解释器缺口
**再加一台解析机** —— 即**填充路严格比既有 `pspaceOracle_eq_pspace` 更贵**。
另外：`PSPACE ⊆ P^A ⇒ PSPACE^A ⊆ P^A` 这个**一般命题本身是假的**（§3 反例），
所以不能、也不该把它当无前提定理去追。

---

## 1. 交付清单（`PvsNP/Padding.lean`，358 行）

| # | 名字 | 内容 | 状态 |
|---|---|---|---|
| 1 | `padWord c x` | 填充词 `1^{|x|^c} 0 1 x`（`tagEncode` 的 `1^i 01 x` 约定） | ✅ |
| 2 | `padLang L c` (def) | 填充语言 `{1^{|x|^c} 0 1 x : x ∈ L}` | ✅ |
| 3 | `padWord_append_inj` | 一元前缀 + `01` 分隔的**解码唯一性**（对一元段长度归纳） | ✅ |
| 4 | `padWord_injective` | `padWord c x = padWord c x' ⇒ x = x'` | ✅ |
| 5 | `padWord_length` | `= |x|^c + 2 + |x|` | ✅ |
| 6 | `padWord_length_gt` / `pow_length_le_padWord` | 严格变长 / `|x|^c ≤ |padWord|` | ✅ |
| 7 | `padWord_length_poly` | `c ≥ 1 ⇒ |padWord c x| ≤ 3(|x|+1)^c`（**归约的数值侧**） | ✅ |
| 8 | `padWord_mem_padLang` | `padWord c x ∈ padLang L c ↔ x ∈ L`（**归约，语言层**） | ✅ |
| 9 | `padLang_eq_image` | `padLang L c = padWord c '' L` | ✅ |
| 10 | `padLang_mono` / `padLang_inj` | 单调 / **单射**（填充不丢信息） | ✅ |
| 11 | **`padLang_ssubset`** | `L ⊊ L' ⇒ padLang L c ⊊ padLang L' c`（**严格**序嵌入） | ✅ |
| 12 | `padLang_empty` / **`padLang_ne_univ`** | `padLang ∅ = ∅` / `padLang univ ≠ univ` | ✅ |
| 12b | `padLang_union` / `padLang_inter` | 填充是类格的（有限）**并/交嵌入** | ✅ |
| 13 | `PadLift A c` (def) | **机器义务①**：`L ∈ PSPACE^A ⇒ padLang L c ∈ PSPACE` | 具名 |
| 14 | `PadReduce A c` (def) | **机器义务②**：`padLang L c ∈ P^A ⇒ L ∈ P^A` | 具名 |
| 15 | **`pspaceOracle_subset_p`** | 第 3 条：`hPS` + ① + ② ⇒ `PSPACEWith A ⊆ OracleP A` | ✅ 装配 |
| 16 | `mem_oracleP_of_pad` / `mem_oracleP_of_padLang_mem_PSPACE` | 逐语言 / 「只差 `padLang L c ∈ PSPACE`」的最细版 | ✅ |
| 17 | **`collapse_of_padding`** | 第 4 条：`hPS` + ①② + `NP^A ⊆ PSPACE^A` ⇒ `P^A = NP^A` | ✅ 装配 |
| 18 | `oracleNP_subset_pspaceWith_of_parts` / `collapse_of_padding_slice` | 把 `NP^A ⊆ PSPACE^A` 拆成 `P^A` + 切片两块 | ✅ |
| 19 | `PadClosurePSPACE c` (def) | `PSPACE` 的填充闭包（**解析机 + 重入 `s`**，无 oracle、无嵌套） | 具名 |
| 20 | **`padLift_of_interp`** | `A ∈ PSPACE` + `SpaceInterp A` + `PadClosurePSPACE c` ⇒ `PadLift A c`（§4 审计的机检形态） | ✅ |
| 20b | `padLift_of_pspaceWith_subset_pspace` | 弱形式：直接给 `PSPACE^A ⊆ PSPACE` + `PadClosurePSPACE c` 也行 | ✅ |
| 21 | `pspace_subset_oracleP_of_pspaceWith` | `PSPACE^A ⊆ P^A` ⇒ `PSPACE ⊆ P^A`（说明 `hPS` 是**弱**前提） | ✅ |

`11`、`12` 是**防自欺守卫**：`padLang` 既严格单调又单射、还不把 `univ` 变成 `univ`
⇒ 「把 `PSPACE^A` 定义成 `PSPACE` 顶过去」在本文件里没有落脚点。

---

## 2. `PSPACE^A` 用的是哪个定义

**仓库既有的 `OracleInPSPACE.PSPACEWith A`**（`PvsNP/OracleInPSPACE.lean:341`，L11 交付）：

```
PSPACEWith A = { L | ∃ k m (M : OTM (Fin k) (Fin m)) (d : ℕ),
                 ∀ x, x ∈ L ↔ OAcceptsInSpace M A x (|x|^d + d) (configCount k m (|x|^d + d)) }
```

是 `OAcceptsInSpace` + `orun` 的**真实形状**（不是 `PSPACE` 换个名字）。两点如实记：

* `OAcceptsInSpace M A x S T = (末态 = accept) ∧ ∀ t ≤ T, (orun A t (oinit x)).cfg.space ≤ S`
  —— 空间只卡**带子**（`Cfg.space`），`OCfg.buf`（询问缓冲）**不在** `S` 里。
  即形式化允许「多项式带空间 + 指数长询问」，比教科书 `PSPACE^A` 略强。
  这对填充不致命（`PadLift` 里询问仍要就地算出来，长询问只让义务更贵），
  但**将来若要贴教科书口径**，得给 `buf` 也加长度界。
* 步数预算是 `configCount k m S = 2^{O(S)}`（多项式空间的配置数）⇒ 这是
  「**多项式空间、指数时间**」的类。仓库 `OSliceGlue`/`FinalAssembly` 一直用这个口径，
  本文件沿用，未另造。

---

## 3. 为什么第 3 条不能「只要 `PSPACE ⊆ P^A`」（**重要**）

### 3.1 一般命题是假的

取 `A := TQBF ⊕ E`（用 tag 把两半分开；`E` 是随机集）。

* `P^A ⊇ P^{TQBF} = PSPACE` ⇒ 前提 `PSPACE ⊆ P^A` **成立**。
* `L_E := { x | ∃ y, |y| = |x| ∧ E(y) = 1 } ∈ NP^E ⊆ PSPACE^E ⊆ PSPACE^A`
  （多项式空间里枚举 `2^{|x|}` 个串，逐个问 `E` —— 空间只要 `|x|` 位计数器）。
* 但 `L_E ∉ P^A`：`P^{TQBF⊕E}` 是**多项式时间**机器，对 `E` 最多问**多项式**次，
  在 `2^{|x|}` 个串里搜不到针（`TQBF` 那半只回答公式问题，帮不上 `E`）。

⇒ `PSPACE ⊆ P^A` 与 `PSPACE^A ⊄ P^A` **可以同时成立**。这条推论不能要。

> 推论给主线的判断：**「BGS 原证走填充」这条前提不成立**。
> BGS 坍缩侧的实质内容是 `NP^{PSPACE} ⊆ PSPACE`（在多项式空间里枚举证书 —— 就是仓库
> `Collapse.exists_slice_space_decider` 的那条 `sorry`），**不是** `PSPACE^A ⊆ P^A`。
> 对 `A = upspaceOracle` 要多一层 `A ∈ PSPACE`，那时
> `NP^A ⊆ PSPACE^A ⊆ PSPACE ⊆ P^A` 就走通了 —— 这条路是既有的 `CollapseAssembly`，
> **不需要填充**。

### 3.2 填充路到底贵在哪（机检：`padLift_of_interp`）

`PadLift A c` 可拆成三块，缺一不可：

| 拼料 | 是什么 | 仓库现状 |
|---|---|---|
| `oracleLang A ∈ PSPACE` | `A` 的询问能在多项式空间里答 | `A = upspaceOracle` 时**也需要**（= 通用模拟机，L11 的 `CodeQuerySim`） |
| `SpaceInterp A` | `PSPACE^A ⊆ PSPACE` 的嵌套解释器 | **缺口**（`OracleInPSPACE.lean:423` 具名，无机器） |
| `PadClosurePSPACE c` | 解析 `1^m 0 1 x`、验 `m = |x|^c`、重入 `s` | **缺口**，但**不含**嵌套（纯拼装） |

⇒ **填充 = 既有缺口 + 一台解析机**，严格更贵。所以：
若目标是 `bgs_collapse : ∃ A, P^A = NP^A`（`Collapse.lean`），
**最短路径仍是 `exists_slice_space_decider`（`NP^{PSPACE} ⊆ PSPACE`）**：
那是一条「枚举证书 + 复用 `W` 的判定机」的机器，语义 3 行、机器几百行；
而填充路要多付一台解析机 + 一层嵌套。

### 3.3 `PadReduce` 缺什么（第 4 条的另一半）

`PadReduce A c` = 「`padLang L c ∈ P^A ⇒ L ∈ P^A`」，即一台**多项式时间归约机**：
`x ↦ 1^{|x|^c} 0 1 x` 再串上 `padLang L c` 的判定机。零件都在仓库里：

| # | 缺什么 | 现有零件 | 估计 |
|---|---|---|---|
| R1 | 数 `|x|` + 算 `|x|^c` 并写出 `1^{|x|^c}` | `HornerIter.accK`（`accK n 0 1 = n^k`，`ExactPrinter.accK_pow_one` 已证）+ `runK_run` 落点 | 300–500（要包成一台 `Fin` 机器） |
| R2 | 抄 `x` 到分隔符后 + 发 `[false,true]` | `Chain1.chain_emit_bits`（`|ys| → 1^{|ys|} 0 1 ys`）、`CodeEmit` | 100–250 |
| R3 | 串接 `padLang L c` 的判定机（`oseq`） | `TM.seq` / `OSeqProof.run_oseq` | 100–200 |

合计 **500–950 行**。**R1 是硬骨头**（`runK_run` 是函数级迭代、`tmplReemit` 步数按输入刻，
见 `NOTES_L9B_PRINTER.md` §3 B-α 同一处坑）。

---

## 4. 交接口径（对交接卡逐条）

| 卡条目 | 状态 | 落点 |
|---|---|---|
| 1 `padLang`：`{x#^{|x|^c}}` | **✓ 做了**（前缀一元段写法 `1^{|x|^c} 01 x`，因 `List Bool` 无保留符，前缀才可唯一解码） | `padWord` / `padLang` / `padWord_injective` |
| 2 `padLang_in_PSPACE` | **⚠ 只有条件式**：`PadClosurePSPACE c ⇒ (L ∈ PSPACE ⇒ padLang L c ∈ PSPACE)`（`PadClosurePSPACE` 即解析机义务） | `PadClosurePSPACE`、`padLift_of_interp` |
| 3 `pspaceOracle_subset_p` | **✓ 装配成 / ✗ 前提只许 `hPS` 做不成**（§3.1 反例；§3.2 义务） | `pspaceOracle_subset_p`（`hPS` + `PadLift` + `PadReduce`） |
| 4 `collapse_of_padding` | **✓ 装配成**：`hPS` + 两条义务 + `NP^A ⊆ PSPACE^A` ⇒ `P^A = NP^A` | `collapse_of_padding`、`collapse_of_padding_slice` |
| 5 `NOTES_L14_PADDING.md` | ✓ | 本文件 |

按任务书的「前提只许一条」判：**第 3 条未达标**（差两条机器义务，且其中一条可证不可去
—— §3.1 反例）；**第 4 条同样差这两条 + `NP^A ⊆ PSPACE^A`**。

---

## 5. 施工记录

* 只新增 `PvsNP/Padding.lean` + 本 NOTE；未改任何已存在 `.lean`。
* 为让 `import PvsNP.OracleInPSPACE` 能过，跑了 `lake build PvsNP.OracleInPSPACE`
  （该模块 `.olean` 原本缺席；只编这一个，未跑全量 `lake build` / `tools/gate.sh`）。
* 编译告警只有 mathlib 本地改动提示（非本文件问题）。
* 走过的两个 Lean 坑（记给后手）：
  1. `Set.Subset` 的变量是**隐式**绑定（`∀ ⦃a⦄, a ∈ s → a ∈ t`）⇒ 写 `h hx`，不是 `h x hx`；
  2. `Nat.le_self_pow {n} (h : n ≠ 0) (a)` 的参数顺序、`Nat.pow_le_pow_left {n m} (h : n ≤ m) (i)`、
     `Nat.pow_le_pow_right {n} (hn : 0 < n) {i j} (h : i ≤ j)` —— 本文件 §1.2 已按这三个真签名写。
