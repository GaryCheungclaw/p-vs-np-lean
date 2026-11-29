# NOTES · L16 · `NP^A ⊆ PSPACE^A`（`PvsNP/NPOracleInPSPACE.lean`）

日期：2026-11-29 21:2x–22:0x ｜ 规矩：不改任何已存在 `.lean` ｜ 595 行 ｜ **EXIT=0，零 error、零 sorry**
公理：`propext / Classical.choice / Quot.sound`（`#print axioms` 全部通过）。

---

## 0. 用了哪个 `NP^A` 定义（先自查的结论）

`grep -rn "Nondet\|NDTM\|OracleNP\|OracleP\b" PvsNP/*.lean` 的结论：

* 仓库**没有**非确定机（`NOTES_L7_CERT.md` 已钉死这条）。
* `NP^A` = `PvsNP.OracleNP A = OracleP A ∪ OracleNPSlice A`（`Relativization.lean:152`），
  其中 `OracleNPSlice A = {L | ∃ W ∈ OracleP A, ∃ q, ∀ x, x ∈ L ↔ ∃ y, |y| = q.eval |x| ∧ y ∈ W}`。
* `PSPACE^A` 已存在：`PvsNP.PSPACEWith A`（`OracleInPSPACE.lean`，L11 补的），
  形状是 `OAcceptsInSpace M A x (|x|^d+d) (configCount k m (|x|^d+d))`。
  **本文件没有**把 `PSPACE^A` 定义成 `PSPACE`，也没有重新定义 `NP^A`。
* 本文件只在 §1 补了一台 `NOTM`（非确定 oracle 机，路径语义），**只**为了写下
  「非确定路径 → 空间搜索」这条引理（§3–§4）；它不参与 `OracleNP` 的定义。

---

## 1. 交付清单（逐条对账）

| 要求 | 定理 | 状态 |
|---|---|---|
| ① 写清 `NP^A` / `PSPACE^A` | 见 §0；代码里直接引用 `OracleNP` / `PSPACEWith` | ✅（不重定义） |
| ② `ndPath_to_space` | `PvsNP.ndPath_to_space` | ✅ **无条件** |
| ③ `npOracle_subset_pspaceOracle` | `PvsNP.npOracle_subset_pspaceOracle` | ⚠️ **条件式**：吃 `NPSliceSearchWith A` |
| ③a `P^A ⊆ PSPACE^A`（③ 的一半） | `PvsNP.oracleP_subset_pspaceWith` | ✅ **无条件**（新证） |
| ④ `p_eq_np_of_pspace_subset_p` | `PvsNP.p_eq_np_of_pspace_subset_p` | ⚠️ 前提**不止** `PSPACE ⊆ P^A`（见 §5） |

### §2 空间账（无条件）
`OTM.ostep_space_le`（答/停/走三分支，格数至多 +1）、`orun_space_le`（`≤ 初格局 + t`）、
`oinit_space`（`≤ |x|+1`）、`orun_eq_of_halted_le`（停机后冻结）。

### §3 DFS = 只留一条路径（无条件）
* `dfsGo_iff`：**正确性**。`dfsGo` 返回 `true` ⟺ 存在长度 ≤ 剩余深度的接受路径。
  两个方向都证了 —— 所以 DFS 不是「启发式」，是等价。
* `dfsGo_w_irrel`：在手的路径 `w` 不参与判定（只是记账）。
* `dfsPeak_le`：**空间账**。从 `(w,c)` 出发、剩余 `t` 步，任何时刻
  `路径长度 + 当前带长 ≤ |w| + space(c) + t`（路径至多 +1/层，格局至多 +1/步）。
  这就是「不复制整棵树」的机器可检验形式。

### §4 `ndPath_to_space`（无条件）
存在长度 ≤ `T`、全程格数 ≤ `S` 的接受路径 ⇒
DFS 在 `T + S + 1` 格记忆内找到它（`dfsGo = true`），且见证满足 `|w| + space ≤ T+S`，
搜索峰值 `≤ |x| + 1 + T`。**整条引理不出现 `2^T`** —— 候选数是时间侧的，DFS 不存它。

### §5 `oracleP_subset_pspaceWith`（**无条件**，本文件的主要新证）
同一台机、同一个 oracle、同一字母表：`d = p.eval 1 + p.natDegree + 5` 时
* `p.eval |x| ≤ configCount k m (|x|^d+d)`（`Nat.lt_two_pow_self` + `k,m ≥ 1`）；
* 全程格数 `≤ |x| + 1 + p.eval |x| ≤ |x|^d + d`（`eval_add_le_pow_add`）。
**不需要**解释器。（`eval_add_le_pow_add` 是 `n+1+p.eval n ≤ n^d + d` 的显式档，
取 `d = p.eval 1 + p.natDegree + 5`，n=0/1/≥2 三段。）

### §6 切片那一半：精确的机器义务
```lean
def NPSliceSearchWith (A) : Prop :=
  ∀ W q, W ∈ OracleP A → ∃ k m (M : OTM (Fin k) (Fin m)) d, ∀ x,
    (∃ y, y.length = q.eval x.length ∧ y ∈ W) ↔
      OAcceptsInSpace M A x (|x|^d+d) (configCount k m (|x|^d+d))
```
`oracleNPSlice_subset_pspaceWith`（纯组装）+ `npOracle_subset_pspaceOracle`
（`P^A` 半边用 §5，切片半边用义务）。

**数学上不缺东西**（§3–§4 就是全部内容），缺的是**机器**：一台 PSPACE^A 机把
「`2^m` 个候选逐个内联跑 `M_W`」落成带子上的循环。这就是 `NOTES_L7_CERT.md` /
`NOTES_L8_CERTENUM.md` 记的那条工程线（`certEnum` 序列 + 字母表桥 + 通用解释器），
L8 记录里自己估 1500–3000 行。**L16 没有**用 sorry 假装它，也没有把义务写成假定理。

---

## 5. ⚠️ 关键发现：`PSPACE ⊆ P^A` **单独**推不出 `P^A = NP^A`

终检定原本的链是「`PSPACE ⊆ P^A` + `NP^A ⊆ PSPACE^A` ⇒ `P^A = NP^A`」。
这条链**缺一环**：还需要 `PSPACE^A ⊆ P^A`。

`P^A ⊆ NP^A ⊆ PSPACE^A` 是定义 + §5/§6；要让 `NP^A ⊆ P^A`，必须把 `PSPACE^A` 关回 `P^A`。
而 `PSPACE ⊆ P^A` **不给**这一环，理由不是技术性的，是**计数**：

* `PSPACE^A` 的机器空间 `n^d` ⇒ 运行步数可到 `2^(n^d)`，可能问**指数多个**不同查询；
* `P^A` 是多项式**时间** ⇒ 至多问多项式多条查询；
* 所以 `P^A` 无法在多项式步内复现那次运行（除非 `A` 本身有结构）。

`PSPACE ⊆ P^A` 只说「PSPACE 里的语言能在 `P^A` 里算」（`PSPACE = P^A` 的初等对象层面），
**不**说 `A ∈ PSPACE`；而 `A ∉ PSPACE` 完全可以（这时 `PSPACE^A ⊄ PSPACE`，更谈不上 `⊆ P^A`）。
真实 BGS 里那一步是「`P^A = PSPACE` ⇒ `A ∈ P^A = PSPACE` ⇒ `PSPACE^A = PSPACE`」，
用的是 `P^A ⊆ PSPACE`（即 `A` 可被 PSPACE 机自己回答 = 解释器义务）**加** `A ∈ PSPACE`。

所以本文件给两种诚实形式：

1. `p_eq_np_of_pspace_subset_p (_hPS) (hSeg : PSPACE^A ⊆ P^A) (hNP : NP^A ⊆ PSPACE^A)`：
   纯包含传递，不碰切片。
2. `p_eq_np_of_pspace_subset_p_of_oracle_memPSPACE (hPS) (hA : A 的语言 ∈ PSPACE) (hI : SpaceInterp A) (hNP)`：
   `hSeg` 由 L11 的 `pspaceOracle_eq_pspace hA hI : PSPACE^A ⊆ PSPACE` 复合 `hPS` 供给。

**给终检定的建议**（最短诚实链）：
`PSPACE ⊆ P^A` + `A ∈ PSPACE`（或直接 `OracleP A ⊆ PSPACE`）+ `SpaceInterp A` +
`NP^A ⊆ PSPACE^A`（本文件，剩 `NPSliceSearchWith` 一台机） ⇒ `P^A = NP^A`。
把「只要两条」写进终稿会是一条**假的**链，先别这么写。

---

## 6. 还剩什么（按代价排序）

1. **`NPSliceSearchWith A`**（唯一真缺口）：证书枚举 + 内联验证器拼成一台
   `OTM (Fin k) (Fin m)`。复用 L8 的 `certEnum_halts_space` / `certEnum_accepts_iff_exists_reject`
   与 L7 的 `askDecider`；难点仍是 `M_W` 的通用解释器（`UniversalSpaceSim` 同款）。
2. `SpaceInterp A`（L11 留下的缺口，同上一个解释器）。
3. 若 1 落地，`npOracle_subset_pspaceOracle` 自动变成无条件；`p_eq_np_of_pspace_subset_p`
   仍需 §5 的第 2 条前提（不是切片问题，是 `PSPACE^A` 的封闭性问题）。

## 7. 复现

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/NPOracleInPSPACE.lean   # EXIT=0，零 error / 零 sorry
```
