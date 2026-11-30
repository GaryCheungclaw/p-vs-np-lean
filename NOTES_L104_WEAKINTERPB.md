# L104 · `hInterpB` 的弱形式 —— 判定报告

日期：2026-11-30 · 只读侦察 + 一条机检装配（新增 `PvsNP/InterpBWeak.lean`，**未改任何已存在 `.lean`**）

---

## 0. 一句话结论

| 项 | 判断 |
|---|---|
| `collapse_d1` 实际用到 `hInterpB` 的哪一条 | **只用到一条**：`PSPACEWithRunB A ⊆ PSPACE`（= `pspaceWithRunB_subset_pspace_of_interpB P.hInterpB`），再被**免费的** `hPS` 送到 `⊆ OracleP A`。而**喂进这条的语言只有切片语言** `sliceOf W q`（`W ∈ P^A`）——`OracleNP A` 的另一支 `OracleP A` 根本不用 interp。 |
| 有没有「已能证、又够用」的弱形式 | **没有**。三候选：一条**够用但没证**（`SpaceInterpSlice`）、一条**弱但不够用**（`SpaceInterpBud`）、一条**换皮**（类关系合并）。 |
| 推荐 | **不换前提**；(1) `SpaceInterpSlice` 只作为「装配已通」的记录，不当新前提用。见 §5。 |
| 有没有实打实的收益 | 有两点：① 机检证明「切片级弱形式**确实**能走完 `collapse_d1`」，② `SpaceInterpSlice` **逃开** L102 的 no-go（它不显然 ⇒ `A ∈ PSPACE`）。 |

机检（`lake env lean PvsNP/InterpBWeak.lean`）：

```
EXIT=0
'PvsNP.spaceInterpBud_of_spaceInterpB' depends on axioms: [propext]
'PvsNP.spaceInterpSlice_of_interpB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.oracleNPSlice_subset_oracleP_of_interpSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.oracleNP_subset_oracleP_of_interpSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.collapse_d1_interpSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 1. `collapse_d1` 里 `hInterpB` 的逐字位置

```
collapse_d1 (hd) (hInterpB) (sel) (hNP) (hBufBdd) : OracleP codeOracle2 = OracleNP codeOracle2
 └ collapse_of_premises' (premises_of_d1 …)
    └ Set.Subset.antisymm (OracleP_subset_OracleNP A)                      -- 平凡
        (Set.Subset.trans (npOracle_subset_pspaceWithB_of_premises P)       -- NP^A ⊆ PSPACE^A_B
                          (pspaceWithB_subset_oracleP_of_premises P))       -- PSPACE^A_B ⊆ P^A
 └ pspaceWithB_subset_oracleP_of_premises P =
     trans (free_globB_subset_runB A)                                   -- 免费
      (trans (pspaceWithRunB_subset_pspace_of_interpB P.hInterpB)       -- ★ hInterpB 唯一入口
             P.hPS)                                                     -- 免费（`hd` 下）
```

**三点确认**：

1. **不是整句 `SpaceInterpB` 被消费**，而是它唯一一步推论 `PSPACEWithRunB A ⊆ PSPACE`
   （`PSPACEWithB.lean:429`）。`spaceInterpB_iff_subset` 说明二者等价，所以「在类关系层面」
   没有弱化余地。
2. **`hInterpB` 必须覆盖的语言，实际只有切片语言**：`collapse_of_premises'` 的第二半虽写成
   类包含 `PSPACEWithB A ⊆ OracleP A`，但真正送到它手上的 `L` 只来自
   `npOracle_subset_pspaceWithB_of_premises`：
   - `L ∈ OracleP A` 那一支：**不需要** interp（目标是 `L ∈ OracleP A`，它本来就在）；
   - `L ∈ OracleNPSlice A` 那一支：`L = sliceOf W q`（`W ∈ P^A`），机器是 `(sel W q).M`，
     预算见证是 `hBufBdd W q hW`。
3. ⇒ 「`hInterpB` 替掉的是哪一步」= **切片支上 `sliceOf W q ∈ PSPACEWithB` 之后那一步
   `→ PSPACE`**。要换前提就换这里，其余（`hPS`、`OracleP ⊆ OracleP`）不动。

---

## 2. 三候选

| # | 陈述 | 是否可证 | 是否够用 | 逃 L102 no-go |
|---|---|---|---|---|
| **1** `SpaceInterpSlice A` | `∀ W q, W ∈ OracleP A → sliceOf W q ∈ PSPACE` | **无现成件**（与 `hInterpB` 同一缺口，只是域小得多） | **够**（机检 `collapse_d1_interpSlice`） | **是** |
| **2** `SpaceInterpBud A` | 同 `SpaceInterpB`，但只对 `BufBudgetRun M A d` 的机器 | 无 | **不够**（`PSPACEWithRunB` 不带预算见证 ⇒ 推不出 `⊆ PSPACE`） | **否** |
| **3** `PSPACEWithRunB A ⊆ OracleP A` | 把 `hInterpB ∘ hPS` 两段合成一条类关系 | 无 | 够 | 是 |

**为什么「够用」只有 1 和 3**：`hPS` 只在 `PSPACE` 这一层起作用，所以中间站只能是
`∈ PSPACE`（候选 1）或干脆并进 `∈ OracleP A`（候选 3，= 结论的换皮）。

---

## 3. 逐条细判

### 候选 1 `SpaceInterpSlice`（机检：够用 + 是真弱化）

- **够用**：`oracleNPSlice_subset_oracleP_of_interpSlice`（`OracleNPSlice A ⊆ OracleP A`，
  只用 `hPS` + 候选 1）+ `OracleP ⊆ OracleP` ⇒ `OracleNP A ⊆ OracleP A`
  ⇒ `collapse_d1_interpSlice`。**前提里不再有 `hInterpB`**，只剩 `hd` + 候选 1。
- **是真弱化**：`spaceInterpSlice_of_interpB` 证明 `SpaceInterpB A`（配 `hNP`/`hBufBdd`）
  ⇒ 候选 1。所以它不是换名。
- **造价**：仍然要「多带内联模拟 + oracle 应答」——`sliceOf W q` 的见证机就是
  `(sel W q).M`，它查 `A`，而 `A = codeOracle2` 不是 PSPACE。所以**没有现成件**。
- **L102 的 no-go 不适用**：L102 的杀伤链是
  `SpaceInterpB A ⇒ oracleLang A ∈ PSPACEWithRunB`（问一次即可）+ 包含关系。
  候选 1 只谈 `sliceOf W q = {x | ∃ y, |y| = q(|x|) ∧ y ∈ W}`，**碰不到 `oracleLang A`**
  （`∃`-带长度约束的形状 ≠ 成员谓词），所以「任何证明都送出一台通用模拟机」这句话
  对候选 1 不成立。这是候选 1 **唯一实打实的收益**。
- **硬伤（必须写在脸上）**：`d = 1` 下 `PSPACE ⊆ P^A` 是**免费的**
  （`free_pspace_subset_oracleP_d1`）。于是
  `候选 1 + 免费 hPS` ⇔ `OracleNPSlice A ⊆ OracleP A` ⇔ `NP^A ⊆ P^A` 的切片部分。
  **它离结论只隔一层免费的桥。** 所以它「弱化」的是机器域，不是结论地位。

### 候选 2 `SpaceInterpBud`（机检：只证了它是真弱化；不够用）

- `spaceInterpBud_of_spaceInterpB`（一行）：`SpaceInterpB ⇒ SpaceInterpBud`。
- **不够用**：`PSPACEWithRunB` 的成员**不带** `BufBudgetRun` 见证（它是逐运行读法：
  `x ∉ L` 时机器可以爆预算），所以拿不到 `hI k m M d hB` 要的那个 `hB`。
  要改在 `PSPACEWithB` 上用，还得先把 `cfg.state = accept ∧ BufBudgetRun`
  桥成 `OAcceptsInSpaceB`（`spaceB_transfer` 是反方向），又是一段真实工作。
- **逃不掉 no-go**：`oracleLang A` 由「问一次 A」判定，`space + buf ≤ |x| + |x| ≤ |x|² + 2`
  —— **满足预算**。所以候选 2 照样 ⇒ `A ∈ PSPACE` ⇒ 照样要 `CodeQuerySim`。
  **省不了造价。** → 弃。

### 候选 3 类关系合并（弃）

- `PSPACEWithRunB A ⊆ OracleP A` 严格弱于 `hInterpB`（`oracleLang A ∈ OracleP A` 平凡，
  所以不 ⇒ `A ∈ PSPACE`，逃 no-go），但：
  ① 没有任何证明路径（比 `hInterpB` 更难找落点）；
  ② 它就是 `hPS ∘ hInterpB`，在 `d=1` 下与「`PSPACEWithB ⊆ P^A`」几乎同句 —— **换皮风险高**。

---

## 4. 为什么没有「又弱又够、又便宜」的那一条（本轮的实质结论）

链条要的是 `OracleNPSlice A ⊆ OracleP A`。能给 `∈ OracleP A` 的中转只有两条路：

- 经 `PSPACE`（`hPS` 免费）⇒ 前提必须给 `∈ PSPACE`，这就是候选 1，域最小；
- 直接给 `∈ OracleP A` ⇒ 就是候选 3 = 结论换皮。

而候选 1 的证明**必须**消掉对 `A = codeOracle2` 的 oracle 查询，
`A ∉ PSPACE` 未证但也没有已知证明 —— 那台能应答任意 `codeQuery` 的机器就是 `CodeQuerySim`。
**所以弱化只能缩小 `∀` 域，不能绕开那台机器。**

唯一能真省钱的方向不是弱化前提，而是**把 `sel` 具体化**：
一旦 `sel`（`hNP`、`hBufBdd` 的见证）变成定理，interp 需求就从
「`∀ k m M d` 的机族」收成「**一台指名的机器**」——那时才谈得上「专门为它写一台模拟机」，
而不是造通用模拟机。这条才是 L105 该开的活。

---

## 5. 推荐

1. **前提不换**：`BGSPremises` 保持 `hPS / hInterpB / hNP / hBufBdd` 四条。
   `hInterpB` 的定位仍是「与 `UniversalSpaceSimFin` 同一缺口」（L98 结论不变）。
2. `PvsNP/InterpBWeak.lean` 只作**判定证据**留档：它机检了
   「切片级弱形式确实够用」和「强 ⇒ 弱」，不声称弱形式被证。
3. 若将来想动，路线是 **`sel` 具体化**（L105 提案），不是换 `hInterpB`。
4. 任何文档里**不许**写「`hInterpB` 已被弱形式替代」——本文只证明「那一步可以由更小的域供给」。
