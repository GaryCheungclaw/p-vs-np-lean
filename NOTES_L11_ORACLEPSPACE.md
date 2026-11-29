# L11 · `codeOracle2 ∈ PSPACE` —— 交付与缺口清单

文件：`PvsNP/OracleInPSPACE.lean`（464 行，EXIT=0，零 sorry/admit，
公理 ⊆ {propext, Classical.choice, Quot.sound}，`#print axioms` 已列在文件末尾）。
未改任何已存在 `.lean`。

## 五条交付

| # | 名字 | 状态 |
|---|---|---|
| 1 | `spaceAcceptDecidable`（+ `acceptsInSpace_iff_bounded`、`acceptsInSpace_stable_from_repeat`、`counterBits_le`）| ✅ 无条件 |
| 2 | `spaceAccept_in_PSPACE`（+ `simCells`、`simCells_poly`） | ✅ 无条件 |
| 3 | `codeOracle2_in_PSPACE` | ⚠️ **条件式**：`CodeQuerySim → codeOracle2Lang ∈ PSPACE`；另有无条件**等价** `codeOracle2_mem_PSPACE_iff_CodeQuerySim`（⟺ 那台机器存在） |
| 4 | `pspaceOracle_eq_pspace` | ⚠️ **条件式**：`oracleLang A ∈ PSPACE → SpaceInterp A → PSPACE^A ⊆ PSPACE`（另给无条件反向 ↑） |
| 5 | `NOTES_L11_ORACLEPSPACE.md` | ✅ 本文件 |

## 1. 判定：短跑/撞重复（不做满 `configCount`）

* `acceptsInSpace_iff_bounded`：`acceptsInSpace = true ↔ ∃ t ≤ configCount k m S,
  acceptsInSpaceBound z S t = true`。这是**有界搜索**（可数、可停）的形状。
* `spaceAcceptDecidable`：上面那个有界存在式的 `Decidable` 实例（`decidable_of_iff`）。
* `acceptsInSpaceBound_stable_of_repeat`：`i < j`、`run i = run j`、第 `j` 步未停机、
  前 `j` 步不超空间 ⇒ **从第 `j` 步起答案恒定**（周期 `p = j-i`，`i+r < j` 处不可能是 `accept`）。
* `acceptsInSpace_stable_from_repeat`：装成 `∃ j ≤ configCount, ∀ t' ≥ j, 答案(t') = 答案(j)`
  —— 三种情形（超空间→恒 false；已停机→`mono_time`；未停机→`exists_repeat_run` + 上面那条）。
* `counterBits_le`：数到 `configCount k m S` 只需 `k + S + S(m+1) + 3` 位
  （由 `configCount_le_two_pow` + `Nat.log_lt_iff_lt_pow`）。

## 2. 空间指数：**2**（查询串长）

`simCells k m S = S·(log₂(m+1)+1) + (log₂ configCount + 1) + (log₂(k+1)+1) + 4`
（配置按符号位、计数器**按位**、状态按位）。

* `simCells_poly`：`k, m, S ≤ n ⇒ simCells ≤ 8(n+1)²`（常数 8，见下注）。
* `spaceAccept_in_PSPACE`：`∃ C, ∀ s z S, simCells s.k s.m S ≤ C·(|codeQuery s z S|+1)²`，
  `C = 8`。用的是新补的 `codeQuery_k_le` / `codeQuery_m_le`（`k,m` 也 `< |w|`）
  + 既有 `codeQuery_budget_lt_length`（`S < |w|`）。

> 常数为什么是 8 而不是 6：中间估计 `n(n+1) + (2n + n(n+1) + 3) + (n+1) + 4 = 2n²+5n+8`，
> 在 `n = 0` 时略超 `6(n+1)²`（=6）。取 8 对所有 `n` 成立（`6n²+11n ≥ 0`）。
> **指数不变：2。**

## 3. `codeOracle2_in_PSPACE`：诚实的形状

**无条件成员资格没有证出来，也没有假装证出来。** 本文件把它钉成一条**等价**：

```
codeOracle2_mem_PSPACE_iff_CodeQuerySim :
  codeOracle2Lang ∈ PSPACE ↔ CodeQuerySim
```

`CodeQuerySim` = 存在 `(k, m, U, d)`：
(i) 对**所有** `s z S`，`acceptsInSpace U (codeQuery s z S) (|·|^d + d) = true ↔ acceptsInSpace s.M z S = true`；
(ii) 对**不在像里**的 `w`，`acceptsInSpace U w (|w|^d+d) = false`。

两个方向都证了：`.mp` 把 PSPACE 的见证 `s₀` 直接当 `U`（用 `codeOracle2_codeQuery` 与
`Bool.eq_false_iff` 处理非像串）；`.mpr` 是 `codeOracle2_in_PSPACE_of_sim`（`codeQuery_inj`
的唯一性没必要用 —— `codeOracle2_iff` 的分解加上 `hin` 的反向就够了）。

⇒ **`∈ PSPACE` 与「那台通用空间模拟机」是同一件事**。这台机器与本仓库已有的
`DeciderExists.UniversalSpaceSim`、`SpaceQuery2.OraclePSimObligation` 是同一个缺口
（解析 `codeTail` 里的 `Nat` 编码 + 表驱动单步 + 空间账，即「解释器」物理工程，
`NOTES_L6_PSPACE.md` 估 900–1800 行）。所以第 3 条的**无条件**版本在本框架里 = 造那台机器。

## 4. `pspaceOracle_eq_pspace`

框架没有 `PSPACE^A`，本文件补 `PSPACEWith A`（`OAcceptsInSpace` 形状：

    ∃ k m (M : OTM (Fin k) (Fin m)) d, ∀ x, x ∈ L ↔
      OAcceptsInSpace M A x (|x|^d + d) (configCount k m (|x|^d + d))

* `pspace_subset_pspaceWith`：**无条件**，`PSPACE ⊆ PSPACE^A` 对**任意** `A`。
  构造 `plainOTM M`（同 `k,m`，`ask := M.reject` —— `ostep` 先查 `halted`，
  所以 `reject` 永远走不到 `ask` 分支；`wr ≡ none` ⇒ 缓冲恒空）。
  `plainOTM_orun : orun A n ⟨c, []⟩ = ⟨M.run n c, []⟩`（对 `c` 归纳）。
* `pspaceOracle_eq_pspace`：`oracleLang A ∈ PSPACE → SpaceInterp A → PSPACEWith A ⊆ PSPACE`。
  唯一机器义务 `SpaceInterp A`（嵌套解释器：空间有界的 oracle 机 + `A` 的判定器 ⇒ 普通
  `SpaceDecider`）—— 与 `UniversalSpaceSim` 同类缺口，故**写进前提**，不写假定理。
* `query_answer_cells_of_memPSPACE`：`hA` 给出指数 `dA`，回答长度 `≤ n` 的查询需
  `simCells kA mA (n^dA+dA) ≤ 8(n^dA+dA+1)²` 格 ⇒ 嵌套一层指数 `2·dA`；
  再套外层 `S = n^d+d` 即 `2·d·dA` 级（数值部分全无条件，只有「编译成一台机器」是缺口）。

## 剩下什么（按优先级）

1. **通用模拟机**（一次补上，第 3、4 条同时变无条件）：`CodeQuerySim` 的 `(k,m,U,d)`。
   最短可验收的片段：`U` 只做 `S = 0/1` 也可先验证接口；完整版 = `NOTES_L6_PSPACE.md` 的
   「clocked 解释器」。
2. `SpaceInterp A`：在 1 之上多一层 oracle 调用替换（把 `ostep` 的 `ask` 分支换成跑 1 的机器）。
3. 若走 `tableOracle`（`SpaceQuery2`）路线，等价缺口是 `OraclePSimObligation tableOracle`，
   三条路是同一台机器。
