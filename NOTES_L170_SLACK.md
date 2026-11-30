# NOTES_L170 · `InlineSimSpecB` 接口锁形（常数松量 + `s.d` 约束）

产出：`PvsNP/InterpBSlack.lean`（新文件，**未改任何已存在 `.lean`**），
gate：`nice -n 10 lake env lean PvsNP/InterpBSlack.lean` → **EXIT=0**，
`#print axioms` 全部只有 `[propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**。

---

## 1. 段 2 要用的峰值界：`peak_space_poly_slack`

```lean
theorem peak_space_poly_slack (sA : SpaceDecider) (d c : ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) + c ≤ n ^ e + e
```

- **`c` 是任意常数松量**（块间边界 O(1)、外层用量差、`simCells` 的 `+4` 管不到的那截）。
- 做法：`exists_pow_add_bound_slack (q) (c)` = 对 `q + C c` 重跑
  `Growth.exists_pow_add_bound`（`ℕ[X]` 的 `n^D + D` 上界对加常数封闭）。
  剩下与 `peak_space_poly` 逐行同形。
- **一致性**：`peak_space_poly_of_slack` 用 `c = 0` 反推出原版 `peak_space_poly`
  ⇒ 松量版是**严格加强**，可以整体替换原版使用，**上游 `SpaceInterp.lean` 不用动**。

⚠️ 实现坑（给后面照抄的人）：goal 里出现 `0 ^ d`（`d` 是变量）时 `omega`
会**假失败**（`0^d` 被它当非线性项处理）。解法：`set Z : ℕ := (0^d+d)+askCells sA (0^d+d)`，
让 `Z` 变成原子；指数单调那步别用 `omega`，用
`le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))`。

## 2. `s.d = e` 能不能放宽：**能，而且下游根本不需要它**

三种形状（都定义在 `InterpBSlack.lean`）：

| 名称 | 结论部分 | 与本仓库关系 |
|---|---|---|
| `InlineSimSpecB`（已存在，`PSPACEWithB.lean:452`） | `∃ s, s.d = e ∧ ∀x, A ↔ acceptsInSpace s.M x (n^s.d+s.d)` | 最紧 |
| `InlineSimSpecB_le`（新） | 同上，但 `s.d ≤ e` | 中间 |
| `InlineSimSpecB_weak`（新） | `∃ s, ∀x, …`（**不约束 `s.d`**） | **= `SpaceInterpB` 的形状** |

已证蕴含链（零 sorry）：
- `InlineSimSpecB_imp_le : InlineSimSpecB → InlineSimSpecB_le`（`le_of_eq`）
- `InlineSimSpecB_le_imp_weak`、`InlineSimSpecB_imp_weak`
- **反方向 `le ⇒ eq` 需要一个「空间垫高」机**（把声明参数从 `s.d` 抬到恰好 `e`、
  行为不变）：仓库没有。只给了**条件版**
  `inlineSimSpecB_le_imp_eq_of_pad (pad : ∀ s e, s.d ≤ e → ∃ s', s'.d = e ∧ 行为等价)`。
  **这不是缺口，因为不需要**——见下。

### 关键事实：下游丢掉了 `s.d = e`

- `SpaceInterpB` 的定义（`PSPACEWithB.lean:423`）**本身就没有** `s.d = e` 约束；
- `spaceInterpB_of_memPSPACE` 里 `obtain ⟨s, _hsd, hs⟩` 直接把 `s.d = e` 扔了。
- 本文件复核：`spaceInterpB_of_memPSPACE_weak : A ∈ PSPACE → InlineSimSpecB_weak → SpaceInterpB A`
  （与 `spaceInterpB_of_memPSPACE` 逐字同形，只是 hSim 用弱形）。零 sorry。

**⇒ 段 2 的机器义务应写成 `InlineSimSpecB_weak` 形状**：
只要造出「空间 `≤ n^e + e` 的模拟机」，**不必把声明参数凑成恰好 `e`**，也不用证明垫高引理。

## 3. 段 2 直接抄的接口（写死）

```lean
-- 峰值界（带松量，段 2 的 hpeak 由它供给）
obtain ⟨e, he⟩ := peak_space_poly_slack sA d C   -- he : ∀n, (n^d+d)+askCells sA (n^d+d)+C ≤ n^e+e
-- 机器义务（弱形；s.d 自由）
hSim : InlineSimSpecB_weak
-- 收尾
exact spaceInterpB_of_memPSPACE_weak hA hSim
```

- 段 2 若要沿用 `PSPACEWithB.lean` 里的 `InlineSimSpecB` 原名，只需换
  `s.d = e` → `s.d ≤ e` 或删掉（`InlineSimSpecB_imp_weak` 保证旧版能喂新接口）。
- `C` 取多少：段 2 布局里数清「块间边界 + 外层用量差」的常数上限（目前看是
  `askCells` 之外一个独立常数，与 `n` 无关），直接传给 `peak_space_poly_slack` 的 `c`。

## 4. 需不需要动上游？

**不需要。**
- `SpaceInterp.lean`：`peak_space_poly` 保持原样；松量版 `c = 0` 蕴含它（`peak_space_poly_of_slack`）。
- `PSPACEWithB.lean`：`InlineSimSpecB` 保持原样（它蕴含 `_le` / `_weak`）。
- 唯一「上游缺口」是**空间垫高引理**（`pad`），但段 2 走弱形就绕过了它。
  若将来想严格化到 `s.d = e`，再补 `pad`（需要一台「声明参数可抬、行为不变」的
  包装机 `SpaceDecider`，估计 50–150 行）。
