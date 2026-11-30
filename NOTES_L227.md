# L227 · `mulVar` 路线接进切片族：`Qfam` → 全量 `q` 差什么（已精确化）

文件：`PvsNP/SliceFamilyMvWiring.lean`（**新增，不改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/SliceFamilyMvWiring.lean` → `EXIT=0`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`（`hornerFrontFamily_of_boolFront` 甚至零公理）；
零 sorry / 零 admit。

## 1. `sliceFamilyCorrectOn_v6c` 的 `Qfam` 精确在哪（任务 1）

```lean
SliceFamilyCorrectOn A {q : ℕ[X] | coeffsOf q = [0, c1]}
  (selW Bof l (HofPin 0 c1) (ctTMOf l hl) (dV6b c1 csp ksp … (b 0)))
```

`Qfam` 限制出现在**三处独立的地方**（不是一处）：

| # | 锁 | 具体 | 本卡 |
|---|---|---|---|
| 1 | **前端族** | `Hof := HofPin 0 c1` 是**常函数**：任何系数表都返回 `HTM c0 c1`；`Station` 只在 `coeffsOf q = [0,c1]` 时成立（`station_pin`） | 精确定义为 `HornerFrontFamily`，语言半接通 |
| 2 | **全局 `d`** | `dV6b c1 …` 是单一常数，靠 `normE` 在族内不变；`SliceFamilyV6` §6 已机检「全局 `d` + `∀q` 的 `hspace` 不可满足」 | 未动（要 `selWD` 逐 `q` 的 `D`） |
| 3 | **数值槽守卫** | `hb` / `hWit` / `hp` 都写成 `coeffsOf q = [0,c1] → …` | 未动 |

新定理 `correctOn_univ_iff`：`Qfam = Set.univ` 的 `SliceFamilyCorrectOn`
**逐字等价**于整条 `SliceFamilyCorrect`；`univ_requires_full`：没有 `SliceFamilyCorrect`，
就没有 `Set.univ` 版。⇒ 锁 1–3 不可能靠「弱化」消掉，只能补真东西。

## 2. 交付（任务 2、3）

| 定理 / 定义 | 内容 | 公理 |
|---|---|---|
| **`mulVarStation_closed`** | **L224 终机的真 `Station`**：`∃ In Out p q, Station (mulPolyPolyEraseFin c cs' b) In Out (fun n => p n+1+q n)` | propext, choice, Quot.sound |
| `HornerFrontFamily` (def) | L73 缺口 A 的**精确形状**：`∃ QH, ∃ Hof : List ℕ → TM QH (Option Bool), ∃ hsteps : List ℕ → ℕ → ℕ, ∀ cs ≠ [], Station (Hof cs) oneEntry (oneEntry ∘ polyEval cs) (hsteps cs)` | — |
| **`accepts_iff_fullQ`** | 给族 ⇒ **全 `q`** 语言半（显式 `Hof`）；比 L52 的 `sliceMachineForAll_accepts_iff` 只把 `hH` 从 `∀coeffs` 降到 `∀cs≠[]`（`coeffsOf` 永非空，空表那台机器用不到） | propext, choice, Quot.sound |
| **`exists_accepts_iff_fullQ`** | `HornerFrontFamily` 的 `∃` 版：选出一台按 `coeffsOf q` 索引的前端，全 `q` 接通 | 同上 |
| `MvToBoolFront` (def) | L224 → `HornerFrontFamily` 的**精确残差**（见 §3） | — |
| `hornerFrontFamily_of_boolFront` | `MvToBoolFront b ⇒ HornerFrontFamily`（只换状态类型标签） | 无 |
| `Qfam` / `correctOn_univ_iff` / `correctOn_mono` / `univ_requires_full` / `v6c_is_Qfam` | `Qfam` 结构 + 单调 + `univ` 等价 | propext, choice, Quot.sound |

`mulVarStation_closed` 的做法：L224 的 `mulVarPoly_final_closed` 只给 `run` 等式 +
`PaddedTape`，**缺 `Station.safe`**（交接前不停机）；但两段的**无假设 `Station`**本来就存在
（`hornerPoly_front_station_closed`、`mvEraseFin_back_station_closed`，都含 `safe`），
所以用 `mulPolyPolyEraseFin_station` 直接复合即补上——接缝（前段出口 = 后段入口，**逐字**）
沿用 L224 的 `hseam`，一步没重证。

## 3. 唯一还差的（任务 2 的「尽量兑现」——诚实收窄）

`MvToBoolFront b` 精确地说：把 L224 终机的 `Station` **搬到 Bool 的 `oneEntry` 上**。

差的两个**翻译器**（这就是 NOT everything）：

1. **编码器** `1^n ↦ cInF c cs' b an L n`（`In n` 现在是 `tap (bz … (padCfg … (cInF …) P P))`，
   `n` 经 `an` 编进 ΓH 带，**不是** `oneEntry n`）；
2. **解码器** ΓH 出口带 `tap (bz … (padCfg (mvEraseFin b) … iFB jFB))` → `oneEntry (polyEval cs n)`
   （出口现在是编码带，`HornerFrontFamily` 要 Bool 的 `1^{valR}`）。

`MulVarPolyClosed` 的 NOTES 已点过第 1 条（「`In` 是编码后的入口三元组」）。
本卡**不**声称 `MvToBoolFront` 成立——它要么补「`1^n` 的 Enc10 编码/解码站」
（L137 `BlankNorm.Enc10` 一族的方向），要么改 `HornerFrontFamily` 的入口口径。

即使 `MvToBoolFront` 补上，锁 2、锁 3 还在：全量 `q` 仍需逐 `q` 的 `D`（`selWD`）+
去掉三门数值槽的 `coeffsOf` 守卫。**所以「`hNP` 收到 `Qfam`」不是一张卡的欠账。**

## 4. 未做 / 沿用 L224 的卡点

- **步数四次界**仍未证（`nF/nB` 依赖无上界的 `pc`、`an`；要 `∃C, p+q ≤ C(n+1)^4`
  需 `an n ≤ n`、`b ≤ n+1`、系数 `≤ n+1`）。`Station` 里的 `p`、`q` 是显式
  `11·nF+1`、`11·nB+1`，没有假装多项式界。
- `HornerFrontFamily` 的 `hsteps` 是**逐系数表**的 `List ℕ → ℕ → ℕ`（不是全局常数）
  ——这是 `sliceMachineForAll` 允许的形状，故意保留，别误读成「统一步数」。

## 5. 判据

`#print axioms` 全部 ⊆ `[propext, Classical.choice, Quot.sound]`（一条零公理）；
无 `sorry`/`admit`；未改任何已存在 `.lean`（只 `git add` 本文件 + 本 NOTES）。
