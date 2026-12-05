# cap8_le_47 证明审计

审计对象：`PvsNP/Width3Capacity8Face47.lean` 的 `cap8_le_47`
（`A ⊆ OddSetN 8`、`Definable3N 8 A` ⇒ `A.card ≤ 47`）。

审计动机：n=7 那条「25 不可达」的证明今日（2026-12-05）被判死，原因是**错误假设**
「距离 2 的点对（公共偶邻居）只有 1 个，实际是 2 个」。本文件检查 cap8 这条线
是否踩了同一个坑（或同类「大小恒为常数 / 互斥 / 精确基数」假设）。

> 机检口径：本机禁止 lake/lean，全部经 `bash tools/ghci.sh` 在 GitHub Actions
> （ubuntu-24.04-arm）上跑，命令见 §3。

---

## 0. 一句话结论

**cap8_le_47 的证明没有踩 n=7 那个坑。** 它的每一条依赖都是
「双射计数 / 子集+基数夹逼 / 显式构造 5 个邻居」三件套，没有任何
「大小恒为 1」「两对不共享邻居」式假设。远端 `lake build` 全绿，
`#print axioms cap8_le_47` = `[propext, Classical.choice, Quot.sound]`
（**无 `sorryAx`、无 `axiom`**），即形式证明完整、机检通过。
**目前可以信。**

---

## 1. 依赖树（文件 + 引理名）

```
PvsNP/Width3Capacity8Face47.lean  :: cap8_le_47
├─ PvsNP/Width3Capacity8Face.lean :: cap8_le_48
│   ├─ sum_half0 / sum_half1        （半区矩恒等式 7a+b / 7b+a，双射证明）
│   │   └─ inner_sum0/1, oh_sum, img_EH00_flip_*（全是 decide + sum_image + 双射）
│   ├─ EH00_card / EH01_card  = 64  （decide，点集仅 256 个）
│   └─ nbN_le_three                 （每点 A-邻居 ≤ 3）
│       └─ PvsNP/PigeonholeN.lean
│           ├─ nbN_le_three         ★（子集论证 + 子立方 |T|≤3）
│           ├─ n_mul_card_eq_sum    ★（两个 card_le_card_of_injOn 双向单射）
│           │   ├─ n_mul_card_le_sum / sum_le_n_mul_card（两向单射）
│           │   │   └─ sum_nbN, pair_inj（对合 flip 的两向单射）
│           │   └─ evenSetN_card = 2^(n-1)（card_bij）
│           ├─ flipN_lt_pow / weightN_flip_parity / bitN_flip_ne
│           │   └─ PvsNP/EvenCovered.lean :: bitN, weightN, OddSetN, EvenSetN,
│           │        agreeN, SubcubesN, CoveredN, Definable3N（纯定义）
│           └─ PvsNP/EvenCovered.lean（同上）
├─ nb_eq_three         ★（双计数夹逼 ⇒ 每偶点 nb=3；只用算术）
├─ face_forced         ★（T = 0 的 A-邻居坐标集 ⇒ T 上强制面）
│   └─ 用到 nb_eq_three + nbN_le_three + Definable3N 定义
└─ （本地小引理）bitN_zero / flipN_zero / bitN_two_pow / flipN_comm / zeroOn

★ = 本审计重点核查的"可能藏假设"的引理（见 §2）。
```

依赖层数：**4 层文件**（Cap8Face47 → Cap8Face → PigeonholeN → EvenCovered），
外加 Mathlib。`cap8_le_47` 自身的证明在 Cap8Face47 内。

⚠️ 陷阱澄清：`EvenCovered.lean` 顶层 `import` 了 `Width3Capacity5/6/7`，但**只用**
它们证明一条独立的兼容性引理 `even_covered_of_definable`（n=7 版），该引理
**不被** PigeonholeN / Cap8Face / Cap8Face47 任何定理引用（grep 已确认）。
`PigeonholeN.lean`、`Width3Capacity8Face.lean`、`Width3Capacity8Face47.lean`
里对 `Width3Capacity7` 只有一句注释，无任何定理引用。**故死证（n=7, 25）不在本链上。**

---

## 2. 危险假设逐条判定

| # | 位置 | 假设/步骤 | 判定 | 依据 |
|---|------|-----------|------|------|
| A | `nb_eq_three` | 「每个偶点 nb = 3（常数）」 | **安全（导出，非假设）** | 由双计数 `Σ nb = 8·48 = 384 = 128·3` + 每点 `nb ≤ 3` 挤等号；`Finset.sum_eq_zero_iff_of_nonneg`。是**结论**不是前提，且 Lean 机检通过。 |
| B | `nbN_le_three` | 「任何 A-邻居的翻位坐标都落在过 u 的 A-free 子立方 T 内」 | **安全** | 纯子集论证：若 i∉T 则 `flip u i` 在 T 上与 u（也即 A-free 面）一致 ⇒ 与 A-free 矛盾。`Finset.card_le_card hsub`。无"唯一性"假设。 |
| C | `n_mul_card_eq_sum` | 「`Σ_{偶} nb(u) = 8·|A|`」 | **安全（真双射）** | 两个方向各用 `card_le_card_of_injOn (u,i)↦(flip u i, i)`，配 `pair_inj`（flip 是对合）；`le_antisymm`。**不是**无证明的基数等式。数值另核（§4）。 |
| D | `face_forced` 里 `T = T'` | 「0 的 A-邻居坐标集 T 恰等于覆盖子立方 T'」 | **安全** | `T ⊆ T'`（每个 i∈T 的 2^i∈A 必落在 T'，否则违背 A-free）+ `|T'| ≤ |T| = 3` ⇒ `Finset.eq_of_subset_of_card_le`。这是**子集+基数**夹逼，正确。 |
| E | `face_forced` 的 `hforced` | 「偶点 u 在 T 上全 0 ⇒ 翻 T 内任一坐标都∈A」 | **安全** | 关键：`filter(u)⊆T`（同样子集论证）+ `|filter(u)| = nb(u) = 3 = |T|` ⇒ `filter(u) = T` ⇒ i∈T 即 flip u i∈A。见 §2.1 的逐步逻辑。 |
| F | 主定理 `hge` | 「p 至少有 5 个 A-邻居」 | **安全（显式构造）** | 对每个 i∈(range 8 \ T)（5 个）显式给出邻居 `flip p i`，并用 `flipN_comm` 证 `flip(flip(flip 0 j) i) t1 = flip p i`。5 个 i 给出 5 个**不同**点（i↦p xor 2^i 单射）。数值核验 §4（336 例 0 失败）。 |
| G | 是否「依赖两个不同点对不共享邻居」 | —— | **不存在** | 全链无任何"距离 2 点对的公共邻居个数"计数。cap8 直接构造 p 的 5 个邻居，不数 (0,p) 共享邻居。|
| H | `simp`/`omega` 关掉的步骤 | 算术收尾 | **安全** | 均为 `A.card=48`、`|T|≤3`、`5=8−3`、`nb(p)=3` 之间的整数算术，前提全部显式在上下文；Lean 机检通过。 |

### 2.1 `hforced` 的逐步逻辑（关键步，手验）

设 `T = {i : flip 0 i ∈ A}`，`|T| = nb(0) = 3`，且 `T` 是**过 0 的 A-free 面**
（由 D 已证）。取偶点 `u`，`zeroOn T u`（∀j∈T, bit u j = 0 = bit 0 j），`u∉A`，`nb(u)=3`。

1. 令 `F(u) = {k : flip u k ∈ A}`，`|F(u)| = nb(u) = 3`。
2. 证 `F(u) ⊆ T`：取 `k∈F(u)`，若 `k∉T`，则对每个 `j∈T`（`j≠k`）有
   `bit(flip u k, j) = bit(u, j) = bit(0, j)`，即 `flip u k` 在 T 上与 0 一致，
   但 `flip u k ∈ A`，违背 T 的 A-free。故 `k∈T`。
3. `F(u) ⊆ T`、`|F(u)| = |T| = 3` ⇒ `F(u) = T`。
4. 于是对任意 `i∈T`：`i∈F(u)` ⇒ `flip u i ∈ A`。∎

**没有任何一步假设"公共邻居唯一"**：T 的唯一性来自 `|T|=3` 的基数夹逼，
不是假设。这与 n=7 死证（断言共享邻居个数恒为 1）本质不同。

---

## 3. 机检依据（远端 Lean，非"看起来没问题"）

经 `tools/ghci.sh` 在 GitHub Actions 上执行（命令原文）：

```bash
printf '%s\n' 'import PvsNP.Width3Capacity8Face47' \
  '#print axioms PvsNP.Width3Capacity8Face47.cap8_le_47' \
  '#print axioms PvsNP.Width3Capacity8Face47.face_forced' \
  '#print axioms PvsNP.Width3Capacity8Face47.nb_eq_three' \
  '#print axioms PvsNP.PigeonholeN.nbN_le_three' \
  '#print axioms PvsNP.PigeonholeN.n_mul_card_eq_sum' \
  '#print axioms PvsNP.Width3Capacity8Face.cap8_le_48' > PvsNP/TmpCap8Audit.lean
lake build PvsNP.Width3Capacity8Face47 2>&1 | tail -5
lake env lean PvsNP/TmpCap8Audit.lean 2>&1 | tail -40
```

输出（节选，原文）：

```
✔ [3144/3144] Built PvsNP.Width3Capacity8Face47 (1.5s)
Build completed successfully (3144 jobs).
=== AXIOMS ===
'PvsNP.Width3Capacity8Face47.cap8_le_47'      depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Width3Capacity8Face47.face_forced'     depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Width3Capacity8Face47.nb_eq_three'     depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.PigeonholeN.nbN_le_three'              depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.PigeonholeN.n_mul_card_eq_sum'         depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Width3Capacity8Face.cap8_le_48'        depends on axioms: [propext, Classical.choice, Quot.sound]
```

含义：`lake build` 成功 = Lean 内核**逐条接受了这条证明**（不是"上界为真"的假设，
是形式推导被机检）；`#print axioms` 只列标准公理（`propext/Classical.choice/Quot.sound`），
**没有 `sorryAx`** = 无 `sorry`/`admit`/自定义 `axiom` 后门。

`grep -n "sorry|axiom|admit"` 三个相关文件均为空。

---

## 4. 独立数值核验（Python，与 Lean 解耦）

脚本 `/tmp/cap8_verify.py`、`/tmp/cap8_sharp.py`（临时，未入库）。

1. **双计数恒等式 `Σ_{偶} nb(u) = 8·|A|`**（对应依赖 C）：
   300 个随机 `A ⊆ OddSetN 8`（|A| 从 0 到 128 随机）——**失败 0 次**。
2. **显式 5-邻居代数恒等式 + 互异**（对应依赖 F）：
   遍历全部 `(t1, j)`（`t1≠j`）共 336 例，验证
   `flip(flip(flip 0 j) i) t1 == flip p i`（`p = flip(flip 0 t1) j`），
   且 5 个 `i` 给出的邻居两两不同 —— **失败 0 次**。
3. **反例搜索**（尝试推翻定理：找 |A|=48、A⊆Odd、Definable3N 的 A）：
   随机子集启发式未找到（Definable3N 是很强的覆盖条件，随机 48-子集几乎必然不可定义）。
   注意：**"没找到"只是弱证据**，不构成证明；真正的证明是 §3 的 Lean 机检。

（尝试对 `face_forced` 的 `hforced` 做"任意 A"暴力复核时，早期脚本因**未施加
`nb(u)=3` 与 `T` A-free 前提**而报"反例"——那些反例恰恰因为 nb≠3，违反引理前提，
属脚本 bug，不是数学反例。正确前提下的纯逻辑推导见 §2.1，且已被 Lean 机检。）

---

## 5. 与 n=7 死证为何不是同一类

- n=7 死证：**假设**「距离 2 的点对公共偶邻居恒为 1」（实际 2），把某个计数算小，
  于是错误地得到矛盾/上界。
- cap8：**没有**任何"公共邻居个数 = 常数"的假设。常数只出现在：
  (i) `nb(u) ≤ 3`（真界，靠子立方 |T|≤3，见 B）；
  (ii) `nb(u) = 3`（由紧的双计数**推出**，见 A）；
  (iii) `|range 8 \ T| = 5`（因 `|T|=3`，纯算术）。
  这三处都给了显式依据（子集/双射/算术），且整条推导被 Lean 内核接受。
- 另外，cap8 的"5 个邻居"是**显式构造**（§4.2 已验 336 例的恒等式），
  不数共享邻居，因此天生不可能踩"共享邻居数错"的坑。

---

## 6. 残余风险 / 未验证项

1. **非空性**：`Definable3N 8 A` 确有非平凡实例——`Width3Capacity8Witness` 给出
   |A|=36（全奇、16 个 codim-3 子立方覆盖全部 128 个偶点）。故定理前提不是空集，
   36 ≤ 47 与该实例相容。**注意**：该 witness 用的是它自己的局部编码
   （`bit/w8/Sat`），与 `EvenCovered.Definable3N` 的桥接**未在本审计中形式化**；
   若要 36-witness 直接落地到 `cap8_le_47` 的前提，还需一条桥引理（未验证）。
2. **定理是条件式的**：结论依赖 `Definable3N 8 A`（3-CNF 可定义性）。这是设计如此
   （见文件头），不是缺陷；本审计只审计"给定前提 ⇒ 结论"的推导。
3. **"48 处紧"的措辞**：`Width3Capacity8Face` 里"48 处紧"指的是**半区不等式系统**
   `face_split_no_strict`（(a,b)=(24,24) 让两条不等式同时取等），**不是**存在
   |A|=48 的真实点集。没有任何机检 witness 声称 |A|=48；故 cap8_le_47（≤47）
   不与任何已证 witness 冲突。真值 `cap3(8)` 仍未知（区间 [36,48]，cap8_le_47 把它收到 [36,47]）。
4. `EvenCovered` 顶层 import 了 `Width3Capacity7` 并证明 `even_covered_of_definable`，
   本审计确认该引理**未被本链使用**；但若将来有人把 n=7 死证改接进
   `EvenCovered` 的这条兼容引理，需重新审计（当前无此依赖）。

---

## 7. 判定汇总

| 检查项 | 结果 |
|--------|------|
| 与 n=7「共享邻居数=1」同类假设 | **未发现** |
| 「交集/邻域大小恒为常数」类假设 | 无（常数均导出，见 §2）|
| 「两对不同点对不共享邻居」互斥性 | 无 |
| `Finset.card` 精确等式缺双射 | 无（两向单射 / card_bij 齐备）|
| `simp`/`omega` 掩盖数学内容 | 无（均为显式算术，机检通过）|
| Lean 机检 | **`lake build` 全绿；`#print axioms` 无 `sorryAx`** |
| cap8_le_47 当前是否可信 | **是（条件式结论，机检成立）** |

---

_审计日期：2026-12-05 · 机检运行：GitHub Actions ubuntu-24.04-arm（run 见 §3）_
