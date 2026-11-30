# L100 · 装配 v4：可直接写进论文的定理形态 + 精确槽清单（`SliceFamilyV4.lean`）

文件：`PvsNP/SliceFamilyV4.lean`（新增；不改任何已存在 `.lean`）。
状态：`lake env lean` **EXIT=0**，零 sorry / 零 admit。
公理：`ctTMOf` / `hCT_auto` / `sliceFamilyCorrect_v4` 只依赖
`propext` / `Classical.choice` / `Quot.sound`（已 `#print axioms`）。

---

## 1. 论文级定理陈述（English，逐字可抄）

> **Theorem (L100 assembly, machine-checked).**
> Let `A : List Bool → Bool`, `Bof : Language → TM Qb (Option Bool)` (per-language
> rejection machine, `Qb` finite), `l : List ℕ` with `l ≠ []`, `Hof : List ℕ → TM QH (Option Bool)`
> a Horner front-end with a uniform station contract, and `d : ℕ`. Write
> `sel := selW Bof l Hof (ctTMOf l hl) d`, where `ctTMOf l hl` is the concrete
> `CT`-station machine `ctTM (tabOf l)` (state space `Fin (2·|tabOf l| + 11)`).
> If, for every `W ∈ OracleP A`,
> (a) `Bof W` is structurally sane (`blank = none`, `reject ≠ accept`, `start ∉ {accept, reject}`),
> (b) `RejB (Bof W) y ↔ y ∈ W` for all `y` (with `|y| = m`), **(interface hypothesis)**
> (c) `Bof W` cleanly halts on every length-`m` input within `b m` steps,
> (d) the composite `front ⨝ chain` run stays within `|x|^d + d` space,
> (e) `q.eval |x| = 0` never drives the chain to `accept`, and
> (f) `¬ RejB (Bof W) []`,
> then `SliceFamilyCorrect A sel`, i.e.
> `x ∈ sliceOf W q ↔ OAcceptsInSpace (sel W q).M A x ((sel W q).S |x|) ((sel W q).T |x|)`
> for all `W ∈ OracleP A`, `q`, `x`.

**Three things this statement does NOT claim** (see §3–§5):
`sliceFamilyCorrect_v4` is a *conditional reduction* of `SliceFamilyCorrect` to the
per-language slots below. It does **not** discharge any of them, and its premise set
is **jointly unsatisfiable** as written (blocking issue §4) — so it must not be read as
a non-vacuous theorem.

---

## 2. v4 相对 `sliceFamilyCorrect_selW` 的**真实**删减

| 槽 | 旧（L95 `selW`） | v4 | 凭什么 |
|---|---|---|---|
| `hCT` | 自由参数 `CT` + 逐 `W` 的 `Station` 槽 | **删除** | `CT := ctTMOf l hl`；`hCT` 由 `hCT_auto`（= L89 `SliceFamilyCT.ctStation`）逐 `W` 自动供给，**0 新证明义务**（仅两个 wrapper：`ctTMOf` + `hCT_auto`） |
| `hsteps` | `Language → List ℕ → ℕ`（伪 `W`-依赖） | **收成** `List ℕ → ℕ` | Horner 站与 `B` 无关 |
| `hH` | `∀ W ∈ OracleP A → ∀ coeffs, Station …` | **收成** `∀ coeffs, Station …` | 同上（`W` 从未被用） |

其余前提**一条不减、一条不藏**。

---

## 3. 精确槽清单（v4 签名里剩下的每一条假设）

记 `∀W` 意为 `∀ W : Language, W ∈ OracleP A →`。

| # | 槽（名字） | 逐字形状 | 谁能填 | 缺多少行 | 类别 |
|---|---|---|---|---|---|
| S0 | `hl` | `l ≠ []` | 常数，取 `l = [1]` 即真 | 0 | 平凡常数 |
| S1 | `hsteps`+`hH` | `hsteps : List ℕ → ℕ`；`hH : ∀ coeffs, Station (Hof coeffs) oneEntry (fun n => oneEntry (polyEval coeffs n)) (hsteps coeffs)` | **未造机**：需要一台具体 Horner 前端 `Hof` 及其 `Station` 契约（`Hof` 现为自由参数，仓库无现成 `Station` 实例） | 一台 Horner TM + 契约，估 150–400 行 | (ii) 机器义务 |
| S2 | `hblank` | `∀W, (Bof W).blank = none` | 由 `Bof W` 的构造给出（选 `blank := none` 即 `rfl`） | 0（只要 `Bof` 这样造） | (ii) 结构 sanity |
| S3 | `hne` | `∀W, (Bof W).reject ≠ (Bof W).accept` | 同上（`decide`/`rfl`） | 0 | (ii) 结构 sanity |
| S4 | `hsA` | `∀W, (Bof W).start ≠ (Bof W).accept` | 同上 | 0 | (ii) 结构 sanity |
| S5 | `hsR` | `∀W, (Bof W).start ≠ (Bof W).reject` | 同上 | 0 | (ii) 结构 sanity |
| S6 | **`hbrW`** | `∀W ∀ m y, y.length = m → (RejB (Bof W) y ↔ y ∈ W)` | **接口，不是定理**：L95 §2/§3 已证「单个 `B`」版不可满足（`hbr_unsat`）、字母表 `Fin 4 ↪ Option Bool` 不存在、oracle 跑动 ≠ plain 跑动。逐 `W` 选 `B` 的版本**可满足**（`SliceFamilyHbr.accAllTM`, `W = ∅`），但内容恰是「`Bof W` 在 plain 跑动上认 `W`」 | 0（作为前提写）；证明其可由别的东西推出 = 0（**不可能**） | **(i) 接口槽** |
| S7 | `b`+`hclean` | `b : ℕ → ℕ`；`∀W ∀ m, CleanHaltsPTB (Bof W) m (b m) 1` | 未造机：需要 `Bof W` 是全停机、poly 步的机器 | 随 `Bof` 设计，~50–200 行/机 | (ii) 机器义务 |
| S8 | **`hspace`** | `∀W ∀ q x, 1 ≤ q.eval |x| → ∀ t ≤ (sliceMachineForAll (Bof W) l Hof ct d q).T |x|, (front ⨝ chain).run t init x).space ≤ …S |x|` | **未填**：即老 `hPsp`（泛 `q` 前端空间）。L94 `hspace_normE_filled` 可在**逐 `q` 指数 `D`** 的世界里把它降到只剩 `hPsp` + `Witness` + 算术，但那条路需要尚不存在的 `sliceFamilyCorrect_v3D`（把 V3 的 `hspace` 从全局 `d` 改成逐 `q` `D(q)`） | `v3D` 一格 + `hPsp` 一台前端空间界 | (ii) 机器义务（泛 `q` 前端） |
| S9 | `hchain0` | `∀W ∀ q x, q.eval |x| = 0 → ¬ ∃ T0, (front ⨝ chain).run T0 init x).state = accept` | 可**换成** `hfront0`（`ChainFront B l (mOf≡0) …`）+ `hnotRejB`，用 `SliceFamilyChain0.chainFront0_no_accept` 推出（见 `sliceFamilyCorrect_all_pigeon_zero_chain0`）——是**交换**不是白送：`hfront0` 本身仍是机器义务 | `hfront0` 一台 + ~20 行接线 | (ii) 机器义务 |
| S10 | **`hnotRejB`** | `∀W, ¬ RejB (Bof W) []` | **没有合法填充物**：与 `hbrW` 在 `W = Set.univ` 处**直接矛盾**（见 §4） | — | **阻断项（见 §4）** |

**计数（精确）**：(i) 接口槽 **1 条**（`hbrW`）；(ii) 机器义务 **5 组**
（Horner 前端 S1、结构 sanity S2–S5、clean-halt S7、空间 `hPsp` S8、`hchain0`/`hfront0` S9）；
另有 **1 条阻断项** S10（`hnotRejB`，不是可填的义务而是**矛盾**，须先改量化域 / `hbrW` 形状，见 §4）。
真正「可白删」的只有 `hCT`（已在 v4 删掉）。

---

## 4. 🔴 阻断项（必须写进论文的诚实结论）：前提集**联合不可满足**

`OracleP A` 恒含 `Set.univ`（`SliceFamilyHbr.univ_mem_oracleP`）。取 `W := Set.univ`：

* `hbrW` 在 `y = []`、`m = 0` 处给出 `RejB (Bof ⊤) [] ↔ [] ∈ ⊤`，即 `RejB (Bof ⊤) []` **为真**；
* `hnotRejB` 在 `W = ⊤` 处要求 `¬ RejB (Bof ⊤) []`，即**为假**。

二者矛盾，与 `Bof` 怎么选无关（因为 `hbrW` 是逐 `W` 钉死 `B := Bof W` 的，逃不掉）。
**因此 `sliceFamilyCorrect_v4`（以及 L95 `sliceFamilyCorrect_selW`、V3）的假设包对任何 `A`
都不可满足**——这正是 `AuditVacuity.hnil_forallW_unsat` 的同一条病，只是换了个位置冒出来。

**含义 / 论文里必须怎么写**：

1. 这不是「难证」，是**假前提**。当前 `SliceFamilyCorrect A sel`（`∀ W ∈ OracleP A`）
   配合逐 `W` 的 `hbrW` + `hnotRejB` 结构**不可能**给出非真空定理。
2. 正确修法只有两条（都未做，记为**剩余设计义务**）：
   * **(a)** 把量化域从 `OracleP A` 收到「空切片安全」的子族
     `{W ∈ OracleP A | ([] : List Bool) ∉ W}`，并同步改 `SliceFamilyCorrect` 的定义
     （或引入 `sliceOf` 在 `q.eval = 0` 的空切片约定）；**这会改变 L16 口径，需重对 FinalBGS**。
   * **(b)** 换 `hbrW` 的形状：不要 `↔ y ∈ W`，而是只在 `m ≥ 1` 上要求（把 `m = 0` 排除），
     让 `hnotRejB`/`hbrW` 在 `[]` 上不再互相打脸。`SliceFamilyHbr.accAllTM` 的逐点可满足性
     说明这条路不违背已有构造。
3. 在 (a)/(b) 落地之前，`v4` 只能作为**机检的「归约骨架」**引用：
   `SliceFamilyCorrect ≤ 逐 W 的 {S1,S2–S5,S6,S7,S8,S9,S10}`，**不得**当作
   「`P^A` 含某 NP 语言」或任何类包含的证据。

---

## 5. 与既有件的关系（谁供谁）

* `hCT` ← `SliceFamilyCTWired.sliceChainFront_CT_free` / `SliceFamilyCT.ctStation`（v4 已接）。
* `hspace` 的逐 `q` 缩减 ← `SliceFamilyCspHalt.hspace_normE_filled`（吃 `hH`,`hCT`,`hblank`,`hne`,
  `hb`,`Witness`,`hPsp`,`T`），但需 `v3D` 才能进 `SliceFamilyCorrect`；当前 v4 走全局 `d`，**未接**。
* `hchain0` ← `SliceFamilyChain0.chainFront0_no_accept`（吃 `hfront0` + `hnotRejB`）。
* `hbrW` 的逐点可满足性 ← `SliceFamilyHbr.hbr_pointwise_sat` / `accAllTM`；**接口性质**不是可证目标。

---

## 6. 一句话总结

**v4 成了**（EXIT=0，axiom-clean）：`hCT` 已删、`hH`/`hsteps` 去伪 `W`-依赖，其余 10 条槽
一条未藏。槽清单 **1 条接口 (i) + 5 组机器义务 (ii) + 1 条阻断项**；但前提集因
`Set.univ ∈ OracleP A` 与 `hbrW`/`hnotRejB` 的冲突而**联合不可满足**——这是必须写进论文、
且必须先修量化域（或 `hbrW` 形状）才能谈「非真空」的**阻断项**。
