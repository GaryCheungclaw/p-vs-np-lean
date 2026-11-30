# L190 · 段 4–6 判定卡（判定 + 骨架，不堆定理）

文件：`PvsNP/InterpBSeg456Sketch.lean`（**新文件**；未改任何已存在 `.lean`，未改 lakefile）
Gate：`lake env lean PvsNP/InterpBSeg456Sketch.lean` ⇒ **EXIT=0**，零 `sorry` / 零 `admit`
公理：9 条定理全部 ⊆ `[propext, Classical.choice, Quot.sound]`（`#print axioms` 见文件尾，
**无 `sorryAx`**）——其中 `budget_forces_space_slack` 初版曾落 `sorryAx`，已修（见 §7）。

本卡**不写整机**。产出物是：① 逐字段核对表；② 段划分的**否决 + 重划**；
③ 一条明确判定（单带够不够）；④ 可编译的 `def … : Prop` 骨架。

---

## 1. 逐字段核对 `InlineSimSpecB_weak`

接口原文（`InterpBSlack.lean:114`）：

```
∀ k m (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d e : ℕ),
  (H)  (∀ n, (n^d+d) + askCells sA (n^d+d) ≤ n^e+e) →
  ∃ s : SpaceDecider, ∀ x : List Bool,
    (A)  OAcceptsInSpaceB M (oracleAsDecider sA) x (|x|^d+d) (configCount k m (|x|^d+d))
    (B)  ↔ acceptsInSpace s.M x (|x|^s.d + s.d) = true
```

拆到「能被单独兑现/单独卡住」的粒度，只有 **8 条**（不是 13 条——13 条是 2a–2d 的内部零件表）：

| # | 字段 / 子义务 | 现状 | 性质 |
|---|---|---|---|
| ① | **(H) 本身可满足**：`∃ e` 使峰值界成立 | ✅ `peak_space_poly_slack`（L170，无条件）⇒ 本卡 `space_peak_closed` | 已兑现 |
| ② | **(H) 蕴含余量** `d < e` | ✅ 本卡 `budget_forces_space_slack`（**新**，严格证明） | 已兑现 |
| ③ | **`∃ s`：机器的状态数/字母表** | ✅ 2a 定了 `stateCount k P ki ctrl` / `altCount m B`（`outerState` 单射、`cellDecode` 往返） | 已兑现（形状） |
| ④ | **`s.d` 的声明** | ✅ 取 `s.d := e`（L170 §4：下游根本不读 `s.d = e`，弱形足够） | 已兑现（口径） |
| ⑤ | **空间义务**：`s.M` 全程 `space ≤ |x|^e+e`（**精确**预算，`acceptsInSpace` 非单调，见 `BudgetGap`） | 上界已有：`interp_space_poly` + `peak_space_poly_slack`；**但「δ 真的不越界」要等 δ** ⇒ 归到 ⑥ | 缺口（账已备，无数学障碍） |
| ⑥ | **整机 `s.M`**（δ 做：外层一步 / 内层一位打包步 / 询问当场跑 `sA` / 相位记账） | ❌ `Seg2MachinePending` | **唯一硬缺口** |
| ⑦ | **步数义务**：`s.M` 在 `configCount K Γ (|x|^e+e)` 步内给判据 | ✅ **已无条件闭合**：`InterpBStep1.budget_absorb`（本卡 `step_budget_closed`）+ `configCount_mono` | 已兑现 |
| ⑧ | **两个方向**：(A)⇒(B) 忠实效仿；(B)⇒(A) 不假接受 | 反方向唯一数学输入 ✅ `acceptsInSpaceBound_configCount`（本卡 `saturation_closed`）；忠实性归到 ⑥ | 缺口（仅剩结构件） |
| ⑨ | **起点**：`s.M.init x`（接口只量 `s.init`，不给编码配置） | ❌ `Seg1InitPending`（L189 在跑） | 缺口（= ⑥ 的初始化相） |

**结论（对齐任务问题 1）**：还差的只有 **⑥ 整机 δ**（它把 ⑤/⑧/⑨ 一次吃掉）。
①–④、⑦ 已兑现；⑤ 的**账**已算平（空间上界 + 常数开销，见 §4-1）；⑧ 的**反方向**只差 δ 的忠实性。

**与 L185 映射表的差异（重要）**：L185 §1 的 13 行里 1–10 是段 2 的**零件**（布局/搬运/打包/空间账），
它们全部无条件可证，但**没有一行**是接口的独立字段——接口没有任何一行提到「线性步数」或「块搬运」。
13 行里真正对接口有贡献的只有 11（整机）、12（初始化）、13（写回），而 12/13 是 11 的子相。
⇒ 「13 条义务」的记账方式**高估了剩余义务的宽度**。

---

## 2. 段 4–6 的划分：**原划分不成立**，重划

原计划：段 4 = 初始化、段 5 = 单步、段 6 = 写回，各对应一批义务。

**否决理由**（两条，都可机检）：

1. **义务侧已经塌成一件**。13 条里 1–10 被 2a–2d 吃掉（L185 实测），剩下的 11/12/13 里
   12、13 是 11 的**相**，不是并列义务——`Seg2Machine` 的陈述本身就含 `s.M.init x` 起点与停机写回，
   所以 `Seg1InitPending` / `Seg3WritebackPending` 无法「各证一条再拼」，它们只是把
   11 拆成可分期施工的三段。写成「段 4–6 各有一批字段」会对不上任何一条接口字段。
2. **段 6 的内容层缺口是被过度规定的**。L187 的 `Seg3ContentRelocateSpec` 要求
   「把 `pack t` 搬到外层区**第二个物理位置**并解码回 `t`」——但接口**不需要**搬整段纸带：
   内层纸带是**草稿区**，询问结束后只有 **1 位答案**要写回外层区（+ 相位寄存器，L187 §6 已闭）。
   1 位的写回是 O(1) 局部操作（§4-1 的常数开销），与 `Θ(L·n)` 的整段搬家无关。
   ⇒ **缺口④可以降级**：它是「更强的目标」，不是接口前提。

**新划分**（同一台 δ 的三个相，不是三批义务）：

| 新段 | 内容 | 对应旧缺口 | 预估 | 依赖 |
|---|---|---|---|---|
| **4′ 初始化相** | `s.init x` → `encCfg p (M.oinit x).cfg`，在 `O(|x|)` 步内（右扫落带 + 摆标记） | `Seg1InitPending`（L189） | 200–400 行 | 2a 的 `encCfg`/`encCells` + 若干 `walkR` 引理 |
| **5′ 单步相** | δ：外层读一格 → `M.δ`；内层跑一位（4 格一块）；询问时把 `buf` 拷进内层区、跑 `sA`、答案写 1 位；相位推进 | `Seg2Machine` 主体 | 1000–2000 行（与 `NOTES_L19` 的 1500–3000 估计同量级，但**不含**新模型） | 2a–2d 全部零件 + `interp_space_poly` + `budget_absorb` |
| **6′ 写回相** | 状态寄存器（已闭）＋ **1 位**答案落到外层区 + 相位切到接受/拒绝 | `Seg3WritebackPending` ✅ / `Seg3_content` 弱化版 | 100–200 行 | L187 `writeBackTM`/`wbOut` |

⇒ 任务问题 2 的答案：**段 4–6 应重划为「三相同一机」**；`Seg3ContentRelocateSpec` 不必做（可弱化）。

---

## 3. 关键判定：**单带模型内可闭合**（明确结论）

> **`hInterpB` 的剩余工作能在单带 `TM (Fin K) (Fin Γ)` 内闭合，不需要多带/双段可见模型。**
> 缺的是**工程量**（那台 δ + 其 `run` 交换证明），不是模型能力。

**五条理由（每条都能落到仓库里已存在的定理）**：

1. **空间开销是常数，不是线性**。三区（外层带 / `buf` / 内层打包区）并排摆、标记隔开：
   本卡 `glueCfg_space` 证明空间 = 三段长 + **2 格**。所以「两段同时可见」在单带上**不需要**多带。
   峰值空间的上界已有 `interp_space_poly`，被 `peak_space_poly_slack` 吸收进 `n^e+e`（①）。
2. **步数预算是指数级的，不是线性的**。`acceptsInSpace` 的判据步数是
   `configCount K Γ (|x|^e+e) = K(S+1)(Γ+1)^S+1`（`S = n^e`，指数）。而
   `OAcceptsInSpaceB` 给的步数是 `configCount k m (n^d+d)`（更小、同型）。**接口从未要求
   「线性步数」**——L185 §4 / L181 / L187 §4 里「单带上 `Θ(L·n)` 搬家 ⇒ 必须换多带」
   这个结论，对「线性步数」这个**更强的目标**成立，对 `InlineSimSpecB_weak` **不适用**。
3. **`Θ(L·n)` 的拷贝成本被 `budget_absorb` 无条件吸收**。外层至多
   `T ≤ configCount k m S` 步，每步成本 `C` 满足 `C+1 ≤ configCount kA mA S`，
   则总步数 `≤ configCount ((k+1)(kA+1)) (4(m+1)(mA+1)) S`——**空间界 `S` 不变**，
   只有状态数/字母表按常数倍膨胀。取 `S := n^e+e`：`hT` 由 `configCount_mono`
   （`n^d+d ≤ n^e+e`）给，`hC` 由「每步 = O(1) 局部 + 拷贝 ≤ S² + 一次内层整跑
   `configCount kA mA (askCells) ≤ configCount kA mA S`」给（`S²+1 ≤ configCount kA mA S`）。
   ⇒ **步数侧没有任何数学缺口**（本卡 `step_budget_closed` 是逐字引用）。
4. **反方向 iff 只需饱和引理**，已无条件存在（`acceptsInSpaceBound_configCount`，本卡 `saturation_closed`）：
   跑满 `configCount` 步未接受就永不再接受 ⇒ 模拟器跑超预算不会「假接受」。
5. **残余只有 δ 的结构性质**：a) 只在内层状态 = `M.accept` 时进外层接受态（不假接受）；
   b) 每步只动 O(1) 格 + 一次拷贝；c) 标记（读头位置）写在带上而非有限状态里
   （`Fin K` 装不下 `≤ n^d` 的计数器，这是唯一的构造技巧，不是模型问题）。

**反过来，哪些事单带真的做不了（口径划清，免得以后又被拿来当挡箭牌）**：
- 线性步数的整段搬家：`Θ(L·n)`，单带不行（L181 的结论对**这个**目标成立）；
- 需要「两段同时被读头读到」的并行操作：单带要串行（但串行的成本被理由 3 吸收）。

---

## 4. 判定卡附带证明的四件（都是真定理，不是 Prop）

1. `glueCfg` / `glueCfg_space`：三区布局空间 = `a.length + b.length + c.length + 2`。
2. `askCells_ge_four`：`askCells sA ℓ ≥ 4`（`simCells` 的 `+4` 项，与参数无关）。
3. `budget_forces_space_slack`：**(H) ⇒ d < e**。只看 `n = 0`：左边 `≥ d+4`，右边 `≤ max 1 e`；
   `e = 0` 时矛盾，`e > 0` 时 `d+4 ≤ e`。这条给了段 5′ 需要的「`e > d` 严格余量」
   ——否则「每步多项式成本」无法被 `(Γ+1)^{n^e}` 吃掉（理由 3 的前提）。
4. `step_budget_closed` / `saturation_closed` / `space_peak_closed`：三本账的引用口径。

## 5. 骨架（`def … : Prop`，未证的部分）

```lean
def InitPhaseSpec            : Prop := InterpBSeg2Assemble.Seg1InitPending
def StepPhaseSpec k m M sA d C E : Prop := InterpBSeg2Assemble.Seg2Machine k m M sA d C E
def AnswerPhaseSpec m B      : Prop := InterpBSeg3.Seg3ContentRelocateSpec m B
def Residual                 : Prop := Seg2MachinePending ∧ Seg1InitPending ∧ Seg3AssemblePending

theorem inlineWeak_of_machine (h : Seg2MachinePending) : InlineSimSpecB_weak        -- 真证（引用 L185）
theorem inlineWeak_of_residual (h : Residual)           : InlineSimSpecB_weak        -- 真证（丢掉后两件）
theorem spaceInterpB_of_residual (hA : …) (h : Residual) : SpaceInterpB A            -- 真证
```

⚠️ `Residual` **比接口强**（多要了初始化/写回两条分解命题），注释里已写明；
`inlineWeak_of_residual` 只用 `h.1`，用它来记「接口只需要第一件」。

---

## 6. 下一步的最短路径（给 L191+）

1. **段 4′ 先做**（不依赖 δ）：≤ 400 行，纯 `run` 等式 + `Cfg.space`，风险最低；
   做完把 `Seg1InitPending` 从缺口降为已证（L189 若已在跑，看它的交付能不能直接换上段 2 的
   `stateCount`/`altCount`）。
2. **段 6′ 弱化版**（不搬 `pack t`，只写 1 位）：100–200 行，复用 L187 `wbOut`。
   顺手把 `Seg3ContentRelocateSpec` 在 NOTES 里标成「非接口必需」。
3. **段 5′ 是主战场**：建议按「三区布局固定 → δ 分 4 个相位 → 每相一条 `run` 引理」拆，
   每相单独 gate，最后 `run_add` 拼。**不要**从 `sweepTM`/`copyTM` 硬拼（L185 §5 的教训）。
4. 空间/步数**不要重证**：直接引 `interp_space_poly`、`peak_space_poly_slack`、`budget_absorb`、
   `configCount_mono`。

## 7. 这一轮踩的坑（下轮别再踩）

1. `omega` 碰 `askCells sA (0^0+0)` 这类**原子 + 定义相等**的项会失效（`norm_num` 改写了一个原子
   却没改另一个，omega 看成两个不同变量）⇒ 别用 `norm_num at h` 之后交给 `omega`；
   改成 `Nat.le_add_left` / `Nat.add_le_add_left` 结构化拼，再 omega 收尾。
2. `0^d` 在 omega 眼里没有下界（cast 成 Int 后忘了 `0 ≤ _`）⇒ 显式给
   `Nat.le_add_left d (0^d)` 之类的引理，不要硬塞。
3. 想省事写 `simp at hkey` 会**顺手把目标关掉**（`d < 0` 与 `hkey : d+4 ≤ 1` 同时化 False）
   ⇒ 后面再跟 `omega` 报 `No goals`。要么只用 `simp at`，要么只 `omega`。
4. `InterpBStep1` / `Interp` 不在 `InterpBSeg3` 的 import 闭包里（`budget_absorb`、
   `acceptsInSpaceBound_configCount` 都在那里）⇒ 新文件要**自己 import**。

## 8. 记账

- 新文件 1 个（`PvsNP/InterpBSeg456Sketch.lean`，~190 行）＋ 本 NOTES。
- 零 `sorry` / 零 `admit` / 零假定理；9 条 `#print axioms` 全部 ⊆ 允许集。
- 未改任何已有 `.lean`；未跑 `lake build`（只 `lake env lean` 单文件）。
