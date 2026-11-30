# NOTES L187 · 段 3 衔接（写回）· 第一块

文件：`PvsNP/InterpBSeg3.lean`（新文件，**未改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/InterpBSeg3.lean` → **EXIT=0**，零 `sorry`/`admit`，
公理只有 `propext` / `Classical.choice` / `Quot.sound`（见文件末尾 `#print axioms`）。

前置：`PvsNP/InterpBSeg2Assemble.olean` 缺 → 用
`lake env lean -o .lake/build/lib/lean/PvsNP/InterpBSeg2Assemble.olean PvsNP/InterpBSeg2Assemble.lean`
补编（1.4s，只写 build 产物，不动源文件）。

## §0 判定（先判后做）

L185 §8 的缺口是

```
def Seg3WritebackPending : Prop :=
  ∀ (k m P ki ctrl B) (M) (p) (c),
    ∃ s : TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B)),
      ∃ steps ≤ 8, (s.run steps (encCfg p c)).state = s.accept ↔ c.state = M.accept
```

先做了一次判定，结论：**这条 Prop 本身是弱的**，但**内容层**有真活可干。于是本文件分两层交：

| 层 | 内容 | 状态 |
|---|---|---|
| 内容层搬运 | `writeBackTM` = 2d 的 `copyTM`（`abbrev`，零新机器）+ `writeBack_run`（运行等式） | ✅ |
| 内容层解码 | 读出器 `readRegion` + `writeBack_decode`（交换图：`unpack∘(读出∘写回) = some t`） | ✅ |
| 空间 | 写回前后 `Cfg.space` **逐字相等** ⇒ 精确预算 `= E` 保持（不是 `≤ E`，见 L185 口径） | ✅ |
| 状态层 | `Seg3WritebackPending` **完整兑现**（`steps = 0` + `s.accept := outerState p M.accept`） | ✅ |
| 内容层总装 | 把结果写成外层区新位置的标记（需多带模型，单带 `Θ(L·n)`） | ❌ 显式 `def`（§7） |

## §1 与 L185 / 2a–2d 的映射表（只读签名，未通读仓库）

| 本文件条目 | 依赖的已存在条目 | 用法 |
|---|---|---|
| `writeBackTM` | `InterpBSeg2d.copyTM`（`TM (Fin 4) Γ`，状态 0 右扫/1 左扫/2 接受/3 拒绝） | `abbrev` 直接复用，**不新造双指针机** |
| `writeBack_run` | `InterpBSeg2d.copyIn_run (m:=m) B2 t tl` | 逐字同形（`writeBackTM (bitEmbed false) (markLb) (markRb) = copyTM …`，`abbrev` 展开即得） |
| `writeBack_steps_le` | `InterpBSeg2d.steps_le` | `2L+3 ≤ 4(L+1)`，`L = |pack t|` |
| `readRegion_wbOut` | `InterpBSeg2d.pack_ne_mark` | 段内无右标记 ⇒ 读出不越界 |
| `writeBack_decode` | `InterpBSeg2c.unpack_pack` | 解回内层纸带 |
| `writeBack_space_exact` | `Cfg.space = left+1+right`（`SpaceSim.lean`） | 精确等式 |
| `seg3WritebackPending_holds` | `InterpBSeg2.outerState`（`q ↦ outerState p q` 单射，本文件 `outerState_fixed_injective`） | 状态寄存器忠实的证明 |
| `markLb/markRb/wbTM/wbIn/wbOut` | `InterpBSeg2.markEmbed` / `bitEmbed` | 标记与入口/出口配置 |

口径（L185 NOTES）：`acceptsInSpace` **对预算不单调**（`BudgetGap.acceptsInSpace_not_mono_space`）
⇒ 写回段必须给**精确 `s.d = E`**。本文件 `writeBack_space_attains` 就是以 `= E` 形式给的
（前提 `入口.space = E`，结论 `出口.space = E`），不是 `≤ E`。

## §2 已兑现条目（可直接被段 3 总装吃）

1. `writeBack_run (B2 : 2 ≤ B) (t : List G10) (tl)`：
   `(wbTM).run (2·|pack t|+3) (wbIn t tl) = wbOut t tl` —— 写回后回到区界、进接受，带形不变。
2. `writeBack_steps_le`：`2·|pack t|+3 ≤ 4·(|pack t|+1)`。
3. `readRegion_append` / `readRegion_wbOut` / `writeBack_decode`：
   **交换图** —— `unpack (读出 (写回 cfg).right) = some t`。
   （若 `t` 是被模拟机跑一步后的纸带，这就是「写回后解码回 = 真跑一步的结果」。）
4. `writeBack_space_exact` / `writeBack_space_attains`：空间**精确** `= E`。
5. `seg3WritebackPending_holds : Seg3WritebackPending`：状态层**完整兑现**。
6. `seg3_parts` / `seg3_summary`：上面四件一处拿全。

## §3 为什么敢说「兑现 Seg3WritebackPending」，以及它为什么弱

证明只用两件事：
- `run 0 c = c`（定义即得），所以 `(s.run 0 (encCfg p c)).state = outerState p c.state`；
- `q ↦ outerState p q` 单射（`outerState_fixed_injective`，纯 `omega`，不需要 `hk`）。

取 `s.accept := outerState p M.accept`，即得 `outerState p c.state = outerState p M.accept ↔
c.state = M.accept`。

**它是弱的，因为**：
- `steps ≤ 8` 允许 `steps = 0` ⇒ 声明里的「`O(1)` 步写回」自动成立，不需要真的动带子；
- 判据只落在**状态**上（`.state = s.accept`），完全不看纸带内容；
- 结构上 `s` 还允许依赖 `c`（我们用不到，但这是缺口写松了）。

⇒ 段 3 的实质是**内容**写回（内层停机 ⇒ 外层区出现接受标记 + 控制态更新，预算精确）。
本文件把这个实质拆成 §2–§5 的机器级零件（都能证），**总装**留在 §7：
- 把 `pack t` 搬去外层区的**另一个物理位置**在单带上是 `Θ(L·n)`（`NOTES_L181_SEG2D.md`），
  需要多带模型，仓库没有；
- 所以 §7 只写「给定一台具备搬运能力的 `s`，它须满足的形状」
  （`Seg3ContentRelocateSpec` 把 `Relocate` 当**假设**），`Seg3AssemblePending` 把
  状态/内容/搬运三件绑成整段 3 的剩余义务。**都不是 `sorry`，也不是假定理**。

## §4 给下一张卡的接口（建议）

- 若要做内容层总装：先补**多带模型**（或「两段同时可见」的工作区模型），
  否则单带上无法在 `O(L)` 内把内容搬去第二位置（与 `NOTES_L181` 一致）。
- 状态层已闭合：`seg3WritebackPending_holds` 可直接替换 L185 §8 的
  `Seg3WritebackPending`（把它从「缺口」降级为「已证」）。
- `wbIn`/`wbOut`/`wbTM` 是段 3 的入口/出口/机器三件套，总装时直接引用即可。

## §5 文件内未兑现清单（显式 `def … : Prop`）

- `Seg3ContentRelocateSpec m B`：内容搬到第二位置 + 解码回 `t` + 预算线性（**假设态**）。
- `Seg3AssemblePending`：`wbTM` 的 start/accept 布局 ∧ `Seg3ContentRelocateSpec`。
