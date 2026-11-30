# NOTES · L189 · 段 1 衔接：初始化落带（`PvsNP/InterpBSeg1Init.lean`）

新文件，**未改任何已存在 `.lean`**（含 lakefile）。gate：`lake env lean PvsNP/InterpBSeg1Init.lean` → **EXIT=0**，零 `sorry`/`admit`。

## 0. 先编 olean（下一棒注意）

`PvsNP/InterpBSeg3.olean` 当时**不存在**（L187 只 gate 过源文件），所以本文件第一行
`import PvsNP.InterpBSeg3` 会报「object file does not exist」。我按规矩补编了它：

```
lake env lean -o .lake/build/lib/lean/PvsNP/InterpBSeg3.olean PvsNP/InterpBSeg3.lean
```

L187 文件本身 EXIT=0、公理表干净（`propext / Classical.choice / Quot.sound`）。
`InterpBSeg3.olean` 是 `.lake/` 下的构建产物，不入库。

## 1. 交付物（公理表实测）

| 名字 | 内容 | 公理 |
|---|---|---|
| `oinit_cfg_nil` / `oinit_cfg_cons` | `(M.oinit []).cfg` / `(M.oinit (b::bs)).cfg` 的形状（`rfl`） | 无 |
| `initTM` | 初始化机（记录级 `def`）：`start := outerState p M.start`、`blank := symEmbed M.blank`、`inp := symEmbed ∘ M.inp`、`δ := stay` | — |
| `initTM_init` | **`(initTM …).init x = encCfg p (M.oinit x).cfg`**（逐字，空/非空都成立，0 例外） | `propext, Quot.sound` |
| `initTM_step` | `δ := stay` ⇒ 每配置是 `step` 不动点 | `propext, Quot.sound` |
| `initTM_run` | **真 `run` 等式**：`run n c = c`（任意 `n`）⇒ `run n (init x)` 恒等于 `encCfg …` | `propext, Quot.sound` |
| `seg1InitPending_holds` | **`Seg1InitPending` 完整兑现**（`steps := fun _ => 0`） | `propext, Quot.sound` |
| `seg1_init_part` | 别名 | 同上 |
| `scanR` / `scanR_step` | 无标记**右扫机**（`δ := right`）+ 未停机单步等式（`start ≠ acc`） | 无 |
| `scanR_run` | **真走带 `run` 等式**：`run (|R|+1) ⟨start,L,a,R⟩ = ⟨start, (a::R).reverse ++ L, blank, []⟩` | `propext` |
| `scanR_decode` | 右扫后左栈**反读解码**回纸带：`decCells ((…)left) = some ((a::t).reverse)` | `propext, Quot.sound` |
| `initTM_space` / `initTM_space_attains` | 初始化段空间**精确 `= E`**（不是 `≤ E`，口径见 L185/L187） | `propext, Quot.sound` |
| `ContainsRun` / `Seg1CounterLandPending` | **更小的明确缺口**（`def … : Prop`，非 sorry，本卡未证） | — |

## 2. ⚠️ 诚实评估：`Seg1InitPending` **证了，但弱**（本卡最重要的结论）

和 L187 撞到的 `Seg3WritebackPending` 完全同一性质。三条理由：

1. **本仓库的 `TM.init` 白送落带**：`init x` 已经把输入串逐位写在纸带上
   （`⟨start,[],inp b, (bs.map inp)⟩`），而「编码」只是一次**字母表改名**
   （`s.inp := symEmbed ∘ M.inp`、`s.blank := symEmbed M.blank`）。所以
   `s.init x = encCfg p (M.oinit x).cfg` 在 **0 步**就成立。
2. **`steps ≤ 4·(|x|+1)` 允许 `steps = 0`**，于是预算毫无约束力。
3. **`s` 允许依赖 `p`**（甚至依赖 `M` 的一切），不要求「一台机服务所有相位」。

⇒ `Seg1InitPending` 的**全部内容**只有一句「存在一台机，其 `init` 恰是编码后的初态」。
它**没有**要求：真的走带、写下一元预算计数器、`s` 不随相位/输入定制。
所以本卡**不拿它充数**：真正有意思的东西另写成 §4（真走带右扫）与 §6
（`Seg1CounterLandPending`，未证）。**下游别把 `seg1InitPending_holds` 当段 1 实绩**。

## 3. §4 是新增的实质内容（不是白拿）

`scanR` 是**真的走带**（`δ := right`）的机，`scanR_run` 是**逐字**的运行等式
（步数 `|R|+1` 精确：多一步就多扛一格空白），`scanR_decode` 证明右扫后左栈反读
`decCells` 解回原纸带。这是 `copyTM`（2d）**第一趟的无标记版**——2d/L187 的
`copyIn_run`/`writeBack_run` 靠 `markL/markR` 标记；本文件补「无标记、纯右扫」这条腿，
供下一棒把「右扫 + 追加写计数器 + 左扫」装成真正的初始化落带机。

**左扫腿没在此重造**：L187 的 `copyTM` 第二趟（`copyIn_run`）已机检，直接复用即可。

## 4. §6 的缺口（下一棒的目标）

`Seg1CounterLandPending`：存在**一台** `s`（只依赖 `k,m,P,ki,ctrl,B,M`，不依赖 `p`、
不依赖输入内容），对任意相位 `p`、输入 `x`、预算 `N`，在 `≤ |x| + N + 2` 步内到达一配置，
其（左栈反读 ++ 头 :: 右带）里含 `N` 个连续 `markEmbed ⟨0,·⟩` 的**一元预算计数器**。

装法（下一棒的路线）：`scanR`（右扫到空白）→ 追加写 `N` 个 mark（每步一个，真 `run` 等式
`run N` 可证）→ `copyTM` 左扫回区界。三趟拼起来就是段 1 的实质；步数账
`|x| + N + 2` 是**故意**把 `N` 计入的（不含 `N` 就退化成 §2 的白拿）。

## 5. 与 L185/L187 的接线

- `seg1InitPending_holds : InterpBSeg2Assemble.Seg1InitPending` —— 缺口② 关闭（弱版）。
- `Seg1InitPending` 在 L185 的 `InlineSimSpecB_weak` 里**不是**直接前提（那只需空间账），
  它只是「段 1 真机存在」的接口占位；所以它弱**不影响** `inlineWeak_of_seg2Machine` 的
  条件总装，但**也**不构成段 1 的实质进展。这一点务必在后续 NOTES 里保持一致口径。
