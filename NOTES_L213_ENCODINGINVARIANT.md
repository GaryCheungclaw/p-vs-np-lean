# L213 · 5′→6′ 的两条「缺失约束」：`hq3` 是定理，`hband` 是路由的等价重述（且不能对 `ι` 白拿）

- 新文件 `PvsNP/InterpBEncInvariant.lean`（355 行，**不改任何已存在 `.lean`**）
- 依赖：`PvsNP.InterpBRouteStepWrite`（L209）+ `PvsNP.InterpBTranscribe`（L206）
- gate：`lake env lean -o …/InterpBEncInvariant.olean PvsNP/InterpBEncInvariant.lean` 通过，零错零警
- 公理：全部 ⊆ `[propext, Classical.choice, Quot.sound]`（`#print axioms` 逐条见文件尾）

## 0. 一句话结论

| 问题 | 答案 |
|---|---|
| `hq3 : qc = ⟨3,·⟩` 是不是假设？ | **不是，是定理**。由「路由落到 6′ 入口」+ `ctrlState` 单射被迫 |
| `hband` 是不是额外假设？ | **不是额外**——它与「路由成立」**逻辑等价**（§1/§3 的 `↔`） |
| 那 5′→6′ 还要做什么？ | **设计义务**：`ι` 必须把 `wmL/wmR` 纳入像，编码器必须把两标记摆在 `pack t` 两侧。**规范嵌入 `iota` 永远做不到**（§5 证否） |

⇒ L209 的 `routeStepWrite_pinned_of_band` **没有削弱任何东西**（它的两条前提是路由的等价改写；
`qc` 那条更是纯后果）。真正剩下的是**编码器/嵌入的设计**，不是「补个证明」。

## 1. 路由 ⇔ 右带带形（精确等价，纯数据层）

`lift5 ι qc γ` 的状态恒为 `ctrlState qc`、三栈逐格过 `ι`；`writePhaseIn … t L₀ a tl` 的形状是
`⟨q3, L₀, a, wmL :: pack t ++ wmR :: tl⟩`。逐字段对齐时**左带/头格自动满足**
（取 `L₀ := γ.left.map ι`、`a := ι γ.head`），只有**右带**留下实质条件。于是

* `route_iff_band_generic`（真证）：
  `(∃ qc t L₀ a tl, lift5 ι qc γ = writePhaseIn …) ↔ (∃ t tl, γ.right.map ι = wmL :: pack t ++ wmR :: tl)`
* `landing_of_right_eq`（真证）：右带切分一给，落点**直接构造**（`qc := ⟨3,·⟩`、`L₀/a` 取像）。

即：**带形不是「多要的假设」，它就是路由**（把状态分量之外的三个字段全部消掉之后剩下的那条）。

## 2. `hq3` 是定理（`route_state_pinned`，真证）

`congrArg Cfg.state` ⇒ `ctrlState qc = ctrlState ⟨3,·⟩` ⇒ `ctrlState_injective` ⇒ `qc.val = 3`
⇒ `qc = ⟨3, by omega⟩`。**无任何额外前提**（只要 `hc : 4 ≤ ctrl` 让 `⟨3,·⟩` 存在）。
⇒ L208 对 `qc` 的全称量化是**多余的**：任何真路由自动用 `⟨3⟩`。`routeStepWrite_true` 把这一点
写成双向：`(∃ qc, …) ↔ (∃ …, qc := ⟨3,·⟩)`。

## 3. 落到 `stepPhaseOut`：与 L209 `hband` 逐字同形（`route_iff_band_block`，真证）

用 `bz_padCfg_right` + `encList4_append` 把 `stepPhaseOut … .right` 展开成
`c1 :: c2 :: c3 :: encList4 e (c'.right ++ ε^j)`，剥一层 `cons` 即得 L209 的 `hband` 两合取项。**双向**。
附带 `wmL_mem_image_of_band`：`hband` ⇒ `wmL` 必在 `ι` 的像里（像点 = 头块 `c1` 格）。
这是「`ι` 必须覆盖标记」的**形式化证据**。

## 4. 无假设版路由（`routeStepWrite_no_assumption`，真证）

`hband`（= §3 已证与路由等价的带形）⇒ 落点存在且状态 `⟨3,·⟩`，**不再带任何假设**。
落点由 `route_iff_band_block.mpr` 直接给出，不经 L209 的 `routeStepWrite_pinned_of_band`（可交叉验证：
两者结论同形）。

## 5. 证否：规范嵌入 `iota` 永远给不出带形

L206 `TranscribeSpec` 的见证嵌入是 `iota : none ↦ 0, some false ↦ 1, some true ↦ 2`。
但 `wmL = markEmbed ⟨0⟩` 的**下标是 `m+2`**，而 `m ≥ 1`（`M.blank.isLt`）⇒ `m+2 ≥ 3 > 2 ≥ iota x`。
于是：

* `iota_val_le_two`（真证）：`(iota h x).val ≤ 2`
* `wmL_val`（`rfl`）：`(wmL B2).val = m+2`
* `iota_ne_wmL`（真证）：`m ≥ 1 ⇒ iota h x ≠ wmL B2`，**对一切 `x`**
* `band_fails_iota`（真证）：`hband` 对 `iota` **恒假**（任意 `e`、`c'`、`i`、`j`、`M`）
* `no_route_iota`（真证）：`iota` 下 5′→6′ 路由**不存在**（对任意 `M, e, c', i, j`，只要 `4 ≤ ctrl, 2 ≤ B`）

**这不是「还没证」，是「对这条 `ι` 是假的」**：6′ 写回机要右扫找 `wmR`、左扫找 `wmL`，
而 `iota` 的像里根本没有这两个标记 ⇒ 它扫到的带子上不存在这两个符号。

## 6. 非空性：带形**可满足**（`band_satisfiable`，真证）

`m=1, B=2` 给具体 `ιlive`：`none ↦ 3 = wmL`、`some false ↦ 4 = wmR`、`some true ↦ 1`；取 `t = []`、
`tl = [ιlive (some true)]`，则 `ι(some false) :: ι(some true) :: [] = pack [] ++ wmR :: tl`。
⇒ 缺口是**设计义务**（换嵌入 + 让编码器把标记摆在 `pack t` 两侧），**不是不可能性**。

## 7. 交付清单

| 名字 | 状态 |
|---|---|
| `landing_of_right_eq` | 真证（带形 ⇒ 落点，构造性） |
| `route_iff_band_generic` | 真证：路由 ⇔ 右带带形（精确等价） |
| `route_state_pinned` | 真证：**`hq3` 是定理** |
| `route_iff_band_block` | 真证：⇔ L209 `hband` 逐字同形（双向） |
| `wmL_mem_image_of_band` | 真证：`hband ⇒ wmL ∈ im ι` |
| `routeStepWrite_true` | 真证：`qc` 自由量化 ⇔ 钉死 `⟨3,·⟩` |
| `routeStepWrite_no_assumption` | 真证：带形 ⇒ 无假设落点 |
| `iota_val_le_two` / `wmL_val` / `iota_ne_wmL` | 真证 |
| `band_fails_iota` / `no_route_iota` | 真证：**`iota` 下带形/路由恒假** |
| `band_satisfiable` | 真证：带形可满足（具体 `m=1,B=2` 实例） |

## 8. 给下一卡的输入（L214）

1. **换 `ι`**：`TranscribeSpec`（L206）必须用「像含 `wmL`,`wmR`」的嵌入（如 `ιlive` 的形状），
   不能再用 `iota`。否则 4.5′ 出口与 6′ 入口的字母约定互相矛盾（§5 的 `no_route_iota`）。
2. **编码器义务**：需要一个编码器 `e`（或其装配）满足「头块 `c1` 格 = `wmL`、且内层区 `pack t`
   恰好夹在 `wmL`/`wmR` 之间」。这条**只能对具体装配**证，对自由 `e`/`ι` 是假的（§5）。
   建议做法：把 `wmL/wmR` 直接定义成外层编码里「分隔区」的两格（而不是从 `altCount` 尾部临时取），
   再用 `encList4_append` / `encLeft4_append` 逐块分解（L209 §1 已备好这两个分配引理）。
3. 一旦 (1)(2) 到位，`route_iff_band_block` 直接给出**无假设**的 5′→6′ 路由，无需再碰
   `routeStepWrite_pinned_of_band` 的两条前提。
