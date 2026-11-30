# L209 · `RouteStepWrite`（5′→6′ 路由）：`bz` 右带分解 + 真假判定

**文件**：`PvsNP/InterpBRouteStepWrite.lean`（新，未改任何已存在 `.lean`）
**上承**：L208 `56da256`（`PvsNP/InterpBMachineDispatch.lean`，`assemblyObligation_iff_gap`）
**gate**：`lake env lean PvsNP/InterpBRouteStepWrite.lean` → `EXIT=0`，零 `sorry`/`admit`；
公理 ⊆ `[propext, Classical.choice, Quot.sound]`（逐条 `#print axioms` 见文件尾部）。

---

## 0. 一句话结论

L208 的 `RouteStepWrite`（`def … : Prop`，对 `qc` / `ι` 全称量化）**按原样是假命题**。
本卡**证否**它，并给出**把缺失约束写出来之后**的真证版本。

不是「还没证出来」，是「陈述本身欠两个约束」。

---

## 1. 真证：`bz` 补白后的带形分解（L208 NOTES §5 点名要的东西）

`stepPhaseOut M e c i j = bz M e (padCfg M c i j)`。补白（`padCfg`）只往**左带尾**和
**右带尾**各加 `i` / `j` 格空白，块编码本身一格不动。于是：

| 引理 | 内容 |
|---|---|
| `encList4_append` | `encList4 e (l₁ ++ l₂) = encList4 e l₁ ++ encList4 e l₂` |
| `encLeft4_append` | 左带版同样对 `++` 分配 |
| `bz_padCfg_right` | 右带 `= (e c.head).c1 :: (e c.head).c2 :: (e c.head).c3 :: (encList4 e c.right ++ encList4 e (replicate j blank))` |
| `bz_padCfg_left` | 左带 `= encLeft4 e c.left ++ encList4 e (replicate i blank)` |
| `bz_padCfg_decomp` | 整配置 4 字段全写出（PaddedTape 级一条拿全） |

**这是真的、可复用的。** 5′ 出口的右带确实能拆成「头块余 3 格 ++ 右块编码 ++ 补白」。

---

## 2. 证否：L208 `RouteStepWrite` 的原陈述是假的

原陈述（`InterpBMachineDispatch.lean` §RoutingPlaceholders）：

```
∀ … (qc : Fin ctrl) (ι : Option Bool → Fin (altCount m B)) …,
  ∃ t L₀ a tl, lift5 ι qc (stepPhaseOut M e c' i j) = writePhaseIn … t L₀ a tl
```

**致命的两个自由参数**：

### (a) 状态分量：`qc` 必须恰好是 6′ 入口态 `q3 = ctrlState ⟨3, ·⟩`

* `lift5 ι qc γ` 的 `.state` **恒为** `ctrlState qc`（与 `γ` 无关）；
* `writePhaseIn …` 的 `.state` **恒为** `q3 hc = ctrlState ⟨3, ·⟩`；
* `ctrlState` 单射（`InterpBSeg2.ctrlState_injective`）⇒ 等式迫使 `qc = ⟨3⟩`。

但原陈述对 `qc : Fin ctrl` **全称量化**。取 `k=m=P=ki=1, ctrl=4, B=2, qc=⟨0,·⟩`
（`4 ≤ 4` 给出 `hc`），得 `⟨0⟩ = ⟨3⟩`，即 `0 = 3`，矛盾。
→ `routeStepWrite_false : ¬ RouteStepWrite`（已证）。

> 现实含义：5′ 出口的状态是 `ctrlState qc`，而写回相的入口态是一个**固定的** `ctrl` 下标。
> 「同一条带子」不够，还要求 **5′ 出口已经把状态重标到写回相起点**（或路由里显式给 `qc := ⟨3⟩`）。

### (b) 右带分量：`ι` 必须把头块第一格映到 `wmL`，并让 `wmR` 落在可 4-格对齐的 `pack` 之后

`writePhaseIn` 的右带是 `wmL :: pack t ++ wmR :: tl`（`wmL` 必在最前、`wmR` 是切点）。
而 `bz` 右带的第一个元素是 `ι ((e c.head).c1)`——**没有任何东西保证它等于 `wmR`/`wmL`**。
原陈述对 `ι` 无约束，取 `ι` 常函数即破（`wmR` 根本不在带子上）。
`wmL_ne_wmR`（`InterpBMachineWrite`）保证两标记不同 ⇒ 无法凑出切分。

这条是 §1 分解引理**之后的、真正的形状缺口**：`bz` 不插入标记；
`wmL/wmR` 是外层编码区的边界标记，得由**外层编码本来就有**它们（或由一道真迁移插入）。

---

## 3. 真证：修正版 `routeStepWrite_pinned_of_band`

把 §2 的两条约束**显式写出来**，路由就是真定理：

```
routeStepWrite_pinned_of_band
  (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) …
  (qc : Fin ctrl) (hq3 : qc = ⟨3, ·⟩)                       -- 约束 (a)
  (hband : ∀ c' i j,
     ι ((e c'.head).c1) = wmL B2 ∧                          -- 约束 (b) 前半
     ∃ t tl, ι ((e c'.head).c2) :: ι ((e c'.head).c3)
               :: (encList4 e (c'.right ++ replicate j M.blank)).map ι
             = pack t ++ wmR B2 :: tl)                       -- 约束 (b) 后半
  ⇒ ∃ t L₀ a tl, lift5 ι qc (stepPhaseOut M e c' i j) = writePhaseIn … t L₀ a tl
```

证明：左带 / 头格由 `ι` 直接映过去（`L₀ := (encLeft4 …).map ι`、`a := ι ((e c'.head).c0)`），
右带用 `hband` 给 `t / tl`，状态用 `hq3`。4 个字段逐字对上（`Cfg.mk.injEq` + `rfl`）。

**这就是「两条路由还剩什么」的精确答案**：
1. 4.5′（`TranscribeSpec`，L206）—— 把 4′ 出口转成 5′ 入口（含 `qback` 移位相 + 1→4 展开）；
2. 5′→6′（本卡的 `hband`）—— （i）5′ 出口状态钉到 `q3`；（ii）补白后的右带（经 `ι`）
   真的能切成 `wmL · pack t · wmR · tl`。

其中 (ii) 的一半是 §1 已证的分解，另一半（`ι` 的像含 `wmL`/`wmR` 且 4-格对齐）是
**外层编码的装配不变量**，应在 L210 由「外层标记 `mL/mR` 物理相邻于内层区」的编码引理给出。

---

## 4. 4.5′ 槽位：空桥（诚实标注 vacuous）

把 `Dispatcher.transPhase` 从 `Option.none` 换成 `some (identitySlot T)` 能让
`Dispatcher.complete` 变 `true`（`dispatcherWithBridge_complete`，`rfl`）。
但**这什么也没证**：

* `identitySlot` 的 `outP := fun _ _ => True`、`steps := 0`、`inCfg := id`；
* 它把**每个配置接到它自己**，不是 4′→5′ 的路由；
* `TranscribeSpec` 里的 `Ω(L²)` 单带搬家成本一点没少。

⇒ **是否可行**：作为「`Dispatcher.complete` 可被平凡满足」的**反面教材**可行且已提交；
作为「真的填上 4.5′」**不可行**——`complete` 本就不是真义务（L208 已说
`assemblyObligation` 才是）。结论：**不建议**把空桥当成 4.5′ 的交付，
保留 `Option.none` 更诚实。本文件只把它当 vacuity audit 的证据留着。

---

## 5. 交付清单

| 名字 | 状态 |
|---|---|
| `encList4_append` / `encLeft4_append` | 真证（propext） |
| `bz_padCfg_right` / `bz_padCfg_left` / `bz_padCfg_decomp` | 真证（propext）—— §5 要的分解 |
| `routeStepWrite_false` | 真证：原 `RouteStepWrite` **是假命题** |
| `routeStepWrite_pinned_of_band` | 真证：修正版（钉 `qc`+带形约束）成立 |
| `identitySlot` / `dispatcherWithBridge` / `dispatcherWithBridge_complete` | 真证；**明确 vacuous** |

## 6. 给下一卡的输入（L210）

要在**不加 `hband` 作为假设**的前提下证 5′→6′，必须补一条**编码不变量**：

> 外层编码 `entryTape`/`outerState` 的装配保证：内层区（`pack t`）左右紧贴 `wmL` / `wmR`
> 两格标记，且 `lift5` 用的 `ι` 在**块边界格**上的像恰是这两标记。

这条在 L208 的 `RouteStepWrite` 里被**漏写成自由参数**，因此原陈述假。
L210 应先形式化这条「标记相邻 + `ι` 对齐」的不变量（应可由 `InterpBSeg2d` 的
`outerState`/区段不交 `otmGlue_space` 推出），再与 §3 的 `routeStepWrite_pinned_of_band` 复合。
