# NOTES · L200 — 4.5′ 转写相（`PvsNP/InterpBTranscribe.lean`）

**基线**：L198（`99551ef`，`InterpBEntryBridge.lean`）判定 4′ `entryTape` 与 5′ `stepPhaseIn`
**类型层不相容**，`entryBridge` 等式写不出来；给出规格 `TranscribeSpec`（`def … : Prop`），当时**未实现**。

**本卡**：把 `TranscribeSpec` 的**带内容部分全部证掉**，只剩一条纯时序义务，并证明
`TranscribeSpec ↔ TranscribeObligation`（等价，不是单向蕴含）。零 `sorry`；新文件，未改任何已存在 `.lean`。

---

## 1. 交付清单（全部真证）

### 转写表与 1→4 展开（§1）
| 名字 | 内容 |
|---|---|
| `blkOfCell e c` | **有限转写表**：`cellDecode c = some (inl a)` ⇒ `e a`，其余 ⇒ `⟨none×4⟩`。不新建字母表 |
| `blkOfCell_symEmbed` | `blkOfCell e (symEmbed a) = e a`（表在原生格上就是 `e`；用 `cellDecode_symEmbed`） |
| `expandCells e` | 结构递归的逐格 1→4 展开（与 `BlockSim.encList4` 同构） |
| `expandCells_length` | 长度 `= 4 * |s|` |
| `expandCells_encCells` | **核心等式**：`expandCells e (encCells s) = encList4 e s`（4′ 的 1 格/符号 ↔ 5′ 的 4 格/符号） |

### 4′ 带上符号层的定位（§2）
| 名字 | 内容 |
|---|---|
| `drop_counters` | `(cnt^N ++ sep :: l).drop (N+1) = l` |
| `entryTape_decode` | `decCells ((entryTape …).left.drop (N+1)).reverse = some (x.map M.inp)` —— 转写机「知道该写什么」的全部依据 |

### 嵌入 `ι`（§3）
| 名字 | 内容 |
|---|---|
| `one_le_m_of_otm` | `1 ≤ m`（`M.blank : Fin m`，所以 `m ≥ 1`；这是「字母表非空」的精确形式） |
| `one_le_m_plus_B` / `three_le_altCount` | `altCount m B = m+2+B ≥ 3` |
| `iota h` / `iota_injective` | 显式 `none↦0, some false↦1, some true↦2`，**单射** |
| `exists_injective_iota` | **无条件** `∃ ι, Injective ι` |

> 判据：`TranscribeSpec` 的 `∃ι, Injective ι` 那一项**不需要任何假设**就成立——因为 `OTM (Fin k) (Fin m)`
> 本身住着 `blank : Fin m`，故 `m ≥ 1`（`Fin 0` 无人居住）。原先担心的 `altCount < 3` 退化情形在类型层就不存在。

### 纯数据转写（§4）
| 名字 | 内容 |
|---|---|
| `cfgOfEntry M s` | 由符号列重建被模拟机配置（空列取 `(M.oinit []).cfg`） |
| `cfgOfEntry_map_inp` | `cfgOfEntry (x.map inp) = (M.oinit x).cfg` |
| `transcribeTape ι e qc s` | **数据层转写**：`lift5 ι qc (stepPhaseIn M.toTM e (cfgOfEntry s) 0 0)`（`ι` 为自由参数） |
| `transcribeTape_eq` | 真实输入上 `transcribeTape ι e qc (x.map inp) = lift5 ι qc (stepPhaseIn M.toTM e ((M.oinit x).cfg) 0 0)`（**逐字**） |
| `transcribeTape_allCells_cons` / `_nil` | 转写后整带 = `(encList4 e s).map ι`（非空）/ `(encList4 e [blank]).map ι`（空） |
| `transcribeTape_space_cons` / `_nil` | 空间 = `4 * |s|`（非空）/ `4`（空）——计数区与 4′ 补白都消失 |

### 步数账（§5）
- `transcribeCost L = 4·L·(4L+4)`（读一格 + 往返写 4 格 × `L` 个符号）
- `transcribe_cost_poly : transcribeCost L ≤ (4(L+1))²`（`O(L²)`）
- `transcribe_cost_absorbed : configCount k' m' S * ((4(S+1))²+1) ≤ configCount ((k'+1)(kA+1)) (4(m'+1)(mA+1)) S`
  （逐字用 `InterpBStep1.budget_absorb`；指数预算吸收多项式成本，接口不受影响）

### 唯一剩下的义务（§6）
```lean
def TranscribeObligation : Prop := … ∃ ι, Injective ι ∧ ∃ tr : TM (Q k P ki ctrl) (G m B),
  tr.start = scanState p M ∧ ∀ x N, ∃ bd, (∀ t ≤ bd, ¬ tr.halted (tr.run t (tr.init x)))
    ∧ tr.run bd (tr.init x) = transcribeTape ι e qc (x.map M.toTM.inp)
```
```lean
theorem transcribeSpec_iff_obligation : TranscribeSpec ↔ TranscribeObligation
```
⇒ **L198 的规格没变弱也没加强**：它恰好等于「把 `transcribeTape` 这台数据转写用时序走出来」这一条运行等式。

---

## 2. 严格程度

- 零 `sorry` / `admit`；`#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`。
- 没有把 `TranscribeObligation` 当定理用；它是 `def … : Prop`，**只**在 `↔` 的左边出现。
- `GATE`：`lake env lean PvsNP/InterpBTranscribe.lean`，EXIT=0。未跑 `lake build`。
- 依赖 olean：`PvsNP/InterpBEntryBridge.olean` 原本不存在，已用 `lean -o` 先编（EXIT=0，公理同 L198）。

## 3. 剩下那条义务该怎么证（给下一张卡的施工图）

目标：一台 `TM (Q k P ki ctrl) (Fin (altCount m B))`，`start = scanState p M`，即
**与 L192 `initPhaseTM` 同一台机的 δ 继续做**（同字母表、同状态空间，只加相位）。

建议相位（在 `ctrlState` 区里加 3 个 ctrl 值，或复用 `qcnt` 的「已写计数」判别）：

1. **init 段**（已有）：L192 已证 `|x|+1+N` 步到 `entryTape`，头在最右空白、左栈 nearest-first。
2. **回扫段**：头左移找到最左的计数/分隔边界（`≠ markEmbed` 即到符号区），途中**只读不写**；
   步数 = 左栈长 `= |x|+N+1`。
3. **展开段**：逐符号「左移 4 格 → 写块 4 格（块内倒序，因为往左写）→ 右移回来」；
   第 `i` 个符号要跨 `4i` 格 ⇒ 总步数 `≤ 4L·L`（= `transcribeCost` 的量级）。
   写出的格子是 `ι ∘ e` 的四个分量，`ι` 用 §3 的 `iota`；查表 `blkOfCell` 已在 §1 证好。
4. **收尾段**：头右移回最左块首格、状态置 `ctrlState qc`，步数 `4L`。

不变式（和 L192 同款三行）：`相位字段 = 扫描/展开/收尾之一`、`已写区 = ι 像的展开`、`未写区 = 4′ 原带`。
**不停机**：三个相位态都 ≠ `acc/rej`（和 L192 一样要求 `qc ≠ acc ∧ qc ≠ rej`，或把 `acc/rej`
放进 `ctrl` 的尾部保留值）。
**空间**：转写只重写已有格（`left` 长度不涨，`right` 空），空间从 `|x|+N+2` 变 `4|x|`（`transcribeTape_space_*` 已给），
若 `N > 3|x|` 则收敛，否则要借用右侧空白——都在 `configCount` 级预算内，用 `transcribe_cost_absorbed` 接入。

⚠️ 唯一要新加的诚实前提：`qc` 与 `tr.accept/tr.reject` 不撞（同 L192 §3 的处理），
以及「展开段要能区分 `markEmbed cnt/sep` 与 `symEmbed`」——已由 §1 的 `cellDecode`/`blkOfCell` 提供，
**不需要** `hinp`（那是 init 段用的，L192 已付过）。
