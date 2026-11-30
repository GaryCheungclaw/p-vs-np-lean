# L142 · `step6` 左支（`dir = left`）接线：复用右支 `wire` 范式

日期：2026-11-30 · 交付：`PvsNP/UniversalStep6LeftWire.lean`（新文件，**不改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/UniversalStep6LeftWire.lean` → **EXIT=0**（仅 mathlib 本地改动 warning，本仓他卡同款）。
`#print axioms`：全部主定理只依赖 `[propext, Classical.choice, Quot.sound]`。零 sorry / 零假定理。

---

## §0 判词（先给结论）

| 问题 | 答 |
|---|---|
| 左支用哪台移位机？ | **`asymShift`（L97）**——同框块**左移**（`mkA` 左锚 / `mkB` 右锚） |
| 为什么不是 `asymShiftR` / `shiftRightSameFrame`？ | `asymShiftR` = `asymShift` 真镜像、**物理框翻面**（`mkB` 左 / `mkA` 右）⇒ 不是同框左移（L112 §3）；`shiftRightSameFrame` = 同框右移，已被右支占用 |
| 左支接线成了吗？ | ✅ **成了**（`lw6_run`，机检）。`wire_run` 对任意 `TM (Fin 10) Sym6` 成立，`asymShift.blank = z0`（`rfl`）⇒ **接线一行不改**（L135 §4 预告兑现） |
| 改动量 | 只换落点引理：`shiftRightSameFrame_run` → `asymShift_run` |
| 步数 | `(2|bs|+4) + 1 + m + 1 + 1 = 2|bs| + m + 7`（`lw6_steps`，与右支同） |
| 落点形状 | `⟨Sum.inr 1, c2.left, mkA, c2.right⟩`（同右支） |
| **L137 那个「位置对、内容错」的洞** | **左支也有，但更轻**：头已**在块首格**（**不用走位**！），缺的只是**内容重建**（§4） |

---

## §1 为什么是 `asymShift`（不是镜像机）

L112 §3 把三台机的关系钉死了：

| 机 | 方向 | 物理框 | 谁用 |
|---|---|---|---|
| `shiftRightSameFrame`（L113） | 同框块**右移** | `mkA` 左 / `mkB` 右 | 右支（L135） |
| **`asymShift`（L97）** | **同框块左移** | `mkA` 左 / `mkB` 右 | **左支（本卡）** |
| `asymShiftR`（L112） | 块右移 | **翻面**：`mkB` 左 / `mkA` 右 | 不用（不是同框） |

左支是右支的**镜像语义**，但「镜像「同框右移」」= 「同框左移」= `asymShift`，
而**不是** `asymShiftR`（`asymShiftR` 连框都翻了，是「整带镜像」不是「同框换向」）。

---

## §2 接线（一行不改，只换落点）

`lw6 w := wire asymShift w`，其中 `wire M w := (M.seq (symRecode w)).seq wAnchor`（L135 定义）。

`wire_run` 对 `M` 是**任意** `TM (Fin 10) Sym6`，只要 `M.blank = z0`；
`asymShift.blank = z0`（`asymShift_blank`，`rfl`）⇒ 直接实例化，证明结构逐字复用：

```
lw6_run = wire_run asymShift w asymShift_blank
            (lw6_shift_landing …) hnh1 (by rw [asymShift_accept]) hrec hnh2 hacc2
```

`lw6_shift_landing` 就是 `asymShift_run`（逐字）：

```
(asymShift).run (2|bs|+4) ⟨⟨0⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩
  = ⟨⟨8⟩, mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩
```

——头落在**移位后块的末/首格**（`left` 近端在前的约定下），`left = mkA :: p0` 原样。

## §3 机检的砖

| 定理 | 内容 |
|---|---|
| `asymShift_blank` / `asymShift_accept` | 空白 `= z0`（`rfl`）/ 接受态 `= ⟨8⟩` |
| `lw6` | 左支复合机 `(Fin 10 ⊕ (ℕ×ℕ)) ⊕ Fin 2` |
| `lw6_shift_landing` | 左移精确落点（`2|bs|+4`、`⟨8⟩`、同框左移） |
| **`lw6_run`** | **左支主定理**：左移精确落点 + 重编码 `m` + 回锚 1 + 交接 2 ⇒ 接受态 + `mkA` 回头格 + `left/right` 原样 |
| `lw6_steps` | `(2L+4)+1+m+1+1 = 2L+m+7` |
| `lw6_landing_nil_shape` | `bs = []`：落点 `= mkA | z0 | mkB :: rest` |
| `z0_ne_phi_true` | `z0 ≠ phi true`（`decide`，`z0=⟨0⟩`、`phi true=⟨2⟩`） |
| **`lw6_landing_head_ne_entry_nil`** | **左支的洞（机检）**：`bs=[]` 落点头格 `z0 ≠ phi true` ⇒ 落点 ≠ 重编码入口 |

---

## §4 L137 那个洞在左支的形态（**比右支轻**）

先回顾右支（L137）：`shiftRightSameFrame` 落点头在**块末格**、右尾 `mkB :: p0`；
要接重编码入口得先把头从块末搬到块首——**先缺走位、再缺内容**（两道）。

左支（`asymShift`）的落点：

```
left = mkA :: p0,  head = (bs ++ [z0]).headD z0,  right = (bs ++ [z0]).tailD [] ++ (mkB :: rest)
```

* **头已经在块首格**（`(bs ++ [z0])` 的首格）⇒ **位置天然对，不用走位**（L137 的导航那半，左支没有）；
* 但**块内容是左移后的块** `bs ++ [z0]`，不是重编码入口块 `ent6b w e`：
  * `bs = []`：落点 `= mkA | z0 | mkB :: rest`，头格 `z0 ≠ phi true`（`lw6_landing_nil_shape` + `z0_ne_phi_true`）
    ⇒ 落点**永不等于**入口（入口头格 = `phi true`）——**机检实例** `lw6_landing_head_ne_entry_nil`；
  * `bs ≠ []`：头格 `= bs[0]`，右尾 `= (bs ++ [z0]).tailD [] ++ mkB :: rest`——仍是移位后的块，
    一般 ≠ `ent6b w e`（**内容差**，不是位置差）。

**判词**：左支缺的**不是走位**（位置已对），而是**内容重建**一段
（把 `bs ++ [z0] ↦ ent6b w e`，首格置 `phi true`）。这正好是 L137 §5「路 2：补重建段」那一活，
左支把它简化到了「纯改写、无走位」。本文件把它写成 `hrec` 的起点形状**显式接收**，
不自造重建段、不假称它成立。

> 与 L137 的差别一句话：**右支要「走位 + 重建」两段；左支只要「重建」一段**（位置天然对）。

---

## §5 给下一步

1. **内容重建段**（唯一缺件，左/右支共用同一性质、但入口/出口形状不同）：
   把移位落点块改写成 `ent6b w e`。左支入口无需走位，接上后 `wire_run` 结构逐字复用（中间插一次 `seq`，多 `+1+t`）。
2. `hrec` 的「不早停」`hnh2` 仍是显式前提（与 L135 / L112 的 `hM` 同款，计数引理，不是新数学）。
3. 状态数：`asymShift` 也是 `Fin 10`，`K6b` 记账口径与右支完全一致（见 L135 §5，`≤ 11d+25`），本卡不重复。

---

## §6 交叉引用

* `PvsNP/UniversalStep6RightWire.lean`（L135）：`wire`、`wire_run`、`symRecode_blank_z0`、`wAnchor_run_one`。
* `PvsNP/UniversalShiftAsym.lean`（L97）：`asymShift`、`asymShift_run`（`2|bs|+4`）、`z0`。
* `PvsNP/UniversalSymRecode.lean`（L109）：`symRecode`、`symRecode_ent6b`、`phi`、`blankS`。
* `PvsNP/UniversalNavBridge.lean`（L137）：`navGap`、`z0_ne_phi_true`（右支走位+内容洞）。
* `NOTES_L135_RIGHTWIRE.md` §3/§4、`NOTES_L112_SHIFTR.md` §3、`NOTES_L137_NAV.md` §4。
