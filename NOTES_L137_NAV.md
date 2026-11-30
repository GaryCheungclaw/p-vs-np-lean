# L137 · 走位桥：移位落点 → 重编码入口（右支接线的最后一段）

日期：2026-11-30 · 交付：`PvsNP/UniversalNavBridge.lean`（新文件，**不改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/UniversalNavBridge.lean` → **EXIT=0**（仅 mathlib 本地改动 warning，本仓他卡同款）。
`#print axioms`：全部主定理只依赖 `[propext, Classical.choice, Quot.sound]`。零 sorry / 零假定理。

---

## §0 判词（先给结论）

| 问题 | 答 |
|---|---|
| 2 状态走位机造出来了吗？ | ✅ `navBridge : TM (Fin 2) Sym6`（`0` 左扫，`1` 停） |
| 「头在块末格 → 头在块首格」机检了吗？ | ✅ `navBridge_walk` / `navBridge_run`（精确落点） |
| 走位步数 | **`\|bs\| + 2`**（不是 `\|p0\|`，见 §3；= `pre.length + 3`） |
| 走位落点 | 头 = **`z0`**（块左首格）、`left = mkA :: rest`、`right = bs'.reverse ++ b1 :: mkB :: p0` |
| 落点 = `symRecode` 入口吗？ | ❌ **永远不是**。入口头格 = `phi true`，而 `z0 ≠ phi true`（`navGap`，`decide`） |
| 所以接上了没有？ | **没接上**。缺的不是走位（位置能到），是**内容** |
| `K6b` 的 `(d+1)` 导航项够不够 | **步数**：`\|bs\|+2`，若 `\|bs\| ≤ d` 则 `≤ d+2`，比 `d+1` **还多 1**；**更根本**：这一项是导航预算，补不了 §4 的内容洞 |

---

## §1 走位机（为什么是「纯移动」）

`navBridge : TM (Fin 2) Sym6`：

* 状态 `0` = 左扫：读非 `mkA` ⇒ `(0, s, left)`；读 `mkA` ⇒ `(1, mkA, right)`（右回一格并停）。
* 状态 `1` = 接受（=拒绝）：任意符号 `stay`。

它**只移动、只写回原符号**，因此**带子内容守恒**——这是后面「内容洞」判词的关键：
走位能把「块首格」摆到头下，但摆不动块里写的是什么。

## §2 机检的砖

| 定理 | 内容 |
|---|---|
| `not_halted_zero` | 状态 `0` 不是停机态 |
| `step_left` / `step_mkA` | 状态 `0` 的两个单步分支（写回原符号 / 右移接受） |
| **`navBridge_walk`** | **通用走位**：`run (pre.length + 3) ⟨0, (pre ++ [c]) ++ (mkA :: rest), h0, rr⟩ = ⟨1, mkA :: rest, c, pre.reverse ++ h0 :: rr⟩`（`h0, c, pre` 全 `≠ mkA`） |
| **`navBridge_run`** | 塞进移位落点（`pre = bs'`、`c = z0`、`h0 = b1`）：`run (bs'.length + 3)`，落点头 = **`z0`** |
| `nav_steps` | `(L-1) + 3 = L + 2`（`1 ≤ L`） |
| **`z0_ne_phi_true`** | **`z0 ≠ phi true`**（`decide`；`z0 = ⟨0⟩`，`phi true = ⟨2⟩`） |
| `nav_landing_head` | 走位落点头格恒为 `z0` |
| **`navGap`** | **走位落点头格 `z0` ∧ `z0 ≠ phi true`** ⇒ 走位落点永不等于重编码入口 |
| `nav_exceeds_navbudget` | `L + 2 ≤ d + 2`（`L ≤ d`） |

## §3 步数账：为什么是 `|bs|+2` 而不是 `|p0|+K`

走位是**向左**扫过「块」（块在头的左边，`left` 近端在前），所以步数吃的是**块长** `|blk| = |bs'| + 1`，
扫完 `blk` 后还多两拍（撞 `mkA` 一拍 + 回退一格一拍）⇒ `|bs'| + 3 = |bs| + 2`。
**与右侧 `|p0|` 无关**（任务指派里猜的 `≤ 2|p0| + 常数` 不成立；真实依赖是块长，诚实记在这里）。

## §4 缺口（唯一一条，机检坐实）：位置对了，内容不对

移位落点的块（`mkA` 与 `mkB` 之间）是 `z0 :: bs.reverse`（左首格 = `z0`）；
走位把它搬正后，头正好压在 `z0` 上。但 `symRecode_run` / `symRecode_ent6b` 的入口要的是：

```
⟨(5w,0), l, phi true, (ent6b w e).tailD [] ++ a :: rest⟩
```

**头格必须是 `phi true`**。机检：`z0 ≠ phi true`（`z0_ne_phi_true`，`decide`）。
⇒ 无论 `w, e, bs` 取什么、位子摆得多正，走位落点都**不可能**等于重编码入口。

所以 **`(d+1)` 导航项补不了这个洞**：洞是「移位产出的块 `z0 :: bs.reverse` ≠ 入口块 `ent6b w e`」，
这是**内容/重建**差，不是**导航**差。要接上，得在「移位 → 走位」之后插一段**重建/重编码**，
把块 `z0 :: bs.reverse` 改写成 `ent6b w e`（首格 `phi true`）；纯走位做不到。

## §5 给下一步（不在本文件动，不改已存在 `.lean`）

两条路，记账要重算：

1. **换移位机**：若右支真正要的是「同框块左移」（`asymShift`，L97；L135 NOTES §4 已指出），
   落点形完全不同——先复跑那条的精确落点，再谈走位。
2. **保留 `shiftRightSameFrame` + 补重建段**：在走位之后插一段把 `z0 :: bs.reverse ↦ ent6b w e`
   的重建机（这其实更像把 `symRecode` 的「写入口块」职责前移，得单独造 + 单独记步数）。

无论哪条，`K6b k w d = (3d+5) + (d+1) + 8 + (3k + (2w+8))` 里那笔 `(d+1)` 都**不够**：
步数上 `|bs|+2` 已可能到 `d+2`，性质上它只是导航、补不了内容重建。

## §6 遗留

* `if_pos` / `if_neg` 弃用 warning（本仓他卡同款，不影响 `EXIT=0`）。
* **内容重建段**——新的缺件（比走位更重），语义见 §4/§5。
