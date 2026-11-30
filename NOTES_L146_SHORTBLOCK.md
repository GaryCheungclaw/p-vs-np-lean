# L146 · 短块情形（块长 `< 5w`）：判定 = **不可达**，右推机器**省掉**

日期：2026-11-30 · 交付：`PvsNP/UniversalShortBlock.lean`（**新文件，不改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/UniversalShortBlock.lean` → **EXIT=0**（仅 mathlib 本地改动 warning，本仓他卡同款）。
`#print axioms`：全部定理只依赖 `[propext, Classical.choice, Quot.sound]`。零 sorry / 零假定理。

---

## §0 判词

| 问题 | 答 |
|---|---|
| 短块（`< 5w`）可达吗？ | **不可达**（对 `layOf6` 派生的块）⇒ 这一整条白省 |
| 为什么？ | 入口块长 `= |ent6b| + (d - 5w) = 5w + (d - 5w) ≥ 5w`（**截断减法只会加长**）；移位**保长** |
| 要用 `5w ≤ d` 吗？ | **不要**。`d < 5w` 时 `d - 5w = 0`，块 = `ent6b` 本体，仍恰 `5w` |
| 右推 `mkB` 的机器造不造？ | **不造**。`rebuild_run`（`= 5w`）+ `rebuild_run_pad`（`≥ 5w`）已覆盖全部可达情形 |
| 是「命题空真」吗？ | **不是**。一般块可以很短（`short_block_witness`：`z0 :: []` 长 1），移位也修不了（`asymShift_keeps_short`）。省掉靠的是长度不变量 |
| 接线时要做什么？ | 引 `shifted_entry_ge_5w` 消掉 `rebuild_run_pad` 的 `hge`，不用再论块长 |

---

## §1 长度不变量的三层机检

| 定理 | 内容 |
|---|---|
| `layOf6_decomp` | `layOf6 = (ent6b ++ replicate (d - 5w) (f6 none)) ++ 其余`（把「入口块」单独拆出来） |
| `entryBlock_len` | 入口块长 `= |ent6b| + (d - 5w)` |
| `entryBlock_ge_ent6b` | `|ent6b| ≤ 入口块长`（`Nat.le_add_right`：截断减法的下限只是 0） |
| **`entryBlock_ge_5w`** | **★ `5w ≤ 入口块长`**（唯一外部输入是 `UnivStep6Full.ent6b_length`：`|ent6b| = 5w`，要求 `EntFits`/`w ≥ 1`） |

关键点：`d - 5w` 是**截断减法**，`d < 5w` 时它是 `0` 而不是负数 ⇒ 块长下界 `5w` 在**任意 `d`** 下都成立，
不需要 `layOf6_prefix_length` 那条 `5w ≤ d` 的假设。

## §2 移位保长

| 定理 | 内容 |
|---|---|
| `headD_cons_tailD` | `l ≠ [] ⇒ l.headD d :: l.tailD [] = l`（还原，不只是同长） |
| `shift_block_eq` | 移位落点块 `= bs ++ [z0]` |
| **`shift_block_len`** | `|bs ++ [z0]| = |b :: bs|` —— `asymShift`（L142 左支）与 `shiftRightSameFrame`（L135 右支）**落点形状相同**，同一条引理全管 |
| `shift_preserves_ge` | `5w ≤ |b :: bs| ⇒ 5w ≤ |移位落点块|` |
| `asymShift_keeps_short` | 反面同理：短块移位后仍短 —— 移位**修不了**短块 |

## §3 主判词（直接给组装用）

```
shifted_entry_ge_5w      : |入口块| = |ent6b ++ 垫| ⇒ 5w ≤ |移位落点块|
shifted_entry_never_short: 同上 ⇒ ¬ (|移位落点块| < 5w)
```

组装时：`rebuild_run_pad` 的 `hge` 与 `rebuild_run` 的 `hL` 之争，由 `d = 5w` 与否分支
（`d = 5w` 走 `rebuild_run`；`d > 5w` 走 `rebuild_run_pad` 并把余量清成 `z0`，邻格读 `z0`、`symIdx z0 = 0` 合法）；
**短块分支不存在**。

## §4 诚实边界

1. `entryBlock_ge_5w` 依赖 `UnivStep6Full.ent6b_length`（要求 `EntFits w e`、`1 ≤ w`）——这是布局侧既有定理，不是我造的。
2. 「重编码把块归一到 `5w`」是 **引用** `UnivSymRecode.symRecode_ent6b`（入口/落点块都是 `ent6b`），本文件**没有**再机检一遍。
3. 本文件只判**块长**；块内容对不对（移位后内容错位需要重写）仍是 L140 `rebuildTM` 的活，已机检。
4. `rebuild_exceeds_navbudget`（`d+1 < 2d+3`）不变：重建段步数仍是 `2|block|+3`，`K6b` 记账不变。

## §5 与 L140 §5 遗留的关系

L140 §5 第 1 条（「块比 `5w` 短需右推 `mkB`」）**结清**：短块不可达 ⇒ 无需右推段。
L140 §5 第 2/3 条（`if_pos` warning、`asymShift` 否证可加强）与本次无关，保持原状。
