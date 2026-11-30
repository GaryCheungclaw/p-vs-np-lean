# L135 · `step6` 右支接线：移位 × 重编码 × 回锚（状态类型桥，机检通过）

日期：2026-11-30 · 交付：`PvsNP/UniversalStep6RightWire.lean`（**284 行**）
`import PvsNP.UniversalShiftSameFrame / UniversalStep6Final / SeqLift`；**不改任何已存在 `.lean`**；**不依赖帧引理**。
gate：`lake env lean PvsNP/UniversalStep6RightWire.lean` → **EXIT=0**（只有 mathlib 本地改动 warning，本仓他卡同款）。
`#print axioms`：全部主定理只依赖 `[propext, Classical.choice, Quot.sound]`。零 sorry / 零假定理。

---

## §0 判词

| 问题 | 答 |
|---|---|
| 状态类型桥（三段状态类型不同） | ✅ **成了**（`wire_run`，机检） |
| 移位段放进复合机了吗？ | ✅ 精确落点（`rw6_run`，`2|bs|+4` 步、接受态 `⟨8⟩`） |
| 回锚段放进复合机了吗？ | ✅ 1 步（`wAnchor_run_one`），落点 `mkA` 补回头格 |
| 步数 | `(2|bs|+4) + 1 + m + 1 + 1 = 2|bs| + m + 7`（`rw6_steps`） |
| 落点形状 | `⟨Sum.inr 1, c2.left, mkA, c2.right⟩`；带子 `c2.left.reverse ++ mkA :: c2.right`（`rw6_run_tape`） |
| **缺什么** | **一条走位桥**：移位落点 ≠ 重编码起点（见 §3，已机检 `mkB ≠ phi`） |
| 要不要帧引理（S1）？ | **不要**。全程裸 `Sym6` 带子上的 `run`，不含任何帧引理假设 |
| `K6b` 的账 | 移位段占 **10** 状态，L68 留的是 `8` ⇒ 差 2；按 10 记 `≤ 11d+25`（`K6b_shift10`） |

---

## §1 造了什么（为什么不是「拼 `TM.run`」）

三段机的状态类型两两不同，`TM.run` 只在单台机里跑：

| 段 | 机 | 状态类型 | 步数 |
|---|---|---|---|
| 1 移位 | `shiftRightSameFrame`（L113） | `Fin 10` | `2|bs|+4` |
| 2 重编码 | `symRecode w`（L109） | `ℕ × ℕ` | `12w+4` |
| 3 回锚 | `wAnchor`（L115 §7） | `Fin 2` | `1` |

按 L127 `ea6` 范式（`Sum` 抬升 + 旧接受态上 `stay` 一步切相）——本仓已有的 `TM.seq`
就是**同一范式的一般化**（`Seq.lean` 的 `TM.seq` 定义：`Sum.inl M.accept ↦ Sum.inr N.start`、`Dir.stay`），
所以直接用它，不重抄 `ea6`：

```lean
def wire (M : TM (Fin 10) Sym6) (w : ℕ) : TM ((Fin 10 ⊕ (ℕ × ℕ)) ⊕ Fin 2) Sym6 :=
  (M.seq (symRecode w)).seq wAnchor        -- 语法上就是：移位 → 重编码 → 回锚
def rw6 (w : ℕ) := wire shiftRightSameFrame w
```

每段交接 = `1` 拍（`seq` 的 `stay`）。两段交接 ⇒ `+2`。

## §2 机检的砖

| 定理 | 内容 |
|---|---|
| `shiftRF_blank` / `symRecode_blank_z0` / `wAnchor_blank_z0` | 三段空白都 `= z0`（`seq` 接线的唯一必要前提） |
| `wAnchor_run_one` | 回锚 1 步：`⟨start,l,a,r⟩ ↦ ⟨accept,l,mkA,r⟩` |
| `seq_no_halt_phases` | 「复合段沿途不停机」由两段各自不停机**推出**（不是新假设） |
| **`wire_run`** | **三段 `run` + 不早停 ⇒ 复合机 `k+1+m+1+1` 步落点 = 接受态 + `mkA` 补回头格 + 第 2 段落点 `left/right` 原样** |
| `rw6_shift_landing` / `shiftRF_accept` | 移位段精确落点（`2|bs|+4`、`⟨8⟩` 接受态） |
| **`rw6_run`** | 通用 `wire_run` 里塞进移位精确落点 ⇒ 右支主定理 |
| `rw6_run_tape` | 带子 `= c2.left.reverse ++ mkA :: c2.right` |
| `rw6_steps` | `(2L+4)+1+m+1+1 = 2L+m+7` |
| `K6b_shift10` | `K6b - 8 + 10 ≤ 11d + 25` |
| `mkB_ne_phi_true` / `_false` / `_f6none` | 缺口的机检证据（见 §3） |

`wire_run` 的证明结构（两次 `seq_run_append_cfg_free`）：

1. `M` 跑 `k` 步到接受态 → 交接 1 拍 → `symRecode` 跑 `m` 步（`h1st`）；
2. `hacc'`：第 1+2 段落点 = 复合机接受态（`Sum.inr (0,9)`）；
3. `hnh'`：复合机前 `k+1+m` 步不停（`seq_no_halt_phases`，由 `hnh1` + `hnh2` 推出）；
4. 交接 1 拍 → `wAnchor` 跑 **1** 步（`seq_run_append_cfg_free`，第 3 段无条件）。

## §3 缺口（唯一一条）：移位落点 → 重编码起点缺**走位桥**

移位段（`shiftRightSameFrame_run`，逐字）：

```
run (2|bs|+4) ⟨⟨0⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩
  = ⟨⟨8⟩, (bs ++ [z0]).tailD [] ++ (mkA :: rest), (bs ++ [z0]).headD z0, mkB :: p0⟩
```

* 头站在**移位后块的末格**（`right` 的第一格是 `mkB`）；
* `right = mkB :: p0`。

重编码段（`symRecode_ent6b`）要的起点：

```
⟨(5w,0), l, (ent6b w e).headD blankS, (ent6b w e).tailD [] ++ a :: rest⟩
```

* 头站在**目标入口块的首格**（`= phi true`）；
* `right` 以**入口块 5w 字段的余下部分**开头（`phi` 的像，`f6` 值域只有 `0/1/2` 号符号）。

**机检证据**：`mkB = 5`，而 `phi true / phi false / f6 none` 都不是 `5`
（`mkB_ne_phi_true` / `mkB_ne_phi_false` / `mkB_ne_f6none`，`decide`）⇒ 移位落点的
`right = mkB :: p0` **永远不可能**等于重编码要求的 `(ent6b …).tailD [] ++ a :: rest`。
所以两者之间**必须**有一条走位段（把 `head` 从块末格移到目标块首格、把上下文摆成入口块形）。

这条走位段正好是 `K6b` 里 `(d+1)` 那项导航预算对应的活（L68 记账已经给它留了位置），
但**本文件不自造它**。`rw6_run` 把重编码起点写成 `hrec` 的**显式前提**，即：

```
hrec : (symRecode w).run m ⟨(symRecode w).start, c1.left, c1.head, c1.right⟩ = c2
```

——`c1` 就是移位落点。谁要是先把走位段造出来（目标形：移位落点的 `(left,head,right)`
→ `⟨(5w,0), l, phi true, ent6b-tail ++ a :: rest⟩`），把它接在 `wire` 中间即可，
`wire_run` 的证明结构逐字复用（多插一次 `seq`，多 `+1+t`）。

## §4 语义口径（诚实，避免写错分支名）

* 本文件按**任务指派**把 `shiftRightSameFrame` 当右支的移位段。按 L113 的几何，
  它实现的是 **`mkA 左 / mkB 右` 框内块右移**（`σ = swap mkA mkB` 抬升 `asymShiftR`）。
* 若右支要的其实是**同框块左移**（S4 的 `dir = right`：`newleft = sym :: L`、`newright = R.tail`，
  对应 L97 的 `asymShift` 同向机），**接线一行不用改**：`wire_run` 对 `M` 是**任意** `TM (Fin 10) Sym6`，
  只要 `M.blank = z0`（`asymShift.blank = z0`，`rfl`）⇒ `wire asymShift w` 直接可用。
  `rw6_run` 同理，把 `rw6_shift_landing` 换成 `asymShift_run` 的落点即可。
* 两者都不涉及左支/stay 支，不碰 `UniversalEngineFrameGen.lean` / `SliceFamilyV6B.lean` / `MulVarBlockSim.lean`。

## §5 `K6b` 账（顺手核的那笔）

`K6b := (3d+5) + (d+1) + 8 + (3k + (2w+8))`（L68）。

* 移位段真实状态数 = **10**（`Fin 10`，`asymShift` 的 `0..9`；`mapTM`/`mirror` 都不改状态类型）；
* `K6b` 里给它留的是 `8` ⇒ **少记 2**；
* 机检账（不改 `K6b`，本文件自加）：`K6b k w d - 8 + 10 ≤ 11d + 25`（`K6b_shift10`，`k,w ≤ d`）。

⇒ 若把移位按 10 记，段集合的总状态上界应写成 **`≤ 11d + 25`**。要不要改 L68 的记账口径，
是下一步的账务决定，不在本文件里动（不许改已存在 `.lean`）。

## §6 遗留

* `if_neg` 弃用 warning 类（本仓他卡同款，不影响 `EXIT=0`）。
* **走位桥**（§3）——唯一的缺件，目标形已固定。
* 重编码段的「不早停」`hnh2` 仍是显式前提（与 L112 `symRecode_to_shiftR_handoff` 的 `hM` 同款），
  它是**计数引理**，不是新数学；`seq_no_halt_phases` 只负责把它从单段抬到复合段。
