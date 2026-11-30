# L112 · 镜像移位机 `asymShiftR`（块右移）+ `symRecode → asymShiftR` 两件套并联样板

日期：2026-11-30 · 交付：`PvsNP/UniversalShiftRight.lean`（`EXIT=0`）
`import` 了 `UniversalShiftCfg` / `UniversalShiftAsym` / `UniversalSymRecode` / `Seq`；
**不改任何已存在 `.lean`**。
gate：`lake env lean PvsNP/UniversalShiftRight.lean` → `EXIT=0`（0 error）。
`#print axioms`：
* `asymShiftR_run` → `[propext, Classical.choice, Quot.sound]`
* `asymShiftR_mirror` → `[propext, Quot.sound]`
* `symRecode_to_shiftR_handoff` → `[propext, Classical.choice, Quot.sound]`

---

## §0 出口判词

| 任务条目 | 状态 | 名字 / 步数 |
|---|---|---|
| **1. `asymShiftR`（镜像机，块右移）+ `_run`** | ✅ **成** | `asymShiftR`（= `asymShift.mirror`）+ `asymShiftR_run`：**`2\|bs\|+4` 步**（与 `asymShift` 同步数） |
| **2. 两件套并联样板（`symRecode → asymShiftR`）** | ✅ **成**（带 1 个外挂前提 `hM`） | `symRecode_to_shiftR_handoff`：`TM.seq` 跑 `12w+4+1` 步，落点 = `⟨Sum.inr asymShiftR.start, 带子一字不动⟩` |
| **3. `NOTES_L112_SHIFTR.md`** | ✅ | 本文件 |

**一句话**：`asymShiftR` 不是重抄 `asymShift` 的证明，而是用**通用带子镜像引理** `TM.mirror_run`
一次推出——`mirror M` 在镜像带上跑 `n` 步 = 原机跑 `n` 步的镜像。`asymShiftR_run` 是
`asymShift_run` 的镜像实例化，步数 `2|bs|+4` 与 L97 一致，且**独立 `#eval` 数值核对无误**（§2）。

---

## §1 通用镜像构造（可复用，不限于本机）

| 物件 | 内容 |
|---|---|
| `flipDir` | `left ↔ right`，`stay` 不动 |
| `mirrorCfg c` | `⟨q, left, a, right⟩ ↦ ⟨q, right, a, left⟩`（两侧列表**不反转**：`left` 本就「离头最近在前」，物理带取逆后仍是这个约定） |
| `TM.mirror M` | 每个转移方向翻转，其余（接受/拒绝态、空白、输入编码）一概不动 |
| `TM.mirror_halted` | `M.mirror.halted (mirrorCfg c) ↔ M.halted c` |
| `TM.mirror_move` | `mirrorCfg (M.move s l a r d) = M.mirror.move s r a l (flipDir d)` |
| `TM.mirror_step` | `M.mirror.step (mirrorCfg c) = mirrorCfg (M.step c)` |
| **`TM.mirror_run`** | **`M.mirror.run n (mirrorCfg c) = mirrorCfg (M.run n c)`** ← 核心，`n` 归纳 |

`mirror_move` 的证明只按 `Dir`（3 值）× `left`（空/非空）× `right`（空/非空）穷举，`simp` 即闭
——关键是 `TM.mirror.blank = M.blank`（故 `move` 的「越界补空白」分支两边一致）。

---

## §2 主定理 `asymShiftR_run`（`2|bs|+4` 步）

`asymShiftR := asymShift.mirror`。由 `TM.mirror_run` 一次推出：

```
asymShiftR.run (2|bs|+4) ⟨0, bs ++ (mkB :: rest), b, mkA :: p0⟩
  = ⟨8, (bs ++ [z0]).tailD [] ++ (mkB :: rest), (bs ++ [z0]).headD z0, mkA :: p0⟩
  （要求 b、bs 全体 ≠ mkB 且 ≠ mkA —— 与 asymShift_run 同一组前提，
    因为镜像不改带上的符号，块内格仍须同时避开两锚）
```

**逐字对称**：把 `asymShift_run` 的输入/输出配置各做一次 `mirrorCfg`，就是上式。
`asymShiftR_mirror` 把这条对称性写成机检定理：

```
asymShiftR.run n (mirrorCfg c) = mirrorCfg (asymShift.run n c)   -- 对任意 c
```

**独立数值核对**（`#eval`，不依赖证明）：

| | 输入带（物理：`left.reverse ++ [head] ++ right`） | 输出带 |
|---|---|---|
| `asymShift`（左移） | `mkA, 1, 2, mkB` | `mkA, 2, z0, mkB` |
| `asymShiftR`（镜像/右移） | `mkB, 2, 1, mkA` | `mkB, z0, 2, mkA` |

两者互为整带取逆 ✅：块 `[1,2]` 左移垫右 vs 块 `[2,1]` 右移垫左。

---

## §3 与 L97 §1「诚实条目 2」的分歧（必须记清）

L97 §1 的口头推断是：`asymShiftR` = **「扫左停 `mkA`、搬右停 `mkB`」**，块右移，且在
**同一物理框**（`mkA` 左 / `mkB` 右）内完成。

**这个口头版不是本文的镜像机，也不等价**。逐字镜像的真相：

* `asymShift` 在 `mkA 左 / mkB 右` 的框里「先右扫、再左搬」→ 块**左移**。
* 把它逐字镜像（方向全翻），得到的是在同一条带上「先左扫、再右搬」的机器；
  但物理框**整体被翻了**——新机器的「左锚」是 `mkB`、「右锚」是 `mkA`
  （见 §2 数值表：输入是 `mkB,…,mkA`）。
* 换句话说：镜像机作用在带 `rest…mkB | 块 | mkA…p0` 上，把块**向 `mkA`（右）**移一格、
  左端垫 `z0`。它**不**在 `mkA 左 / mkB 右` 的框里工作。

若 S10 的引擎实际要给的是「**同一物理框**内把块右移」（`mkA 左 / mkB 右`，块右移、
右端垫 `z0`、丢最左格），那不是任何「镜像」能给的——那是**另一个方向的移位算子**，
需另造机（扫右停 `mkB` 后，把块**搬往 `mkB`** 而非搬往 `mkA`）。本卡**未建**它，
但可以判断：它在 3 符号/6 符号下**可行**（同样的 scan+carry 骨架，只是 carry 的停锚改回
`mkB`、垫格方向相反），只是「逐字镜像」给不出来。**不要把它和 `asymShiftR` 混用。**

> 一句话给 S10：**`asymShiftR` 是 `asymShift` 的真镜像（物理框翻面）**；
> 若引擎要「同框右移」，请另开一张卡造 `shiftRightSameFrame`，别拿 `asymShiftR` 顶。

---

## §4 两件套并联样板 `symRecode_to_shiftR_handoff`

用 `TM.seq`（`PvsNP/Seq.lean` 的活版本）把 `symRecode w` 与 `asymShiftR` 串起来，
证明「**第一段落点 = 第二段起点**」（S10 段间接线的接口样板）：

```
(symRecode w |>.seq asymShiftR).run (12w+4 + 1)
    ⟨Sum.inl (5w,0), l, entry.headD blankS, entry.tailD [] ++ a :: rest⟩
  = ⟨Sum.inr asymShiftR.start, l,
      entry'.headD blankS, entry'.tailD [] ++ a :: rest⟩
      （entry  = ent6b w e，  entry' = ent6b w ⟨e.dst, symIdx a, e.dir⟩）
```

* `12w+4` 步：`symRecode` 跑满到接受态 `(0,9)`（=`symRecode_ent6b`）。
* `+1` 拍：`seq` 在 `M.accept` 上「原地换状态」把**一字不动的带子**交给 `asymShiftR.start`
  （`seq_step_accept`）。
* 结论：`left / head / right` 三者与 `symRecode` 落点**逐字相同**，只把状态从 `Sum.inl (0,9)`
  换成 `Sum.inr asymShiftR.start`。这就是「落点能对上」——第二段直接从第一段的带子起步，不搬带。

底座：`TM.seq_run_accept_from'`（`Seq.lean:253`）+ `blankS_eq_z0`（两机空白都是 `0`，
由 `unfold blankS z0; rfl` 机检；`#eval` 也确认 `blankS=0=z0`）。

### ⚠️ 唯一外挂前提 `hM`（未证的「不提前停」计数引理）

`seq` 的接线只有在 `M` **确实跑满 `t` 步才进接受态**时才成立（否则 `seq` 会在中途提前
桥接到 `N`，行为就变了）。`symRecode` 的 `accept = reject = (0,9)`，所以要证：

```
hM : ∀ i < 12w+4, (symRecode w).run i ⟨起点⟩ |>.state ≠ (0,9)
```

`symRecode_ent6b` 只证了「跑满 `12w+4` 步落在 `(0,9)`」，**没证中途不到 `(0,9)`**。
本卡把 `hM` 作为**显式前提**留给 S10（这是 `Seq.lean` 里所有 `seq_run_inl/accept` 的标准做法，
它们本就都带这种「不提前停」前提）。

**怎么补**（若 S10 要无条件版）：`symRecode` 的 `δ` 里 `(0,9)` 只在 `q=(0,11)` 时产出，
`(0,11)` 只在 `q.1=0 ∧ q.2>4 ∧ q.2≠11` 时产出……按 `q.2` 的相位序做一次可达性计数，
约 40–60 行，属 `symRecode` 内部引理。本卡未做（省上下文，且不属「镜像机」本身）。

---

## §5 步数总账

| 段 | 步数 | 对照 |
|---|---|---|
| `asymShiftR`（镜像右移） | `2\|bs\|+4` | **同** `asymShift` / `shiftLeft_gen_cfg` |
| `seq` 交接桥 | `+1` | `seq_step_accept`（原地换状态） |
| `symRecode → asymShiftR` 全段 | `12w+4+1` | `12w+4`（L109）+ `1`（桥） |

---

## §6 已证清单（本文件全部定理）

`flipDir`（+3 条 `@[simp]`）· `mirrorCfg`（+`mirrorCfg_state/left/head/right`）· `mirrorCfg_invol` ·
`TM.mirror`（+`mirror_start/accept/reject/blank`）· `TM.mirror_halted` · `TM.mirror_move` ·
`TM.mirror_step` · `TM.mirror_run` · `asymShift_blank` · `asymShiftR` · `asymShiftR_run` ·
`asymShiftR_steps` · `asymShiftR_mirror` · `blankS_eq_z0` · `symRecode_to_shiftR_handoff`。

零 sorry / 零 admit / 零新 axiom。

---

## §7 S10 接线注意（要点）

1. **别把 `asymShiftR` 当「同框右移」用**（§3）。它是镜像机：物理框翻面（`mkB` 左 / `mkA` 右）。
2. **`seq` 前必须给出 `hM`**（§4）：`symRecode` 的「不提前进 `(0,9)`」。`Seq.lean` 的标准做法。
3. **空白一致已证**：`blankS_eq_z0 : blankS = z0`，`hbl` 直接可用。
4. **状态类型**：`asymShiftR : TM (Fin 10) Sym6`；`symRecode w : TM (ℕ×ℕ) Sym6`；
   `seq` 的状态是 `(ℕ×ℕ) ⊕ Fin 10`。落点状态是 `Sum.inr asymShiftR.start`。
5. 若引擎真正要「同框右移」：另造 `shiftRightSameFrame`（§3 末），`asymShiftR` 顶不上。

---

## §8 交叉引用

* `PvsNP/UniversalShiftAsym.lean`（L97）：`asymShift`、`asymShift_run`（`2|bs|+4`）、`z0`。
* `PvsNP/UniversalSymRecode.lean`（L109）：`symRecode`、`symRecode_ent6b`、`blankS`、`symIdx`。
* `PvsNP/Seq.lean`：`TM.seq`、`seq_run_accept_from'`、`seq_step_accept`。
* `PvsNP/TuringMachine.lean`：`TM`、`Cfg`、`Dir`、`TM.move/step/run/halted`。
* `NOTES_L97_SHIFTASYM.md` §1（诚实条目 2）、`NOTES_L109_SYMRECODE.md` §5/§6。
