# NOTES · L206 — 展开相第三段（`qback` 移位相）：骨架 + 显式接缝 + 障碍论证

**基线**：L204（`3e0f1a5`，`InterpBTranscribeExpand.lean`）交展开相**第一半**（`tr_expand_seek`：
`|hs|+2` 步 `⟨qex,[],blank,hs++[blank]⟩ → ⟨qback, hs.reverse++[blank], blank, []⟩`），
并在 NOTES §4 把 `qback` 起的「每符号 4 格 + 右推剩余 3」移位相留作占位。

本卡新文件 `PvsNP/InterpBTranscribeShift.lean`（**未改任何已存在 `.lean`**），EXIT=0、零 `sorry`/`admit`、
公理 ⊆ `{propext, Quot.sound}`。

---

## 1. 交付清单

| 名字 | 内容 | 强度 |
|---|---|---|
| `shiftTM` | `expandTM` 的扩展：`qback`（空白⇒左移；符号⇒`qcar0` 左移）+ `qcar0/1/2`（三相位循环、左扫）+ `qret` | δ 明确 |
| `shift_step_back_blank_cons` / `_back_sym_cons` | `qback` 单步（空白 / 符号分支，左栈非空） | **真证** |
| `shift_step_car0_blank_cons` | `qcar0` 撞左端空白 ⇒ `qret`（右移回位） | **真证** |
| `shift_step_car0_sym_cons` / `_car1_sym_cons` / `_car2_sym_cons` | 进位链三相位循环单步（左移） | **真证** |
| `shift_car0/1/2_noHalt` | `qcar* ∉ {qacc,qrej}` ⇒ 不停机 | **真证** |
| `landed` | 「展开完成」配置的字面形状（左栈空、头在最左格） | def |
| `SeekPhaseSpec` | 展开相第一半的接缝（对 `shiftTM` 的逐字说法） | def : Prop |
| `ShiftPhaseSpec` | 移位相接缝：`∃ T ≤ transcribeCost \|hs\|`，一步不差到 `landed target` | def : Prop |
| **`tr_shift_run`** | 移位相运行等式（由 `ShiftPhaseSpec` 兑现，步数 `≤ transcribeCost \|hs\|`） | 条件式 |
| **`tr_expand_full`** | **三段串接**：`SeekPhaseSpec` + `ShiftPhaseSpec` ⇒ `\|hs\|+2+T` 步到 `landed target` | 条件式 |
| `transcribeCost_eq` | `transcribeCost L = 4·L·(4L+4)` | 真证 |

## 2. `shiftTM` 的 δ（扩展段）

```
q = qback  : g = blank → (qback, g, left)     -- 左移（左端哨兵）
             g ≠ blank → (qcar0, g, left)     -- 进入位链
q = qcar0  : g = blank → (qret, g, right)     -- 撞左端空白 ⇒ 回位
             g ≠ blank → (qcar1, g, left)
q = qcar1  : g = blank → (qret, g, right); 否 (qcar2, g, left)
q = qcar2  : g = blank → (qret, g, right); 否 (qcar0, g, left)   -- 相位循环
q = qret   : else ⇒ (qret, g, stay)
```

**注意：`qcar*` 的写格语义（`g` 写什么）没有内容——只是「原样写回」。** 这是本卡的诚实边界。

## 3. 为什么 `tr_shift_run` 是条件式（不给假定理）

任务书要求「证 `tr_shift_run`：从 `⟨qback,…⟩` 走到展开完成配置」。**本卡没有无条件真证它**，
因为**该命题在本机模型下不可为真**（见 §4）。按任务书「串不起来就把接缝写成明确 `def … : Prop` + NOTES」
的授权，`ShiftPhaseSpec` 即那条接缝，`tr_shift_run` / `tr_expand_full` 以它为假设给出，**不作无根据断言**。

## 4. 障碍论证（为什么「每符号 4 格 + 右推 3」在此状态空间下不可实现）

**模型事实**：

1. `δ : Q → Γ → Q × Γ × Dir`，一步只**读当前格、写当前格**、再移动一格；状态本身是 `Q k P ki ctrl`。
2. `stateCount k P ki ctrl = k*P + ki + ctrl`（`InterpBSeg2.lean:46`）——**与字母表规模无关**。
   字母表 `altCount m B = m + 2 + B`（`:214`）可随 `m` 任意大。

**推论（非形式论证，本卡未形式化）**：一台机若要在**它当时并不在**的格子上写下「取决于某符号 `a`」的格值，
它必须在离开 `a` 所在的格之后把 `a` 带在状态里。由于 `|Q|` 与 `|Γ|` 无关，固定机不可能携带任意符号：
- 极端特例：**「把一个符号复制到相邻格」就要求 `|Q| ≥ |Γ|`**（`δ(q, blank)` 的输出格必须是常量，
  除非 `q` 区分不同符号）。本机字母表可远大于 `stateCount`。

而「每符号写 4 格 + 右推剩余 3」恰恰需要这种「符号搬运/复制」：
读符号 `a`（在位置 `i`）→ 在位置 `≫ i` 的块区写 `e a` 的 4 格；或把未读右段整体右推 3（等价于逐格搬运符号）。
**两者都要求状态携带符号 ⇒ 在 `Q k P ki ctrl` 上不可实现。**

因此建议的修法（供主代理决策，**本卡不动已存在文件**）：

* **(A) 放大状态空间**：转写机状态改为 `Q k P ki ctrl × (Fin (altCount m B) ⊕ Fin 4)`（状态携带一个符号 + 一个块内下标）。
  这样 1 格右移可做「两格交换 + 进位寄存器」，每符号 3 遍、每遍 O(带长) ⇒ 总 `O(L²) = O(transcribeCost L)`，
  与 L200 的成本口径吻合。代价：`TranscribeObligation`（L200）的机器类型随之改为「状态 × 字母表」，
  纯数据层数学（`expandCells_encCells`、`transcribeTape_eq` 等）**不受影响**。
* **(B) 弱化义务**：让转写机只把展开写到**输入右侧的空白区**（输出 = 前导空白 + 原输入 + 展开），
  再由下游忽略前缀——但这会改变 5′ 入口形状，需与 `stepPhaseIn` 对齐，代价更大。
* **(C) 接受接缝**：把 `ShiftPhaseSpec` 作为**唯一剩余义务**并入 `TranscribeObligation`，并在论文口径里
  标注「转写机的状态空间需要字母表维度」，诚实记录。

## 5. `SeekPhaseSpec` 的可兑现性（下一步最省力的活）

`SeekPhaseSpec` 是 `tr_expand_seek` 对 `shiftTM` 的逐字翻版。`shiftTM` 与 `expandTM` 在
`scanState/qrw0/qrw/qex/qseek` 上的 δ **逐字相同**，所以最省力的兑现路径是任选其一：

* 把 L204 的 `exp_step_*` / `exp_seek_run` / `tr_expand_seek` 照抄到 `shiftTM`（改 `expandTM`→`shiftTM` 加 6 个新态），或
* 证一条**运行同余引理**：两台机若 `accept/reject/blank` 相同、且在「轨道上可达的状态×格」上 δ 相同，
  则 `run` 相同（需要状态不变式，L204 的 `exp_seek_state_inv` 正是现成抓手）。

本卡未做（60 分钟预算内优先交「骨架 + 接缝 + 障碍论证」），留作 L207。

## 6. 判据

* `lake env lean PvsNP/InterpBTranscribeShift.lean` → **EXIT=0**。
* `grep sorry|admit` → 空。
* `#print axioms` 11 条全部 ⊆ `{propext, Quot.sound}`。
* 依赖 olean `InterpBTranscribeExpand.olean` 原缺，已 `lean -o` 先编（EXIT=0）。
* 未跑 `lake build`；未改已存在 `.lean`；`git add` 只加本文件 + 本 NOTES。
