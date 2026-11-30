# NOTES L212 — 宽状态转写机（方案 A）：状态 = `Q × Γ × 块内相位`

新文件：`PvsNP/InterpBTranscribeWide.lean`（**未改任何已存在 `.lean`**）。分阶段提交（`feat(L212a/b/c)`）。

---

## 0. 一句话

依 L211（`689f057`）判定「接口不钉死状态数」，把 L202 的转写机状态由
`Fin (stateCount k P ki ctrl)`（**与字母表无关**、因而扛不住符号）换成
**`WState Q Γ = ⟨q : Q, a : Γ, ph : WPh⟩`** —— `a` 就是随身携带的符号，
`blockSim.BState` 的同款形状。字母表不换（仍是 `Γ`），只换状态。于是 `|Γ| ≤ |Q|` 的
鸽笼障碍（`carrier_requires_card`）**被绕开**：状态基数 `|Q|·|Γ|·5 ≥ |Γ|`。

---

## 1. 机器 `wideTM base qacc qrej : TM (WState Q Γ) Γ`

```
start  = ⟨base.start, base.blank, scan⟩
accept = ⟨qacc, base.blank, fin⟩
reject = ⟨qrej, base.blank, fin⟩
blank  = base.blank ;  inp = base.inp
δ:
  scan : g = blank ⇒ (⟨q,a,rw0⟩, g, stay)   否则 (⟨q,a,scan⟩, g, right)   -- a 保持不变
  rw0  :            (⟨q,a,rw⟩,  g, left)
  rw   : g = blank ⇒ (⟨q,a,exp⟩, g, stay)   否则 (⟨q,a,rw⟩,  g, left)     -- a 保持不变
  exp  : 展开相（占位：本阶段只右移，不声称语义）
  fin  : 自环
```

**关键简化**：扫描/回扫两相写回的是**当前头格 `g`**（原样写回、保带不变），
状态里 `a` 只是「占位」并保持不变 ⇒ 单步与 `run` 闭式里状态**恒定**，证明干净。

**停机**：`accept`/`reject` 都带 `WPh.fin`，故任何非 `fin` 相位恒不停机
（`wide_not_halted`，只靠 `congrArg WState.ph` + 构造子区分，无需额外假设）。

---

## 2. 本阶段（L212a）已证（全部真证，零 sorry）

| 名字 | 内容 |
|---|---|
| `WPh` / `WState` | 宽状态：相位 + 携带符号 |
| `wideTM` | 宽状态转写机（四相 δ + 停机壳） |
| `wide_not_halted` | 非 `fin` 相位恒不停机 |
| `wide_init_cons` / `wide_init_nil` | `init` 逐字展开 |
| `wide_step_scan_cons` / `_nil` / `_blank` | 扫描相单步 |
| **`wide_scan_run`** | `\|R\|+1` 步把右带整段扛到左栈、头落空白，**状态不变** |
| `wide_step_rw0_nil` / `_cons` | 回扫起点单步（无条件左移） |
| `wide_step_rw_nil` / `_cons` / `_stop` | 回扫相单步（符号格左移、空白格停） |
| **`wide_rewind_run`** | 从 `⟨rw, L, g, r⟩` 走 `\|L\|+2` 到 `⟨exp, [], blank, L.reverse ++ g :: r⟩` |
| **`wide_rewind_run₀`** | 从 `⟨rw0, R, blank, []⟩` 走 `\|R\|+2` 到 `⟨exp, [], blank, R.reverse ++ [blank]⟩` |

判据（L212a）：`lake env lean PvsNP/InterpBTranscribeWide.lean` → **EXIT=0**；
`grep sorry|admit` → 空；`#print axioms` ⊆ `{propext}`（无 `Classical.choice`/`Quot.sound` 依赖）。

---

## 3. 阶段划分与动机

- **L212a（本段）**：扫描 + 回扫两相。这是 L202 `tr_scan_run`/`tr_rewind_run` 的**宽状态重做**，
  状态类型从窄变宽后逐条重证；`a` 字段在两相不承担语义（占位），证明反而更简。
- **L212b（下一段）**：1→4 展开相。此相**真正使用 `a` 字段**——读入当前符号 `a ↦` 走带把它写成
  4 格块 `blockOf a`。这是 L206 卡死的正是这一步（窄状态写值只由状态定 ⇒ 搬不动符号），
  宽状态因 `a` 随身而可写。计划：每符号「读入 `a` → 走至写入点 → 写 4 格 → 回走」，总步 `O(L²)`，
  目标 `≤ transcribeCost L`。
- **L212c（再下一段）**：收尾相 + `wide_transcribe_run` 总等式（`init x → transcribeTape` 形态），
  兑现 / 改写 `TranscribeObligation`（`Q` 窄 vs `WState` 宽，类型不同 ⇒ 视情况另立
  `TranscribeObligationWide` 并给关系，NOTES 说清）。

---

## 4. L212b · 展开内核（单符号原子步）- 已证

窄状态在固定读格写值只由状态定 ⇒ 写不出 4 个不同格（`carrier_requires_card`）。
本段把「读符号 → 写其 4 格块」的原子步真证：`exOne blk ι blank : TM (ESt Γ) Γ`，
状态 `ESt Γ = ⟨a : Γ, ph : EPh⟩`（携带符号 + 相位），4 步把当前符号 `c` 连同右侧 3 格
换成 `(blk c).toList` 的 `ι`-像。

| 名字 | 内容 |
|---|---|
| `EPh` / `ESt` | 展开原子步相位/状态（携带符号） |
| `exOne` | 原子步机：读 `c` 存 `a`，依次写 `ι c0..c3` 到连续 4 格 |
| `exOne_not_halted` | 非 `done` 相位不停机 |
| `ex_step_rd` / `_w1` / `_w2` / `_w3` | 四步单步引理 |
| **`ex_one_run`** | 原子步 `run` 闭式（4 步，头停块末格 `ι c3`，状态 `done` 携带 `c`） |
| **`ex_one_allCells`** | 原子步纸带效果：`⟨c,b1,b2,b3⟩` 段 → `(blk c).toList` 的 `ι`-像 |

判据（L212b）：EXIT=0；无 sorry；`ex_one_run`/`ex_one_allCells` 公理 ⊆ `{propext}`。

---

## 5. 诚实边界（未完成项，供下一段接）

**整条 1→4 展开（多符号 `wide_expand_run`）尚未完成。** 原因（也是必须写清的技术事实）：
单带把 1 格改成 4 格，若输入符号在带上**紧排**（相邻符号占据后续格），则展开某符号必须把
它右侧的**后缀整体右移 3 格**——这是「走到空白再走回」的搬运相（`O(带长)`/符号 ⇒ 总 `O(L²)`），
本段的原子步 `exOne` 只覆盖「右侧 3 格是空白工作格」的情形（读入 → 写 4 格），**不含**后缀搬运循环。

- 已证：`wideTM` 的扫描/回扫两相（L212a）+ 展开**原子步**（L212b）。
- 待做（L212c）：把 `exOne` 的 δ 接进 `wideTM` 的 `exp` 相，补「右移后缀 3 格」搬运相，
  用 `S : List Γ` 上的归纳证 `wide_expand_run`（步 `≤ transcribeCost L`），再做收尾相与
  `wide_transcribe_run` 总等式，兑现/另立 `TranscribeObligationWide`。
- 本处**无假定理**：`wideTM.exp` 仍是占位（docstring 与 NOTES 都写明不声称语义），
  `exOne` 是独立真机、真证原子步，未冒充整条展开。

---

## 6. 诚实边界小结（L212a/b）

- 本两段**只**交：扫描/回扫两相（完整真证）+ 展开原子步（完整真证）。
- **未交**：多符号展开循环、收尾相、总等式、`TranscribeObligation(Wide)` 兑现。
- 全程零 `sorry`/`admit`；公理 ⊆ `{propext}`；未改任何已存在 `.lean`。

