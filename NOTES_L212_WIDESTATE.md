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

## 4. 诚实边界

- 本段**只**做扫描/回扫两相，不含展开与总等式（那两段会说话）。
- `wideTM` 的 `exp` 相在本段是**占位**（右移自环），`NOTES` 与文件 docstring 都写明「不声称语义」，
  **没有**任何定理把占位 δ 当展开用（无假定理）。
