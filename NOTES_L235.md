# L235 · 6′ 写回机 × `blockCode` 复合

新文件 `PvsNP/InterpBWriteBlockCode.lean`（不改任何已存在 `.lean`），namespace `PvsNP.InterpBWriteBlockCode`。

## 补的是哪块（L232 诚实边界）

L232 明写「**不声称** 6′ 写回机自身的 `run`」。L205 已在 `Fin (stateCount …)` 侧给了
`writePhase_run`（`2·|pack t| + 4` 步落 `writePhaseOut`）；L228 给了 `Fin 4 → Fin (altCount m B)`
的 `blockCode` 及 6′ 真带（尾 `[]`）**无条件**路由存在 `routeStepWrite_block_nil`。
本卡把两者复合，让写回机真正跑在 `Fin 4` 带经 `blockCode` 投影出的带形上。

## 交什么

| 名字 | 内容 |
|---|---|
| `writePhase4` | 6′ 写回机在 `Fin 4` 侧入口：`⟨q3, L₀, a, l6.map blockCode⟩` |
| `writePhase4_eq_in` | `l6.map blockCode = wmL :: pack t ++ [wmR]` ⇒ `= writePhaseIn t L₀ a []` |
| `writePhase4_run` | **真 `run`**：`2·|pack t| + 4` 步落 `writePhaseOut … t L₀ []`（同一台 `WTM`、同一步数） |
| `writePhase4_decode` | 区段 `unpack = some t` ∧ 答案格 `= wAns` ∧ 状态 `Sum.inl (p, ans)` |
| `writePhase4_space` | 空间逐字 `=`（写回零开销，经 `blockCode` 保持格数） |
| `writeback4_obligation_holds` | `Fin 4` 侧写回义务：**∃** `l6`（`blockCode` 像 = 带形）+ 上述四条全成立 |

## 证明要点

* 复合是**真**复合：机器仍是 L205 的 `WTM`，步数未变；只把右带换成 `l6.map blockCode`。
* `writePhase4_eq_in` 是唯一「对齐」步（`unfold` 两个 `def` + `rw [hl6]`，剩 `rfl` 级）；
  其余三条全是 `rw [writePhase4_eq_in]` 后直接调用 L205 的对应定理（`tl := []`）。
* 义务里 `l6` 的存在性由 `routeStepWrite_block_nil`（L228，无条件）给出。

## 诚实边界

* 不声称转写机存在性（`TranscribeSpec`，L206）；不声称 `blockSim4` 整机 `run`（L231）。
* `l6` 只是**存在**，具体串由路由给出；其格数不影响空间等式（结论在 `blockCode` 像上比较）。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；不改任何已存在 `.lean`。
Gate：`lake env lean PvsNP/InterpBWriteBlockCode.lean` → `EXIT=0`。
