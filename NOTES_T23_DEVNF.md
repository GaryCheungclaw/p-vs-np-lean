# T23 · 消掉 `four_run` 的 `hNH₂`/`hNH₃` + 3 段版（2 接缝）

日期：2026-11-29 · 基线 HEAD `dc09d0b` · 新文件 `PvsNP/DeviceFull2.lean`
（零 sorry/admit；公理 ⊆ {propext, Quot.sound, Classical.choice}；未改任何已存在 `.lean`）

## 0. 结论

| 件 | 内容 | 定理 | 状态 |
|---|---|---|---|
| 1 | 「沿途不停机」机械化 | `DevFour.noHalt_seg`（+ `halted_encR`、`segment_run_to_nextCfg`） | ✅ |
| 2 | 无条件 4 段主定理 | `DevFour.four_run'`（`n₁+n₂+n₃+n₄+3` 步，无 `hNH`） | ✅ |
| 3 | 3 段版（2 接缝） | `DevFour.threeTM` / `three_run`（`n₁+n₂+n₃+2` 步） | ✅ |
| 3b | 3 段 ↔ 4 段落点一致 | `DevFour.four_run_prefix3`（= `encL (encR d₃)`） | ✅ |
| 4 | 干净实例（无 `hNH`） | `DevInstance2.hsem_inst'`（3 段机 fin 编码 + `HSem 0 (qFixed t)`） | ✅ |

## 1. 件 1 · `noHalt_seg`（T20 §残留的 80–120 行技术活）

```
noHalt_seg (M₁ M₂) (hblank : M₂.blank = M₁.blank) (n₁ n₂) (c₁)
  (h1 : ∀ j < n₁, ¬ M₁.halted (M₁.run j c₁)) (hn1 : M₁.halted (M₁.run n₁ c₁))
  (h2 : ∀ j < n₂, ¬ M₂.halted (M₂.run j (nextCfg M₂.start (M₁.run n₁ c₁))))
  : ∀ j < n₁ + 1 + n₂, ¬ (segmentTM M₁ M₂).halted ((segmentTM M₁ M₂).run j (encL c₁))
```

按 T20 给的三段路子，与预案逐条对上（一处小改进）：

* **`j ≤ n₁`**：`segment_run_left`（前提 `fun i hi => h1 i (lt_of_lt_of_le hi hjle)`）
  ⇒ `run j (encL c₁) = encL (M₁.run j c₁)`，再 `not_halted_inl`。
* **`j = n₁+1+k`（`k = j-(n₁+1) < n₂`）**：`TM.run_add` 拆成 `run k (run (n₁+1) …)`，
  前段用 **`segment_run_to_nextCfg`**（改进点：先把 `segment_run_to_M₂` 的终点写成
  `encR (nextCfg M₂.start (M₁.run n₁ c₁))`，省掉后续手撕 `⟨s,l,a,r⟩` 的重贴），
  后段 `segment_run_right` ⇒ `encR (M₂.run k (nextCfg …))`，最后 `halted_encR` + `h2 k hk`。
* 辅助：`halted_encR`（`halted_inr` 的格局形）、`segment_run_to_nextCfg`（`nextCfg` 版接缝落点，
  `obtain` 后 `rfl`）。

## 2. 件 2 · `four_run'`（无条件 4 段）

`hNH₂ := noHalt_seg M₁ M₂ hb21 n₁ n₂ c₁ h1 hn1 h2`（一次代入）；
`hNH₃ := noHalt_seg (segmentTM M₁ M₂) M₃ hb32 (n₁+1+n₂) n₃ (encL c₁) hNH₂ hh₂ h3'`
（第二次代入，起点换成层 2 的落点；`h3'` 由 `h₂run` + `h3` 平移得到）。
剩下原样转给 `four_run`。**注意**：`hNH₃` 的证明顺序要求先有 `h₂run`（`chain2`）与 `hh₂`
（`halted_encR d₂ .mpr (hn2 经 hd₂ 平移)`），与 `four_run` 内部一致。

## 3. 件 3 · 3 段版（T20 §语义的接法修正）

`prefixTM` 出口 `1^n` 直接接 `zoneTM2`（`prefix_zone_entry` 0 步）⇒ `shiftOneTM` 是**冗余段**，
真接法是 **3 段 2 接缝**：

* `threeTM M₁ M₂ M₃ := segmentTM (segmentTM M₁ M₂) M₃`；
* `three_run`：`run (n₁+n₂+n₃+2) (encL (encL c₁)) = encR d₃`
  （`nested_run` 直接套，步数 `n₁+1+n₂+1+n₃` 与 `n₁+n₂+n₃+2` `ring` 同）；
  **不需要 `h3`**（3 段落点只要求 `M₃` 从 `d₂` 跑 `n₃` 步到 `d₃`，不要求沿途不停机）；
* `four_run_prefix3`：**落点一致**——4 段机跑前 `n₁+n₂+n₃+2` 步 =
  `encL (encR d₃)`（状态 `Sum.inl (Sum.inr ·)`，带子即 `d₃` 的带子）。证法：
  `segment_run_left` 把 4 段机的前 3 段折回 3 段机（前提是 `hNH₃`，
  `hNH₃` 的界 `n₁+1+n₂+1+n₃` 用 `omega` 转成 `n₁+n₂+n₃+2`），再 `congrArg encL ∘ three_run`。

## 4. 件 4 · `hsem_inst'`（干净实例）

3 段机状态是 `((Qb ⊕ Qb) ⊕ Qb)`，用 T20 件 1 的 `DevFin.finTM` 搬进 `Fin k` / `Fin K`
（`eQ : ((Qb⊕Qb)⊕Qb) ≃ Fin k`、`eΓ : Option Bool ≃ Fin K`），得 `TM (Fin k) (Fin K)`，
直接喂 `DevInstance.hsem_inst` ⇒ `SelfRefSem.HSem 0 (qFixed t) (finTM (threeTM …) eQ eΓ) T`。
**本实例无 `hNH₂`/`hNH₃`**；`Tp/tp/sim/bb` 仍是 `DeviceLayer` 的字段（调用方给，不是本件的数学内容）。

## 5. 残留 / 下一步

1. `demoTM`（4 段）与 3 段真机的**语义串接**：`prefixTM` 出口直接 `zoneTM2` 的
   `prefix_zone_entry` 0 步已就位，但「`zoneTM2` 出口 → `loopTM` 入口」的带子对齐仍靠 `nextCfg` 传，
   没写成一条 `three_run` 的具体实例（缺 `zoneTM2` 出口形态的显式引理，或直接照 `ChainWire` 的写法补）。
2. `finTM` 搬 4 段机时 `k` 固定问题（T20 NOTES §1 已记）：`CandZone.WS` 含 `ℕ` 计数，
   整体 `Fin k` 只在 3 段（`Qb` 有限）时装得上；真链仍需 `EvalPolyTM` 的 materialize。
3. 本文件未动 `four_run` 本体（不改已存在 `.lean`）；`four_run'` 是它的无条件包装，
   下游若要用「无 hNH」版，替换成 `four_run'` 即可（参数表只少两条）。
