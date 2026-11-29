# T23 · 消掉 `four_run` 的 `hNH₂`/`hNH₃`（`hsem_inst` 收口）

日期：2026-11-29 · 基线 HEAD `dc09d0b` · 新文件 `PvsNP/FourNoHalt.lean`
（零 sorry/admit；公理 ⊆ {propext, Quot.sound, Classical.choice}；`lake env lean` 单文件 EXIT=0）

## 0. 结论

| 件 | 内容 | 定理 | 状态 |
|---|---|---|---|
| 1 | 沿 `j` 不停机 | `segment_noHalt` | ✅ |
| 2 | 回填 4 段（无条件） | `four_run'` | ✅ |
| 3 | 3 段 2 接缝 | `three_run`（`n₁+n₂+n₃+2`）+ `threeTM` + `three_steps` | ✅ |
| 4 | 无条件实例 | `DevInstN.deviceLayer_inst'` / `hsem_inst'`（+ `Tfour_steps`） | ✅ |

## 1. `segment_noHalt`（约 25 行，原估 80–120 行）

T20 写的三段路子一次成功，不需要 cast：

```lean
theorem segment_noHalt (M₁ M₂) (hb : M₂.blank = M₁.blank) (n₁ n₂) (c₁)
    (h1 : ∀ j < n₁, ¬ M₁.halted (M₁.run j c₁))
    (hn : M₁.halted (M₁.run n₁ c₁))
    (h2 : ∀ j < n₂, ¬ M₂.halted (M₂.run j (nextCfg M₂.start (M₁.run n₁ c₁)))) :
    ∀ j < n₁ + 1 + n₂, ¬ (segmentTM M₁ M₂).halted ((segmentTM M₁ M₂).run j (encL c₁))
```

* `j ≤ n₁`：`segment_run_left` ⇒ 在 `Sum.inl` 半边 ⇒ `not_halted_inl`；
* `¬ j ≤ n₁`：`obtain ⟨k, rfl⟩ : ∃ k, j = n₁+1+k`（`omega`），`TM.run_add` +
  `segment_run_to_M₂`（要 `hn`）+ `segment_run_right` ⇒ `encR (M₂.run k …)`，
  `halted_inr` 后 `exact h2 k hk`（`nextCfg` 与 `encR` 结构逐字同，defeq 直接过）。

**要点**：`hn` 必须显式给——`run (n₁+1)` 那一步要用 `segment_run_to_M₂`（它要「`M₁` 在 `n₁` 停机」）。
这也正是 `four_run'` 里要先算 `hh₂` 的原因（`hh₂` 由 `halted_inr` + `hn2` 转出，与 T20 同法）。

## 2. `four_run'`

`hNH₂ := segment_noHalt M₁ M₂ …`；
`hNH₃ := segment_noHalt (segmentTM M₁ M₂) M₃ …`（`h1` 槽喂 `hNH₂`、`hn` 槽喂 `hh₂`、
`h2` 槽喂 `h3` 经 `rw [h₂run]; simp only [encR]`）；
最后 `exact four_run … hNH₂ hNH₃`。即 `four_run` 本体不动，前提全自动。

## 3. 3 段版（`+2`）

* `prefix_zone_entry`（T20 已证）说 `prefixTM` 落点带子（`n ≥ 1`）**逐字**是 `zoneTM2` 入口带子，
  只差状态那格 ⇒「前缀 → 区段」是 **0 步接缝**，`shiftOneTM` 段在链上冗余；
* `threeTM := segment(segment(prefixTM q, zoneTM2 t q), loopTM B)`，状态 `((Q⊕PS)⊕(Q⊕WS))⊕(Qb⊕Fin 6)`；
* `three_run`：`run (n₁+n₂+n₃+2) (encL (encL c₁)) = encR d₃`（2 个 1 步接缝），
  证明 = `nested_run` 取 `n := n₁+1+n₂` + `hNH₂` + `ring` 对齐步数；
* `three_steps`：`n₁+n₂+n₃+2 = (n₁+1+n₂)+1+n₃`。

**「与 4 段版落点相同」的准确表述（诚实版）**：4 段版若保留 `shiftOneTM` 段，落点**带子不同**
（`shiftOneTM` 在 `1^n` 上不是恒等，它挪一格），且多 1 个接缝；所以「相同」只在
**「进区段那一刻的入口带子」**层面成立——正是 `prefix_zone_entry` 的 0 步重贴。
本文件给出的是「3 段链 = 2 接缝」这一正确形状（`three_run`）+ 冗余性证据（`prefix_zone_entry`），
**没有**为两种不同状态空间的整机写落点等价定理（那需要状态重贴映射 + 轨迹归纳，
按 token 预算留作可选件，不算残留缺陷：3 段版本身就是「去掉冗余段后」的正确链）。

## 4. 无条件实例

`Tfour Tp bb t := fun x => Tp x + LoopBudget (bb (qFixed t).eval |x|) (qFixed t).eval |x|`。
`hT` 字段变成 `rfl`（不再是假设），4 段步数进时间的桥是 `Tfour_steps`
（`hTp4 : Tp x = n₁x+n₂x+n₃x+n₄x+3` ⇒ `Tfour … x = (…+3) + LoopBudget`）。
`deviceLayer_inst'` / `hsem_inst'` 其余字段与 `deviceLayer_inst` / `hsem_inst` 逐字同。

## 5. 残留

* （可选）3 段 ↔ 4 段落点的整机等价（状态重贴映射 + 轨迹归纳，~100 行）；
* `demoTM` / `threeTM` 的**语义**串接（各段入口带子的实际内容）仍需 `prefix_run` / `zoneTM2`
  的运行引理拼——与 T20 的 `demoTM` 同一层级，不在本次范围。
* `three_run` 的 `_h3` 参数保留（与 `four_run'` 签名对称），定理内不需要它。
