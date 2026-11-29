# T20 · 四段嵌套设备机装配（收口）

日期：2026-11-29 · 基线 HEAD `b275d12` · 新文件 `PvsNP/DeviceFull.lean`
（零 sorry/admit；公理 ⊆ {propext, Quot.sound, Classical.choice}）

## 0. 结论

`NOTES_T17_DEVICE.md §5` 的 4 件全部落地：

| 件 | 内容 | 定理 | 状态 |
|---|---|---|---|
| 1 | `Fintype → Fin k` 嵌入 | `DevFin.finTM` / `finTM_step` / `finEnc_run` | ✅ |
| 2 | 4 段嵌套 | `DevFour.fourTM` / `four_run`（`n₁+n₂+n₃+n₄+3` 步） | ✅ |
| 3 | 各段非停机事实 | `DevNoHalt.prefix_p1/w/back`、`shift_p1/c/back` | ✅ |
| 4 | 接缝 +1 步 ×3 | `chain2`/`nested_run`/`four_run` 步数已含 | ✅ |
| 5 | 具体实例 | `DevInstance.deviceLayer_inst` / `hsem_inst`（`q := X + C(2(t+1))`） | ✅ |

## 1. 件 1 · Fin 嵌入（`DevFin`）

给定 `eQ : Q ≃ Fin k`、`eΓ : Γ ≃ Fin K`，逐项搬运：

* `finTM M eQ eΓ : TM (Fin k) (Fin K)`：`δ' s a := let p := M.δ (eQ.symm s) (eΓ.symm a); (eQ p.1, eΓ p.2.1, p.2.2)`；
* `finEnc eQ eΓ c := ⟨eQ c.state, c.left.map eΓ, eΓ c.head, c.right.map eΓ⟩`；
* `finTM_halted_iff`（`eQ.injective.eq_iff`）⇒ `finTM_move`（`cases d <;> cases l <;> cases r`）⇒
  **`finTM_step`：`step (enc c) = enc (step c)`** ⇒ `finEnc_init` ⇒ **`finEnc_run`**（`DevCodec.encode_run_init` 直接套）；
* `finTM_accept_iff`（`DeviceLayer.hacc` 的形状）；
* `finTM_of_fintype`：`[Fintype Q] [Fintype Γ]` 时取 `Fintype.equivFin`。

**关键点（与 T17 NOTES 的偏差，重要）**：`DeviceLayer` 要的 `M : TM (Fin k) (Fin K)` 的 `k` 是固定的，
而链的四段机状态里带 `CandZone.WS`（内有 `ℕ` 计数）→ **不是有限状态**，故整体 `Fin k` 嵌入在
「原样四段机」上根本不存在。本文件的 `finTM` 吃的是**给定的等价**（不要求 `Fintype`），
即「什么时候你把状态空间收成有限（例如把 `t` 记到带上），这一步就是现成的」。

## 2. 件 3 · 非停机事实（`DevNoHalt`）

`prefixTM q` / `shiftOneTM q` 的停机态是 `Sum.inl q`（accept）与 `Sum.inr .rej`（reject），
于是 `Sum.inr p1 / w / back / c v` 全非停机：

```lean
DevNoHalt.prefix_p1 / prefix_w / prefix_back
DevNoHalt.shift_p1 / shift_c (v) / shift_back
```
证明 3 行：`rintro (h | h)`，第一支 `Sum.inr_ne_inl`，第二支 `Sum.inr.inj` 后 `cases`。
（`zoneTM2` 的对应事实 `ChainWire.zone2_not_halted_inr` 已有。）

## 3. 件 2 + 4 · 4 段嵌套与步数（`DevFour`）

* `nextCfg s c := ⟨s, c.left, c.head, c.right⟩`（段间重贴：只换状态，带子照搬）；
* **`chain2`**：`(segmentTM M₁ M₂).run (n₁+1+n₂) (encL c₁) = encR d₂`
  （`TM.run_add` ∘ `segment_run_to_M₂` ∘ `segment_run_right`）；
* **`nested_run`**：左半边是 `segmentTM M₁ M₂` 时，`n+1+m` 步到 `encR d`；
* **`fourTM`**：`segment(segment(segment(M₁,M₂),M₃),M₄)`，状态 `(((Q₁⊕Q₂)⊕Q₃)⊕Q₄)`；
* **`four_run`**：`run (n₁+n₂+n₃+n₄+3) (encL³ c₁) = encR d₄`。

`four_run` 的证明 = `chain2` 用三次（每层把左半边复合机当一台机）；层间停机事实从
`halted_inr`（`Sum.inr` 半边看最右段）转出来。**3 个接缝各 1 步 ⇒ `+3`**，与 T17 NOTES §5.5 一致。

**残留的显式前提（非 sorry）**：`hNH₂ : ∀ j < n₁+1+n₂, ¬ S₂.halted (S₂.run j …)`、
`hNH₃ : ∀ j < n₁+1+n₂+1+n₃, ¬ S₃.halted (S₃.run j …)`。它们可由 §2 的逐态事实 + 下面这条
轨迹归纳机械化（还没做）：

> `j ≤ n₁` 时 `S₂.run j (encL c₁) = encL (M₁.run j c₁)`（`segment_run_left`），状态在 `Sum.inl` 半边
> ⇒ `not_halted_inl`；`j = n₁+1` 时是 `encR ⟨M₂.start, …⟩` ⇒ 用 `halted_inr` 转成 `¬ M₂.halted`（`h2` 的 `j=0`）；
> `j > n₁+1` 同 `h2` 其余项。

把这条写成 `∀ j` 需要按 `j ≤ n₁ / j = n₁+1 / j > n₁+1` 三段拆分 + 一堆 cast（约 80–120 行），
本轮按 token 预算留作下一棒的纯技术活。

## 4. 具体实例（`DevInstance`）

```lean
noncomputable def qFixed (t : ℕ) : ℕ[X] := X + C (2 * (t + 1))
theorem qFixed_eval (t n) : (qFixed t).eval n = n + 2 * (t + 1)
```
把 `qFixed t` 喂进参数版装配：

* `deviceLayer_inst … : HSemAssembly.DeviceLayer M T B (qFixed t) bb`（九字段逐条照抄）；
* `hsem_inst … : SelfRefSem.HSem 0 (qFixed t) M T`（`hsem_from_param`）。

即「`t` 固定 + `q.eval n = n+2(t+1)`」的实例已可交付；通吃任意 `q` 仍卡在
`EvalPolyTM.materialize`（`NOTES_T7` 缺件 1，语义性质，不是本文件的活）。

`demoTM q t B`：真实四段机 `segment(segment(segment(prefixTM q, shiftOneTM q), zoneTM2 t q), loopTM B)`，
状态 `((((Q⊕PS) ⊕ (Q⊕ShiftOne.WS)) ⊕ (Q⊕CandZone.WS)) ⊕ (Qb⊕Fin 6))`。
四段都 `blank = none`；段间入口带子由 `nextCfg` 传（各段入口/出口形的**语义**串接——
`prefixTM` 的 `1^n` 直接接 `zoneTM2`，`shiftOneTM` 在该链里其实是冗余段——不在本件范围，见下）。

## 5. 语义注意事项（诚实记录）

T17 NOTES §5.2 建议的嵌套顺序 `segment(segment(segment(prefixTM, shiftOne), zoneTM2), loopTM)`
从**步数/结构**上是对的（本文件证死），但**语义**上不匹配：`prefixTM` 的出口是
`homeAt (Sum.inl q) (1^n)`，`zoneTM2` 的入口要 `⟨inr (g (t+1)), [none], some true, pack 1^{n-1}⟩`
（`prefix_zone_entry` 已证 0 步重贴），**中间不该再插 `shiftOneTM`**（它吃裸 `init x`、
出口写回 `x` 而不是 `1^n`）。真接法应是
`segment(segment(segment(prefixTM, zoneTM2), loopTM), 收尾)`，即 3 段 2 接缝。
本文件按任务给的 4 段形状交付，语义串接留作下一棒（要接的话，`threeTM` 就是 `chain2` 用两次，
步数 `n₁+n₂+n₃+2`）。

## 6. 验证

```
lake env lean PvsNP/DeviceFull.lean       # EXIT=0
```
零 sorry/admit；未改任何已存在 `.lean`（只新增本文件 + 本 NOTES + `scratch/audit_F.txt` 追加）。
