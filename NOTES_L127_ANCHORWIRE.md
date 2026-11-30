# L127 · S2 补锚段接线：`ea6`（引擎相 + 一步补锚）机检通过

日期：2026-11-30 · 交付：`PvsNP/UniversalAnchorWire.lean`（**280 行**）
`import PvsNP.UniversalStep6Final / UniversalStep6`；**不改任何已存在 `.lean`**；与 S1 帧引理**无关**。
gate：`lake env lean PvsNP/UniversalAnchorWire.lean` → **EXIT=0**（只有 `if_neg` 弃用类 warning + mathlib 本地改动提示，与本仓他卡同款）。
`#print axioms`：6 条主定理**只依赖 `[propext, Classical.choice, Quot.sound]`**。零 sorry / 零假定理。

---

## §0 判词

| 问题 | 答 |
|---|---|
| `restoreAnchor` 段成没成？ | ✅ **成了**（机检） |
| 步数？ | 引擎 `n` 步 **+ 2**（切相 `stay` 1 步 + 补锚 `stay` 1 步） |
| 需不需要 S1 的参数？ | 需要**一条**：引擎 `n` 步后的**带子形 + 状态**（`haltAccept` / `L.reverse ++ f6 none :: rest`）。已在主定理里写成**显式假设**，没等 S1。 |
| 有没有不需要 S1 的实例？ | ✅ `ea6_image_restore`：在 `f6` **像带**上（`deltaEngine6_run` 的输入形）**无条件**成立 |

---

## §1 为什么要造复合机（卡点本身）

`wAnchor : TM (Fin 2) Sym6`（L115 §7，一步在头格写 `mkA`、`stay`）与引擎
`deltaEngine6 : TM (DSt k) Sym6` **状态类型不同**（`Fin 2` vs `DSt k`），
`TM.run` 只在单台机器里跑 ⇒ **直接拼不起来**。这不是小事：任何「段 A 跑完接着段 B」
都必须先有状态类型的桥。本文件把桥做成了：

```
ea6 : TM (DSt k ⊕ Fin 2) Sym6
  inl se  ── 引擎相：与 deltaEngine6 逐字同步
  引擎跑到 haltAccept 的那一步：**不 halt**，`stay` 切到 `inr 0`（带子一字不动）
  inr 0   ── 补锚相：写 `mkA`、`stay`，进 `inr 1`
  inr 1   ── 接受态、停机（= ea6.accept）
```

- 接受态 `Sum.inr 1`；拒绝态 `Sum.inl haltReject`（引擎拒绝 ⇒ 整机拒绝，行为不变）。
- `blank`/`inp` 逐字沿用引擎（`ea6_blank`），所以 `move` 在两端补白时一致。
- 账：**只加 2 步、加 2 个状态**，字母表不变 ⇒ `K6` 只需 `+2`。

## §2 机检的砖（全部无条件）

| 定理 | 内容 |
|---|---|
| `ea6_step_inl` | `se ≠ accept, se ≠ reject` ⇒ `ea6.step ⟨inl se, l, a, r⟩` = `inl`-抬升的 `deltaEngine6.step`（**逐字同步**） |
| `ea6_step_accept` | `ea6.step ⟨inl haltAccept, l, a, r⟩ = ⟨inr 0, l, a, r⟩`（切相，`stay`，带子不动） |
| `ea6_step_inr0` | `ea6.step ⟨inr 0, l, a, r⟩ = ⟨inr 1, l, mkA, r⟩`（补锚 = `wAnchor` 的复合机版） |
| `ea6_step_inr1` / `ea6_halted_inr1` | `inr 1` 是固定点（`TM.step_of_halted`） |

## §3 主定理

```
ea6_run_restore (U) :
  ∀ n c₀ L rest,
    (deltaEngine6 U w).run n c₀ = ⟨haltAccept, L, f6 none, rest⟩          -- ← S1 的交付物（显式假设）
    → (ea6 U w).run (2 + n) ⟨inl c₀.state, c₀.left, c₀.head, c₀.right⟩
        = ⟨inr 1, L, mkA, rest⟩                                          -- 接受态 + 锚补回 + 左帧/右尾原样
```

* `ea6_run_restore_tape`：带子 `= L.reverse ++ mkA :: rest`
* `ea6_run_restore_accept`：落点状态 `= (ea6 U w).accept`

**归纳结构**（对 `n`，`run` 的定义是 `run (n+1) c = run n (step c)`，所以用 `2 + n` 的写法让 succ 形与 `run` 方程对齐）：

1. `n = 0`：假设逼出 `c₀ = ⟨haltAccept, L, f6 none, rest⟩`，两步直接算。
2. `n+1`，**引擎已 halt**：`step c₀ = c₀` ⇒ `c₀ = 落点`；切相 + 跑 `2+n` 步（`TM.run_add`）⇒ `inr 1` 停机固定点。
3. `n+1`，**引擎未 halt**：`ea6_step_inl` 逐字同步一步，再吃 IH。

> 「引擎提前 halt」不需要额外假设：停机态是固定点（`TM.run_of_halted`），第 2 支直接吞掉。

## §4 不需要 S1 的那一半

`ea6_image_restore`（+ `_tape`）：取 `n = 7w+3`、`c₀ = cfgSym f6 ⟨go1 0, pre, some true, (bits e).tail ++ none :: post⟩`
（`deltaEngine6_run` 的输入形，**已证**），则

```
(ea6 U w).run (2 + (7w+3)) c₀ = ⟨inr 1, ((bits e').reverse ++ pre).map f6, mkA, post.map f6⟩
```

⇒ **S2 的缺口真的只剩 S1**（引擎在裸 `Sym6` 帧上的精确 `run`），补锚段本身没有任何欠账。

## §5 与 S1 / S3 / S8 的接口（诚实清单）

* **要 S1 给的唯一东西**：`hpos` —— 引擎 `n` 步后状态 `= haltAccept`、带子 `= L.reverse ++ f6 none :: rest`
  （等价于 `EngineFrameGen`（L122 §3）在 `g = f6 none` 上的实例）。**不需要** S1 的中间相位置、不需要它给头下标。
* **给 S3/S8 的形状**：落点 = `⟨inr 1, L, f6→mkA, rest⟩`，即**接受态 + 头站在补回的锚格上** + 左帧 `L` 原样。
  S3（`stepByEntry_stay_head`，L115 §3）与后续段同样需要「状态类型桥」——本文件的 `ea6` 是**范式**：
  下一段照样用 `Sum` 抬升一次、在旧接受态上 `stay` 一步切相。这属于接线活，不含新数学。
* **S1 若只给「模 `dec6`」的落点**（`engineFrame_proj`），则 `hpos` 的「`f6 none` 那格」拿不到 ⇒ 补锚**必须**等 S1 的
  `Sym6` 级帧引理。这是唯一硬依赖。

## §6 遗留

* `if_neg` 弃用 warning（本仓他卡同款，不影响 `EXIT=0`）。
* 未做的：把 `ea6` 与 S0（初始布局 `layIso6`）拼、以及 S3 之后的 `Sum` 桥 —— 都等 S1 落点定型后再照抄本法。
