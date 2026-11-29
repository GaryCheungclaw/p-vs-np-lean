# NOTES_G3_FINITIZE — 洞#3：ℕ → Fin 的状态有限化桥

**状态**：✅ 完成。`PvsNP/Finitize.lean`（408 行，25 个声明），
`lake env lean PvsNP/Finitize.lean` → **EXIT=0**，零 sorry / 零 admit。

## 1. 洞是什么（`GAP_AUDIT_2_20261128.md` §3 装配行 ①）

`ComputesBoolInSpace (M : TM (Fin k) (Fin m))` 与 `InSpaceStrictly` 都要求状态集是 `Fin k`；
但全仓机器长在 `TM ℕ ΓH` 上。已有的 `Clock.tableTMOf` 是 **Fin → ℕ**（读表机），
**没有反方向**。本文件补上 `ℕ → Fin` 这半边。

关键观察：**字母表根本不是缺口**。`HeadTM.ΓH` 是 `abbrev ΓH : Type := Fin 10`，
所以 `TM ℕ ΓH` 的带子已经是 `Fin 10`；缺的只是**状态**。
因此 `finitize M k hb : TM (Fin k) ΓH = TM (Fin k) (Fin 10)`，`m = 10` 是白送的。
（`Embed` 侧无需任何字母表重编码。）

## 2. 前提（可查）

```lean
structure StateBounded (M : TM ℕ ΓH) (k : ℕ) : Prop where
  start_lt : M.start < k
  accept_lt : M.accept < k
  reject_lt : M.reject < k
  delta_lt : ∀ (q : ℕ) (g : ΓH), q < k → (M.δ q g).1 < k

structure StateClosed (M : TM ℕ ΓH) (k : ℕ) : Prop where   -- 有限量词版，等价
  ... ; delta_closed : ∀ q : Fin k, ∀ g : ΓH, (M.δ q.val g).1 < k
```

* `stateClosed_iff_forall_fin`：两者只差量词形式（`StateClosed` 是**有限合取**，`Fin k × Fin 10` 格）。
* `StateBounded.ofClosed` / `StateBounded.toClosed`：双向转换。
* `stateClosed_decidable`：`Decidable (StateClosed M k)`（`Classical.dec`；公理预算允许）。
* `finitize_of_bounded`：把前提展开成裸 ∀（`hs ha hr hδ`）+ 逐步结论，方便实际机器直接套。

## 3. 桥本体

| 名字 | 内容 |
|---|---|
| `finitize M k hb` | `TM ℕ ΓH → TM (Fin k) ΓH`，`δ` 里用 `hb.delta_lt` 填 `Fin` 的 `isLt` |
| `embSt` | 格局投影 `Cfg (Fin k) ΓH → Cfg ℕ ΓH`（状态取 `.val`，带子原样） |
| `embSt_inj` | `embSt` 单射（`Fin.ext`） |
| `finitize_halted_iff` | 停机 ⇔ 投影后停机（**零公理**） |
| `embSt_move` | `TM.move` 抹索引不变（只吃 `blank`，两边相同） |
| `finitize_step` | **单步交换图**：`embSt (step c) = M.step (embSt c)`（**零公理**） |
| `finitize_init` | 初始格局抹索引不变 |

## 4. `finitize_run` 与四个投影（任务要求的「四个投影」）

```lean
theorem finitize_run (t) (c) : embSt ((finitize M k hb).run t c) = M.run t (embSt c)
theorem finitize_run_state  : ((finitize).run t c).state.val = (M.run t (embSt c)).state
theorem finitize_run_halted : (finitize).halted ((finitize).run t c) ↔ M.halted (M.run t (embSt c))
theorem finitize_run_accept : ((finitize).run t c).state = (finitize).accept ↔ (M.run t (embSt c)).state = M.accept
```
（`run` 是主定理，另三个是 `state / halted / accept` 投影。原任务列的第四项是 `run` 本身，
这里 `run` 单列，`halted` 与 `accept` 各一条，`state` 一条 —— 四个投影齐。）

## 5. 空间 / 停机口径（套 `ClockStrict.InSpaceStrictly`）

* `finitize_runInSpace`：`Option.map embSt ((finitize).runInSpace S t c) = M.runInSpace S t (embSt c)`。
* `finitize_acceptsInSpaceBound`：同预算 `S,T` 下两边 `acceptsInSpaceBound` 相等（Bool 逐点）。
* `finitize_acceptsInSpace`：`acceptsInSpace (finitize) x S = M.acceptsInSpaceBound x S (configCount k 10 S)`。
* `finitize_halts`：`haltsWithin` 两边等价（步钟口径）。
* `finitize_haltsInSpace_iff`：`HaltsInSpace`（空间钟口径）两边等价 ——
  右侧写成 `∃ c : Cfg ℕ ΓH, M.runInSpace … = some c ∧ M.halted c`（因为 `HaltsInSpace` 的类型只吃 `TM (Fin _) (Fin _)`）。
* `finitize_inSpaceStrictly_iff`：**整条 `InSpaceStrictly` 不变**（停机侧 + 接受侧）。
* `finitize_computesBoolInSpace`：**直通洞#8** —— 从 `ℕ` 机器的同口径 `∃ 停格局` 条件
  得到 `ComputesBoolInSpace (finitize) f S`。

## 6. 公理体检（`#print axioms`，全部实测）

`finitize_halted_iff`、`finitize_step`、`StateBounded.ofClosed`、`StateBounded.toClosed`：**零公理**；
其余全部 `[propext]`。**没有** `Classical.choice`（除了 `stateClosed_decidable` 这个
`Decidable` 实例，它不进任何定理的证明项）。零 `sorryAx`。

## 7. 怎么用（给洞#8 的装配）

```lean
-- 1) 裸前提（实际机器就是这一条）：
have hb := StateBounded.ofClosed ⟨hstart, hacc, hrej, hdelta⟩   -- 或直接 finitize_of_bounded
-- 2) 搬家：
let N : TM (Fin k) ΓH := finitize M k hb
-- 3) 洞#8 要的 ComputesBoolInSpace 直接拿：
exact finitize_computesBoolInSpace M k hb f S (ℕ 机器上的 ∃ 停格局证据)
```

## 8. 剩余

* 洞#3 **已关**。洞#8（装配）还缺的是 §3 里 ②「布局机是同一台的前缀」与 ③「模拟器自己数符号数」，
  以及 §3 第四行「oracle 内联引理」—— 那些不是本桥的活。
* 本桥只处理**状态**有限化；如果将来出现 `TM ℕ ℕ`（`tableTM` 那种）要搬到 `TM (Fin k) (Fin m)`，
  还需要字母表一侧的重编码（`Fin m` 的 `Equiv`），本文件没做（也不需要：全仓机器都在 `ΓH` 上）。
