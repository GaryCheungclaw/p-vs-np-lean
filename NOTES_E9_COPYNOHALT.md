# E9 · `copyRun` / `writeBack` 不停机（把 E8 剩下的半格 `hSafe` 补上）

新文件：`PvsNP/CopyNoHalt.lean`（187 行，0 error，零 sorry / admit）。
`#print axioms`：`copyRun_noHalt`、`writeBack_noHalt`、`writeBackClean_run'` 三条均为
`[propext, Classical.choice, Quot.sound]`。**没有改任何已存在的 `.lean`。**

## 0. 一句话

E8 交的 `writeBackClean_handover` 是无条件的，但整趟 `writeBackClean_run` 缺一格 `hSafe`
（`writeBack` 自己 `writeBackSteps` 步里不停）。本棒把这一格变成定理，于是
`writeBackClean_run'` **不再有任何前提**（除 `hW : k+2 ≤ W-1`）。

## 1. `copyRun_noHalt`——不必重证

E8 的诚实判断是「StepCopy2 里没有汇总版 `copyRun_noHalt`，中间状态散在 `round_*` /
`leftOverY` / `copy_restore` 里，估计 100~150 行」。实际**已经有**了，只是不在 StepCopy2：

> `PvsNP/StepA.lean` §3：`StepA.copyRun_run_state`。它证的就是 **同一台机**
> `StepWrite.copyRun`、**同一个入口** `⟨0, L, x, w^pad ++ s :: o^(k+1) :: z :: R⟩` 的
> 前缀安全，由 `cr_toSep`（状态恒 0）/ `cr_skipY` / `cr_skipToZ` / `cr_backToX` /
> `cr_fold_safe`（按轮归纳）/ `cr_finish_safe` / `cr_restore` 用 `cr_safe_add`
> 两段拼接拼出来的（`i ≤ steps - 1` 口径）。

本文件只做两件事：定义 `copySteps k pad := (k+1)*(2*pad+8) + (pad+2*k+8)`（这个是
`WriteBack.writeValueSteps` 的 `rfl` 级副本），然后把 `StepA.copyRun_run_state` 搬过来：

```
copyRun_noHalt (k pad) (hpad : k+2 ≤ pad) L R :
  ∀ t < copySteps k pad, (copyRun.run t ⟨0,L,x, w^pad ++ s :: o^(k+1) :: z :: R⟩).state ≠ 8 ∧ ≠ 9
```

所以任务里「补 `round_*_state` 之类」这一项**不需要做**：`StepA` 里那套 `_state` 已经齐了，
只是在另一个文件 / 另一个命名空间里（E8 没找到）。这一点值得记：**先在仓库里 grep
`copyRun_run_state`，再动手重证。**

## 2. `writeBack_noHalt`——三段账

`writeBack = navL.seq writeValue`，`writeValue := copyRun`，步数
`writeBackSteps W k = (W-1)+3 + 1 + writeValueSteps k (W-1)`。

复合机的两个出口是 `Sum.inr 8`（接受）/ `Sum.inr 9`（拒绝）。分两段：

| `i` 范围 | 状态在 | 工具 | `≠ Sum.inr 8/9` 靠 |
|---|---|---|---|
| `i < (W-1)+3+1` | `Sum.inl _` | `TM.seq_run_inl_from` + `WriteBack.writeBack_safe` | `simp`（`Sum.inl ≠ Sum.inr`） |
| `i = (W-1)+3+1+j` | `Sum.inr _` | `TM.seq_step_accept`（1 步交接）+ `EnumLoop.seq_run_inr_any` | `by simpa using hh` 把 `Sum.inr a = Sum.inr 8` 化回 `a = 8`，交 `copyRun_noHalt` |

注意第一段把「交接前一刻」（`i = (W-1)+3`，状态 `Sum.inl 2`）也算进 `inl` 分支里，所以不用
单列 `i = n1` 这个边界。

```
writeBack_noHalt (W k) (hW : k+2 ≤ W-1) L R :
  ∀ i < writeBackSteps W k,
    (writeBack.run i ⟨writeBack.start, s :: (w^(W-1) ++ x :: s :: L), o, o^k ++ z :: R⟩).state
      ≠ writeBack.accept ∧ ≠ writeBack.reject
```

这条的结论形状与 E8 `writeBackClean_run` 的 `hSafe` 前提**逐字相同**，所以回填是一行。

## 3. 回填：`writeBackClean_run'`（无条件）

```
theorem writeBackClean_run' (W k) (hW : k+2 ≤ W-1) L R :
    writeBackClean.run (writeBackSteps W k + 1 + (W+2)) ⟨writeBackClean.start, …⟩
      = ⟨Sum.inr 2, o^(k+1) ++ (s :: L), z, w^(W-k-2) ++ z^(k+3) ++ R⟩ :=
  CopyFinish.writeBackClean_run W k hW L R (writeBack_noHalt W k hW L R)
```

即：`navL ▸ copyRun ▸ cleanUp` 整趟，从「格子区第一格」出发，走
`writeBackSteps W k + 1 + (W+2)` 步，落到**干净的定宽格** `encCellW W k`（头在格的 `z` 上），
**没有任何不停机前提**。

## 4. 坑（下次省时间）

1. **`open NS (a b c)` 在嵌套 namespace 里会报「ambiguous identifier」**
   （`possible interpretations: [WriteBack.navL, WriteBack.navL]`）→ 用整段 `open PvsNP.WriteBack`。
2. **`rw` 不展开 def**：目标里是 `writeBack.run`，引理里是 `(navL.seq writeValue).run`，
   rw 视为不同项 → 先 `rw [show writeBack = navL.seq writeValue from rfl]`，或者把引理全写成展开形。
   同理 `writeBack.start / .accept / .reject` 要在展开前先 rw 掉。
3. **`(s :: U) ++ rest` 与 `s :: (U ++ rest)`**：`rw` 的键控匹配不做 `List.cons_append` 归约，
   从 `navL_run`（入口写 `(s :: U) ++ x :: s :: L`）挪到目标（写 `s :: (U ++ …)`）时必补
   `List.cons_append`；`o^(k+1) = o :: o^k` 也要 `List.replicate_succ` + `List.cons_append` 两下。
4. **`Sum.inr.injEq` 单独用不了**（缺隐式 `α`），`Sum.inr.inj` 也缺；最省事 `by simpa using hh`
   ——simp 自己就把 `Sum.inr a = Sum.inr 8` 归一成 `a = 8`。
5. `writeBackSteps W k = (W-1)+3+1+copySteps k (W-1)` 直接 `:= rfl` 拿到（两个 def 都展开），
   再 `omega` 拆 `j` 的上界，比 `rw [... ] at hi ⊢` 稳。

## 5. 交接 / 还剩什么

* 新文件 `PvsNP/CopyNoHalt.lean`（187 行）。名字：
  `copySteps`、`copySteps_eq_writeValueSteps`、`copyRun_noHalt`、`writeBack_noHalt`、
  `writeBackClean_run'`。
* **没碰** `StepCopy2.lean` / `CopyFinish.lean` / `WriteBack.lean` / `BridgeDet.lean` / `StepA.lean`。
  （`CopyFinish.olean` 在本棒开头是缺的，用 `lake env lean -o …CopyFinish.olean PvsNP/CopyFinish.lean`
  补了一次，只为 import 用；源码没动。）
* 下一棒只剩 §4（`bridgeDetFull_run`）那条：六段写格器的形状 ↔ 本机出口的接缝，A（换写器）/
  B（不接 `cleanUp`，靠 `decodeCell` 对多出的 `s`/残留不敏感）两案，见 `NOTES_E8_COPYFINISH.md` §4。
  B 案现在更划算：出口已经能无条件落到干净格，不需要再绕开 `hSafe` 了。
