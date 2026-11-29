# NOTES_T3_HANGK — `k ≥ 3` 整机装配：`hangHaltK` 的检测段 / 停机段带子闭式

仓库 `frontier/p-vs-np-lean`，基线 HEAD `2f3f6b8`（T2 `RouteClose`）。
新文件：`PvsNP/HangK.lean`（namespace `PvsNP.HangK`）。**不改任何已存在 `.lean`**。
验证：`lake env lean PvsNP/HangK.lean` → **EXIT=0**，零 sorry / 零 admit。

## 交付（三件 + 小例）

| # | 任务 | 定理 | 状态 |
|---|---|---|---|
| 1 | k 版检测段闭式（右带 `l.reverse ++ g :: r`） | `hangHaltK_scan_run_exact` + `hangHaltK_pre_run_exact` | ✅ |
| 2 | k 版 `run_at`，`z := zOf M x t` | `hangHaltK_run_at_zOf` | ✅ |
| 3 | k 版整机终局逐格相等 | `hangHaltK_askRoundBK_tape_agree` | ✅ |
| 4 | `decide` 小例（k = 3） | 扫描 `3+2` 步 / `sub 1 ↦ out 0` / `noutHaltK` 三例 / 标签≠ | ✅ |

**没重证任何已有引理**：1 是 `AskRoundKStart.scan_run_exact` / `pre_run` 的薄壳（同语句，
名字对齐 `RouteClose` 的 `k = 2` 版），2 = `pre_run` + `hangHaltK_step_pending` + `run_sub`，
3 = 2 + `AskRoundKStart.askRoundBK_from_init`。

## 1. 检测段闭式

```lean
theorem hangHaltK_scan_run_exact … (hl : ∀ a ∈ l, a ≠ M.blank) (hg : g ≠ M.blank) :
    (hangHaltK k M ask S nout).run (l.length + 2) ⟨inr Ctl.scan, l, g, r⟩
      = ⟨inr Ctl.pending, [], M.blank, l.reverse ++ g :: r⟩

theorem hangHaltK_pre_run_exact … (hlen : (M.run t (M.init x)).left.length = k) :
    (hangHaltK k M ask S nout).run (t + 1 + (k + 2)) (init x)
      = ⟨inr Ctl.pending, [], M.blank, left.reverse ++ head :: right⟩
```

## 2. `hangHaltK_run_at_zOf`

```lean
theorem hangHaltK_run_at_zOf … (hlab : HaltLabel S nout) (b : ℕ) (i : Fin k)
    (hnone : ∀ j < b, nout ((S.run j (c0 M S (zOf M x t))).state) = none)
    (hsome : nout ((S.run b (c0 M S (zOf M x t))).state) = some i) :
    (hangHaltK k M ask S nout).run (t + 1 + (k + 2) + (1 + b + 1)) (init x)
      = ⟨inr (Ctl.out i), (S.run b (c0 …)).left, …head, …right⟩
```

证明三步：`pre_run` 把右带钉成 `zOf`（δ 归约，`have` 直接给 `zOf` 形），
`pending → sub S.start` 一步（`hangHaltK_step_pending`），`run_sub` 吃 `b+1` 步。

**与 `k = 2` 的结构差别**（不是平移）：

1. 出口是 `Ctl.out i`，**不是本机停机态**（`hangHaltK.accept = inl M.accept`）——
   真停机只在 `askRoundBK` 的 `inr (i, inr pending)`；所以 `hangHalt` 侧的
   `_halts`（出口即停机）在 k 版**没有对应物**，只有整机侧有。
2. 子机段要多一条 `HaltLabel S nout` 契约（`run_sub` 的 `hnA`/`hnR`）：
   k 版标签可能"漏标"或"两个停机态同标"，`hangHalt` 的 `if qs = S.accept` 结构不成立。

## 3. `hangHaltK_askRoundBK_tape_agree`

```lean
theorem hangHaltK_askRoundBK_tape_agree … (hk : 1 < k) …
    (hb : ∀ r' i, i < b → S 不停机) (hbacc : (S.run b (c0 M S (zOf M x t))).state = S.accept)
    (hv : v ⟨0, _⟩ = (S.run b (c0 …)).head) :
    let cH := (hangHaltK k M ask S (noutHaltK hk S)).run (t+1+(k+2)+(1+b+1)) (init x)
    let cB := (askRoundBK k M ask S (noutHaltK hk S) v i0).run (t+k+b+7) (init x)
    cH.left = cB.left ∧ cH.head = cB.head ∧ cH.right = cB.right
```

`hnone` 由 `hb_at_z` + `noutHaltK_eq_none` 得；`hsome` = `noutHaltK_acc` 经 `hbacc` 重写；
`i` 取 `⟨0, _⟩`（`noutHaltK` 的 accept 标签），`i0` 任意（只比带子，不比状态）。
比 `k = 2` 版多的是 `hk : 1 < k`（`noutHaltK` 需要）和 `k` 在步数里。

## 公理实测（`#print axioms`，临时行已删）

| 定理 | 公理 |
|---|---|
| `hangHaltK_scan_run_exact` | `{propext, Quot.sound}` |
| `hangHaltK_pre_run_exact` | `{propext, Quot.sound}` |
| `hangHaltK_run_at_zOf` | `{propext, Quot.sound}` |
| `hangHaltK_askRoundBK_tape_agree` | `{propext, Quot.sound}` |

全 ⊆ `{propext, Quot.sound, Classical.choice}`。

## 还剩什么（精确）

1. **k 版「出口即停机」**：`hangHaltK` 本身在 `out i` 不停机（设计如此），所以没有
   `hangHalt_run_at_zOf_halts` 的 k 对应；真停机结论在 `askRoundBK` 侧
   （`AskRoundK.askRoundBK_halted`，`i = i0` 时 `Or.inl rfl`，已有）。若要 k 版
   「`askRoundBK_from_init` 出口即停机」的一行变体（`i = i0`），本文件没写 —— 缺的只是
   `show ... = Or.inl rfl` 的一行，`askRoundBK_from_init` 的结论状态就是 `inr (i0, inr pending)`。
2. **reject 侧**：全套 k 版只做了 accept 支（`hbacc`）；reject 侧（`hb` + `hbaccR : state = S.reject`）
   同构，未写 —— `noutHaltK_rej` 已给 `some ⟨1, hk⟩`，补一条 `run_at_zOf_rej` 即可。
3. `hangHaltK_run_at_zOf` 若要从「逐 `z` 前提」而非「`zOf`」起，需要外部给
   `hblk : run (t+1+(k+2)) init = ⟨pending, [], blank, z⟩` —— 和 `AskSubSpec.hangHalt_run_at`
   同形，本文件未另开一条（用不上：`zOf` 是真值）。
