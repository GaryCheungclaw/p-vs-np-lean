# NOTES_T2_CLOSE — 装配收尾四小件

仓库 `frontier/p-vs-np-lean`，基线 HEAD `838a444`（T1/F20 `RouteBridge`）。
新文件：`PvsNP/RouteClose.lean`（namespace `PvsNP.RouteClose`）。**不改任何已存在 `.lean`**。
验证：`lake env lean PvsNP/RouteClose.lean` → **EXIT=0**，零 sorry / 零 admit。

## 现场清点（§6 四条 → 全成）

| # | §6 的剩活 | 交付 | 状态 |
|---|---|---|---|
| 1 | `hb` 从 `∀ r'` 特化到 `z` | `hb_at_z` | ✅ |
| 2 | 出口真是停机态（`i0 = 0` 变体） | `askRoundBK_from_init_of_halt_halts` | ✅ |
| 3 | `k ≥ 3` 的标签 | `noutHaltK`（`hk : 1 < k`）+ `haltLabel_noutHaltK` / `noutHaltK_hnA` / `noutHaltK_hnR` / `noutHaltK_acc_ne_rej` | ✅ |
| 4 | `hangHalt` ↔ `askRoundBK` 的整机带子换算 | `hangHalt_run_at_zOf` / `hangHalt_run_at_zOf_halts` / `hangHalt_askRoundBK_tape_agree` | ✅ |

## 1. `hb_at_z`

```lean
theorem hb_at_z (M) (S) (b) (z)
    (hb : ∀ r' i, i < b → (S.run i ⟨S.start,[],M.blank,r'⟩).state ≠ acc ∧ … ≠ rej) :
    ∀ j < b, (S.run j (c0 M S z)).state ≠ acc ∧ … ≠ rej := fun j hj => hb z j hj
```

`c0 M S z` 定义就是 `⟨S.start, [], M.blank, z⟩`，`rfl` 级对齐，一条 `fun` 即可。
公理：无。

## 2. 出口即停机（`i0 = 0`）

```lean
theorem askRoundBK_from_init_of_halt_halts (…) (hi0 : i0 = 0) :
    (askRoundBK 2 M ask S (noutHalt S) v i0).halted ((…).run (t + 2 + b + 7) ((…).init x))
```

证明：`subst hi0` → `rw [askRoundBK_from_init_of_halt]` → `Or.inl rfl`。
关键事实：`seqBranchK.accept = Sum.inr (i0, (Br i0).accept)`，`ansLane.accept = Sum.inr Ctl.pending`，
所以 `i0 = 0` 时出口 `inr (0, inr pending)` **就是**整机接受态（不是「碰巧同形」）。
公理：`{propext, Quot.sound}`。

## 3. `noutHaltK`（`k ≥ 2`，覆盖 `k = 3+`）

```lean
def noutHaltK {k : ℕ} (hk : 1 < k) (S : TM Qs Γ) : Qs → Option (Fin k) :=
  fun qs => if qs = S.accept then some ⟨0, _⟩ else if qs = S.reject then some ⟨1, hk⟩ else none
```

- `noutHaltK_acc` / `noutHaltK_rej (hAR)` / `noutHaltK_eq_none`
- `haltLabel_noutHaltK : HaltLabel S (noutHaltK hk S)` → 直接给 `noutHaltK_hnA` / `noutHaltK_hnR`
  （即 `hangHaltK k M ask S (noutHaltK hk S)` 的 `hnA`/`hnR` 契约，任意 `k ≥ 2`）
- `noutHaltK_acc_ne_rej`：两个标签在 `Fin k` 上确实不同（`k ≥ 2`）
- `k = 3` 玩具机 `toy` 三例 `decide`（`isSome` 判：`1,2 ↦ true`，`0 ↦ false`）

相比 `noutHalt`（`Fin 2` 硬编码）这里是**同一构造族的 `k` 版**；`k = 2` 时与 `noutHalt` 同值。
公理：`{propext}`。

## 4. 整机带子换算（桥从「`S` 状态标签层」升到「带子层」）

```lean
theorem hangHalt_run_at_zOf … (hlen : left.length = 2) (hb : ∀ r' i, i < b → …)
    (hbacc : (S.run b (c0 M S (zOf M x t))).state = S.accept) :
    (hangHalt M ask S).run (t + 1 + (2+2) + (1+b+1)) ((hangHalt M ask S).init x)
      = ⟨inr Ctl.acc, (S.run b …).left, (S.run b …).head, (S.run b …).right⟩
```

要点：`hangHalt_run_at` 要求一个抽象的 `z` + `hblk`；这里 `z := zOf M x t` 直接由
`AskSubSpec.hangHalt_pre_run_exact` 的闭式满足（`zOf` 就是那串 `left.reverse ++ head :: right`），
于是「检测段出口 = 交接块」不再需要额外假设。`hangHalt_run_at_zOf_halts` 再给出出口即
`Ctl.acc`（`Or.inl rfl`）。

**换算本体**：

```lean
theorem hangHalt_askRoundBK_tape_agree … (hv : v 0 = (S.run b (c0 M S (zOf M x t))).head) :
    let cH := (hangHalt M ask S).run (t+1+(2+2)+(1+b+1)) ((hangHalt M ask S).init x)
    let cB := (askRoundBK 2 M ask S (noutHalt S) v 0).run (t+2+b+7) (…init x)
    cH.left = cB.left ∧ cH.head = cB.head ∧ cH.right = cB.right
```

同一组前提 → 两台**整机**终局带子逐格相等；差别只有「`askRoundBK` 多两步（派发 + 写回，均 `Dir.stay`）」
和「状态层：`Ctl.acc` ↔ `inr (0, inr pending)`」。写回符号取子机出口头格（`hv`）时头格也对上。
公理：`{propext, Quot.sound}`。

## 公理实测（`#print axioms`，临时 scratch 已删）

| 定理 | 公理 |
|---|---|
| `hb_at_z` | 无 |
| `askRoundBK_from_init_of_halt_halts` | `{propext, Quot.sound}` |
| `haltLabel_noutHaltK` / `noutHaltK_hnA` | `{propext}` |
| `hangHalt_run_at_zOf` / `_halts` / `hangHalt_askRoundBK_tape_agree` | `{propext, Quot.sound}` |

全 ⊆ `{propext, Quot.sound, Classical.choice}`。

## 还剩什么（精确）

1. `hangHalt_askRoundBK_tape_agree` 是「同一前提 ⇒ 两机带子相等」；**没有**做「由 `hangHalt` 的
   终局反推 `askRoundBK` 终局状态」这种跨机模拟（也不需要：两台机各自有自己的终点定理）。
2. `noutHaltK` 的 `k` 版只到「标签 + `hnA`/`hnR` 契约」；没有把 `askRoundBK_from_init` 的
   `k` 版装配（`k ≥ 3` 的 `hangHalt_run_at` 也要 `k` 版检测段，目前 `AskSubSpec` 只有具体 `Fin 2`）。
   若要 `k ≥ 3` 全装配，缺的是：`hangHaltK` 侧「检测段闭式 + 停机段闭式」的 `k` 版带子结论。
3. `.lake` 里为验证生成了 `PvsNP/RouteBridge.olean` / `PvsNP/RouteClose.olean`（构建产物，未入库）。
