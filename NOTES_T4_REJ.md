# T4 · `PvsNP/HangKRej.lean`：拒绝支 + 出口停机（`i = i0`）

基线 `3c67e95`（T3 `HangK` 全绿）。本文件只补 T3 NOTES 末尾 ①②，不改任何已有 `.lean`。

## 1. 拒绝支（与接受支同构）

```lean
theorem hangHaltK_run_at_zOf_rej (hk : 1 < k) … (hAR : S.accept ≠ S.reject)
    (hnone : ∀ j < b, noutHaltK (k:=k) hk S ((S.run j (c0 M S (zOf M x t))).state) = none)
    (hbaccR : (S.run b (c0 M S (zOf M x t))).state = S.reject) :
    (hangHaltK k M ask S (noutHaltK hk S)).run (t+1+(k+2)+(1+b+1)) (init x)
      = ⟨inr (Ctl.out ⟨1, hk⟩), (S.run b …).left, …head, …right⟩
```

```lean
theorem hangHaltK_askRoundBK_tape_agree_rej (hk : 1 < k) … (hAR)
    (hb : ∀ r' i, i < b → S 不停机) (hbaccR : … = S.reject)
    (hv : v ⟨1, hk⟩ = (S.run b (c0 …)).head) :
    let cH := hangHaltK 侧跑 t+1+(k+2)+(1+b+1)
    let cB := askRoundBK 侧跑 t+k+b+7（`i0` 任意）
    cH.left = cB.left ∧ cH.head = cB.head ∧ cH.right = cB.right
```

证明就是接受版换名字：`hsome` 由 `rw [hbaccR]; exact noutHaltK_rej hk hAR` 得到
`some ⟨1, hk⟩`，其余原样喂 `hangHaltK_run_at_zOf` / `AskRoundKStart.askRoundBK_from_init`。
比接受版多一条 `hAR : S.accept ≠ S.reject`（`noutHaltK_rej` 需要它把 `accept` 分支排掉）。

## 2. 出口停机（`i = i0`）

```lean
theorem askRoundBK_from_init_halts … (hsome : nout ((S.run b (c0 M S (zOf M x t))).state) = some i0) :
    (askRoundBK k M ask S nout v i0).halted
      ((askRoundBK k M ask S nout v i0).run (t + k + b + 7) (init x)) := by
  rw [AskRoundKStart.askRoundBK_from_init … b i0 hnone hsome]
  exact Or.inl rfl
```

- `askRoundBK_from_init` 的结论状态是 `inr (i0, inr pending)`（`rfl` 级）；
- `askRoundBK.accept = inr (i0, (ansLane … i0).accept) = inr (i0, inr Ctl.pending)`，
  所以 `Or.inl rfl` 一行收工（T2 的 `askRoundBK_from_init_of_halt_halts` 的 k 版、不再需要 `i0 = 0`）。
- 拒绝支实例 `askRoundBK_from_init_halts_rej`：`hk` + `hAR` + `hbaccR`，`i0 := ⟨1, hk⟩`，
  `hz/hsome` 同 §1，套上面那条。

注意：整机停机与标签取值无关 —— `accept` 只认 `i0`，标签只决定写回哪个 `v i`。
所以拒绝路线在 `i0 = ⟨1, _⟩` 时同样是「出口即停机」。

## 3. `decide` 小例（`k = 3`，`toy` 的拒绝路径）

- `toy` 的 `reject = 2`，`δ` 在非 `0` 态自环：`sub 2` 一步 ↦ `out ⟨1,_⟩`（带子不动）；
- `askRoundBK` 从 `inl (inr (Ctl.sub 2))` 起跑 `3` 步（子 → 派发 → 写回）：
  状态 `inr (⟨1,_⟩, inr pending)`、头格 `v ⟨1,_⟩ = 1`（`vT3 = if i = 1 then 1 else 0`）；
- 同一条路径 `halted` 也 `decide` 通过（`i = i0 = ⟨1,_⟩`）。

## 公理实测（`#print axioms`）

| 定理 | 公理 |
|---|---|
| `hangHaltK_run_at_zOf_rej` | `{propext, Quot.sound}` |
| `hangHaltK_askRoundBK_tape_agree_rej` | `{propext, Quot.sound}` |
| `askRoundBK_from_init_halts` | `{propext, Quot.sound}` |
| `askRoundBK_from_init_halts_rej` | `{propext, Quot.sound}` |

零 sorry / 零 admit；验证：`lake env lean PvsNP/HangKRej.lean` → `EXIT=0`
（注：`PvsNP/HangK.olean` 此前缺失，先用 `lean -o` 单独编出，未跑 `lake build`）。

## 还剩什么

1. T3 NOTES 的 ③「逐 `z` 前提版 `run_at`」（`hblk : run (t+1+(k+2)) init = ⟨pending,[],blank,z⟩`）仍未开，
   现有 `zOf` 版够用。
2. 拒绝支的「`hb` 只到 `b-1`」变体没有额外价值（`hb` 已含 `j < b`）。
3. `hangHaltK` 本体在 `Ctl.out i` 仍不停机（设计如此），k 版「出口即停机」只在
   `askRoundBK` 侧（本文件 §2）。
