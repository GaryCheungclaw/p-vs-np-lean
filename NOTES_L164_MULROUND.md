# L164 · `mulRound`：一轮 Horner 的复合机（`mulU ▸ sepU c ▸ addU`）

文件：`PvsNP/MulVarRound.lean` §8（新增）。判据：`lake env lean PvsNP/MulVarRound.lean` **EXIT=0，零 error、零 sorry/admit**。

## 1. 交付

| 名字 | 内容 |
|---|---|
| `sepAdd c` | `(sepU c).seq addU`：`TM (SepSt ⊕ ℕ) ΓH` |
| `sepAddSteps c m` | `sepSteps c m + 1 + addSteps m c` |
| `sepU_no_halt` | `hS`（末步不停机）⇒ `sepU` 前 `sepSteps` 步不停机（`no_halt_of_endpoint` 一行） |
| `sepAdd_run` | `sepU ▸ addU`：`cfS scan (hz::L₁) (hw^m ++ [hz])` → `cfS (inr 9) (hz::hz::L₁) (hw^{m+c} ++ [hz])` |
| `sepAdd_no_halt` | `sepAdd` 前 `sepAddSteps` 步不停机（`seq_no_halt` 拼两段；`addU` 段用 `addU_hhalt`） |
| `mulRound c` | `mulU.seq (sepAdd c)`：`TM (ℕ ⊕ (SepSt ⊕ ℕ)) ΓH` |
| `mulRoundSteps a b c` | `mulSteps a b + 1 + sepAddSteps c (a*b)` |
| `mulRound_run` | 见下 |
| 小件 | `cfS_left / cfS_head' / cfS_right' / cfS_state'`（`cases R` 级投影） |

## 2. 主定理（一轮 Horner）

```
mulRound_run (a b c : ℕ) (L : List ΓH)
  (hS : ¬ (sepU c).halted (sepU c).run (sepSteps c (a*b) - 1)
          (cfS SepSt.scan (hz :: (hz^{a+b} ++ L)) (hw^{a*b} ++ [hz]))) :
  (mulRound c).run (mulRoundSteps a b c)
      (cfS (Sum.inl 0) L (hw^a ++ hx :: (hw^b ++ [hz])))
    = cfS (Sum.inr (Sum.inr 9))
        (hz :: (hz^{a+b+1} ++ L))
        (hw^{a*b+c} ++ [hz])
```

- **语义**：`hw^a hx hw^b`（`a` = 累加器、`b` = 基数）↦ `hw^{a*b + c}`。
- **落点**：`addU` 出口形 —— 右带 `hw^{a*b+c} ++ [hz]` 连续 `hw`、**读头在块首**（`cfS` 的头就是块首 `hw`）；左带补 `a+b+2` 格空白（`mulU` 的 `a+b+1` + `addU` 多写的一格 `hz`）。
- **步数闭式**：
  `mulSteps a b + 1 + (2*(a*b) + 2*c + 4) + 1 + (2*((a*b)+c) + 3)`
  = `mulSteps a b + 4*(a*b) + 4*c + 10`。
  其中 `sepSteps c m = 2m+2c+4`（L150）、`addSteps p q = 2(p+q)+3`（`AddU.addSteps`）、`+1` 是 `TM.seq` 每段的交接步。

## 3. 唯一假设 `hS` 怎么读 / 怎么消

`hS` 只说一件事：`sepU` 在第 `sepSteps-1` 步（即最后一步之前）**没停机**。由 `no_halt_of_endpoint`（停机后 `step` 恒等 ⇒ 早停会把末状态钉死）反推整段不停机 —— 这和 `addU_hhalt`、`mulU_hhalt` 用的是同一招。

- `mulU` 段：`mulU_hhalt`（`MulVarHalt.lean`），已零前提。
- `addU` 段：`addU_hhalt`（`MulVarAddEnc.lean`），已零前提。
- `sepU` 段：`hS` 仍是显式前提（`sepU` 只有 scan/write k/sweep 三相，末步前状态必是 `sweep ≠ halt0 ≠ bad`，但本文件没留相位轨迹引理，所以没有现场证）。

要彻底无条件化，两条路（都只动本文件）：
1. 给 `sepU` 补一条"`run (sepSteps-1)` 状态 = `sweep`"的端点引理（顺着 `sepU_run_zero/succ` 的 `run_add` 分解拆最后一步）；
2. 或按 `no_halt_of_phase_inv`（`MulVarHalt.lean` 框架 A）对 `sepU` 三相建相位不变式。

## 4. 接线细节（给后面复用的人）

- `TM.seq` 的两段搬运用仓库现成的：
  - `TM.seq_run_accept_from`（任意起始格局，`M` 跑 `t` 步接受 + `N` 跑 `s` 步）——需要 `hM`/`hN` 是"状态 ≠ accept ∧ ≠ reject"的**对**；
  - `seq_no_halt`（本文件 §7）——需要 `¬ halted` 形式，两者别混（本次踩过）。
- `cfS q L R` 只在 `R` 语法上是 `::` 时定义性地规约；非 cons 形态一律走 `cfS_left/cfS_head'/cfS_right'/cfS_state'` 或 `mk_hdTl`，别指望 `rfl`。
- `TM.seq` 的 `blank := M.blank` ⇒ `hbl` 全是 `rfl`。
- 链式 `(M.seq N).run`+`rw` 时，`show` 里必须写成**展开形** `(mulU.mulU.seq (sepAdd c)).run …`，写 `(mulRound c).run …` 会让 `rw` 的 keyed matching 找不到模式（定义不按 reducible 透明展开）。
