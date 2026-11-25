# T9 装配清单：把解释器变成一个 `SpaceDecider`（2026-11-25 19:3x）

## 目标（一句话）

产出 `PvsNP/Collapse.lean:109` 要的那个 `s : SpaceDecider`，满足

```
∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q
```

## 需要填的四个字段

```lean
structure SpaceDecider where
  k : ℕ                  -- 状态数
  m : ℕ                  -- 符号数
  M : TM (Fin k) (Fin m) -- 机器本体（δ 全函数）
  d : ℕ                  -- 空间指数：预算按 n^d + d 给
```

`acceptsInSpace M x S = M.acceptsInSpaceBound x S (configCount k m S)`，
所以只要证明「机器在 `configCount` 步内按预期跑完」就够（`Interp.acceptsInSpace_eq_state` 是官方接口）。

## 装配顺序（每步都能单独编译）

1. **字母表合并**：把 T1/T2 的 `ΓL = Fin 5`、T5 的 `Option Bool`、工作区的位符号
   并成一个大 `Fin M`。用 `Interp.Retract` + `padTM` 把每个子机器搬进来，
   搬完的行为由 `mapTM_run` / `mapTM_runInSpace` 保证不变。
2. **状态合并**：各子机器的状态用 `Sum` 串起来（`Seq.TM.seq` 已经处理两段串联），
   阶段编号写成 `Fin k` 的一个前缀，剩下的留空。
3. **控制流**：`initWork → (tryOneCandidate → accept? → clear → count → loop)`。
   循环用「轮数记在带上」的写法（同 T5），不要试图把 `2^m` 放进状态数。
4. **主定理**：把 T7 的 `enumLoop_run` 与 `Interp.acceptsInSpace_eq_state` 拼起来，
   得到 `acceptsInSpace` 的等式，再交给 `exists_slice_space_decider`。

## 空间账（直接引用，不用重证）

- 每轮：内层 `budget` + 计数器 `2m+6` + 清工作区 `O(m)`。
- 总时间 `≤ 2^m · poly(m)`：这是 `NP^{PSPACE} ⊆ PSPACE` 的标准账，**不是多项式**，
  但这里要的是「空间多项式」，时间只用来保证 `configCount` 够大。
- 空间：`Interp.padTM_acceptsInSpace` 与 `SpaceAccount.space_account_pspace` 已经把
  「多项式每步空间 + 多项式步数 ⇒ 单一指数 `n^D + D`」证好了。

## 坑

- `configCount k m S` 可能远大于实际所需步数，`acceptsInSpace_eq_state` 要求
  「跑了 `T ≥ configCount` 步且每步不超空间」；实际写法是让机器跑完就停在接受/拒绝态，
  再用 `TM.acceptsInSpace_of_run_accept` / `_of_run_reject`（`SpaceAccount.lean`）收尾。
- `d` 必须留够：`S = n^d + d` 要能装下「表段 + 工作区 + 计数器」三块的编码。
- 只要有一条 `sorry` 就前功尽弃；拼装阶段严禁 `admit`，卡住就停下来记录形状。
