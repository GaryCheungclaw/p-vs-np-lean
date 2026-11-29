# F3 · 写回答案位：子机结果 → 答案格，再回可续状态

> 上一棒：`NOTES_F2_HANG.md`（第二段 挂子机，停在 `Ctl.after` 不动点）。
> 本棒：**第三段**——把子机结果写进查询编码的答案位。代码：`PvsNP/AskWriteBack.lean`
> （零 sorry / 零 admit，公理 ⊆ `{propext, Quot.sound}`——本文件没用到 `Classical.choice`）。

## 0. 一句话

`writeAns` 是**一台 1 步机**：把当前头格写成 `ans`，然后进状态 `1`（不动点、非 halt ⇒ 可续）。
合成主定理把三段接起来：

```
检测 t+1+(k+2)  ▸  交接 1 + 子机 b + 收尾 1  ▸  写回 1
⟨after, [], blank, r'⟩                       ⟨1, [], ans, r'⟩
```

`r'` 就是原查询块——答案只占一格，查询块原封不动（F1 §2 第 2 条规则：可重入）。

## 1. 写回目标格 = 当前头格

`pending` 时刻带子是 `⟨[], blank, r'⟩`（`scan_run` 产物）：头格是空白 ⇒ 就是「答案格」，
`r'` 第一格是查询块原头。子机结束时的带子是 `S.run b ⟨S.start,[],blank,r'⟩`。
所以写回正确的前提只有一条：**子机归位**（`Restores S b blank st`：跑完带子原样交还、头仍在答案格）。

## 2. 定理清单

| 名字 | 内容 |
|---|---|
| `writeAns ans blank` | 1 步机：`δ 0 c = (1, ans, stay)`；`1` 不动点、`2/3` 是 accept/reject（永不进） |
| `writeAns_step` | `step ⟨0,l,a,r⟩ = ⟨1,l,ans,r⟩`（只改头格） |
| `writeAns_step_fixed` / `writeAns_run_fixed` | 状态 `1` 不动点 / 任意步原地 |
| `writeAns_run` | `run (m+1) ⟨0,l,a,r⟩ = ⟨1,l,ans,r⟩`——常数 1 步 + 之后任意 `m` 步停住 |
| `writeAns_noHalt` | 任意步都不落在写回机自己的 accept/reject |
| `Restores S b blank st` | `∀ r', S.run b ⟨S.start,[],blank,r'⟩ = ⟨st,[],blank,r'⟩`（归位规格） |
| `hang_run_st` | 通用收尾版 `hang_run`：终端态 `st`（`st = S.accept ∨ = S.reject`）；accept 侧即 F2 的 `hang_run` |
| `askAnswer_run` | **整段合成**（见下） |
| `askAnswer_continue` | 出口 `⟨1,[],ans,r'⟩` 再跑任意 `m` 步原样 |
| `askAnswer_noHalt` | 挂接段 `1+b+1` 步内不撞 `hang` halt ∧ 写回段任意步不撞写回机 halt |
| `Smoke.idleAcc` / `idleRej` | `b=0` 的最简子机（接受 / 拒绝），+ 5 条 `decide` 小例 |

主定理：

```
askAnswer_run : 前提 = hang_run 的前提 + hbl + 子机界内不撞 accept/reject
                      + st / hst : st = S.accept ∨ st = S.reject
                      + hrest : Restores S b M.blank st
                      + ans : Γ
                 结论 = ∃ r', hang.run (t+1+(k+2)+(1+b+1)) (init x) = ⟨after, [], blank, r'⟩
                          ∧ (writeAns ans).run 1 ⟨0,[],blank,r'⟩ = ⟨1,[],ans,r'⟩
```

## 3. 一个必须交代的接口缺口：accept / reject → 1 / 0

`hang` 的收尾把「子机接受」和「子机拒绝」**都**收敛到 `Ctl.after`（`step_finish` / `step_reject`
都是「一步 stay、带子不动」），**那一比特没进状态**。所以本棒的做法是：

- `hang_run_st` 用 `st` + `hst` 把终端态参数化，收尾按 `hst` 分派 `step_finish` / `step_reject`；
- `askAnswer_run` 吃一个字母 `ans : Γ`：子机接受就传 **1 字母**、拒绝就传 **0 字母**。

两条路径的带子演化**逐字相同**，差别只在 `ans`。小例已验证：`idleAcc`（接受）⇒ 写 `true`，
`idleRej`（拒绝）⇒ 写 `false`。

要「从状态里读出比特」（即 `after` 自己承载一比特，从而不必由调用方选字母），
得给 `hang` 的 `Ctl` 加构造子 / 改 `after`——那是改 F2 的 `AskHang.lean`，本棒规则不许。记账在此。

## 4. 本棒边界

- ✅ `writeAns` + 4 条引理（逐字 + 常数步 + noHalt）
- ✅ 整段合成 `askAnswer_run`（出口形显式、前提显式）+ 可续 + noHalt
- ✅ 5 条 `decide` 小例（两层机都最简，整段真跑）
- ❌ 「比特从状态读」的 `after` 改造（要动 F2 文件）
- ❌ 自指空间账定理（`NOTES_F1_ASK.md` §2 三条规则仍是规则，不是 Lean 定理）
- ❌ 与 `SliceGap` / `CollapseFinal` 接线

## 5. 名字清单（给下一棒 grep）

`PvsNP.AskWriteBack.writeAns` · `writeAns_step` · `writeAns_run_fixed` · `writeAns_run` ·
`writeAns_noHalt` · `Restores` · `hang_run_st` · `askAnswer_run` · `askAnswer_continue` ·
`askAnswer_noHalt` · `Smoke.idleAcc` / `idleRej`
