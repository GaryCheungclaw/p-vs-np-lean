# F2 · 挂子机：`pending` 交接 → 跑 `S` → 回 `after`

> 上一棒：`NOTES_F1_ASK.md`（第一段 检测 + 第三段 接口规格）。
> 本棒：**第二段**——把 `AskDevice.detect` 的 `Ctl.pending` 从「不动点」换成「启动子机」。
> 代码：`PvsNP/AskHang.lean`（零 sorry / 零 admit，公理 ⊆ `{propext, Quot.sound}`——本文件没用到
> `Classical.choice`）。

## 0. 一句话

`hang M ask S` = `detect` 的前半段（逐字搬过来的 4 条引理）+ 三段微码：

```
Ctl.pending  --1 步(stay)-->  Ctl.sub S.start  --b 步(按 S 的 δ)-->  Ctl.sub S.accept  --1 步(stay)-->  Ctl.after
```

`Ctl.after` 仍是**不动点**（留给第三段写回）。

## 1. 状态类型与 δ

```
inductive Ctl (Qs) | scan | pending | sub (qs : Qs) | after
hang (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) : TM (Q ⊕ Ctl Qs) Γ
```

- `Sum.inl q0`：与 `detect` 完全相同（进 `ask` → `scan`，否则直通）。
- `Sum.inr Ctl.scan`：与 `detect` 完全相同（头格空白 → `pending`，否则左移）。
- `Sum.inr Ctl.pending`：**交接**，一步 `(sub S.start, c, stay)`——带子一格不动。
- `Sum.inr (Ctl.sub qs)`：`qs = S.accept` 或 `S.reject` → 一步 `(after, c, stay)`；
  否则逐字 `S.δ qs c`（状态包一层 `sub`）。
- `Sum.inr Ctl.after`：不动点 `(after, c, stay)`。

外层 accept/reject 仍是 `Sum.inl M.accept` / `Sum.inl M.reject`，跟 `sum` 态**构造子不相交**
⇒ 子机在跑的整段里外层不可能停机（`hang_noHalt`）。

## 2. 定理清单

| 名字 | 内容 |
|---|---|
| `run_succ` | `run (n+1) = step ∘ run n`（`Seq.lean` 没被导入，本地重证） |
| `step_inl` / `run_mirror` / `run_to_scan` / `scan_run` | F1 四条逐字搬运（δ 前半段同形，证明体不变） |
| `hang_pre_run` | 同 `askDetect_run`：`t+1+(k+2)` 步到 `⟨pending, [], blank, r'⟩` |
| `step_pending` | 交接一步（stay） |
| `step_sub` | 子机没停 ⇒ 带子逐字按 `S` 走（需要 `M.blank = S.blank`，见下） |
| `step_finish` / `step_reject` | `sub S.accept` / `sub S.reject` → `after`（各一步 stay） |
| `step_after` | `after` 不动点 |
| `run_sub` | 子机 `b` 步（自己界内不撞 accept/reject）⇒ 带子 = 子机 `b` 步后的带子 |
| `run_dispatch_sub` | `1 + j` 步：`pending` → 「子机 `j` 步后的状态」 |
| `hang_run` | **主定理**（见下） |
| `step_inr_inr` / `run_inr` / `hang_noHalt` | 整段状态都在 `Sum.inr` 半边 ⇒ 不撞外层 halt |

主定理：

```
hang_run : 前提 = askDetect_run 的前提 + hbl : M.blank = S.blank
                + hb  : ∀ r' i, i < b → 子机在自己的 i 步里 ≠ accept ∧ ≠ reject
                + hbacc : ∀ r', (S.run b ⟨S.start,[],blank,r'⟩).state = S.accept
           结论 = ∃ r', run (t + 1 + (k+2) + (1 + b + 1)) (init x)
                    = ⟨Ctl.after, (S.run b ⟨S.start,[],blank,r'⟩).{left,head,right}⟩
```

步数：`t+1+(k+2)`（F1 检测）+ `1`（交接）+ `b`（子机）+ `1`（收尾）。

`hang_noHalt`：从 `pending` 起 `1+b+1` 步内（**不需要**子机的界前提），
`hang` 的状态全在 `Sum.inr`，故 `¬ halted`。比「子机界内」更强。

## 3. 一个必须记住的接口细节：`M.blank = S.blank`

子机与外层**同带**，`hang` 的 `blank` 取 `M.blank`，但 `S.move` 用的是 `S.blank`。
两者不等时「子机跑完的带子」与「挂接机跑完的带子」在补格处不一致。
所以 `step_sub` / `run_sub` / `run_dispatch_sub` / `hang_run` 都带 `hbl : M.blank = S.blank`。
下一棒（写回）也会需要它。

## 4. 本棒边界

- ✅ 挂接（`pending` → `sub S.start`）+ 跑子机 + 收尾（→ `after`）+ 主定理 + noHalt + 4 条 `decide` 小例
- ❌ 写回答案位（第三段；`SubAnswerSpec` 仍是规格）
- ❌ 自指空间账定理（`NOTES_F1_ASK.md` §2 的三条规则没动）
- ❌ 与 `SliceGap` / `CollapseFinal` 接线

## 5. 名字清单（给下一棒 grep）

`PvsNP.AskHang.Ctl` · `hang` · `hang_pre_run` · `step_pending` · `step_sub` · `step_finish` ·
`step_reject` · `step_after` · `run_sub` · `run_dispatch_sub` · `hang_run` · `run_inr` · `hang_noHalt` ·
`Smoke.oneStep`（1 步子机）+ 4 条 `decide` example
