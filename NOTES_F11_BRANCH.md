# F11 · 分流写回：让出口符号真的依赖子机结论

`PvsNP/AskBranch.lean`（新文件，532 行，零 sorry / 零 admit；
公理实测 `askRoundB_run_accept` / `askRoundB_run_reject` / `askRoundB_depends` / `seqBranch_run_bridgeA`
⊆ {propext, Quot.sound}）。

F10 的缺口（`NOTES_F10_ORACLE.md` §3）：`askLoopNDecider` 每轮注入**固定**字母 `ans`，
诱导 `constOracle ans` —— 答案不依赖查询。F11 补的是缺口**正面对照**：把「按子机结论写不同符号」
做成真机，并证出符号随结论变。

## 1. `writeAnsB`：双入口写回机

状态类型换成自定义 inductive `WB`（`entryT / entryF / done / bad`），避开 `Fin 4` 上
`if q = 0 / q = 2` 的数值化简麻烦：

```
δ entryT c = (done, tru, stay)      -- 接受入口 ⇒ 写 TRUE 符号
δ entryF c = (done, fal, stay)      -- 拒绝入口 ⇒ 写 FALSE 符号
δ done/bad = stay
```

交出：
- `writeAnsB_run_one_true` / `writeAnsB_run_one_false`（两入口各一条，一步后头格 `tru` / `fal`）
- `writeAnsB_noHalt_true` / `_false`（入口一步内不停机）
- `writeAnsB_step_true` / `_false`（单步形）
- `decide` 小例：`(writeAnsB true false false).run 1 ⟨entryF, [], false, []⟩.head = false` ✓

## 2. `seqBranch`：分流串接（`TM.seq` 缺的那一半）

`TM.seq` 只有「`M1` 接受 ⇒ 启动 `M2.start`」一条路，`M1` 拒绝就整机停机。
`seqBranch M1 M2 eA eR`：`M1.accept ↦ eA`、`M1.reject ↦ eR`（两者在分流机里**都不停机**），
停机态是 `M2` 的 `accept` / `reject`。

交出：`seqBranch_step_inl` / `_bridgeA` / `_bridgeR` / `_step_inr`（+ 两条 move 交换）、
`seqBranch_run_inl`（前段整段镜像）、`seqBranch_run_bridgeA` / `_bridgeR`
（`M1` 停在接受/拒绝后：1 步换入口 + 1 步跑 `M2`，共 `k+1+1` 步）。

⚠️ 踩到的两个坑（记账）：
- `Cfg.mapState` 在 `PvsNP.Cfg`（文件 `SeqTM.lean`），本文件没 import 它 ⇒ 自己定义了 `mapSt`
  + 四条 `@[simp]` 投影引理，避免多引一个模块。
- `seqBranch_step_inr` 与 `*_bridge*` 都需要 `hblank : M1.blank = M2.blank`：
  分段写 `M2` 的 `move` 会用到 `M2.blank`，不给这条泛型陈述在 Blank 不同时是假的。

## 3. `hangHalt_run_rej`：`AskSingle` 只交了接受侧

`AskSingle` 有 `hangHalt_run`（落 `Ctl.acc`）、`hangHalt_noHalt`，**没有**拒绝版；
本文件补 `hangHalt_run_rej`（`hbrej : ∀ r', S.run b … .state = S.reject` ⇒ 落 `Ctl.rej`，
多要 `hne : S.accept ≠ S.reject`，因为 `step_reject` 要它）。证明与 `hangHalt_run` 逐字同构，
只把 `step_accept` 换成 `step_reject`。

## 4. `askRoundB` + 两条运行定理

```
askRoundB M ask S tru fal
  = seqBranch (hangHalt M ask S) (writeAnsB tru fal M.blank) WB.entryT WB.entryF
```

| 定理 | 内容 |
|---|---|
| `askRoundB_run_accept` | 子机 `b` 步后**接受** ⇒ 跑 `t+1+(k+2)+(1+b+1)+1+1` 步后出口 `⟨done, ·, tru, ·⟩` |
| `askRoundB_run_reject` | 子机 `b` 步后**拒绝** ⇒ 同样步数后出口 `⟨done, ·, fal, ·⟩` |

两条分开写（不合一条含糊的）：接受侧用 `hangHalt_run`，拒绝侧用本文件的 `hangHalt_run_rej`；
「前段不停机」这一前提都由 `hangHalt_noHalt` 直接喂（它覆盖 `i ≤ t+1+(k+2)+(1+b)`
= `N-1`，正好够 `j < N`）。

## 5. `askRoundB_depends`：答案真的依赖结论

小机器：`M₀ : TM (Fin 3) Bool`（`0` 既是起点又是 ask 点，一步不问）、
`idleAcc`（`start = accept`）、`idleRej`（`start = reject`），输入 `[true]`，7 步：

```
同一台 askRoundB（同一 M₀、同一输入 [true]、同一对符号 true/false）
  idleAcc ⇒ 出口头格 true        (run_accept_demo)
  idleRej ⇒ 出口头格 false       (run_reject_demo)
```

`askRoundB_depends = run_accept_demo ∧ run_reject_demo`；另有两条 `by decide` 小例
（`.head = true` / `.head = false`）用内核直接算 7 步机器验证。

这正是 F10 缺的东西：出口符号**随子机结论**变，而不是 `constOracle` 的固定符号。
（注意口径：`hangHalt_run*` 仍要求「对所有 `r'` 同一结论」——即子机结论是**全局性质**；
逐查询变化要等 `SliceGap` 那层的接线，见下。）

## 6. 还剩什么

1. **N 圈循环**：`askRoundB` 是一问；把它接成 `askLoopN` 的「多问」版（每轮入口读上一轮写回的符号）。
2. **逐查询依赖**：现在依赖的是「子机型（⇒ 结论）」这一参数；要「同一条机器、答案随输入变」，
   需子机读查询块（`S` 扫进 `r'`），并给出逐 `r'` 的结论定理（现有 `hangHalt_run` 假设 `∀ r'` 同结论）。
3. **`SliceGap` 接线**：把 `tru`/`fal` 与 `SpaceDecider` 的接受/拒绝口径接上，才能谈 `SubAnswerSpec`。

## 7. 文件纪律

- 只新增 `PvsNP/AskBranch.lean`；`AskSingle.lean` / `AskLoop.lean` / `AskVsOracle.lean` /
  `AskWriteBack.lean` 一字未改（`hangHalt_run_rej` 是从 `hangHalt_run` 抄的**新**定理）。
- 验证只跑 `lake env lean PvsNP/AskBranch.lean`（EXIT=0）。
