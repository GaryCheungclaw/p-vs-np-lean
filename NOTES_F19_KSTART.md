# NOTES F19 · `k` 版整机「从 `init` 起跑」（`PvsNP/AskRoundKStart.lean`）

接 F18（`AskRoundK.lean`：`hangHaltK` 子机段 `t+1` 步 + `askRoundBK_run` `t+3` 步，
起跑点是手捏的 `⟨Sum.inl (Sum.inr (Ctl.sub c.state)), …⟩`）。本棒补上「`init` → 出口」的前两段。

## 1. 判机段（`Sum.inl` 一侧）

| 引理 | 内容 |
|---|---|
| `hangHaltK_step_inl` | `q0 ≠ ask` 且 `M` 未停机 ⇒ `hangHaltK` 一步 = `M` 一步的 `mapSt Sum.inl` 镜像 |
| `run_mirrorK` | 前 `t` 步既不进 `ask` 也不停 ⇒ `run t` 逐字镜像 `M.run t` |
| `run_to_scanK` | `M` 第 `t` 步进 `ask` ⇒ `hangHaltK` 第 `t+1` 步在 `Ctl.scan`（带子 = `M.run t` 的带子） |

## 2. 左扫段（`k+2` 步）

| 引理 | 内容 |
|---|---|
| `scan_state_leK` | 从 `scan` 起 `l.length+1` 步内状态仍 `scan` |
| `scan_run_exact` | 左带全非空白 ⇒ `run (l.length+2)` 停在 `pending`，右带 **恰为** `l.reverse ++ g :: r` |
| `pre_run` | 合成：`run (t+1+(k+2)) (init x) = ⟨inr pending, [], blank, left.reverse ++ head :: right⟩`（用 `hlen : left.length = k` 对齐步数） |

## 3. `ansLane` 的真输入版

`ansLane.inp` 原为 `fun _ => blank`（F16 §4.4 的老账）。本棒给 `ansLaneI`：`[NeZero k]` 下
`inp := fun _ => v ⟨0, NeZero.pos k⟩`（真符号），其余逐字同 `ansLane`；并证 `ansLaneI_run_init`：
从 `init (b :: bs)` **一步**写回 `v i0`、停在 `pending`。不改已有 `ansLane`。

## 4. 整机从 `init` 起跑

- `hangHaltK_step_pending`：`pending` 一步 = `sub S.start`（带子不动）。
- `askRoundBK_pre_run`：`run (t+1+(k+2)) (init x) = ⟨inl (inr pending), [], blank, zOf M x t⟩`
  （整机 = `seqBranchK`，判机段由 `run_inl` 搬；沿途 `routeOut = none`、非停机由 `run_mirrorK` /
  `run_to_scanK` + `scan_state_leK` 给）。
- `askRoundBK_pending_run`：从 `pending` 起 `b+4` 步 = `pending→sub` 1 + 子机 `b+1`（`run_sub`）
  + 派发 1（`wire_out_step`）+ 写回 1（`step_lane` + `ansLane_step_entry`）。
- **`askRoundBK_from_init`**：`run (t + k + b + 7) (askRoundBK.init x)` 停在
  `⟨inr (i, inr pending), (S.run b c0).left, v i, (S.run b c0).right⟩`。
  步数账：`(t+1+k+2) + (b+4) = t+k+b+7`。

零 sorry / 零 admit；`#print axioms` 全查：`{propext, Quot.sound}`（`askRoundBK_from_init`、
`pre_run`、`pending_run`、`scan_run_exact`、`run_to_scanK` 都是这两条；`ansLaneI_run_init` 只 `propext`）。

## 5. 踩坑

1. `c0` / `zOf` 写成 section-variable 依赖的 def 时，Lean 会把用到的变量**自动绑成隐式**并按
   声明顺序重排 —— 调用写成 `c0 (Γ := Γ) k M ask …` 会报「k 期望 TM」。老老实实写
   `def c0 (M : TM Q Γ) (S : TM Qs Γ) (z : List Γ)`，参数显式。
2. `run (k+2)` 里想 `rw [← hlen]` 把 `k` 换成 `left.length`：**motive 里 `hangHaltK k` 带 `k`，
   改写会往类型下标里钻**（motive is not type correct）。改成
   `show k + 2 = left.length + 2 from by omega` 只动指数。
3. `run_sub` 的 `c` 是 `c0 M S z`（未展开），目标里是 `⟨inr (sub S.start), [], blank, z⟩` ——
   `rw` 匹配不上，先 `show` 成 `⟨inr (sub (c0 M S z).state), (c0 M S z).left, …⟩` 再 `rw`。
4. 组合步数时 `run_add` 的顺序：`run (b+4)` 从 `pending` 起要写成
   `run (b+4) = run 1 (run (1+(b+2)))`，先 `run_add (b+3) 1`、再 `run_add 1 (b+2)`、再 `h1`，
   最后 `h3` 才匹配（写成 `(b+2)+1` 的话内层 run 的起点还是 `pending`，h3 找不到）。
5. `scan` 段 `move left` 在 `l = []` 时新头是 `(hangHaltK …).blank`，`simp [TM.move]` 不会自动
   展成 `M.blank` —— 要带 `hangHaltK` 进 simp 集。

## 6. 还剩什么

- 无（本棒把 F18 §4 三条全清了）。下一步可把 `askRoundBK_from_init` 与
  `AskSubSpec.hangHalt_run_at` 的「子机真停机 `acc`」路线接起来（本机是 `nout` 标签路线，
  两者接口不同，属 T 线装配）。
