# NOTES_F16_KBranch — `seqBranchK`（k 路分流）+ `writeAnsK`（k 答案写回）

文件：`PvsNP/SeqBranchK.lean`（新，350 行，EXIT=0，零 sorry / 零 admit，
公理 `run`/`noHalt`/`two_eq` = {propext, Quot.sound}，未用 Classical）。未改任何已存在的 `.lean`。

## 1. 设计（和 `seqBranch` 的差别）

`seqBranch` 用**两个**固定入口 `eA`/`eR`；k 路要把「进哪一路」变成数据。本棒用**派发函数**

```
route : Q → Option (Fin k)
```

`seqBranchK k M Br route e i0 : TM (Q ⊕ (Fin k × Q)) Γ`
- 判机侧：`route q = some i` ⇒ 一步进第 `i` 路的 `e i`（`Dir.stay`，带子不动）；`route q = none` ⇒ 照 `M` 走。
- 路侧：`inr (i, q)` 就镜像 `Br i`。
- 停机态：`inr (i0, (Br i0).accept)` / `inr (i0, (Br i0).reject)` —— **只有 `i0` 这一路**参与
  本机停机判定（`i0` 显式给，k=2 取 `0`）。这是 `Sum (Fin k × Q)` 编码的必然结果，见 §4.1。

`route` 而不是 `ent : Fin k → Q`：入口态在 `M` 里不必互不相同、也不必可逆；
「哪一路由入口态决定」= 判机自己走到某个态、`route` 把它指到某一路。这条在
`seqBranch` 里是 `q1 = M.accept → eA / q1 = M.reject → eR` 的 if 链，现在是数据表。

## 2. 结论表

| 定理 | 内容 | 前提 |
|---|---|---|
| `move_comm` / `move_comm_lane` | 换态与移动交换（判机侧 / 路侧，路侧要 `M.blank = (Br i).blank`） | — |
| `not_halted_inr` | 在 `inr (i,q)` 且 `q` 不是该路停机态 ⇒ 本机不停机 | — |
| `step_inl` | `route q = none` 且 `q` 非 `M` 停机态 ⇒ 镜像 `M.step` | — |
| `step_bridge` | `route q = some i` ⇒ 一步进 `inr (i, e i)`，带子不动 | — |
| `step_lane` | 路内镜像 `Br i`（要空白一致） | — |
| `run_inl` | `m` 步判机整段搬运 | 沿途 `route = none` + 非 `M` 停机态 |
| `run_lane` | `s` 步路内整段搬运 | 沿途非该路停机态 |
| **`run`** | **`m + 1 + s` 步**：`m` 步判机 + **`1` 步派发** + `s` 步该路，逐字给出出口格局 | 见上 |
| **`noHalt`** | 同前提下出口不停机（`s` 也要求非该路停机态） | — |
| `run_halted_stable` | 到本机停机态后任意多步不动（`TM.run_of_halted`） | — |
| **`two_eq`** | k=2、两路都是 `M2` ⇒ **判机侧**转移逐条等于 `seqBranch`（接受/拒绝/普通三档），状态投影 `pairMap = Sum.map id Prod.snd` | `route M1.accept = some 0`、`route M1.reject = some 1`、其它态 `route = none`、`e 0 = eA`、`e 1 = eR` |
| `writeAnsK` | k 个入口 `entry i` ⇒ 头格写 `v i`，停 `done` | — |
| `writeAnsK_step` / `_run_one` | 一步闭式（`[entry i, l, a, r] ↦ [done, l, v i, r]`） | — |
| `writeAnsK_noHalt` | 入口一步内不停机 | — |
| `writeAnsK_laneIdle` | `done`/`bad` 上 `δ` 是 `Dir.stay`（喂未来的 idle 前提） | — |
| `example` | `decide`：k=2、`v = ![true,false]`、1 号入口 ⇒ 头格 `false` | — |

## 3. 步数怎么读（这条要跟下一棒说清）

`run` 给的是**精确**步数 `m + 1 + s`，其中 `s` 是**被选中的那一路自己的**步数 —— 一台
确定机只跑一条路，所以「各支步数取 max」不是 `run` 的形状。要写成 `m + 1 + S`（`S ≥ s`）
需要「该路停在停机态后一步不动」这条额外的 **idle 前提**：

- `i = i0` 时本机已停机 ⇒ `run_halted_stable` 够用；
- `i ≠ i0` 时本机**不**停（`Sum (Fin k × Q)` 编码丢了「哪一路属于停机态」），
  必须靠 `LaneIdle`（`writeAnsB`/`writeAnsK` 都满足：停机态 `δ` 给 `Dir.stay`）
  把「本机在该格局上一步不动」证出来，再 `run (S - s)` 抬步。

本棒写了 `LaneIdle`/`step_lane_fix`/`run_lane_fix`/`run_max` 的草稿（`step_lane_fix` 卡在
`Prod.rec` 的 `rfl` 收尾），**未过编译就没提交**。§5 列了精确的剩余。

## 4. 真剩下的（精确清单）

1. **`run_max`（= max + 1 版）**：见 §3。需要 `hblank : ∀ i, M.blank = (Br i).blank` +
   `LaneIdle k Br i`（`def LaneIdle (k) (Br) (i) := (∀ g, (Br i).δ (Br i).accept g = ((Br i).accept, g, Dir.stay)) ∧ (… reject …)`，
   **必须把 `k Br i` 写成显式参数、别让它被 section variable 变成隐式**——本棒踩过），
   再证 `step_lane_fix : (K).step (inr (i,q) 且 q = accept ∨ q = reject) = 本格局`。
   收尾难点：`TM.step` 展开成 `Prod.rec` 后 `simp only [seqBranchK, hidle.1]` 剩下的目标不是
   `rfl` 能关的形状，得先 `show … = Cfg.mk …` 或改成 `cases` 三档（`Dir`）逐一 `rfl`。约 30–40 行。
2. **k=2 退化的路侧**（`two_eq` 的 lane 半）：`two_eq` 只给了判机侧。路侧要两件：
   `hblank : M1.blank = M2.blank`（`step_lane` 需要）和 `M2` 停机态一步不动
   （否则 `inr (1, M2.accept)` 在本机**不**停、在 `seqBranch` 里**停**，`step` 天然不等）。
   给了 idle 后，`q = M2.accept` / `q = M2.reject` 两档两边都是「格局不变」，可关。约 25 行。
3. **`writeAnsK` 接进 `seqBranchK`**：还差「出口 `Fin k` 标签」那一环 —— `askRoundB` 的 k 版要
   `hangHalt` 出 `Fin k` 标签（`Ctl.out : Fin k → Ctl`），本棒只做了写回机本身 + 它与
   `seqBranchK` 的 idle 接口（`writeAnsK_laneIdle`）。
4. `writeAnsK.inp` 用了 `fun _ => blank`（避免 `OfNat (Fin k) 0`，因为 `Fin k` 在 `k=0` 时没有 `0`）；
   `start := entry i0` 靠 `i0` 参数兜住，语义上无碍（入口是外部决定的），但若要 `init` 有意义，
   下一棒可改成 `[NeZero k]` + `⟨0, NeZero.pos k⟩`。

## 5. 踩坑

- `theorem f (hblank : M.blank = (Br i).blank) (i : Fin k)` —— `i` 出现在前面的类型里会被
  Lean **自动绑成隐式变量**（日志里变成 `i✝`），后面显式的 `i` 就是另一个变量，`hblank` 用不上。
  **参数顺序必须是 `(i) (hblank)`**。本棒踩两次（`move_comm_lane`、`step_lane`）。
- `(seqBranchK …).accept` 在 `simpa` 里**不会**自动展开（unfold 之后不是它想要的形状）——
  补一条 `@[simp] theorem seqBranchK_accept : (seqBranchK …).accept = Sum.inr (i0, (Br i0).accept) := rfl`。
- `obtain ⟨rfl, h2⟩ := h'` 在 `h' : (i, q) = (i0, …)` 且上下文里有 `i` 依赖项（`e i`）时
  报 dependent elimination 失败 —— 别 `rfl` 掉 `i`，改成 `obtain ⟨h1, h2⟩` 然后 `rw [h1] at hA`。
- `decide` 遇到含自由变量的目标（`¬(WBK.entry i = WBK.done ∨ …)`）会报
  「Expected type must not contain free variables」—— 用 `simp [TM.halted, writeAnsK]`（构造子互异是 simp 引理）。
- `variable (hblankAll : ∀ i, M.blank = (Br i).blank)` 在 section 里对**证明体**里的引用不生效
  （报 unknown identifier）—— 直接写成定理的显式参数最省事。
- `if_neg` 已 deprecated（`ite_eq_right`），只出警告不影响。
