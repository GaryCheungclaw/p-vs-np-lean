# E3 阻塞报告：`SetupTM.sδ` 有两处与设计不符

日期：2026-11-28 · 子会话 E3b · 结论：**E3 的「摊开机运行规格」在当前的 `sδ` 上不可证**，
因为表本身有两处错。`SetupTM.lean` 按交接要求**一个字符未改**；下面给出**已验证过的修法**。

## 证据从哪来

直接在这条真实的表上把机器跑起来（`#eval`，临时探针已删，副本在
`/tmp/E3_ProbeE3.lean`（原表）、`/tmp/E3_ProbeFix.lean`（修好版））：

- `k=K=1`（`M1`：`inp _ = 0`、恒 `stay`）、`W=5`（满足 `K+3 ≤ W`）。
- 原表在 `m=1`、输入 `[true]` 上：**永不停机**（见下）。
- 修好版在同样的参数上：**恰好产出目标编码**，`m=1` 时 223 步进 `StA`，`m=2` 时 283 步。

## 错一：`mg (j+1)` 多写一格 `cellP`

表里（`PvsNP/SetupTM.lean`，`sδ`）：

```lean
| Sum.inl (.mg (j + 1)), g =>
    (Sum.inl (.sh .go (.bR (cellP M W) (.wr (cellP M W) (.lk (W + 1) (.mg j))))),
      g, Dir.stay)
```

`sh .go` = `shiftRTM W`：在内壁右边插 `W` 格空白、把右边整段右移 `W`；
`bR` 走一格；`wr (cellP)` 写 `W` 格——**正好吃掉那 `W` 格空白**。
紧接着**第二个 `wr (cellP)` 又写 `W` 格**：把输入的**头 `W` 个符号连同尾墙 `hs`** 一起覆写。
而回退是 `lk (W+1)`（`W` 格 + 墙 = **一格**），说明设计上每步 `mg` 只写**一格**。

后果（实测，`W=5、m=1、[true]`）：
`mg 1` 一步之后左边就有 `preP(5) + 墙(1) + 2W(10) = 16` 格——两格 `cellP`；
尾墙被吃掉 ⇒ `mg 0` 的 `shiftRTM` 里 `seek` 永远找不到 `hs` ⇒ 每步右移一格、无限长带：
**永不停机**（已机器检查：`SetupTMRun.setupTM_never_halts`，
`t ≥ 300` 时状态恒为 `sh .seek (.bR (cellP M1 5) (.wr (cellP M1 5) (.lk 6 (.mg 0)))`）。

**修法**：删掉多余的 `.wr (cellP M W)`，并把宽度显式传下去：

```lean
| Sum.inl (.mg (j + 1)), g =>
    (Sum.inl (.sh W .go (.bR (cellP M W) (.lk (W + 1) (.mg j)))), g, Dir.stay)
```

## 错二：摊开相的位移宽了一格

`ex`/`exH` 用 `sh .go`，而 `sh` 一律委托给 `shδ W`（机器参数 `W`）。
设计（`SetupTM` 文件头 ⑥、`NOTES_E2_SHIFT`）要的是 `shiftRTM (W−1)`：
把输入符号那格改写成临时墙 `hs` 后插 `W−1` 格空白，再把 `hhd/hz :: cbody W v`（`W` 格）
从墙格开始写——正好填满「墙格 + `W−1` 格」，下一轮读头落到**下一个真输入符号**上。
用 `W` 就多留一格空白：下一轮把空白当成输入符号读（`vOf hz = (M.inp false).val`），
块宽也不再是 `W`。

**修法**：给 `StCtx.sh` 加宽度参数。

```lean
| sh (w : ℕ) (s : StSh) (next : StCtx k K)     -- 原来是 sh (s) (next)
...
| Sum.inl (.sh _ .halt next), g => (Sum.inl next, g, Dir.stay)
| Sum.inl (.sh w s next), g =>
    let r := shδ w s g
    (Sum.inl (.sh w r.1 next), r.2.1, r.2.2)
...
| Sum.inl (.exH (n + 1)), g =>
    (Sum.inl (.sh (W - 1) .go (.wr (hhd :: cbody W (vOf M g)) (.ex (vOf M g) n))), hs, Dir.stay)
| Sum.inl (.ex v₀ (n + 1)), g =>
    (Sum.inl (.sh (W - 1) .go (.wr (hz :: cbody W (vOf M g)) (.ex v₀ n))), hs, Dir.stay)
```

`dShOther` 要多一个 `w` 参数（证明仍是 `match s, h with ... rfl`）。
可用的完整 diff：`/tmp/E3_SetupTM.patch`（`diff -u PvsNP/SetupTM.lean /tmp/SetupTM_patched.lean`）。

连带要改（都是机械加一个 `w`，陈述形状不变）：`SetupTMRun` §6 的
`sm_step_at` / `sh_step` / `sh_run` / `sh_phase_cf`（`shiftSteps w S`，`hW : 1 ≤ w`）。

## 修好版实测：产出**正好**是目标编码

`k=K=1、W=5、m=2、输入 [true,false]`（`v₀ = (M.inp true).val = 0`，值 `[0,0]`），283 步：

```
state = StA（即 Sum.inr (Sum.inl (StR.entry …))）  left = []  head = hs
right = [hz, ho, hz, hz, hz,            -- preCell（hz :: ho^(q₀+1) ++ hz^(P−q₀)，P = 2k+1 = 3）
         hs,                            -- 内壁
         hz, ho, hz, hz, hz,            -- cellP（左边距 1）
         hz, ho, hz, hz, hz,            -- cellP（左边距 2）
         hj, ho, hz, hz, hz,            -- headcell W v₀
         hz, ho, hz, hz, hz,            -- 第 2 个输入符号的格
         hm]                            -- 尾哨兵
```

`m=1`（223 步）同形，只是 `headcell` 后直接 `hm`。
即 `EncTape W (2k+1−M.start.val) M.start v₀ (replicate 2 M.blank.val) vs []`；读头在外壁上、左带空。

## 修好之后 E3 还差什么（都能证，只是要按新表重算步数）

相序（与 `SetupTM` 文件头一致）：

| 相 | 状态区间 | 结果 |
|---|---|---|
| A | `goL`→`mkWall`→`lk (2k+4)`→`wr preP`→`rk (m+1)`→`mkTrail`→`lk (m+1)` | `mg 2`，左 = `preP`，右 = 输入 `++ [hs]` |
| B | `mg 2`→`mg 1`→`mg 0`（每步：`sh W` + `bR` + `wr cellP` + `lk (W+1)`） | 两格 `cellP` |
| C | `rk (2W+1)` + 1 | 读头到首格，`exH m` |
| D | `exH`/`ex` 循环（每步：`sh (W−1)` + `wr` 格） | `ex v₀ 0`，右 = `hm` 前的整串 |
| E | `ex 0`→`hmw`→`home` 左行撞内壁→`lk (2k+4)` | `fin v₀`，读头在外壁、左带空 |
| F | `fin` | `Sum.inr (Sum.inl (StR.entry …))` |

`SetupTMRun` 里已经绿、且与表无关的件可以照用：`phaseA`（A 相）、`phaseC`（C 相）、
`rk_*` / `lk_*` / `wr_run` / `pw_run` / `sh_*` / `cf*` / `step*`。
B、D、E 三相依设计写的陈述（`margin_one` / `phaseB` / `ex_step` / `exH_step` /
`expand_run` / `phaseE`）在**修好版**上成立——先把表改好，再照上面相序写。

步数要**按修好版重算**（不要再抄老稿），可用实测当 oracle：

- `W=5、m=1、k=1` ⇒ 223 步进 `StA`；
- `W=5、m=2、k=1` ⇒ 283 步。

（探针副本 `/tmp/E3_ProbeFix.lean` 里就是修好版的完整表，改一行参数就能再跑别的例子。）
