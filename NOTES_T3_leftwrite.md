# T3 左向写机 `copyRunL`（`PvsNP/StepLeftWrite.lean`）

口径：`NOTES_T3_final.md` §6 + `StepBFinal.leftDest_ne_copyRunIn`（左方向**不能**复用
`eraseCell ▸ pushx ▸ copyRun`）。

## 0. 结论（一段话）

`copyRunL := munchRun ▸ StepWrite.copyRun`（`TM.seq`），**一字不改复用右向写段**。
磨段把目标格剩下的 pad `o` 磨成 `w` 并让 `x` 站到目标格左端；写段的第 `0` 态
「脚下不是 `s` 就右移」自己跨过旧头格走到源段 `s`，之后每轮「消费一个源段 `o` +
回 `x` 写一个 `o`」= 把源段**跨过旧头格向左**搬进目标格。`k+1` 轮后目标格
= `o^(k+1) x w^(W-(k+2))` = `encHeadW W k`（左向 nearest-first 顺序，**实测逐字**）。

## 1. 三段 + 步数

| 段 | 定理 | 步数 |
|---|---|---|
| ① 磨段（导航） | `munch_run n L R g (hg : g ≠ o)` | `3*(n+1) + 2`（`n = z0`）|
| ①′ 磨段安全 | `munch_run_state` | 同上，不进 `1`/`4` |
| ② 一轮写段 | `roundL m j Z Z' L1 T` | `2*|Z| + 2j + 8` |
| ②′ 一轮安全 | `roundL_safe` | 同上 |
| ②″ `m` 轮 | `roundsL W m Rest L1 T` | `j * (2*(W-1+|Rest|) + 8)` |
| ②‴ `m` 轮安全 | `roundsL_safe` | 同上 |
| ③ 出口 | `exitL W m Rest L1 R` | `(W-1-m+|Rest|) + 3m + 6` |
| ③′ 出口安全 | `exitL_safe` | 同上 |
| ③″ 写段整趟 | `writeL_run` / `writeL_safe` | `m*(2*(W-1+|Rest|)+8) + ((W-1-m+|Rest|)+3m+6)` |
| **合体** | `copyRunL_spec`（`.1` = `copyRunL_run`，`.2` = `copyRunL_run_state`） | `3*(z0+1)+2 + 1 + 写段整趟` |

`copyRunL_run`：

```
入口  ⟨Sum.inl 0, o^(z0+1) ++ g :: L1, x, w^(W-(z0+2)) ++ Rest ++ s :: (o^m ++ z :: R6)⟩
出口  ⟨Sum.inr 8, o^m ++ (s :: ((w^(W-1-m) ++ Rest).reverse ++ (x :: (o^m ++ g :: L1)))), z, R6⟩
```

约束：`g ≠ o`、`Rest` 不含 `s`/`x`、`g :: L1` 不含 `x`、`z0+2 ≤ W`、`1 ≤ m`、
`m+2 ≤ W`（`m = k+1`）。

## 2. 出口 = `encHeadW W k`（实测）

出口配置里 `x` 仍在**目标格**上（头只是临时跑回源段的 `z` 去复原源段）：

* `x` 左手（nearest-first）= `o^m` = `o^(k+1)`
* `x` 右手 = `w^(W-1-m)` = `w^(W-(k+2))`
* 再往右才是旧头格残迹 `Rest` + 旧头格的 `s`（源段跨过它的痕迹）

即目标格（左向格内容 = 左半 ++ `x` ++ 右半）逐字 = `o^(k+1) ++ (x :: w^(W-(k+2)))`
= `encHeadW W k`。`scratch/probe_copyRunL.lean` 用
`destCell`（从出口左文里按 `x` 切两半拼回）实测：

| 组 | 参数 | 步数 | `destCell` | `= encHeadW` |
|---|---|---|---|---|
| A | `W=5, z0=1, k=1, m=2, a=3, v=2` | **105** | `o o x w w` | `encHeadW 5 1` ✅ |
| B | `W=6, z0=2, k=2, m=3, a=4, v=1` | **167** | `o o o x w w` | `encHeadW 6 2` ✅ |

两组都另比了「整趟 run 逐字 == `copyRunL_run` 的右端」（`true`）。

## 3. 关键技术点（给后人）

1. **左向左文是 nearest-first**（`TuringMachine.lean` 文档 + `scratch/probe_final.lean`
   的 `c.left.reverse.map showsym`）。所以「目标格」在左文里是 `o^m ++ x` 逆序摆放。
2. **不能 `eraseCell`**：左移后 pad 左边是上一格的 pad `w`（不是 `z`），
   `StepBFinal.leftDest_ne_copyRunIn` 已证。
3. **写段不必重写**：`copyRun` 第 `0` 态右移跳过非 `s` 符号，天然跨过旧头格
   （`o^(a+1) z w^… encCellW W v` 里没有 `s`）；只要把「`x` 到源段 `s` 之间那段」
   记作 `Z`，把「pad + 旧内容」都收进 `Z`/`Rest` 即可。`toSepAny` 把 `toSep` 的
   `replicate n w` 推广成任意 `X`（不含 `s`）。
4. **磨段边界判据**用「左邻不是 `o`」（`munch_finish`），这样 `W = v+2` / `W = m+2`
   两种退化都不用在合体里 case split。
5. **合体走 `Search5Run.seq_round`**：它一次给「run + 全程不停机」，
   省掉 `seq_run_append` 的安全半句手工拼装。两段 `blank` 都是 `z`。
6. **安全半句全是 `StepA.cr_*` 的实例**（泛型 `A`/`B`/`S`），只有右扫那段换成
   `cr_toSepAny`；`Safe c := c.state ≠ 8 ∧ c.state ≠ 9` 让陈述短一半。
7. 一处 **pad 拼接**：磨完右边是 `w^(z0+1) ++ w^(W-(z0+2)) ++ …`，写段要
   `w^(W-1) ++ …`；用 `rep_add_w` + `omega` 补 `z0+1+(W-(z0+2)) = W-1`。

## 4. 判据

零 `sorry` / 零 `admit`；`#print axioms` 全部落在
`[propext, Classical.choice, Quot.sound]`（见 `scratch/axcheck_leftw.lean`）。
`bash tools/gate.sh` 见提交记录。
