# D15 · 逆转码机 `unflatTM`：闭环补上反向一环

仓库：`projects/frontier/p-vs-np-lean`，起点 HEAD `4941f25`（D14）。新文件：`PvsNP/Unflat.lean`
（**未改任何已有 `.lean`**）。零 sorry、零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。

## 1. 问题：平铺工作区 ↔ `roundIn` 入口形

D13 的 `readAll` 把系数流读成平铺工作区。注意 `Cfg.left` 是**最近格在前**的列表，所以

```
wsOf [a, n] W = (hread :: hw^n) ++ ((hread :: hw^a) ++ W)
```

物理带形（从左到右）= `W ++ hw^a ++ hread ++ hw^n ++ hread`（`hread = hm` 是块首标记，
一元块 `hw^·`，读头在板右空白上）。而下一拍入口

```
roundIn a n W = cfH 0 W (hw^a ++ hx :: hw^n ++ [hz])
```

物理带形 = `W ++ hw^a ++ hx ++ hw^n ++ hz`。

**关键观察**：两者的**一元块位置完全相同**，只差两个标记的改写：中间的 `hread ↦ hx`、
最右的 `hread ↦ hz`。所以逆转码不需要搬块、不需要旋转（D14 结尾担心的「一元块合成单块」
其实不需要：`hw^a`/`hw^n` 只是被两个标记隔开，照原位重贴标记即可，线性）。

## 2. 机器 `unflatTM`（4 状态，线性步数）

读头从板右空白出发，一路**左行**：

| 状态 | 动作 |
|---|---|
| `0` | 空白 `hz`：继续左行；`hread`（**最右**标记）：写 `hz`，转 `1` 左行；其它：原地（兜底） |
| `1` | `hw`：原样左行；`hread`（**中间**标记）：写 `hx`，转 `2` 左行；其它：左行 |
| `2` | `hw`：原样左行；其它（`W` 首格，非 `hw`）：写回原值，转 `3` 右行一格 |
| `3` | 任意：原地，回 `0`（落点 = 板首 = `hw^a` 第一格 / `a=0` 时 `hx`） |

`accept = reject = 4`（`4` 不可达，见 `unflat_noHalt`）。

## 3. 交付

| 定理 | 内容 | 公理 |
|---|---|---|
| `unflat_run` | **逐字**：`run (a+n+5) (cfH 0 ((hread::hw^n) ++ ((hread::hw^a) ++ W)) []) = cfH 0 W (hw^a ++ hx :: hw^n ++ [hz, hz])`，前提 `W = hz :: W'` | propext, Quot.sound |
| `unflat_steps` | 步数口径 `unflatSteps a n = a+n+5`（线性于 `a+n`，与 `W` 无关） | — |
| `unflat_run_state` / `unflat_noHalt` | 状态恒 ∈ {0,1,2,3}，`4` 不可达 | propext |
| `TailEq` / `tailEq_step` / `tailEq_run` | **尾部空白关系**：`c₂.right = c₁.right ++ hz^k`（状态/左带/读头相同）；被**任意** `blank = hz` 的机器保持（一步 ⇒ `n` 步） | propext |
| `tailEq_cfH` | `cfH` 形：右带末尾补空白只改尾部 | propext |
| `cycle_run` | **闭环一拍**：`roundIn a n L` ▸ 取数 ▸ `iterStep` ▸ 再转码 ▸ 逆转码 `= roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)`（`TailEq`） | propext, Quot.sound, Classical.choice |
| `cycleK_run` | **闭环 `K` 拍**：出口 `= roundIn (accK n c K a) n (hzPrefixK n c K a ++ L)`（`TailEq`） | 同上 |
| `cycleTM` / `cycleKTM` / `cycleSteps` / `cycleKSteps` | 闭环函数与名义步数 | — |
| `decide` 小例 ×2 | `(a,n)=(0,0)`：`[hread,hread,hz] → cfH 0 [hz] [hx,hz,hz]`；`(a,n)=(2,1)` | — |

## 4. 那格「多出来的尾部空白」——为什么不影响结论

读头从**板右空白**出发左扫，那格空白必然被压进右带，所以出口右带比 `roundIn` 的正规形
多一格 `hz`（`blank = hz`，与带子其它空白不可分；`Cfg` 是列表，两者**不是**字面相等）。
处理办法是通用的 `TailEq`：它说「右带只多一串尾部空白」，并证明

* `tailEq_step`：**任意** `blank = hz` 的机器一步后仍 `TailEq`；
* `tailEq_run`：`n` 步后仍 `TailEq`（对 `iterStep` 的四台机器 `mulU / roundMove / addU /
  tmplReemit` 都成立，它们 `blank` 全是 `hz`）。

于是 `cycle_run` / `cycleK_run` 的结论是「出口与下一拍入口 **TailEq**」：状态、左带、读头
逐字相同，右带只差尾部空白 ⇒ 下一拍 `iterStep` 的行为完全一致（沿 `tailEq_run` 可继续
喂给 `iterStep`）。**这就是「下一拍入口」的准确口径**，也是 D14 留下的那一环。

## 5. 步数

- `unflatSteps a n = a+n+5`（线性）；
- `cycleSteps a n c = fullTakeSteps a n c + unflatSteps (a*n+c) n`（= `iterStep` 四段 +
  `2*(a*n+c+n)+3` 再转码 + 两次取数 + `a*n+c+n+5` 逆转码）；
- `cycleKSteps n c K a = fullStepsKSteps n c K a + unflatSteps (accK n c K a) n`。

## 6. 边界（留给后续）

- **闭环是 `TailEq` 意义下的**（多一格尾部空白）；要做到**字面**相等，需要机器在出口
  「吞掉」那格空白（例如最后多一步右移并重写右带末端），本文件没做——`TailEq` 已经把
  语义上讲清楚，字面相等只是记账口味。
- **终点 accept**（流读空后判停）：仍未做（沿 D13/D14）。
- `cycleK_run` 的前提是 `L = hz :: L'`（真实流水线里 `L` 是 `hz` 串，由 `iterStep` 的
  `hz :: hz^{a+n+1} ++ L` 归纳保持；`L = []` 的首拍不进闭环）。
