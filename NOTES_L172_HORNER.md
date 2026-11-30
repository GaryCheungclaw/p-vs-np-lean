# L172 · Horner 循环：`mulRound` 迭代成「算多项式值」

日期：2026-11-30 · 文件：`PvsNP/MulVarHorner.lean`（新，不改任何已存在 `.lean`）
gate：`EXIT=0`（原始输出见下）

---

## 1. 判定（先算清再动手）

问题：`mulRound_run` 要求入口 `hw^a ++ hx :: hw^b ++ [hz]`，每轮都得把 `b`（`x` 的一元值）
重新摆到累加器右边。**能不能复用 `mulRound` 的出口？**

**不能。** 出口是

```
cfS (Sum.inr (Sum.inr 9)) (hz :: hz^{a+b+1} ++ L) (hw^{a*b+c} ++ [hz])
```

1. `hw^b` 被乘法段**消费掉**（`mulU` 是消耗式读块），出口右带只剩 `hw^{a*b+c}`；
2. `addU` 出口把块尾 `hz` **之后整段截掉**（`addU_run` 右带正好 `hw^{p+q} ++ [hz]`），
   所以模板 `hx :: hw^b` 也不在出口里。

⇒ **必须先造 `dup`（复制一元数）**，每轮把 `hx :: hw^b` 重新吐出来。
本文件直接复用仓库现成的复制机：

| 件 | 内容 | 代价 |
|---|---|---|
| `dupT b = TmplReemit.tmplReemit b`（= `RoundMove.roundMove b`） | `hw^m ++ [hz] ↦ hw^m ++ hx :: hw^b ++ [hz]` | `2*(m+b)+4` 线性 |
| `dupT_spec` | 上述规格（左带原样、头回块首、态 `9 → 0`） | — |

**第二个结构发现（写进交付里）**：`mulRound` 是 `mulU.seq (sepAdd c)` 的复合机，
状态类型 `ℕ ⊕ (SepSt ⊕ ℕ)`；出口态 `Sum.inr (Sum.inr 9)`，下一轮入口态 `Sum.inl 0`。
`seq` 复合机的态轨迹**不可逆**（进了 `inr` 半边回不到 `inl`），所以 `mulRound`
**不能**用 `TM.seq` 自我串联成单机循环。

对照：抽象链 `HornerIter` 之所以能直接串，是因为它全在 `TM ℕ` 上且状态恰好闭成环
（`addU.accept = 9 = roundMove.start`，`roundMove` 出口 `0 = mulU.start`）。
物理 `mulRound` 把这些态封进了 `Sum`，环就断了。

---

## 2. 循环结构（带子级协议，每步都是真实 `TM.run`）

```
roundCfg a b c L
  = mulRound c    （mulRoundSteps a b c 步）   hw^a hx hw^b ↦ hw^{a*b+c}，左带 +hz^{a+b+2}
  ▸ 态归零到 dup 起点 9
  ▸ dupT b        （dupTSteps (a*b+c) b 步）  块尾补回 hx :: hw^b
  ⇒ 左带 hz^{a+b+2} ++ L，右带 hw^{a*b+c} ++ hx :: hw^b ++ [hz]
```

`iterCfg b cs a L`：对系数表 `cs` 逐轮跑 `roundCfg`，左带前缀当参数往下传：

* `accK  b (c::cs) a = accK b cs (a*b+c)` —— 累加器；
* `blankK b (c::cs) a = (a+b+2) + blankK b cs (a*b+c)` —— 左带空白前缀；
* `iterCfg_eq`：`K` 轮后整条带子
  `cfH 0 (hz^{blankK} ++ L) (hw^{accK} ++ hx :: hw^b ++ [hz])`。

**诚实的口径**：`iterCfg` 每轮是两次真实 `TM.run`（`roundCfg_eq` 由
`mulRound_run_uncond` + `dupT_spec` 直接 `rw` 得到），**中间有一次态归零**（`inr → inl`）。
归零只是「下一步从哪个态起步」，不声称一步可达 —— 所以这是**协议轨迹**，不是单机 run。
合成单机要扁平化四相态空间（`mulU`/`sepU`/`addU`/`dup` 压进同一 `ℕ` 态、出口回 `0`）。

---

## 3. 步数（闭式，已证）

| 定理 | 内容 |
|---|---|
| `mulRoundSteps_eq` | `mulRoundSteps a b c = mulSteps a b + 4·a·b + 4·c + 9` |
| `roundSteps_eq` | **每轮** `= mulSteps a b + 6·a·b + 6·c + 2·b + 13` |
| `stepsK_eq` | **`K` 轮闭式**：`mulSumK + 6·b·accSumK + 6·Σc_k + K·(2b+13)` |
| `horner_two_steps_eq` | 两项系数 `[c0]`、初值 `c1`：`mulSteps c1 b + 6·c1·b + 6·c0 + 2b + 13` |

其中 `mulSumK = Σ_k mulSteps a_k b`、`accSumK = Σ_k a_k`（`a_k` 按 Horner 递推）。
`a_k` 指数增长（`b ≥ 2`），所以总步数是真闭式而非常数界。

---

## 4. 终点（对上 `SliceFamilyV6` 的 `Qfam`）

`horner_two c0 c1 b L`：初值 `c1`、乘一次 `b`、加 `c0`

```
iterCfg b [c0] c1 L = cfH 0 (hz^{c1+b+2} ++ L) (hw^{c0 + c1*b} ++ hx :: hw^b ++ [hz])
```

右带首块宽度正好 `c0 + c1·b` —— 即 `Qfam` 的 `c0 + c1·x`（`x = b`）。

---

## 5. 剩余缺口

1. **单机串联**：`mulRound` 的 `Sum` 态封包使 `K` 轮不能直接 `TM.seq`。要么
   (a) 造一个「扁平」`mulRoundFlat : TM ℕ`（四相态压一维、出口回 `0`，工作量≈重证
   `roundMove` 的 δ），要么 (b) 保留本文件的带子级协议，把「态归零」在总装层用
   `Cfg.mapState` 显式写出（不改任何已证陈述）。
2. **出口干净收尾**：现在末轮右带是 `hw^acc ++ hx :: hw^b ++ [hz]`（模板留着）。
   要 `hw^acc ++ [hz]` 的干净块，得多一步「抹模板」（线性），本文件没做。
3. **多系数**：`iterCfg` 已是任意 `List ℕ`，但只给了两项系数的实例定理；三项以上直接
   `iterCfg_eq` + `accK` 展开即可（不需要新证明件）。

---

## 6. gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; nice -n 10 lake env lean PvsNP/MulVarHorner.lean > /tmp/l172.log 2>&1; echo EXIT=$?
EXIT=0
$ cat /tmp/l172.log
warning: mathlib: repository has local changes:
  .../.lake/packages/mathlib
```

公理审计（`#print axioms`）：

```
dupT_spec          : [propext, Quot.sound]
roundCfg_eq        : [propext, Classical.choice, Quot.sound]
roundSteps_eq      : [propext]
stepsK_eq          : [propext]
iterCfg_eq         : [propext, Classical.choice, Quot.sound]
horner_two         : [propext, Classical.choice, Quot.sound]
horner_two_steps_eq: [propext]
```

零 sorry、零 admit、零新公理。
