# 预研 · 2026-12-03 08:30 · 驱动入口（load）到底缺什么

> 结论先行：缺的不是一个「load 相」，而是 **realTM13 的整条入口链断了三处**。
> 修法：新建 `realTM14`（同 `Fin 108` 状态空间），δ 只改 1 条边（init），
> 其余全部委托 `delta12`（它已经带正确的 test/descend/postPush 控制边）。

## 一、实测的三处断点（都有行号依据）

1. **`init` 是 3 符号基例求值器，不是入口**（L10m 已证）
   - `delta10`（`SavitchFinalLoop.lean:117-119`）：`init → eval1 → eval2 → halt`，
     算 `andSG (orSG b0 b1) b2`，3 步 halt。
   - 设计层 `stepK8`（`SavitchControl.lean:50`）要的是 `init → test`，一格不动。

2. **`test` / `descend` 在 `delta10` 里没有分支，是固定点（永不停、也走不动）**
   - `delta10` 的 `_ => (q, g, .stay)`（`SavitchFinalLoop.lean:151`）吃掉了 `.test` / `.descend`。
   - 它们在 `delta12`（`SavitchDepth2.lean:73-75`）里已有正确控制边，
     但 `delta13` 委托的是 `delta11 → delta10`（`SavitchBackMerge.lean:190`），
     **把 delta12 的四条控制边弄丢了**。

3. **`postPush → test` 是旧口径**（`SavitchPushExit.lean:128`），`delta12` 里是 `postPush → popTst`。
   - 如果只补 test/descend 不补这一条，会出现死循环：
     `pushRd(空白) → postPush → test → descend → pushRd(空白) → …`
   - 所以必须连 postPush 一起接到 delta12 的口径。

## 二、正确的入口链（设计层 + 机器层对照）

设计层（`stepK8`）：`init → test → descend → pushRd →`（pushRd/pushWr 逐格把输入压栈）
- `init`：读头格符号进进位符，`stay`，转 `test`（**1 步，不改带面**）
- `test → descend → pushRd`：各 1 步，只改状态字
- 之后 `pushRd/pushWr` 每符 2 步把输入倒压到左带（栈），见 `delta10:121-123`

### 关键事实：输入不用「搬运」
`TM.init (b :: bs)` 的构型是 `⟨start, [], inp b, bs.map inp⟩`——头已经在第一个输入符号上。
`pushRd` 从 head 开始读、`pushWr` 把 carry 写到 head 并右移一格（旧 head 进左带），
所以 **pushRd/pushWr 本身就是 load 循环**，init 只需把首符读进 carry 即可。

## 三、新机器 realTM14（卡 L11a）

同状态空间 `Fin 108`（`st13` / `phOf13` / `carryOf13` 全部复用），δ 只改 init：

```lean
def delta14 (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  match phOf13 q with
  | .p11 (.p10 .init) => (st13 (.p11 (.p10 .test)) (sgOf g), g, Dir.stay)
  | .p11 p => lift3_13 (delta12 (st11 p (carryOf13 q)) g)
  | _ => delta13 q g      -- bkShift / bkJoin 两支
```

- `sgOf blankA = SG.bl`（`SavitchRealTM.lean:60-64`），空输入自然落 `.bl`
- 入口闭式（目标）：`run (2 * x.length + 5) (init x)` = `popTst` 构型，
  左带 = `(x.map inp).reverse`，head = 空白
  - m=1 时 7 步，m=2 时 9 步；**2m+5 ≠ 2m+3 / ≠ 5**

## 四、卡 L11b（审计）：把三处断点机检钉死

只新建 `SavitchDriverAudit.lean`，证 `delta13` 在 `test/descend` 上是固定点、
`postPush → test`、`init` 3 步 halt（引用 L10m 结论），并用 `delta12` 的四条正确支做对照。
产出是「realTM13 从输入端永远到不了 pushRd」的机器证据，给 OPEN_GAPS 用。

## 五、不做 / 后续

- 不做中点算术、不做正确性桥（那是 load 通了之后的事）
- 不跑全库；不碰 existing 文件；卡片各自 `git add` 自己的一个文件
- OPEN_GAPS.md 的刷新留到两条线收口后一起做
