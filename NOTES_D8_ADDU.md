# D8 · `addU`（一元加法拼接）+ Horner 一轮串联规格

新增文件（两个，未改任何既有 `.lean`）：

* `PvsNP/AddU.lean` —— 一元加法机 `addU` + 主定理 `addU_run` + 9 个 `decide` 小例
* `PvsNP/HornerPoly.lean` —— 一轮 `acc := acc*n + c` 的串联规格 `hornerRound_run`

⚠️ 编译注记：`HornerPoly` 要 `import PvsNP.AddU`，而单跑 `lake env lean` 不会生成 olean。
本棒用的是「只编自己这一台」：

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean -o .lake/build/lib/lean/PvsNP/AddU.olean PvsNP/AddU.lean   # 生成 AddU.olean
lake env lean PvsNP/HornerPoly.lean                                      # 验证
```

（没跑 `lake build`，没跑 `tools/gate.sh`。）

## 1. `addU`：形状与机器

* 入口：`cfH 0 L (hw^p ++ [hx] ++ hw^q ++ [hz])`
* 出口：`cfH 9 (hz :: L) (hw^{p+q} ++ [hz])`

出口左带只多 **一格** 空白（= 被吃掉的那格）；输出块是一整段 `hw^{p+q}`，
读头停在块首格。为什么不吃 `p+q+1` 格空白（像 `mulU` 那样）：`mulU` 的模板/计数器
是一次性的，可以整段擦；这里两侧块的内容都要保留，只能吃「块首那一格」当接缝，
再让分隔符 `hx` 变回 `hw` 把两段接起来。

3 个状态：

| 状态 | 作用 |
|---|---|
| `0` | 块首：`hw`（`p ≥ 1`）或 `hx`（`p = 0`）→ 改 `hz`、右移（这格就是接缝） |
| `1` | 右行：`hw` 原样右移；`hx` 改写成 `hw` 右移；撞 `hz`（块尾空白）→ 左行 |
| `2` | 左行：`hw` 原样左移；撞 `hz`（接缝格）→ 右移一格接受 |

`accept = 9`、`reject = 99`；状态 0/1/2 的 `else` 分支全落 `(9, g, stay)`（预定输入上不可达，同 `mulU` 惯例）。

## 2. 步数（线性，如实）

`addSteps p q = 2*(p+q) + 3`

* 1 步：吃掉块首格（`hw` 或 `hx` → `hz`）
* `p+q` 步：右行（`p-1` 个 `hw` + `hx`→`hw` + `q` 个 `hw`）
* 1 步：块尾空白转身
* `p+q` 步：左行回接缝（`p+q-1` 个 `hw` + 1 个 `hz`）
* 1 步：右移落到块首

分相引理：`phaseA_p1`（`p ≥ 1`，`1+(p+q)` 步）、`phaseA_p0`（`p = 0`，`1+q` 步）、
`phaseB`（`s ≥ 1`，`s+2` 步）、`phaseB0`（`s = 0`，2 步）。
走路零件：`walkR_rep`、`walkL_hw`、`walkL_hz`。

主定理：

```
theorem AddU.addU_run (p q : ℕ) (L : List ΓH) :
    addU.run (addSteps p q)
      (cfH 0 L (replicate p hw ++ (hx :: (replicate q hw ++ [hz]))))
      = cfH 9 (hz :: L) (replicate (p+q) hw ++ [hz])
```

`decide` 真跑：`addU_run_{0,1,2}_{0,1,2}` 共 9 条（含 `p=0` / `q=0` 两个边角），全过。

公理：`addU_run` / `phaseB` / `walkL_hz` ⊆ `[propext, Quot.sound]`。

## 3. Horner 一轮（`PvsNP/HornerPoly.lean`）

四个形状定义（定义即规格）：

```
roundIn  a n L   = cfH 0 L (hw^a ++ [hx] ++ hw^n ++ [hz])
mulOut   a n L   = cfH 9 (hz^{a+n+1} ++ L) (hw^{a*n} ++ [hz])
addIn    a n c L = cfH 0 (hz^{a+n+1} ++ L) (hw^{a*n} ++ [hx] ++ hw^c ++ [hz])
roundOut a n c L = cfH 9 (hz :: hz^{a+n+1} ++ L) (hw^{a*n+c} ++ [hz])
```

已证：

* `mulPhase_run a n L : mulU.run (mulSteps a n) (roundIn a n L) = mulOut a n L`
  （`MulU.mulU_run` 逐字特化）
* `addPhase_run a n c L : addU.run (addSteps (a*n) c) (addIn a n c L) = roundOut a n c L`
  （`AddU.addU_run` 逐字特化，左操作数 `a*n`、右操作数 `c`）
* `hornerRound_run a n c K L tr (htr : tr.run K (mulU.run (mulSteps a n) (roundIn a n L)) = addIn a n c L)
    : addU.run (addSteps (a*n) c) (tr.run K (...)) = roundOut a n c L`
  —— **搬运显式**。整轮步数 = `mulSteps a n + K + addSteps (a*n) c`，量级
  `O((a*n)^2)`（`mulU` 的二次方 + 线性）。
* `hornerRound_run_of_cfg`：搬运给成配置等式 `T = addIn a n c L` 的版本（无机器无步数）。

搬运为什么只是假设：`mulU` 出口右带只有 `hw^{a*n} ++ [hz]`，而 `addU` 入口要求
同一卷带上是 `hw^{a*n} ++ hx :: hw^c ++ [hz]`，即读头要右行到块尾空白、补写 `hx`
和 `c` 格 `hw`、状态回 `0`。那是 `O(a*n + c)` 的简单右行扫描，「段搬运」那条线
（`Reemit*` / `DropSeg*` / `TranscodeU`）的活，本棒不重造。

## 4. 还剩什么（下一棒）

1. **搬运机**：把 `mulOut` 变 `addIn` 的真 TM（右行补 `hx ++ hw^c`、回状态 0），
   给出 `tr`/`K` 的显式构造后，`hornerRound_run` 就变成无条件定理。
   附带要能「重发 `n` 模板」（第二段 `hw^n` 每轮要有），这一步和 `n` 块的位置绑定。
2. **迭代**：`polyEval coeffs n` —— 对 `coeffs` 归纳，每轮的 `acc` 换成上一轮
   `roundOut` 的块；注意左带 `hz` 前缀逐轮累积（第 `i` 轮后 `hz` 个数 = 前几轮的
   `a+n+1` 之和 + 1），迭代规格要把这个前缀参数化，否则形状对不上。
3. **步数闭式**：`d` 位、`acc` 最大约 `n^d` → 总步数 `O(d · (n^d)^2)`；要在迭代
   定理出来后用 `Nat` 归纳 + 单调性证。
4. （可选）`p = 0` 的出口形状与 `p ≥ 1` 一致（左带 `hz :: L`），已经统一；
   下游解码器若要求「块前严格一个空白」可以直接用。
