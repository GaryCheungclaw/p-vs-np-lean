# E20 · `hIter` 缝合：能缝的缝死，缝不动的钉住

新文件：`PvsNP/IterStitch.lean`（**不动**任何已存在 `.lean`）。
验证：`lake env lean PvsNP/IterStitch.lean` → `EXIT=0`；零 sorry / 零 admit；
`#print axioms` 全部 ⊆ `[propext, Quot.sound, Classical.choice]`（无 `sorryAx`）。

## 1. 交付了什么

| 定理 | 内容 | 前提 |
|---|---|---|
| `cfH_eq_cfS` | `cfH q L r = TailShift.cfS q L r`（两台机同口径，只有常量名不同） | 无 |
| **`mulU_tailStitch_run`** | `mulU` 出口（`cfH 9 block (hw^{a·n} ++ [hz])`）→ `tailShift`（`2\|P\|+1` 步）→ `streamEnd` **2 步** → `cfH 9 (hz::block) P`；`a n` 任意、`P` 非空由结构本身保证 | **无** |
| **`mulU_tailStitch_halted`** | 上式出口是 accept（`9`） | **无** |
| **`hIter_nil`** | `hIter` 在 `T = []` 时**是定理**（`runFK_run` 的直接推论） | **无** |
| **`polyEvalNoIter_run`** | `polyEvalTail_run` **去掉 `hIter`** 的完整版（`T = []` 支）：迭代 + 收尾 + accept + 步数账，全无条件 | **无** |
| `tape_align_tailShift` | `tailShift` 出口与 `roundInT` 入口**整带逐字相同**（只差读头位置），纯 list 恒等式 | 无 |
| `iterStep_tail_count` | `mulSteps + roundMove + addSteps + roundMove = iterStepSteps a n 0`（口径核对，rfl） | 无 |

`decide` 小例 4 条（`tailShift` 真跑、`mulU(1,1)` 缝合后 halted、整带对齐、`hIter_nil` 实跑），全 `EXIT=0`。

## 2. 关键结构发现（便宜但重要）

`mulU_run` 的出口**本来就在 `cfH` 口径**（`cfH 9 block P`），而 `tailShift` 的入口/出口用 `cfS`。
两个定义同构不同名 ⇒ 先证 `cfH_eq_cfS`（`cases r <;> rfl`），后面全部顺。
`P = hw^{a·n} ++ [hz]` **必然非空**（尾巴是 `[hz]`）——所以 `mulU` 出口**永远**命中
`tailShift` 的 `⟨9, L, t, ts⟩` 入口，不存在 `P = []` 的分支要特殊处理（nil 支是 `simp at hP` 直接矛盾）。

## 3. `hIter` 消掉没：**T = [] 消掉了；T ≠ [] 没有**

- **`T = []`**：`hIter_nil` + `polyEvalNoIter_run`，零前提，完全消掉。
- **`T ≠ []`**：**没消**，且不是「差一条引理」，是**差四条尾巴版闭式**：
  1. `MulU.mulU_run_tail`：入口 `hw^a ++ hx :: hw^n ++ hz :: T`，出口
     `cfH 9 (hz^{a+n+1} ++ L) (hw^{a·n} ++ hz :: T)`（`T` 逐字保留）；
  2. `RoundMove.roundMove_run_tail`（两处：步数 `c` 与 `n`）；
  3. `AddU.addU_run_tail`；
  4. `TmplReemit.tmplReemit_run_tail`。
  四条到手后，`runFK_run` 的归纳**照抄**即得 `T ≠ []` 的 `hIter`；`tailShift` 只是
  第 1 条（`mulU`）的补丁。

**为什么 `tailShift` 补不了整个 `hIter`**：`tailShift` 只在**一次** `mulU` 出口把尾巴
右移一格；`hIter` 是 `K` 拍，每拍 `mulU → roundMove → addU → tmplReemit` 都各自要在
「terminator 右边有尾巴」的带子上开工。`Cfg` 层没有「尾部惰性 / 尾巴不被读」定理，
所以要么给四台机各补一条尾巴闭式，要么另造一台「带尾巴的整拍机」。
今天交付的是**最后一拍**（`mulU_tailStitch_*`）+ **无尾巴全链**（`polyEvalNoIter_run`）。

## 4. 对 E 侧主线意味着什么

`seamShiftThenEval_run`（E19）里的 `T = hw :: r` **非空**，所以它的 `hIter` **不能**靠
`hIter_nil` 消。要真消它，落到上面四条尾巴闭式中的**第 1 条起**；E20 已把
「`mulU` 出口 → accept」在机器层零前提封死（`mulU_tailStitch_run/halted`），
剩的是同款工作乘 3（`roundMove ×2`、`addU`、`tmplReemit`）。

## 5. 环境备忘

* `TailShift.olean` 当时**没生成**（E19 只提交了源码）→ 先用
  `lake env lean -o .lake/build/lib/lean/PvsNP/TailShift.olean PvsNP/TailShift.lean`
  单独补 olean（没跑 `lake build`），再验本文件。
* `P = replicate (a*n) hw ++ [hz]` 不是字面 cons，`tailFixThenAccept_run` 接不上 ⇒
  用 `generalize hP : … = P` 再 `cases P`（nil 支 `simp at hP` 关掉）。
* `(cfH q L r).state` 在 `r` 不是 cons 字面时**不约简** ⇒ 证 `halted` 同样要
  `generalize + cases`，不能直接 `Or.inl rfl`。
* `simp` 里别塞 `List.singleton_append`（unused 警告）；`replicate (m+1)` 用 `simp` 能劈。
