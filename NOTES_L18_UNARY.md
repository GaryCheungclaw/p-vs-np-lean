# L18 · 缺口 D（一元打印机）— 出口规格与剩余缺口

文件：`PvsNP/UnaryPrinter.lean`（911 行，`lake env lean` EXIT=0，零 error，零 sorry/admit）。
判据：`#print axioms` 输出 —— `writeTM_run` / `writeTM_run_exact` / `writeTM_noHalt` /
`encInputTM_run` / `encInputTM_seq_run` / `encInputTM_seq_space` / `unaryPrinter_ready` /
`unaryPrinter_chain_accept_iff` 全部只依赖 `[propext, Classical.choice, Quot.sound]`。

## 0. 机器（一台，四相，步数闭式）

`writeTM W`（`W` 是要打印的字）：

```
x  ──St.erase k（右扫擦除，k→|x|）──▶ St.back k（左走 |x| 步回第 0 格）
   ──▶ St.fwd k（右走 |W|-1 步）──▶ St.writeR r（r = W.reverse，从右往左写）
   ──▶ .acc
```

- 擦除相把 `x` 全擦成空白，所以随后写的 `W` **不会被输入残留污染**（与
  `LayoutInputTM`（写代码字）/ `LenPrinter`（只打 `|x|`）的关键差别）。
- 倒写相 `St.writeR (b :: bs)` 一律「写 `some b` + 左移」，`St.writeR []` 右挪一格接受
  —— 读头正好落回第 0 格，**没有台阶回程相**。
- 步数闭式 `T = 2·|x| + 2·|W| + 3`（`writeTM_run`）。

## 1. 出口规格

| 定理 | 内容 |
|---|---|
| `writeTM_run_exact` | `run T (init x) = handoff St.acc W (|x|+1-|W|)`（`Q` 显式） |
| `writeTM_run` | 存在量词版：`∃ Q ≤ |x|+1, run T (init x) = ⟨acc, [none], hdOf W, W.tail.map some ++ 0^Q⟩` |
| `writeTM_run_nil` | `W = []`：`2|x|+2` 步直接接受（不写符号） |
| `writeTM_padded` | 出口与理想形 `exitTape W` 只差远端空白（`PaddedTape`） |
| `writeTM_space` | 全程空间 `≤ |W| + |x| + 2` |
| `writeTM_noHalt` | **交接前不停机**：`j < T ⇒ state ≠ acc ∧ state ≠ rej` |

`handoff q W n = ⟨q, [none], hdOf W, (W.map some).tail ++ 0^n⟩` 是交接点格局。

## 2. 条目 2：`encInputTM`（**无条件**）

```lean
abbrev encWord (m : ℕ) (tab : List Bool) : List Bool := encInput m tab (List.replicate m false)
abbrev encInputTM (m : ℕ) (tab : List Bool) : TM St (Option Bool) := writeTM (encWord m tab)
def    encSteps  (m : ℕ) (tab : List Bool) (n : ℕ) : ℕ := 2 * (encWord m tab).length + 2 * n + 3
```

- `encInputTM_run m tab x`：**对 `x` 无任何前提**（前提只有显式参数 `m`、`tab`），
  跑 `encSteps m tab |x|` 步后出口带形即 `encInput m tab (0^m)`（只差远端空白）。
- `encInputTM_padded`：出口对 `exitTape (encWord m tab)` 是 `PaddedTape`。
- `encInputTM_space`：全程 `≤ |encWord m tab| + |x| + 2`。
- `encInputTM_run_nil_input`：**空输入守卫** `x = []`（擦除相 1 步）。

## 3. 条目 4：显式复合机定理（步数、空间都相加）

`encInputTM_seq_run`（`N : TM Qb (Option Bool)`，`N.blank = none`）：

```
((encInputTM m tab).seq N).run (encSteps m tab |x| + 1 + s) (init x)
  = ofTap (Sum.inr (N.run s (handoff N.start (encWord m tab) (|x|+1-|encWord m tab|))).state)
          (tap  (N.run s (handoff N.start …)))
```

即 **打印机步数 `encSteps` + 交接 `1` 步 + `N` 自己 `s` 步**，三个数就是相加关系；
交接点格局是 `handoff N.start (encWord m tab) (…)`，正是整链入口字写在带上。

- `encInputTM_seq_space`：整趟空间 `≤ max (|encWord m tab| + |x| + 2) SB`
  （打印机那段用 `writeTM_space`，交给 `N` 之后用 `N` 自己的界 `SB`）——
  「空间相加」以 `max` 形式给出（单带模型下空间只由带子决定，两段的界取大者）。
- `N` 取 `EnumLoop.loopTM B` 时就是 L8 的 `certEnumTM B`（`CertEnum.lean:105` 是
  `abbrev certEnumTM B := EnumLoop.loopTM B`，**定义相等**，`rfl` 即可换名）。
  之所以在定理里写通用 `N` 而不是直接写 `certEnumTM`：`CertEnum.olean` 不在
  `.lake/build/lib/lean/PvsNP/`，本机禁 `lake build`，直接 `import PvsNP.CertEnum` 会
  报「object file does not exist」。用 `EnumLoop.loopTM`（同一台机、`EnumChainFull`
  的 import 链里已有）绕开这个纯工程问题。

## 4. `ChainFront` 实例（`unaryPrinter_ready`）与判定推论

```lean
theorem unaryPrinter_ready (B) (l) (m : ℕ) :
    ChainFront B l (fun _ => m) (fun _ => True)
      (encInputTM m (l.flatMap CodeBits.unary))
      (fun x => encSteps m (l.flatMap CodeBits.unary) x.length)
```

字段逐条：`blank = none`（`rfl`）；出口带形对 `entryTape B l m` 是 `PaddedTape`
（走 `tap_init_cons`：`blank = none` + `inp = some` 的机器其 `init (b :: bs)` 三元组
就是 `exitTape (b :: bs)`；`chainTM` 两条都是 `rfl`）；`j < p x` 不停机
（`writeTM_noHalt`）。**`dom` 取全集、`mOf x = m` 常量**——`m` 是外显参数，
真正实现里它等于 `q.eval |x|`（见下节）。

`unaryPrinter_chain_accept_iff`：把它喂进 D1 的 `chainFront_accept_iff`，
得到「复合机（打印机 ▸ 整链）从 `TM.init x` 能到接受态 ⟺ `∃ s, |s| = m ∧ B` 拒绝 `s`」，
前提只有 D1 标准前提（`B.blank = none`、`B.reject ≠ B.accept`、`B.start ≠ accept/reject`）
加 `l ≠ []`、`1 ≤ m`、`CleanHaltsPTB B m b 1`。

## 5. `q.eval`：只交付常数退化情形，缺口在哪

条目 1 要的是「输入 `x`，输出 `q.eval |x|` 的一元表示」。本文件交付的是**退化情形**：

- `eval_const`：`(Polynomial.C a).eval (x.length) = a`（`Polynomial.eval_C`）。
- `evalLenTM a := writeTM (List.replicate a true)`：打印 `1^a`；
  `evalLenTM_run`（`a ≥ 1`，`∃ Q ≤ |x|+1`）与 `evalLenTM_run_zero`（`a = 0`，`2|x|+2` 步）。

**一般 `q.eval |x|` 缺什么**（精确卡点）：

1. 一元输入上没有「多项式求值」的现成机器。项目里 `HornerUnary.lean`
   （`horner_chain`）只给了 Horner 迭代的**算术/链式写法**，`EvalPolyTM.lean` 里
   缺把一元块 `hw^n` 真正 **materialize** 成 `n` 份 `o^n z` 的**铺段件**；
   这层铺段件正是 `NOTES_G3B_PLAN` 与 `EnumChainFull.lean:19` 同时点名的那台机器的内核。
2. 有了铺段件之后还要 `DupTM2.dupTM2`（`hw^n ↦ hw^{2n}`）或 `ArithTM.mulTM`
   （`hw^a · hw^b`）来把 Horner 各步的「乘以 `|x|`」做出来；这两个件的
   **组合**（复制 → 乘 → 加系数）目前也没有单台机器的端到端步数账。
3. 因此本文件只把 `m` 作为**显式参数**交出去：入口机对 `x` 无条件（条目 2 达标），
   而「`m = q.eval |x|`」这一步留给上述铺段件。补上它之后，
   `unaryPrinter_ready` 不用改一行——`mOf` 从 `fun _ => m` 换成 `q.eval` 即可。

## 6. 工程记录（给下一位）

- 提交：`9ff79c9` → `8ee5c0f` → `6cffb3b` → `ceafcb0` → `41f55ac` → `51d2583`。
- ⚠️ 21:52 曾发现**同一文件被另一个写者追加了一份重复的第 8–11 节**（`writeTM_run`
  等 `already declared`），已去重（22:0x 的 `8ee5c0f` 起文件只有一份）。若还有并行
  L18 会话在写 `PvsNP/UnaryPrinter.lean`，以本文件为准，别再追加同名定理。
