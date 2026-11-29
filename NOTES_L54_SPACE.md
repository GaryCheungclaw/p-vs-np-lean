# L54 · 切片机的空间半实例化 + oracle 前端（D / C / E）

**文件**：`PvsNP/SliceFamilySpace.lean`（新文件，597 行，**不改任何已存在 `.lean`**）
**依赖**：`PvsNP.SliceFamilyCoeffs`（→ `SliceFamilyHalt` → `SliceFamilyFront` / `SliceFamilyAssembly`）
**gate**：`lake env lean PvsNP/SliceFamilySpace.lean` → **EXIT=0**
**公理**：`#print axioms` 八条全部 ⊆ `{propext, Classical.choice, Quot.sound}`，**无 `sorryAx`**

---

## 0. 交付对照（对着任务书三条）

| 任务 | 结果 | 位置 |
|---|---|---|
| **D** 空间半：`sliceMachineForAll_space`（前端 + 链的 `space` 界，`S ≤ |x|^d + d` 形状） | **成（结构 + 算术全证）**，缺**前端两站自身的空间实例**（仓库里没有 `unaryTM`/`Horner`/`CT` 的 `space` 定理），所以两站改以**终点空间**前提出现 | `sliceMachineForAll_space`（`:328`）、`sliceMachineForAll_space_all`（`:368`） |
| **C** `d` 的反向数值账 | **一半成**：`d` 可任意放大（`configCount_mono` + `pow_budget_mono` + `exists_d_frontSteps_mono`）；真正缺的鸽笼计数**已逐字命名**（`PigeonholeAccept`） | `:531`–`:584` |
| **E** oracle 前端机（`B : OTM`） | **未做**：需要 `chainOTM` 的整台前端版（`frontOTM`），本文件不假装做了；精确缺口见 §5 | — |
| `sliceFamilyCorrect_all` | **填了能填的两块**（右⇒左全填；左⇒右的装配）、**退化格与两条数值义务逐字当前提** | `:442` |

---

## 1. D：到底证了什么

### 1.1 分层（每层一个文件级引理，都可单独引用）

| # | 名字 | 内容 |
|---|---|---|
| 1 | `seq_run_inr_cfg`（`:85`） | **`seq` 右半段的配置账**：复合机第 `j` 步 = `N` 在某个**冻结指标** `k ≤ j` 的格局，且 `N` 从 `k` 到 `j` 不动。关键点：`N` 提前停机时复合机**冻结在 `N` 的停机带上**（复合机的 accept/reject 就是 `Sum.inr N.accept/reject`，`seq_comp_halted_iff`）。 |
| 2 | `seq_run_inr_space_le`（`:123`） | **无条件**（不要「`N` 不停机」）：`space((M ▸ N) 第 j 步) ≤ space(N 第 j 步)`。靠 `space` 沿 run 单调（`run_space_le_run`）+ 冻结指标。 |
| 3 | `seq_space_le_of_end`（`:144`） | **`seq` 的空间拼接**：`M` 在 `P` 步接受、空间 ≤ `B`；`N` 从**交接带**跑 `S` 步空间 ≤ `B` ⇒ 复合机 `P+1+S` 步内**全程** `≤ B`。左半靠 `seq_space_run_inl` 同步、右半靠 (2)。 |
| 4 | `frontChain_space_le`（`:180`） | 套到 `ChainFront` 接口：前端 `p x` 步接受、末端装进 `B`，链 `s` 步装进 `B` ⇒ 整链全程 `≤ B`。**前端的不停机/接受事实从 `ChainFront` 白拿**（`hsafeP`、`hrunP`），不需要新前提。 |
| 5 | `space_all_steps_of_halted`（`:280`） | **越过停机点**：`P` 步内 `≤ B` 且第 `P` 步已停机 ⇒ **任意** `T` 步内 `≤ B`（停机后带子不动）。这是 `SliceFamilySpace` 要的 `∀ t ≤ T` 形状（`T = configCount` 远大于实际步数）。 |
| 6 | `three_mul_pow_le` / `three_mul_pow_le_of_le`（`:211`/`:304`） | 算术：`3·n^e ≤ n^(e+2)+(e+2)`，更一般地 `e+2 ≤ D ⇒ 3·n^e ≤ n^D + D`（含 `n = 0`、`n = 1` 的退化情形）。 |
| 7 | **`sliceMachineForAll_space`**（`:328`） | **成形版**：`q` 的整链在 `frontSteps + 1 + s` 步内，**只要两端各装进 `|x|^e`**，就全程 `≤ |x|^D + D`（`e+2 ≤ D`）。 |
| 8 | **`sliceMachineForAll_space_all`**（`:368`） | 再加「`frontSteps+1+s` 步时已停机」⇒ 对**任意** `T`（尤其 `configCount k 3 S`）全程 `≤ |x|^D + D`。 |

### 1.2 为什么「只有两条终点前提」就够

空间沿 run 单调（`SpaceBoundTM.run_space_le_run`，本文件 `space_mono` 重述），
所以「每一步 ≤ B」⟺「这一步之前的最大者 ≤ B」⟺「终点 ≤ B」。
`seq` 两段各自终点装得下、交接不动带子（`TM.seq_step_accept`、`seq_space_run_inr`），
于是全程 = 两段终点账的 `max`。

### 1.3 **没**做的部分（不假装）

* `unaryTM`、Horner 站 `Hof`、计数器 `CT` **自身**的 `space` 定理，仓库里**没有**。
  所以 `hPsp`（前端末端 `space ≤ |x|^e`）、`hCsp`（链末端 `space ≤ |x|^e`）在
  `sliceMachineForAll_space` 里是**前提**。要消掉它们需要：
  - `unaryTM` 的终点空间：`unaryTM_run_cons` 已给终点带 = `1^{|x|} ++ [none]`，
    `Cfg.space` 直接算出 **`|x| + 2`**（很小，一条 `simp` 的活，本轮没做）；
  - `Hof`/`CT`：`Station` 接口**不带空间字段**，得给 `Station` 加一条
    「出口带子 `space ≤ B`」或另立 `SpaceStation`；
  - 链那一端：`EnumChain.chainTM_space_le_accept` 已给**理想**入口的界
    `2·(|encInput|+1)^1`，从**交接带**（`PaddedTape`，`ChainFront` 白拿）搬过去要
    `padded_space_run` + 空白格数 `= space(交接带) - space(理想入口) ≤ |x|^e`，
    即 **≤ 2·|x|^e**（算术已被 `three_mul_pow_le` 吃掉）。

  这三条都是机械的，但每条都是真机器事实，本轮没证就不写。

---

## 2. C：`d` 的反向账

### 2.1 证了的

* `configCount_mono`：`S ≤ S' ⇒ configCount k m S ≤ configCount k m S'`；
* `pow_budget_mono`：`d ≤ D ⇒ n^d + d ≤ n^D + D`（含 `n = 0` 时 `0^0 = 1` 的坑）；
* `exists_d_frontSteps_mono`：**L52 的 `∃d` 见证可任意放大**。

  ```lean
  (h : ∀ x, frontSteps (coeffsOf q) hsteps ctsteps x ≤ configCount k mw (|x|^d + d))
    → (d ≤ D) → ∀ x, frontSteps … x ≤ configCount k mw (|x|^D + D)
  ```

  这正好是「`d` 的显式下界够大」这句话的**右半边**：L52 的 `d` 由 `polyStep_eval q`
  给出，任何更大的 `D` 都仍压得住 `frontSteps`。

### 2.2 缺的那一条（**逐字**，已命名进 Lean）

```lean
def PigeonholeAccept (k m : ℕ) : Prop :=
  ∀ (M : TM (Fin k) (Fin m)) (x) (S),
    (∃ t, (M.run t (M.init x)).state = M.accept) →
    (∀ t, (M.run t (M.init x)).space ≤ S) →
    ∃ t ≤ configCount k m S, (M.run t (M.init x)).state = M.accept
```

这就是「空间 `S` 的机器若接受，`configCount k m S` 步内就接受」——
鸽笼计数（`configCount k m S = k·(S+1)·(m+1)^S + 1` 正是「空间 ≤ `S` 的格局数 + 1」）。
仓库里**没有**它：`SpaceAccount.lean:79` 的 `TM.acceptsInSpace_of_run` 直接把它当
**前提** `ht : t ≤ configCount …` 吃。所以 `SliceFamilyLang`（「`T` 步内停在接受态」）
的左⇒右方向要实例化，**必须**先补这条（或等价地把接受见证的步数直接算出来）。

> ⚠️ 注意：`hfront`（枚举那一截的步数界）也还没有实例（L52 §4 已说明由 `CertEnum` 供给），
> 但那是**独立**的一条，不在本文件范围内。

---

## 3. `sliceFamilyCorrect_all`：填了哪些、缺哪些

**已填**（真证明，无前提冒充）：

1. **右 ⇒ 左**（`OAccepts ⇒ x ∈ sliceOf`）：直接用 L52 的
   `mem_sliceOf_of_OAccepts`（全 `q`、任意 `S`/`T`，不需要空间半）；
2. **左 ⇒ 右的装配**：`∈ sliceOf` ⇒（L52 语言半）跑某 `T0` 到接受 ⇒
   （前提 `hT0`：`T0 ≤ T = configCount …`）⇒ 用 `run_stable` 推到 `T` ⇒
   （前提 `hspace`：全程 `space ≤ S`）⇒ `OAcceptsInSpace`（L52 的桥 `…_OAccepts_iff` 的 `mpr`）。

**缺**（三条，全部逐字写成前提，**没写成已填**）：

| # | 前提 | 是什么 | 缺什么定理 |
|---|---|---|---|
| 1 | `hT0` | **C**：接受见证 `T0 ≤ configCount k 3 S` | `PigeonholeAccept`（§2.2）+ 前端步数界实例 |
| 2 | `hspace` | **D**：`∀ t ≤ T`，`space ≤ |x|^d + d` | §1.3 的三条机器事实（`unaryTM`/`Hof`/`CT` 的终点空间 + 链的 padded 搬运） |
| 3 | `hzero` | 退化格 `q.eval |x| = 0`：`x ∉ sliceOf` ∧ 机不接受 | 一片 `chainFront_accept_iff` 的退化版（那里 `hm : 1 ≤ mOf x` 是硬前提，`m = 0` 时切片为空、链不该接受，但仓库**没有**这条） |

**额外收获**（写进定理注释）：`W ∈ OracleP A` **完全没用上**——
`sliceMachineForAll` 造的是纯 `TM`（`otmOfTM` 之后问 oracle 的步数恒为 0），
所以 `sliceFamilyCorrect_all` 是**逐 `W`** 的陈述，比 `SliceFamilyCorrect`（只对
`W ∈ OracleP A`）**更强**。

---

## 4. 与 L52 §5 缺口表的对照（更新）

| # | 缺口 | L52 状态 | L54 状态 |
|---|---|---|---|
| A | `coeffsOf` + `polyEval_coeffsOf` | 已关 | 已关 |
| B | 右⇒左 | 已关 | 已关（并接进 `sliceFamilyCorrect_all`） |
| C | 左⇒右步数账 | 缺 `hfront` + 缺「`d` 够大」 | **`d` 放大单调已关**；剩 `PigeonholeAccept`（已命名）+ `hfront` 实例 |
| D | 空间半 | 缺实例化 | **结构 + 算术全关**（`seq` 拼接 + 倍加）；剩三站自身的空间事实 |
| E | oracle 前端 | 缺机器 | **仍未做**（§5） |

---

## 5. E：oracle 前端机（没做，精确说缺什么）

`SliceFamilyCorrect` 的 oracle 版要求内层是 `OTM`：`B` 换成 `B : OTM Qb (Option Bool)`，
枚举链换成 `SliceFamilyOracle.chainOTM`（L37）+ `bufBudgetFinal`（L47）。要的是一台

```
frontOTM = unaryTM ▸ (Hof ▸ CT) ▸ chainOTM B        （全 OTM，状态数 K 相应变）
```

本轮**没造**它。原因（诚实）：`OTM.seq` 的语义（`ask` 步、`ospc`）与 `TM.seq`
不同（`ospc_orun_le_add` 已在 `SliceFamilyPrefixSpace` 里能 reuse），
但「前端三站是纯 `TM` ⇒ 提升成 `OTM`（无 ask）」这一步仓库里有
`SliceFamilyFin.otmOfTM`（整机提升），**逐段提升**（`unaryTM`、`Hof`、`CT` 各自
`otmOfTM` 再 `OTM.seq`）需要确认 `OTM.seq ∘ otmOfTM = otmOfTM ∘ TM.seq` 的交换律
—— 本轮没时间核，不敢瞎写。

**下一步的最短路径**（给接手的人）：
1. 证 `otmOfTM_seq : otmOfTM (M.seq N) = (otmOfTM M).seq (otmOfTM N)`（逐字对 `δ`/`ask` 拆，
   `otmOfTM` 的 `ask` 恒 `none`，应该只是 `rfl` 级 + 两个 `cases`）；
2. 把本文件 §1 的 `seq_space_le_of_end` 换成 `OTM` 版（`ospc` 单调 + `oask_space` 不动带子）；
3. `chainOTM` 的接受侧空间界：`SliceFamilyPrefixSpace.SprePrefix` 只给前缀段，
   枚举段要 `chainOTM` 版的 `chainTM_space_le_accept`（L36 §5 第 3 条，**仍未做**）。

---

## 6. 坑（给后续）

* `TM.seq` 的 accept/reject 是 `Sum.inr N.accept/reject`，所以**左半段的 `accept` 不是复合机的 `accept`**；
  `seq_step_accept` 只换状态不换带子（`Dir.stay`），这是 §1 全部空间账的根。
* `TM.run` 的定义是 `run (n+1) c = run n (step c)`（从前往后剥），
  要 `run_succ`（`step ∘ run n`）才好用；`TM.run_add` 是 `run (m+n) c = run n (run m c)`。
* `N` 提前停机时 `seq_run_inr` 不能直接用（它要「`N` 之前不停机」）；本文件用**冻结指标**
  `k = Nat.find` 的替代（归纳时携带 `k`）绕开，得到**无条件**的 `seq_run_inr_space_le`。
* `Cfg.space = left.length + 1 + right.length`；`rw` 掉 `space` 之后 `← hfrz`
  才能把 `N.run j` 换成 `N.run k`（直接 `rw` 找不到，因 `space` 未展开）。
* `Nat.zero_pow` 要 `0 < n` 的证明；`n = 0` 且指数 `0` 时 `0^0 = 1`，`omega` 不认，
  必须先 `rcases` 出来。
* `mem_sliceOf_of_OAccepts` 的 `hsteps`/`ctsteps` 是**隐式**，必须 `(hsteps := …) (ctsteps := …)`。
