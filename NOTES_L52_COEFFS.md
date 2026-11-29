# L52 · `coeffsOf`：`q` 的系数列表（前端机的最后一块）

**文件**：`PvsNP/SliceFamilyCoeffs.lean`（新文件，377 行，**不改任何已存在 `.lean`**）
**依赖**：`PvsNP.SliceFamilyHalt`（→ `SliceFamilyFront` / `SliceFamilyLang` / `SliceFamilyAssembly` / `CollapseFinal`）
**gate**：`lake env lean PvsNP/SliceFamilyCoeffs.lean` → **EXIT=0**
**公理**：七个 `#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`，**无 `sorryAx`**

---

## 0. 交付对照

| # | 要求 | 结果 |
|---|---|---|
| 1 | `coeffsOf : 码 → List ℕ` | **成**：`coeffsOf q := (List.range (q.natDegree+1)).map q.coeff`（`:67`）。**`q` 的类型是 `ℕ[X]`（Mathlib `Polynomial ℕ`），不是判定机编码** —— 见 §1 |
| 1b | `q.eval` 与它的关系 | **成**：`polyEval_coeffsOf : polyEval (coeffsOf q) n = q.eval n`（`:119`），**全 `q`、无前提** |
| 2 | `evalOfTM`（机器物化系数） | **不需要，也不存在**：见 §2 —— `sel : (W) → ℕ[X] → SliceMachine` 是**数据函数**，`coeffs` 在元层被算出并硬连线进 Horner 站 `Hof (coeffsOf q)`；没有「读 `q` 的码」这一步 |
| 3 | 接进 `sliceChainFront` ⇒ `∀ q, SliceMachine` | **成**：`sliceMachineForAll : ℕ[X] → SliceMachine`（`:161`）+ 语言半 `sliceMachineForAll_accepts_iff`（`:212`，全 `q`，`m = q.eval |x|` 机算） |
| 3b | 机器级 `OAcceptsInSpace` | **成**：`sliceMachineForAll_OAccepts_iff`（`:301`，纯桥）+ `mem_sliceOf_of_OAccepts`（`:347`，`SliceFamilyCorrect` 右⇒左一半，全 `q`） |
| 3c | 步数账 `d` 只依赖 `q` | **成**：`exists_d_frontSteps_coeffsOf`（`:250`） |
| 4 | `sliceFamilyCorrect_all` | **没填满** —— 剩两条**数值**义务 + oracle 版，见 §3（不假装） |

---

## 1. `q` 是什么类型？`coeffsOf` 从哪读？

`SliceFamilyCorrect`（`FinalBGS.lean:135`）里的 `q : ℕ[X]` 是 **Mathlib 的 `Polynomial ℕ`**
（`open Polynomial`），`q.eval n` 是 Mathlib 的多项式求值
（`q.eval n = ∑ i ∈ range (natDegree+1), q.coeff i * n^i`，`Polynomial.eval_eq_sum_range`）。

所以「`q` 的码」不是任何机器编码，**就是 `q` 自己**：系数由 `q.coeff : ℕ → ℕ` 直接读出。

```lean
noncomputable def coeffsOf (q : ℕ[X]) : List ℕ :=
  (List.range (q.natDegree + 1)).map q.coeff
```

`polyEval`（`EvalPolyTM.lean:54`）是 `foldr (fun c acc => acc*n + c) 0`，即
`coeffs = [c₀,c₁,…] ⇒ c₀ + c₁n + c₂n² + …`。两者口径一致（同序）。证明分三步：

* `foldr_affine_from`（`:92`）：`foldr f v cs = v * n^|cs| + foldr f 0 cs`；
* `polyEval_append_singleton`（`:101`）：`polyEval (cs ++ [c]) n = polyEval cs n + c * n^|cs|`；
* `polyEval_map_range`（`:109`）：`polyEval (map f (range k)) n = ∑ i∈range k, f i * n^i`
  （对 `k` 归纳，用 `List.range_succ` + `Finset.sum_range_succ`）；
* 收口：`polyEval_coeffsOf`（`:119`）= `polyEval_map_range` + `Polynomial.eval_eq_sum_range`。

两个具体实例（仓库里真出现过的两个多项式）：`polyEval_coeffsOf_X`（`= n`）、
`polyEval_coeffsOf_C`（`= c`）。

---

## 2. 为什么没有 `evalOfTM`

L50 NOTES §5.1 把缺口写成「`coeffsOf : 码 → List ℕ`」。读清 `q` 的类型后，
「码」= `q` 本身（§1），**没有一层机器可读的编码要解**。

`SliceFamilyCorrect A sel` 里的 `sel` 是**元层的函数** `(W : Language) → ℕ[X] → SliceMachine`：
调用方在写证明时把 `q` 具体化，`coeffs := coeffsOf q` 也在元层算好，
然后传给 `sliceChainFront`（它要 `H` 的规格 `Station H (1^n ↦ 1^{polyEval coeffs n})`，
即**按 `coeffs` 硬连线的 Horner 站**）。所以「机器物化 `m`」的真正载体是

```
Hof : List ℕ → TM QH (Option Bool)      -- 按系数列表硬连线的 Horner 站族
hH  : ∀ coeffs, Station (Hof coeffs) (fun n => oneEntry n) (fun n => oneEntry (polyEval coeffs n)) (…)
```

`m = polyEval (coeffsOf q) |x| = q.eval |x|`。**没有一台「输入 `q` 的码、输出系数」的机器**，
因为 `q` 不是机器输入 —— 它是 `sel` 的（元层）参数。要造这么一台机器就得先定义
「多项式的字符串编码」并证明 `decode ∘ encode = id`，但 `SliceFamilyCorrect` 从头到尾
**不提编码**：`sel W q` 是 Lean 函数，`q` 直接可用。任务书第 2 条的「或直接输出一元化的
系数列表」也落空 —— 没有东西要解码。这一点写清楚，比造一台没用的解码机更诚实。

---

## 3. 语言半（全 `q`）：这是本轮真正的交点

### 3.1 全 `q` 的拒绝候选桥

L48 `rejB_iff_sliceOf` 的前提是 `hq : ∀ n, q.eval n = m`（**`q` 必须是常数多项式**）。
把 `m` 直接取成 `q.eval x.length` 后，这条前提消失：

```lean
theorem mem_rejectedCandLang_eval_iff (hbr : ∀ m y, y.length = m → (RejB B y ↔ y ∈ W)) :
  x ∈ rejectedCandLang B (q.eval x.length) ↔ x ∈ sliceOf W q
```

`hbr` 只逐串说「`B` 干净拒绝 ⟺ 属于 `W`」，长度无关，所以全 `q` 通用（`:145`）。

### 3.2 机器族 + 语言半

```lean
noncomputable def sliceMachineForAll (B) (l) (Hof) (CT) (d) : ℕ[X] → SliceMachine :=
  fun q => sliceMachineFront B l (Hof (coeffsOf q)) CT d
```

```lean
theorem sliceMachineForAll_accepts_iff (… hH : ∀ coeffs, Station (Hof coeffs) …
    hbr : ∀ m y, y.length = m → (RejB B y ↔ y ∈ W)
    b : ℕ → ℕ  hclean : ∀ m, CleanHaltsPTB B m (b m) 1
    q x (hm : 1 ≤ q.eval x.length) ) :
  (∃ T, 前端(Hof (coeffsOf q), CT) ▸ 链 在 T 步到接受)  ↔  x ∈ sliceOf W q
```

对比 L50 `selChain_lang`：那里的 `m` 是参数、要求 `q` 常数（`not_lang_of_fixed_m` 证了常数
必不够）。这里**没有 `hq`**，`q` 任意（唯一条件是 `hm` 这个非退化 `1 ≤ q.eval |x|`，
它在 `chainFront_accept_iff` 里是必需的：切片长度不能是 0）。`hclean` 是**按长度**
的干净停机界 `b : ℕ → ℕ`（不是单个数），这对真正的验证器是自然的。

### 3.3 机器级（`OAcceptsInSpace` 形态）

`SliceFamilyCorrect` 的右端是 `OAcceptsInSpace`，不是裸的「∃ 步数接受」。所以补了两个：

* `sliceChainFrontGamma_run`（`:281`）：`Fin` 形 + `Fin 3` 字母表下整条轨迹 = 原整链轨迹
  先 `reindex (equivFin …)` 再 `mapSym gammaEquiv`（`mapSym_*` + `TM.reindex_*`）；
* `sliceMachineForAll_OAccepts_iff`（`:301`）：`OAcceptsInSpace M A x S T ⟺`
  「跑 `T` 步到接受 ∧ 全程 `space ≤ S`」（无水货前提，纯桥；与
  `SliceFamilyFin.sliceMachineFin_OAccepts_iff` 同构，只是机器换成前端+链）；
* `mem_sliceOf_of_OAccepts`（`:347`）：`OAcceptsInSpace … ⇒ x ∈ sliceOf W q`
  —— 这就是 `SliceFamilyCorrect` 的**右 ⇒ 左**一半，全 `q`，任意 `S`/`T`。

---

## 4. 步数账：`d` 只依赖 `q`

L50 `exists_d_frontSteps_bound` 要 `hpe : PolyStep (fun n => polyEval coeffs n)`。
现在 `coeffs := coeffsOf q`，这条**无条件**（`polyStep_polyEval_coeffsOf` ← `polyStep_eval q`）：

```lean
theorem exists_d_frontSteps_coeffsOf … (hfront : ∀ n, 2n+6+hsteps n+ctsteps(polyEval (coeffsOf q) n) ≤
    2^(polyEval (coeffsOf q) n)*(b+2m+7)+(b+m+2)) :
  ∃ d, ∀ x, frontSteps (coeffsOf q) hsteps ctsteps x ≤ configCount k mw (|x|^d + d)
```

⇒ `d` 由 `q` 的多项式增长给出，不再依赖 `coeffs` 数据。**只剩 `hfront` 这一条**
（枚举那一截的步数界，仍由 `CertEnum` 供给，本文件不当它免费）。

---

## 5. 离 `SliceFamilyCorrect` 还差什么（精确，且都**不是** `coeffsOf` 的事）

| # | 缺口 | 状态 |
|---|---|---|
| A | `coeffsOf` + `polyEval_coeffsOf`（`m = q.eval |x|` 的物化） | **已关**（本文件） |
| B | 语言半：`OAccepts ⇒ ∈ sliceOf`（右⇒左） | **已关**（`mem_sliceOf_of_OAccepts`） |
| C | 语言半反方向：`∈ sliceOf ⇒ T` 步内接受 | **缺一条数值账**：`hfront`（枚举步数界）+ `frontSteps_le_configCount_coeffsOf`（`:261`，已给，`d` 已可造） |
| D | 空间半：全程 `space ≤ n^d+d` | **缺实例化**：前端+链的 `space` 界（L36 §5 第 3 条：`chainTM_space_le` 的前端版 + `n^D+D` 加倍算术） |
| E | oracle 版（`W ∈ OracleP A`，内层是 `OTM`） | **缺机器**：`SliceFamilyOracle.chainOTM` 的**前端版**（G-O，L36 §5 第 2 条）。本文件的 `B` 是纯 `TM`，`sliceChainFront` 也是纯 `TM` |

即：`coeffsOf` 这一里已经打通，`SliceFamilyCorrect` 的完整实例化现在只卡在
**两条数值事实（C、D）+ 一台 oracle 前端机（E）**，而**不再是**「`m` 无法由 `q` 算出」。

---

## 6. 坑（给后续）

* `polyEval` 是 `PvsNP.EvalPolyTM.polyEval`，`polyStep_eval` / `PolyStep` 在 `PvsNP`
  根命名空间；`RejB`/`mem_rejectedCandLang` 在 `PvsNP.SliceFamilyLang`；`CleanHaltsPTB`
  在 `PvsNP.EnumLoop`（三个都要 `open` 进来，缺一个就是 `Unknown identifier`）。
* `sliceChainFront_accepts_iff` 的 `hsteps ctsteps` 是**隐式**参数：位置传参会把
  `hsteps …` 当成 `hH` 的类型错误 —— 必须 `(hsteps := …) (ctsteps := …)`。
* `coeffsOf q` 的长度化简不能靠 `simpa`（`simp` 不展开 `noncomputable def` 的
  `List.length` 组合）；`coeffsOf_length` 要显式 `rw`。
* `frontTM` 的 `Γ = Option Bool`，整链 `mapSym gammaEquiv` 只换符号**不动状态**，
  所以 `Cfg.mapSym … |>.state` 是 `rfl` 简化；`reindex` 才动状态（`e.injective` 要显式用）。
* `List.getElem?_range` 在本版 Mathlib **不存在**（`List.getElem_range` 才是）；想要
  「第 `i` 项 = `q.coeff i`」得用 `getElem` 显式证明（本文件没留这条，不需要）。
