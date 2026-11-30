# L72 · 零预算前端：`frontTM` 在 `m = 0` 上的 `ChainFront` 实例

**交付**：`PvsNP/SliceFamilyFront0.lean`（新文件，**不改**任何已存在 `.lean`）。
gate：`lake env lean PvsNP/SliceFamilyFront0.lean` → **EXIT=0**（零 sorry / 零 admit；
公理只有 `propext` / `Classical.choice` / `Quot.sound`）。

## 结论

| 定理 | 内容 | 状态 |
|---|---|---|
| `sliceChainFront_zero_of` | `ChainFront B l (fun _ => 0) dom (frontTM H CT) (frontSteps …)`，`dom` 上带 `polyEval coeffs \|x\| = 0` | ✅ |
| `sliceChainFront_zero_hfront0` | `hfront0` 槽的**逐字形状**：`∀ q, ChainFront B l (fun _ => 0) (fun x => q.eval \|x\| = 0) (frontTM (Hof (coeffsOf q)) CT) …` | ✅ |
| `sliceChainFront_zero_accepts_iff` | 接受 ⟺ `RejB B []`（经 `SliceFamilyChain0.chainFront0_decides`） | ✅ |

## `1 ≤ m` 到底在哪一步用上（核心发现）

`EnumChainFull.chainFront_accept_iff` 里 `hm : 1 ≤ mOf x` **只出现两次**
（`:296`、`:300`），两处都是喂给 `EnumInit.stripClose_decides`——
剥段机要在候选区 `c :: cs` 上跑，至少得有一个候选，所以它要求 `1 ≤ m`。

`hm` **没有**出现在前端半边（`obtain ⟨L,a,R,hrunP,hpad,hsafeP⟩ := hexp x hx` 一块）
和 `TM.seq` 拼装里，也**不**出现在 `ChainFront` 的定义里
（`ChainFront = P.blank = none ∧ ∀ x, dom x → ∃ L a R, …`，纯带形 + 交接前不停机）。

⇒ 所以 `m = 0` 的 `ChainFront` 实例**不需要新机器、不需要新引理**：
证明与 `SliceFamilyFront.sliceChainFront` 逐字同构，唯一差别是出口带形
写 `entryTape B l 0` 而不是 `entryTape B l (polyEval coeffs |x|)`，
用 `dom` 上的 `polyEval coeffs |x| = 0` **改写**一下即可（一行 `rw`）。
判定那半边直接换 `chainFront0_decides`（内部是 `chain0_decides`，不需要 `1 ≤ m`）。

一句话：`1 ≤ m` 是**候选枚举**的门槛，不是**前端交接**的门槛。

## 实现要点

1. 前端构造复刻，一字不改：
   ```
   Station.comp hH (Station.pre (fun n => polyEval coeffs n) hCT)   -- H ▸ CT
   InitStation.comp unaryInitStation hinner                         -- unaryTM ▸ …
   ```
2. `hzero : ∀ x, dom x → polyEval coeffs x.length = 0` 只用于
   `rw [hzero x hx] at hpad`（把 `entryTape B l (polyEval …)` 变 `entryTape B l 0`）。
3. `hfront0` 槽实例化：`hzero` 由 `polyEval_coeffsOf : polyEval (coeffsOf q) n = q.eval n`
   供给（`dom x = (q.eval |x| = 0)` ⇒ `polyEval (coeffsOf q) |x| = 0`）。
   `CT` 半仍吃参数 `hCTs`，未重证。
4. `sliceChainFront_zero_accepts_iff` 只调 `chainFront0_decides`，**不需要**新机器层引理。

## 待主 agent 接的一步

`SliceFamilyChain0.sliceFamilyCorrect_all_pigeon_zero_chain0`（`:805`）的 `hfront0`
现在可以直接填：

```lean
fun q => SliceFamilyFront0.sliceChainFront_zero_hfront0 B l Hof CT hH hCTs q
```

（`p` 用 `frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps` 即可，`pq` 那一槽是自由参数。）
该文件本身未改动，按规矩留给主 agent（避免动已存在 `.lean`）。

## 观察（值得记）

`hfront0` 的 `dom` 是 `q.eval |x| = 0` 而不是 `True`——这是**必须**的：
`mOf ≡ 0` 时前端能交出的入口带是 `entryTape B l (polyEval coeffs |x|)`，
只有 `polyEval coeffs |x| = 0` 的输入才恰好等于 `entryTape B l 0`。
这解释了为什么零预算分支只在 `q.eval |x| = 0` 上被用到——不是巧合，是接口的
`dom` 精确刻画了「前端交出的带子确实是零候选入口」。
