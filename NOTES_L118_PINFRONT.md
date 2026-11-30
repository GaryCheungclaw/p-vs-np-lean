# L118 · 钉死前端：`hspace` 的 `hPsp` 槽在 `unaryTM ▸ (HTM c0 c1 ▸ CT)` 下被填掉

- 文件：`PvsNP/SliceFamilyPinFront.lean`（新，未改任何已存在 `.lean`）
- gate：`lake env lean PvsNP/SliceFamilyPinFront.lean` → **EXIT=0**
- 公理审计：三条定理均 `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`）
- 零 sorry / 零 admit

## 1. L66 那条 `hPsp` 的前提（逐字）

`PvsNP/SliceFamilyPsp.lean:359` `theorem hPsp`：

```
hPsp (c0 c1 csp ksp : ℕ) (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
     (hCTblank : CT.blank = none)
     (hCTsp : ∀ m j, j ≤ ctsteps m →
        (CT.run j (ofTap CT.start (oneEntry m))).space ≤ csp * m + ksp)
     (x : List Bool) :
  ((frontTM (HTM c0 c1) CT).run (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
     ((frontTM (HTM c0 c1) CT).init x)).space
    ≤ x.length ^ PspE c0 c1 csp ksp + PspE c0 c1 csp ksp
```

只有 **三条**前提：

| 前提 | 内容 | 与 `q` 有关？ |
|---|---|---|
| `hCTblank` | `CT.blank = none` | ❌ 无 |
| `hCTsp` | `∀ m j ≤ ctsteps m, space(CT.run j (ofTap CT.start (oneEntry m))) ≤ csp*m + ksp` | ❌ 无 |
| `x` | 输入串 | ❌ 无 |

**结论里也不出现 `q`**：机器是 `HTM c0 c1`（`c0 c1` 是显式数字），步数是
`frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x`。

## 2. 「能不能由 `q` 的系数是 `[c0,c1]` 直接给」→ **能，只差形状对齐**

`SliceFamilyCspHalt.hspace_normE_filled` 的 `hPsp` 槽是**泛 `q`** 形式：

```
((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x) ...).space
  ≤ x.length ^ e + e
```

`q` 只通过两处进来：`Hof (coeffsOf q)` 和 `frontSteps (coeffsOf q) …`。所以

1. **钉 `Hof := fun _ => HTM c0 c1`**（`HofPin c0 c1`）⇒ `Hof (coeffsOf q) = HTM c0 c1`（`rfl`）；
2. **钉 `hsteps := fun n => hHSteps c0 c1 n`**；
3. 用 **`hcoeffs : coeffsOf q = [c0, c1]`** 把 `frontSteps (coeffsOf q) …` 改写成 `frontSteps [c0, c1] …`。

之后 L66 `hPsp` 的结论与槽**逐字相同**，`exact` 即可（只需 `simpa [HofPin]` 抹掉 eta 差异）。

### 形状引理的充分条件（本文件给出）

`coeffsOf q = (List.range (q.natDegree+1)).map q.coeff`，所以一次多项式就够：

```lean
theorem coeffsOf_eq_pair_of (q : ℕ[X]) {c0 c1 : ℕ}
    (hdeg : q.natDegree = 1) (h0 : q.coeff 0 = c0) (h1 : q.coeff 1 = c1) :
    coeffsOf q = [c0, c1]
```

（不需要额外的 `coeffsOf` 引理族 —— 只有 `natDegree` 与两个系数。）

## 3. `hspace` 零槽成没成：**成了**

`hspace_normE_closed`（本文件）与 `hspace_normE_filled` 同一结论，但：

| `hspace_normE_filled` 的槽 | L118 状态 |
|---|---|
| `Hof`（任意函数） | **钉死** `HofPin c0 c1` |
| `hH : Station (Hof (coeffsOf q)) …` | **消掉**（`station_pin`，由 `HStation` 搬 + `hcoeffs`） |
| `hPsp`（L116 证明其不可从 `Station` 推出） | **消掉**（L66 `hPsp` + `hcoeffs`） |
| `he : 1 ≤ e` | **消掉**（`e := PspE c0 c1 csp ksp`，`he` 由 `PspC c1 csp ≥ 4` 得） |

结论右端：`≤ |x|^(normE (coeffsOf q) tab + e + 1) + (…)`，`e = PspE c0 c1 csp ksp`。

`hspace_normE_closed` 剩下**唯一**的前提（全是数据条件，无机器语义槽）：

| 前提 | 内容 |
|---|---|
| `hcoeffs` | `coeffsOf q = [c0, c1]`（或用 §2 的 `hdeg/h0/h1`） |
| `hCT` | `Station CT oneEntry (entryTape B l) ctsteps` |
| `hCTblank` | `CT.blank = none` |
| `hCTsp` | `CT` 的空间预算 `≤ csp*m + ksp` |
| `a as htab hl` | `l.flatMap CodeBits.unary = a :: as`、`l ≠ []` |
| `hblank hne` | `B.blank = none`、`B.reject ≠ B.accept` |
| `hb C E0` | 数值 `b + 2·q.eval|x| + 7 ≤ C·(q.eval|x|)^E0` |
| `W` | `Witness B b (q.eval |x|)` |
| `hm hn` | `1 ≤ q.eval |x|`、`1 ≤ |x|` |

## 4. 剩况（诚实记录，未做）

1. **`Hof` 从「任意函数」变成「常量函数」**：`HofPin c0 c1` 对每个 `(c0,c1)` 是一条固定机器，
   与 `SliceFamilyPerQ.fullTM` 的 `Hof : List ℕ → TM QH` 相容（`QH` 仍是单一类型），
   但**上游若显式要求 `Hof` 依赖系数形状**（如 `fun cs => HTM (cs.getD 0 0) (cs.getD 1 0)`），
   则需要一条 `Hof (coeffsOf q) = HofPin c0 c1 (coeffsOf q)` 的改写 —— 本文件未做，
   因为上游目前全部把 `Hof` 当不透明参数（`SliceFamilyPerQ.lean:56` 起）。
2. **`coeffsOf q = [c0,c1]` 本身**仍是一条前提（`q` 一一对应 `(c0,c1)`）；
   若要把「系数表长 = 2」这层剥掉（即支持 `q` 的 `natDegree > 1`），需要把 `H` 换成
   能算任意系数表的版本 —— 那是 L66 之外的机器，不在本次范围。
3. 结论的指数是 `normE + e + 1`（沿用 L94/L90 的「留一档」设计），**不是**裸 `normE`；
   与 `SliceFamilyCspHalt` 的既有说明一致，非本文件引入。
