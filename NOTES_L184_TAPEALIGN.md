# L184 · `MulVarTapeAlign.lean`（新文件，A 全交；B 交零件）

## A（已完成并 gate/commit）

`PvsNP/MulVarTapeAlign.lean` §1–§3：

| 定理 | 内容 |
|---|---|
| `pad_absorb_blank` | `1^a ++ [Z] ++ 1^{ab} ++ ␣^k = (1^a ++ [Z] ++ 1^{ab} ++ [␣]) ++ ␣^{k-1}`（`k ≥ 1`） |
| `mvCanonTape` | `MvSpec` 形状字段要求的规范接受带 `⟨[], Z, 1^a Z 1^{ab} ␣⟩`（`abbrev`，好让 `.left/.right` 决定性地展开） |
| `mv_accept_padded` | 出口带 `1^a Z 1^{ab} ␣^k`（`k ≥ 1`）在 `PaddedTape` 下 = 规范带（`p=0, q=k-1`） |
| `mvTM_run_accept` | `SliceFamilyMv.mv_run` 的 `some true/false` 写法（出口带同上形） |
| `mvTM_accept_padded` | **实机实例**：`mvTM` 的接受带形已对齐 `MvSpec` 规范带（零假设；`k = if a=0 then b+1 else 2`，恒 `≥ 1`） |
| `mv_spec_of_padded` | **适配器**：机器只交「`κ(a+1)(b+1)²+8` 步接受、出口带 `1^a Z 1^{ab} ␣^k`（`k ≥ 1`）」即可拼出整条 `MvSpec` |

公理检查：全在 `{propext, Classical.choice, Quot.sound}` 内（`mvTM_run_accept` 因 `simpa` 用到 `Classical.choice`，可接受）。

### 结论要点（写进账里）

`MvSpec` 的**形状/空间字段**与实机完全对齐：实机出口末尾空白数是 2 或 `b+1`，不固定，
但 `PaddedTape` 只差远端空白 → `k ≥ 1` 就够。**注意**：`MvSpec` 里的**步数上界**
`κ(a+1)(b+1)²` 与 `SliceFamilyMv` 的实机不符（该机是 `O(a·b² + a²·b²)` 量级，见
`SliceFamilyMv` 头注释 §步数），所以 `mv_spec_of_padded` 的步数前提要真用
`mvTM` 实例化是**假的**（`mvSteps` 不是 `O(ab²)`）。本文件只对齐形状字段，不去伪造步数前提；
若将来要断言 `MvSpec` 全条，需另换一台 `O(ab²)` 的实现（双带/多带或更好的单带算法），
或把 `MvSpec` 的步数界改成与实机相容的形式。**这是发现了的坑，别硬套。**

## B（零件已交，装配留给下一轮）

`PvsNP/MulVarTapeAlign.lean` §4（全部零 sorry、gate 通过）：

* `run_one` / `state_succ` / `pair_ne_nine`（`(c,t) ≠ (0,9)` 当 `t ≠ 9`）
* `stepR_state` / `stepL_state` / `stepRet_state` / `stepW1_state` / `stepW0_state`（`step` 级态）
* `walkR_state`（tag 0）、`walkL_state`（tag 2..4）、`walkL11_state`（tag 11）、
  `writeOnes_state`（tag `20+n-j`）、`writeZeros_state`（tag 20）——
  每条：`run j` 的**精确态** `(计数 - j, tag)`，`j ≤ n`。

### 剩下的装配（下一轮直接照这个写）

目标定理（起点/步数照抄 `UniversalSymRecode.symRecode_run`）：

```lean
theorem symRecode_noEarlyHalt (w) (e) (a) (l rest) (hfit) (hw : 4 ≤ w) (hav : symIdx a + 1 < w) :
    ∀ i < 12 * w + 4,
      ((symRecode w).run i ⟨(5*w,0), l, phi true, (dst-tail ++ sym-tail ++ dir-tail ++ Z) ++ a :: rest⟩).state ≠ (0,9)
```

分 7 段（偏移：`s0=0, s1=5w, s2=5w+1, s3=9w+1, s4=9w+2, s5=10w+2, s6=10w+3, s7=12w+3, s8=12w+4`）：

1. `i ≤ 5w` → `walkR_state`，tag 0；
2. `i = 5w+1` → `stepRead` 后态 `(4w, 2+v)`，tag 2+v（`v ≤ 2`）；
3. `5w+2 ≤ i ≤ 9w+1` → `walkL_state`（k=K3=`Z.rev++Pd.rev++[φ]++S₁.rev`，t=2+v）；
4. `i = 9w+2` → `stepFieldStart`，tag `21..23`；
5. 写相拆两段（`S₁.drop v = y :: F2`，`F2.length = w-v-2`）：
   `i ≤ 9w+2+(v+1)` → `writeOnes_state`（tag `20+(v+1)-j ≥ 20`）；
   之后 `≤ 10w+2` → `writeZeros_state`（tag 20，起点态由 `writeOnes_run` 给出全 cfg）；
6. `i = 10w+3` → `stepWriteDone`，tag 11；
7. `10w+4 ≤ i ≤ 12w+3` → `walkL11_state`（k=`(enc6 (padU w v)).rev ++ D.rev`），tag 11。

各段都用 `run_add` 把 `run i S` 拆成 `run (i - s) (run s S)`（`s` 段首偏移），
再套对应计数引理，最后 `pair_ne_nine`（`omega` 证 tag ≠ 9）。
边界 cfg 的推导照抄 `symRecode_run` 证明里的 `hleft3 / hright5`（`simp only` 洗 `reverse_append`）。
注意 `rw [show w = ...]` 会误伤 `padU w v` 里的 `w` → 用 `nth_rewrite 1` 或把段首 cfg 写成
「`k.length + 1`」形式（本文件的计数引理就是这种形式，正是为此）。

## 工程备注（重要）

* `lake env lean <file>` 在本仓库**不产 olean**；gate 依赖 `.lake/build/lib/lean/PvsNP/*.olean`。
* 本次发现 `SliceFamilyHof.olean` **缺失**、`SliceFamilyMv.olean` **陈旧**（源 11:46，olean 11:36，
  缺 `mvSteps`/`mv_run`）。已用
  `lake env lean -o .lake/build/lib/lean/PvsNP/<M>.olean PvsNP/<M>.lean`
  从**未改动的源**重刷这两个 olean（只动构建产物，不动 `.lean`）。
* 因此 `import PvsNP.SliceFamilyHof` 现在可用了；别的文件若也 import 它，之前同样是坏的。
