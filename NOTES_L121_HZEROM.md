# L121 · `hzeroM`：零预算链接受 ⟺ `RejB B []`

文件：`PvsNP/SliceFamilyZeroM.lean`（新文件，**未改**任何已存在 `.lean`）
Gate：`lake env lean PvsNP/SliceFamilyZeroM.lean` → **EXIT=0**，零 sorry / 零 admit，
公理只有 `propext` / `Classical.choice` / `Quot.sound`（11 条 `#print axioms` 全干净）。

---

## 0. 一句话结论（先说不夸大）

**`hzeroM` 不是机器语义缺口。** 它的机器内容是**已有定理**：

* L67 `SliceFamilyChain0.chainFront0_decides`：`m = 0` 的 `stripTM`/`loopTM` 轨迹账，
  「零预算整链到接受态 ⟺ `RejB B []`」；
* L72 `SliceFamilyFront0.sliceChainFront_zero_accepts_iff`：把 `ChainFront` 接口
  （`mOf ≡ 0`）接到 `frontTM`，结论同上。

本文件把这条接到 `OAcceptsInSpace` 上，并**逐个方向说清**：

| 方向 | 状态 |
|---|---|
| **接受 ⇒ `RejB B []`**（任意 `S T`） | ✅ **无条件定理**（`accepts_imp_rejB` / `hzeroM_pin_mp`） |
| **`RejB B []` ⇒ 接受** | 需要一条**显式轨迹账 `htrace`**（`T0 ≤ T` + 全程 space ≤ `S`） |
| **两者合起来** | ✅ `hzeroM`（任意 `S T`）**⟺ `htrace`**（`hzeroM_iff_of_trace`） |

⇒ `sliceFamilyCorrectOn_v6` 的零分支**不再有机器槽**；剩下的是**纯数值预算搬运**
（`T0 ≤ configCount k 3 (|x|^d + d)` 与 m=0 的 space 账 ≤ `|x|^d + d`），
本文件**没有造**，也**不声称**已造。

---

## 1. `hzeroM` 的逐字形状（V6 `:289-305`）

```
hzeroM : ∀ W ∈ OracleP A, ∀ q x, coeffsOf q = [0,c1] → q.eval |x| = 0 →
  OAcceptsInSpace (sliceMachineForAll (Bof W) l (HofPin 0 c1) (ctTMOf l hl) dV6 q).M A x
    ((…).S |x|) ((…).T |x|)
  ↔ SliceFamilyLang.RejB (Bof W) []
```

判据右边**与 `x` 无关**。关键非平凡点：左边是否也对 `x` 一致？

## 2. 零预算只发生在空输入（新机检，§2）

`coeffsOf q = [0,c1]` ⇒ `q.eval n = c1 * n`（`eval_of_coeffs_pair`），而

* `coeff_one_ne_zero`：`coeffsOf q = [0,c1]` ⇒ **`c1 ≠ 0`**（`c1` 是首项系数，
  `natDegree q = 1`，`coeff_natDegree` + `leadingCoeff_ne_zero`）；
* ⇒ `coeffsOf_ne_zero_zero : coeffsOf q ≠ [0,0]` —— V6 的 `c1 = 0` 子情形**自动为假**；
* ⇒ `eq_nil_of_eval_zero`：`q.eval |x| = 0` ⇒ **`x = []`**。

所以 `hzeroM` 的全部内容就是一句话：**复合机在空输入上接受 ⟺ `RejB B []`**。
（这也解释了为什么 L119 的零分支只需要 `q.eval|x| = 0`、不需要别的形状条件。）

## 3. 机器半的三条定理（逐字）

| 名字 | 陈述 |
|---|---|
| `chain0_accepts_iff_rejB` | `(∃T, compTM.run T (init x) = accept) ↔ RejB B []`，前提只有 `hHq`（`Station (Hof (coeffsOf q))`）、`hCT`、`hblank/hne/hsA/hsR/hl`、`hclean : CleanHaltsPTB B 0 b 1`、`hx0` |
| `accepts_imp_rejB` | `OAcceptsInSpace (sliceMachineForAll …).M A x S T → RejB B []`，**任意 `S T`** |
| `OAccepts_of_trace` | `htrace → OAcceptsInSpace … S T`，`htrace := ∃T0 ≤ T, run T0 = accept ∧ ∀t ≤ T0, space ≤ S` |
| `hzeroM_iff_of_trace` | 上面两条 ⟹ `OAcceptsInSpace … S T ↔ RejB B []` |
| `hzeroM_pin_of_trace` | **V6 逐字形状**（`Hof := HofPin 0 c1`，`S/T` 取 `sliceMachineForAll` 的），`hH` 由 `station_pin 0 c1 q hcoeffs` 内部消掉 |
| `hzeroM_pin_mp` | V6 形状的 (⇒) 半边，**不需要 `htrace`、不需要任何数值账** |

技术上两处要点：

1. `hzeroM_pin_of_trace` 里 `x0 : polyEval (coeffsOf q) |x| = 0` 由 `h0` + `polyEval_coeffsOf` 推出 ——
   这就是 L72 说的「`m = 0` 只需 `polyEval coeffs |x| = 0`」。
2. `OAccepts_of_trace` 用 `TM.run_add` + `TM.run_of_halted (Or.inl hacc)` 把「`T0` 步接受」
   延到「`T` 步接受」（接受后冻结），space 同理：`t > T0` 时 `run t = run T0`。
   这是**唯一**用到数值的地方，且只用到 `T0 ≤ T`。

## 4. 诚实残余（说清楚，不藏）

`hzeroM` 的完全无条件版还缺**一条数值账**：

```
htrace :  ∃ T0 ≤ configCount k 3 (|x|^d + d),
            run T0 到接受态 ∧ ∀ t ≤ T0, space ≤ |x|^d + d
```

具体要证的两件事（都需要新的步数/空间引理，未做）：

* **步数**：`RejB B []` 的接受时刻 `T0 = frontSteps + (K + 4 + N)`，
  `K = 1 + (Σl + |l|)`，`N ≤ b`（`hclean`），要证 `≤ configCount k 3 (0^d + d) = configCount k 3 d`；
* **空间**：m=0 全程 space ≤ `d`（`dV6` 里 `normE [0,c1] tab` 是否已经覆盖 m=0 的
  `K` 格左文 + `b` 格 B 空间，需要一条 m=0 版的 `hspace`）。

`hspace_v6_pin` 只有 `1 ≤ q.eval |x|` 版，**不能**直接用到 m=0。
本文件把这块抽成 `htrace`，让「机器半已完 / 数值半未做」这条界线是**机检的**，不是口径问题。

## 5. 主 agent 接的一步

`sliceFamilyCorrectOn_v6` 的 `hzeroM` 参数（∀ W）可以这样用：

* 若接受「数值残余」：把 `hzeroM` 换成
  `∀ W hW q x hcoeffs h0, ∃ T0 ≤ (…).T |x|, (run T0 = accept ∧ ∀t≤T0, space ≤ (…).S |x|)`，
  再用 `hzeroM_pin_of_trace (hclean := hclean W hW 0)` 逐 `W` 填。
* 若只想先删掉 (⇒) 半边：`hzeroM_pin_mp` 已无条件给出
  「接受 ⇒ `RejB (Bof W) []`」，即 `hzeroM` 的一个方向可零残余插入。

## 6. gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/SliceFamilyZeroM.lean > /tmp/l121.log 2>&1; echo EXIT=$?
EXIT=0

warning: mathlib: repository has local changes:
  /Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/.lake/packages/mathlib
'PvsNP.SliceFamilyZeroM.polyEval_pair_zero' depends on axioms: [propext]
'PvsNP.SliceFamilyZeroM.eval_of_coeffs_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroM.coeff_one_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroM.coeffsOf_ne_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroM.eq_nil_of_eval_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroM.chain0_accepts_iff_rejB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroM.accepts_imp_rejB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroM.OAccepts_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroM.hzeroM_iff_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroM.hzeroM_pin_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyZeroM.hzeroM_pin_mp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
