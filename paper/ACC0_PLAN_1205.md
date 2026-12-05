# ACC⁰∘THR 的 PARITY 下界：三步可机检计划（2026-12-05）

设计线文档。不写 Lean、不改 `.lean`。基线 commit `0a79e6d`。事实来源：仓库 `grep` + 本文列出的 file:line，未重跑 build。

## 0 先划线：目标有三种读法，强度差三级

「ACC⁰∘THR 的 PARITY 下界」不是一个命题，是三个：

| 读法 | 命题 | 本仓库状态 |
|---|---|---|
| **R1 有界扇入** | 深度 `d`、门为二元 AND/OR/NOT（+二元 MOD₂）、且无真 MOD 门 ⇒ 算 PARITY 需 `n ≤ 2^d` | 零件全在，**装配没做**（S1/S2） |
| **R2 真 AC⁰（无界扇入）** | PARITY 需规模 `n^Ω(1)`/深度 `ω(1)` | 只到**深度 ≤ 3**（机检）；深度 ≥ 4 需开关引理，零底座 |
| **R3 ACC⁰∘THR** | `PARITY ∉ ACC⁰∘THR` | **陈述都写不出**；THR 走的是**另一套语法** `ThrCircuit`（`WilliamsTHR.lean:110`），与 `ACC0Syntax.Circuit` 只有单向嵌入 `toThr`，且唯一结论是条件式 `fast_thr_sat_implies_separation`（`:370`）；PARITY 相关的定理为零 |

关键结构事实（本文最重要的一句）：**有界扇入下，次数界和叶子数是同一个数**。扇入 ≤ w、深度 `d` 的电路最多读 `w^d` 个输入，`degree_le_of_depth` 给的 `2^d` 就是 `w=2` 的特例。所以 R1 里任何「PARITY 次数 = n，故 `n ≤ 2^d`」的论证，数学内容等于「读不到所有输入」。这不假，但它**不是**下界技术：真 ACC⁰ 的硬核是**一个门读 n 个输入**，那里次数界变成 `n^d`，PARITY 的 n 次需求正好落进界内，次数法**必然失效**（`paper/MOD3_ROUTE_VERDICT.md` §5 同一句话的另一面）。这条事实决定了下面三个步骤的价值上限。

## 1 三个具体下一步

### S1 装配 PARITY 的电路层次数下界（R1，扇入 2，无真 MOD 门）

```lean
-- 新文件 PvsNP/ACC0ParityDepth.lean，import ACC0ModThreeCircuit + ModTwoDegreeLowerBound
namespace PvsNP.ACC0Parity
variable {F : Type*} [Field F]

def parityBool (n : Nat) (x : Fin n → Bool) : Bool :=
  decide (Odd ((Finset.univ.filter (fun i => x i = true)).card))

theorem acc0_no_parity_of_depth (h2 : (2 : F) ≠ 0) (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial)
    (hcomp : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityBool n x) :
    n ≤ 2 ^ C.depth

theorem no_acc0_parity (h2 : (2 : F) ≠ 0) (n d : Nat) (hnd : 2 ^ d < n) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ d ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityBool n x
```

依赖（全部已机检）：`ModTwoDegree.modTwo_degree_lower_bound`（`ModTwoDegreeLowerBound.lean:398`，给 `n ≤ totalDegree`，前提 `(2:F) ≠ 0`）、`ACC0Algebraize.degree_le_of_depth`（`:550`，给 `totalDegree ≤ 2^depth`）、`ACC0ModThreeConditional.eval_polyEval_on_cube`（`:137`，多项式求值 = 电路求值）、`ACC0ModExact.bit_decide`（`:215`）。装配形状完全照抄已机检的 MOD₃ 版 `ACC0ModThreeCircuit.acc0_no_modthree_of_mod_ne_three`（`:108`），把 `modThreeFn` 换成 `parityBool`。**行数档：150–250 行**，一天。

**怎么死**（按发生概率排）：
1. **`bit` 桥对不上**（最可能）。`modTwo_degree_lower_bound` 的右边是 `parityFn n x : F`（`ModTwoDegreeLowerBound.lean:55`），左边要求 `eval (bit ∘ x) p`；我们要的是 `bit (parityBool …) = parityFn …`。若 `parityBool` 用 `xor` 折叠或 `Nat.testBit` 写，这步要 30–80 行换算。**规避**：`parityBool` 直接按 `parityFn` 的 `filter`+`Odd` 形式写，让 `bit_decide` 一步过。
2. **`2 ≠ 0` 是硬前提**。`F = ZMod 2` 时定理不可陈述（那正是「次数」不存在的域）。退化结果：结论只在 ℚ 或 ZMod p（p 奇）上成立。**这不是缺陷**——电路是布尔的，域只是证明工具，所以「对某个域成立」已经足够推出「不存在这样的电路」；但**不能**写成「PARITY ∉ AC⁰」。
3. **`n = 0/1` 边界**（`Boundary.lean` 那类老坑）。`n = 0` 时 `2^d < 0` 空真；`n = 1` 时深度 0 就够（恒等门），`n ≤ 2^0` 取等。推论版必须写 `1 ≤ n`，否则「已证」里混进空真。
4. **想顺手把 `hmod` 换成 `ModExact`（含 NOR，k=0）**：不行。`polyEval` 走的是 E15 的 `polyOfGate`，它的语义引理要求 `ModTrivial`（`k = 1`，见 `ACC0Algebraize.lean:262-270`），k=0 落进占位符。换谓词等于重做整条 `polyVals` 归纳 = S2 的工作量。

### S2 扩门集：允许**二元** XOR 门（k = 2）

```lean
-- 新文件 PvsNP/ACC0ModBinary.lean（不要改 ModTrivial / degree_le_of_depth）
def Gate.ModBinary : Gate → Prop
  | .mod 2 args => args.length = 2      -- 只收二元 XOR；变长 mod 2 的次数 = arity
  | .mod k _    => k = 1
  | _           => True

noncomputable def polyEvalB (n : Nat) (C : Circuit) : MvPolynomial (Fin n) F

theorem degree_le_of_depth_binMod (h2 : (2 : F) ≠ 0) (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : ∀ nd ∈ C.nodes, nd.gate.ModBinary) :
    (polyEvalB F n C).totalDegree ≤ 2 ^ C.depth

theorem acc0_no_parity_of_depth_xor (h2 : (2 : F) ≠ 0) (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : ∀ nd ∈ C.nodes, nd.gate.ModBinary)
    (hcomp : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityBool n x) :
    n ≤ 2 ^ C.depth
```

数学依据：`XOR(x,y)` 在 `{0,1}²` 上的唯一多线性表示是 `x + y - 2xy`（任意 char ≠ 2 的域），次数 2，与 AND/OR 同阶，所以 `2^depth` 照旧。**行数档：350–600 行**（门级 80–120；`polyVals` 归纳重做 150–250；装配 + 反例 100–200）。

**怎么死**：
1. **把 `ModTrivial` 直接放宽成 `k = 1 ∨ k = 2`（最危险，会静默造假定理）**。`Gate.mod` 是**变长**的（`ACC0Syntax.lean:61`）：`mod 2 [a,b,c]` 的多项式是 `x+y+z+xy+xz+yz+xyz`，次数 3。`totalDegree_polyOfGate_le`（`ACC0Algebraize.lean:358`）最后一行是 `have hk : k = 1 := hg` —— 改谓词它**编译不过**；更坏的情况是有人顺手把 `2 * D` 放宽成 `arity * D`，那时 `degree_le_of_depth` 对 `mod 2 (n 元)` 给出次数 `n`，整条 R1 下界当场变成恒真。**纪律**：先写反例定理再动谓词（反例 20 行，`decide` 可验）。
2. **k=2 的 `hP` 归纳**：`eval_polyOfGate'`（`ACC0ModExact.lean:221`）的 `hP` 前提是「每个被引用多项式的求值 = 对应布尔值」，加 k=2 分支要重算 `bit` 桥（`bit_and`/`bit_or` 那族已有，`bit_xor` 要新写 10–20 行）。
3. **参数不成立时退化**：若允许任意 arity 的 XOR，界退化成 `arity`（无信息）；若 `(2:F) = 0`，`x+y-2xy` 退化成 `x+y`（合法但线性），次数界变成 1 ⇒ 定理仍真但逻辑上退化成「投影」，不再覆盖 XOR。

**价值诚实条款**：S2 通过后结论仍是「读不到所有输入」，**不产生新下界**。它的唯一价值是给「门集扩张后 `2^depth` 框架仍活着」一句机检背书，并为 R3 的 CKK 近似留接口。

### S3 负结果：把「次数法对 THR / 无界扇入必然失效」钉成定理

先做**便宜的半边**（30–80 行，建议做）：

```lean
-- 追加到 PvsNP/ACC0ParityDepth.lean
theorem unbounded_and_degree (n : Nat) :
    (∏ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree = n
-- 配 n ≥ 2：n > 2^1，即深度 1 的无界 AND 已经超过 2^depth
```

再做 THR 半边（200–400 行，只要多项式层，不要 THR 语法）：

```lean
-- 叶子是扇入 ≤ m 的阈值函数（次数 m），上层二元门
theorem degree_bound_thr_leaves (d m : Nat) :
    (polyEvalT F n C).totalDegree ≤ 2 ^ d * m
-- 于是 PARITY 的 n 次需求只给 n ≤ 2^d * m；m = n 时恒真
```

依赖：`ModTwoDegree.altSum`（`:63`）与 `altSum_eq_zero_of_lt`（`:219`）可直接复用给「MAJ_m 次数 = m」。

**怎么死**：
1. **`2^d * m` 与 `m = n` 组合是恒真**：`n ≤ 2^d · n` 对一切 `d ≥ 0` 成立 ⇒ 这条定理**结构上不可能**排除任何电路。这正是要机检的结论，但必须写成「负结果」而不是「进展」，否则就是自我欺骗。
2. **char 依赖**：`MAJ_m` 的交替和是 `±C(m-1, (m-1)/2)`，char p 整除它时为零 ⇒ 只能对 ℚ（或 char > m）陈述。退化：char 小时连「THR 次数 = m」都拿不到，只剩空切片。
3. **真 THR 语法要动 `WilliamsTHR`**（`ThrGate` 扇入写死 3），那是重构，不是新增；两周内做不完。**结论：S3 只做多项式层，不碰 THR 语法。**

## 2 三类事实，不许混

| 命题 | 类别 |
|---|---|
| PARITY ∉ AC⁰（任意深度、多项式规模） | **文献**：Furst–Saxe–Sipser 1981 / Håstad 1986；`references.md` **未收录**（仅 `ACC0Counting.lean:266` 提及名字） |
| MOD₃ ∉ AC⁰[2] | **文献**：Smolensky 1987；`references.md` 未收录 |
| NEXP ⊄ ACC⁰ | **文献**：Williams 2011/2014；`references.md` 已核 DOI（[Wi11]/[Wi14]） |
| NEXP ⊄ ACC⁰∘THR | **文献**：Ren–Williams 2024；`references.md:67` 明确写「Crossref 无匹配，需人工确认」→ 现状按**未核对**处理 |
| **PARITY ∉ ACC⁰∘THR** | **未核实**。本库零条目；且它强于已证的 PARITY ∉ AC⁰，不能「顺手」得到。R3 的正确状态是「未知，属公开问题候选」 |
| `modTwo_degree_lower_bound`、`altSum_of_parity` | **本仓库机检**（`ModTwoDegreeLowerBound.lean:398`、`:368`） |
| `degree_le_of_depth`、`totalDegree_polyOfGate_le` | **本仓库机检**（`ACC0Algebraize.lean:550`、`:358`） |
| `acc0_no_modthree_of_mod_ne_three`（MOD₃ 侧镜像） | **本仓库机检**（`ACC0ModThreeCircuit.lean:108`） |
| 深度 2 无界扇入：`2^(n-1) ≤ literals` | **本仓库机检**（`ParityDnf`/`Target.parity_depth2_or_lower:259`） |
| 深度 3 无界扇入：`terms ≥ 2^(⌈n/2⌉-1)` | **本仓库机检**（`MajorityParity.depth3_lower_sharp`、`Depth3AllGates.depth3_all_gates_uncond`） |
| `polyOfGate'` 对 `k ≥ 2` 返回占位 0 且算错 | **本仓库机检**（`ACC0ModExact.mod_two_empty_placeholder_gap:375`） |
| `hSat`（多项式非零 ⇔ 可满足）为假 | **本仓库机检**（`ACC0SATAlgebra.hSat_fails_zmod65537:646`） |
| `acc0_no_parity_of_depth`（S1）、`degree_le_of_depth_binMod`（S2）、`degree_bound_thr_leaves`（S3） | **纯计划**，一个都没写 |
| `ParityNotInAC0 : Prop` | **只是定义**（`Target.lean:289`），**未证**，文中不得当结论 |

## 3 一句判断

**两周最值得投的是 S1**，因为它是唯一能在 1–2 天内产出「完整机检链 + 可复跑基线」的步骤（`acc0_no_parity_of_depth` → `no_acc0_parity` → 一个 `d = 10, n = 1025` 的封闭数值例），并且它是 S2 必须重证的回归目标；S2 最多再给 3–5 天当「门集扩张」的背书，S3 只写那 30–80 行的无界 AND 反例当护栏。**不投** R3（ACC⁰∘THR 真下界）：缺 SAT 算法、缺无界扇入语法、缺 THR 语义，`ASSESSMENT_DEPTH4.md` §2 已判死，两周投进去只会得到一句「此路不通」。
