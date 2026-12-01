# CARD_S2-N35 —— 桥收口（`PolyTimeBridge` 证出来）

日期：2026-12-01 11:22
前置：
- `PvsNP/HaltHold.lean`（`2918ca7`）：**`stepsSimulatesH_holds`（无条件成立！）** / `dagStepRowH` / `eval_stepsH_center` / `StepsSimulatesH`
- `PvsNP/RowCenter.lean`（`e5daff5`）：`initFamC` / `initFamC_evalBit` / `initFamC_size_le` / `acceptDag_eval_rowC`
- `PvsNP/RowIO.lean`（`5fac0f5`）：`acceptDag` / `acceptDag_size_le`
- `PvsNP/BridgeAssembly.lean`（`c4f57a6`）：**二级 `Dag.compose` 接线路的写法**（`bridgeDag` / `gatesVarOK_toDagS` / `evalList_toDagS_of_bits`）/ `polyTimeBridge_of_steps`
- `PvsNP/NaturalFinal.lean`（`ee4751a`）：`PolyTimeBridge` / `testFn` / `testFn_eq_decider_list`

---

## 0. 现在的局面（很重要，别搞重）

N31 的总装**已经能用了**，但带两条假设：`hno`（停机前不停）和 `hK`（算术）。
N33 把 `hno` **彻底消掉了**：`stepsSimulatesH_holds` 是**无条件定理**（任何 `M`、任何 `T`）。
所以本卡只需要把 N31 的接线**换一层**（`dagStepRow` → `dagStepRowH`，入口 `initFam` → `initFamC`），
把 `hno` 从签名里删掉，剩下唯一参数是 `hK`。

**只新建 `PvsNP/BridgeClosed.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BridgeClosed.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 700 行。**别整文件回读，只看错误行。**

## 2. 要交的

### §1 `T` 取 `p.eval (2^m)`，窗口宽度 `RowW T k m`

```lean
/-- 判定器 `M`（界 `p`）在长度 `2^m` 的输入上的**单个** DAG。 -/
noncomputable def closedDag (p : ℕ[X]) (k m : ℕ) (M : TM (Fin k) (Fin m)) (v : Fin (2^m) → Bool) : Dag
```

接线：`initFamC T k m (2^m) M` → `iterateS (dagStepRowH T k m M) (p.eval (2^m))` → `acceptDag`，
**照 `BridgeAssembly.bridgeDag` 的两级 `Dag.compose` 写法**（别重造）。

```lean
theorem closedDag_eval (…) :
    (closedDag p k m M v).eval … = some (decide (List.ofFn v ∈ L))
theorem closedDag_size_le (…) :
    (closedDag p k m M v).size ≤ 20000 * (((p.eval (2^m) + 1) * (k + 1) * (m + 1)) ^ 5) * (p.eval (2^m) + 1)
```

（规模式照 `BridgeAssembly` 的**实际**式子抄，别照我这张卡猜。）

### §2 收口

```lean
/-- **桥（DAG 版，机检）**：`Constructive` 给的语言在 P 里 ⇒ `testFn` 有 `2^(K·m)` 规模 DAG。
    唯一的参数是纯算术 `hK`（另一张卡在证）。 -/
theorem polyTimeBridge_closed (C : Property) (L : Language) (k m : ℕ)
    (M : TM (Fin k) (Fin m)) (p : ℕ[X])
    (hdec : PvsNP.DecidesInTime M L (fun n => p.eval n))
    (hC : ∀ n (f : BoolFn n), truthTable f ∈ L ↔ f ∈ C n)
    (K : ℕ)
    (hK : ∀ m', 20000 * (((p.eval (2^m') + 1) * (k + 1) * (m' + 1)) ^ 5) * (p.eval (2^m') + 1) ≤ (2^m')^K + K) :
    PolyTimeBridge C K
```

**签名里不许出现 `hno`。** 停机之后由 `dagStepRowH` 自己保持（`stepsSimulatesH_holds` 已无条件）。

### §3 端到端（**本卡真正的目的**）

```lean
/-- **自然证明屏障，桥已闭合**：只剩尺寸敏感安全假设。 -/
theorem no_natural_property_dag_closed (C : Property) (hNat : NaturalAgainstPPoly C)
    {c n₀ : ℕ} (hsec : SecureAgainstSmallDag C c n₀) (F : BoolSeq) (hF : F ∈ PPoly) : False
```

（内部：从 `hNat.1 : Constructive C` 拆出 `L, hL, hC`；从 `hL : L ∈ P` 拆出 `M, p, hdec`；
用 `§2` 拿 `PolyTimeBridge`；`hK` 由 `N34` 的 `hK_holds` 提供（若那张卡还没回来，
就把 `hK` 留成参数并**点名**）。最后 `NaturalFinal.no_natural_property_dag`。）

## 3. 明确不做

1. 不证 `hK`（`S2-N34` 在做；你可以先把它当参数，但**必须点名**）
2. 不改任何已存在文件
3. 不碰 `LayerStep` / `StepsEval` / `BridgeAssembly` 的旧版

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**签名里还有没有 `hno`（必须答「没有」或说明为什么）** +
**端到端定理交没交** + token
