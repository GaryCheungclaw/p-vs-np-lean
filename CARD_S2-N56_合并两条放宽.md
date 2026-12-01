# CARD_S2-N56 —— 合并：弱判定 + 无 `m = 0` 补丁（两条放宽要同时成立）

日期：2026-12-01 13:19
前置：
- `PvsNP/BridgeWeak.lean`（`48389c3`）：`WeakDecidesInTime` / `ConstructiveWeak` / `polyTimeBridge_closed_exists_weak` / `no_natural_property_dag_closed_weak`
- `PvsNP/NaturalNoPatch.lean`（`d914625`）：`natural_barrier_secure_dag_layer` / `natural_barrier_dag_closed_ge1` / `no_natural_property_dag_closed_ge1`

---

## 0. 这次要修的问题（**这是回归，必须修**）

两条放宽各自独立做成了：

- `BridgeWeak`：`hdec` 弱到「只要真值表算对」，**但**它的证明体里仍然调了
  `PvsNP.BridgeClosed.hasDagCircuitOfSize_testFn_zero`（`BridgeWeak.lean:169` 附近）——
  **`m = 0` 的补丁又回来了**
- `NaturalNoPatch`：把 `m = 0` 补丁拿掉了，**但**用的是原来的强 `hdec`

所以现在的状态是「**二选一**」：要么弱判定，要么无补丁。
这条线要把**两个都拿到**：弱判定 + 无补丁。

**只新建 `PvsNP/BarrierFinal.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BarrierFinal.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 300 行。**别整文件回读，只看错误行。**

## 2. 要交的两块

### §1 弱判定的单层屏障（对应 `natural_barrier_secure_dag_layer` 的弱版）

```lean
/-- 弱判定版 + 只在见证层上要求规模：不经过 `m = 0`。 -/
theorem natural_barrier_secure_dag_layer_weak (C : Property) (K : ℕ)
    (hbridge : PolyTimeBridge C K) (hsec : …) (F : BoolSeq) (hF : F ∈ PPoly) : False
```

**做法**：把 `NaturalNoPatch.natural_barrier_secure_dag_layer` 的证明抄过来，
把里面那处 `hasDagCircuitOfSize_testFn_zero` 换成 `NaturalNoPatch` 里用的做法
（见证层取 `m := max N (max n₀ 1) ≥ 1`，直接用带 `hm : 1 ≤ m` 的引理）。
上游 `polyTimeBridge_to_smallDag` / `testHasSmallDag_of_polyBridge` 的弱版在
`BridgeWeak` 里已经有了，先 grep 确认名字。

### §2 终局头条（**这张卡的目的**）

```lean
/-- **同时**要：弱判定（不要求 `L ∈ P`、不要求停机）+ 安全假设从 `m ≥ 1` 起（无 `m = 0` 补丁）。 -/
theorem no_natural_property_dag_closed_final (C : Property)
    (hNat : NaturalAgainstPPolyWeak C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1)
    (F : BoolSeq) (hF : F ∈ PPoly) : False
```

**验收标准**（汇报里逐条回答）：
1. 证明里有没有出现 `hasDagCircuitOfSize_testFn_zero`？（**必须没有**）
2. `hsec` 的 `n₀` 是不是 `1`（不是 `0`）？
3. `hNat` 用的是不是 `NaturalAgainstPPolyWeak`（不是 `NaturalAgainstPPoly`）？

**第三条如果做不到**（比如弱判定和 `Large` 的常数对不齐），
就退回 `NaturalAgainstPPoly` 再试；**但前两条必须满足**，否则这张卡没意义。

## 3. 做不到怎么办

- 若 `NaturalNoPatch` 的做法依赖 `polyTimeBridge_closed`（强版）的某个中间引理，
  而 `BridgeWeak` 只有弱版 → **把缺的那条弱版补上**（这属于正常工作量，不算降级）
- 若两者真的冲突（比如弱判定拿不到 `hm : 1 ≤ m` 需要的前提）→ **停手回报冲突点**，
  这个结论本身很重要

## 4. 明确不做

1. 不改 `BridgeWeak.lean` / `NaturalNoPatch.lean`（都在用）
2. 不碰代数化
3. 不许用 `hsec 0` 绕回来

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**验收三条逐条回答** + token
