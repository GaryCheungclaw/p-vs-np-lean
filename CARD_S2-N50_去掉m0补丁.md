# CARD_S2-N50 —— 自然证明屏障：把 `m = 0` 的补丁从前提里拿掉

日期：2026-12-01 12:53
前置：
- `PvsNP/BridgeClosed.lean`（`0b1387f`）：`no_natural_property_dag_closed`、`hasDagCircuitOfSize_testFn_zero`、`bridgeDag` / `closedDag`
- `PvsNP/NaturalFinal.lean`：`natural_barrier_dag_closed`、`SecureAgainstSmallDag`、`NaturalAgainstPPoly`
- 先读 `NaturalFinal.lean` 里 `SecureAgainstSmallDag` 的**实际定义**（尤其是 `n₀` 这个参数怎么用的）

---

## 0. 要改什么

现在的头条定理长这样：

```lean
theorem no_natural_property_dag_closed (C) (hNat : NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 0) (F) (hF : F ∈ PPoly) : False
```

注意 `hsec` 的第三个参数是 **`0`**，意思是「从 `m = 0` 开始就要安全」。
`m = 0` 是个退化层（只有 `2^0 = 1` 个变量），为了让这一步过关，`BridgeClosed` 里专门
加了一块 `hasDagCircuitOfSize_testFn_zero` 补丁（`BoolFn 1` 的四个函数都有规模 1 的 DAG）。

**这块补丁是可以拿掉的**：把 `n₀` 提到 `1`（从一层变量开始要求安全），
`m = 0` 就不在安全假设的范围内，补丁不再是前提的一部分。

**这是对头条定理的实质收紧**（假设变弱了），不是修饰。而且它让「安全假设的形状」
和 RR 的原始写法（从某个 `n₀` 起）对齐。

**只新建 `PvsNP/NaturalNoPatch.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/NaturalNoPatch.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 300 行。**别整文件回读，只看错误行。**

## 2. 要交的三块

### §1 单调性：安全假设往上走（**先确认它到底成不成立**）

```lean
/-- 若从 `n₀` 起安全，那么从更大的 `n₀' ≥ n₀` 起也安全（截断）。 -/
theorem secure_mono {C : Property} {c n₀ n₀' : ℕ} (h : SecureAgainstSmallDag C c n₀)
    (hle : n₀ ≤ n₀') : SecureAgainstSmallDag C c n₀'
```

**⚠️ 这条要看实际定义再动手。** 如果 `SecureAgainstSmallDag` 的形式是
「`∀ m ≥ n₀, 测试规模 ≤ 2^(c·m) 时优势 ≤ …」那这条就是 `fun m hm => h m (le_trans hle hm)`，一行。
**如果定义形状不同（比如 `n₀` 出现在指数或阈值里），先回报你看到的定义原文，再动手。**
**这条是假的就立刻停手**，别硬证。

### §2 收紧版的头条定理

```lean
/-- 安全假设从 `m ≥ 1` 起：`m = 0` 那一层的补丁不再是前提。 -/
theorem no_natural_property_dag_closed_ge1 (C : Property) (hNat : NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1) (F : BoolSeq) (hF : F ∈ PPoly) : False
```

**做法**：从 `hsec` 造出旧定理要的 `∀ c, SecureAgainstSmallDag C c 0`？
**不行** —— 那是反方向的弱化，`m = 0` 恰恰是旧定理唯一过不去的地方。

正确做法是**回到旧的证明内部**看 `m = 0` 到底在哪一步被用：
- 如果旧证明在 `m = 0` 处用的是 `hasDagCircuitOfSize_testFn_zero`，那就把那一处改成
  「`m = 0` 时结论直接由 `F ∈ PPoly` 的平凡性给出」，或者干脆把 `m = 0` 从量词里排除
- 如果旧证明是 `∀ m` 一次性处理的，就拆成 `m = 0` 与 `m ≥ 1` 两段，前一段单独处理

**这条是这张卡的正题。做不出来就如实回报卡在哪一步，不许绕。**

### §3 登记：旧定理保留，新定理并存

老定理 `no_natural_property_dag_closed` **不许删、不许改**（它还是对的，只是假设更强）。
在新文件头写一段注释：两条定理的关系（假设强弱、适用场合），一句话说清。

## 3. 做不到怎么办

- §1 若定义形状让单调性不成立 → 停手回报定义原文
- §2 若拆不开，回报「旧证明在哪一行用了 `m = 0`」，这本身也是有价值的结论
- 不许加新假设凑结论

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**`SecureAgainstSmallDag` 的定义原文抄一遍** + §2 结果（交没交、没交卡在哪一行）+ token
