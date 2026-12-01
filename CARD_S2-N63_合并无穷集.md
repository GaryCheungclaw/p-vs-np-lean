# CARD_S2-N63 —— 解决 §C-1 的冲突：把「两层无穷」合并成一个无穷集

日期：2026-12-01 13:35
前置：
- `AUDIT2_自然性质三件套.md` §C-1（两条弱化不能同时上的原因）
- `PvsNP/BarrierInf.lean`（`LargeInf`）
- `PvsNP/BarrierMenu.lean`（`UsefulWeak` / `bb8c52e`）

---

## 0. 真正的堵点在哪

两条弱化各自成立，但**拼不起来**：

- `LargeInf C := ∃ c, ∀ N, ∃ n ≥ N, large at c n`
- `UsefulWeak C := ∀ f ∈ PPoly, ∀ N, ∃ n ≥ N, f n ∉ C n`

两个 `∃ n` 是**各自独立**取的，不一定落在同一层。

**但那不是数学上的困难，是陈述写法的困难。** 正确的写法是**要求同一个 `n` 同时满足两件事**：

```lean
def LargeInfUseful (C : Property) : Prop :=
  ∃ c, ∀ (N : ℕ) (f : BoolSeq), f ∈ PPoly →
    ∃ n ≥ N, <该层大 at c> ∧ f n ∉ C n
```

这样两个无穷**在定义层面就相交**，不需要额外的组合引理。
**这才是「无穷多层大、且在这些层上通用」的正确表述**，而且它比
「`LargeInf` + `UsefulWeak`」两个独立量词**更强一点**（正是多出来的那点交集）。

⚠️ 必须如实说明：这是**换了个更强的前提**，不是把两个弱化同时拿下了。
但它是**最自然的一组**，而且比「`LargeInf` + 完整 `Useful`」那一版弱。

**只新建 `PvsNP/BarrierBoth.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BarrierBoth.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 250 行。

## 2. 要交的四块

### §1 `LargeInfUseful` 定义（照上面那个形状）

### §2 和已有前提的关系（**能证几条证几条，证不出的点名说清**）

1. `LargeInfUseful C → LargeInf C`？（应该成立，扔掉 `f` 那一半）
2. `LargeInfUseful C → UsefulWeak C`？（应该成立，取 `n`）
3. `LargeInf C → UsefulWeak C → LargeInfUseful C`？（**应该不成立**，这是 §C-1 那个坑；能给出「为什么不能」就写清，给不出反例就如实说「未证」）

### §3 头条

```lean
/-- **同时**拿：弱判定 + 无 `m = 0` 补丁 + 只在无穷多层上要求「大且通用」。 -/
theorem natural_barrier_both (C : Property)
    (hcon : PvsNP.BridgeOpen.ConstructiveWeak C)
    (hBoth : LargeInfUseful C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1)
    (F : BoolSeq) (hF : F ∈ PPoly) : False
```

证明应该比 `natural_barrier_inf` 更简单：`hBoth` 直接给出「同一层又大又逃出」。

### §4 非空泛检查

像 `BarrierMenu.not_usefulWeak_univ` 那样，给一条「`LargeInfUseful` 不是恒真式」的定理
（比如取 `C := fun _ => Set.univ`，然后证 `¬ LargeInfUseful C`，若证不出来就说明卡在哪）。

## 3. 做不到怎么办

- §3 若因为 `Large` 与契约的常数对齐出问题 → 把常数抬到 `max c₀ (K+1)` 那套照抄 `BarrierInf`
- §4 若证不出非空泛 → 如实说「未证」，**不许悄悄跳过**

## 4. 明确不做

1. 不改任何已存在文件
2. 不碰代数化
3. **不许把 `LargeInfUseful` 说成「两个弱化同时成立」** —— 它是换了更强的前提

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§2 三条各自成立与否（逐条点名）** + §4 是否成立 + token
