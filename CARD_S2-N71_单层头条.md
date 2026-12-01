# CARD_S2-N71 —— 按第三轮审计改真：把「无穷多层」收成单层，把冗余前提删掉

日期：2026-12-01 15:12
前置：`AUDIT3_新定理账.md` 的 **W1 / W4 / W5**（这三条是审计机检过的改进项）

---

## 0. 审计说了什么（**先读那份文件，别只信这张卡**）

审计实测：

- `natural_barrier_both` 的 `∀ N`（无穷多层）**证明里只用了 `N = 1`**
- 同一条的 `∀ f, f ∈ PPoly` **只用了给定的那个 `F`**
- `oracleNP_eq_oracleP_of_sliceGap` 的 `hSlice` 前提**整条冗余**（载荷只是「每片切片 ∈ PSPACE」）

也就是说 `LargeInfUseful` 这个「合并两条无穷」的定义**比需要的强得多**。

## 1. 要交的（三块）

新建 `PvsNP/BarrierSingle.lean`：

### §1 单层头条（W1）

```lean
/-- `natural_barrier_both` 只需要**一层**：存在 `c`、存在 `n ≥ 1`，
    该层够大且给定的 `F` 在该层逃出。**不要求 `∀ N`，不要求 `∀ f`。** -/
theorem natural_barrier_single (C : Property)
    (hcon : PvsNP.BridgeOpen.ConstructiveWeak C)
    (c n : ℕ) (hn : 1 ≤ n) (hnL : PvsNP.BarrierInf.LargeAt C c n)
    (F : BoolSeq) (hF : F ∈ PPoly) (hnU : F n ∉ C n)
    (hsec : ∀ c' : ℕ, SecureAgainstSmallDag C c' 1) : False
```

**验收**：这条的假设里**不许出现 `LargeInf`、`LargeInfUseful`、`∀ N`、`∀ f`**。

§2 顺带给推论：`LargeInfUseful → natural_barrier_single` 可用（证 `natural_barrier_both` 是它的特例，一句 `obtain`）。

### §2 删掉冗余前提（W4 / W5）

```lean
/-- `oracleNP_eq_oracleP_of_sliceGap` 的无 `hSlice` 版。 -/
theorem oracleNP_eq_oracleP_of_sliceInPSPACE (h : ∀ j q, oracleSliceLang codeOracle2 j q ∈ PSPACE)
    (hPS : PSPACE ⊆ OracleP codeOracle2) : OracleP codeOracle2 = OracleNP codeOracle2
```

（**先看 `RelativizationBarrier.lean:163` 的实现**，确认审计说的「`hSlice` 冗余」是不是真的；
如果删不掉，回报失败行，别硬删。）

### §3 一张表（Lean 注释）

四个头条按「前提强度」排序，写清各自**真正用到**的东西：
`natural_barrier_single`（最强/前提最弱）< `natural_barrier_both` < `natural_barrier_inf` < `no_natural_property_dag_closed_final`。

## 2. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
2. 只新建 `PvsNP/BarrierSingle.lean`。**不改已存在文件**
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BarrierSingle.lean`
4. import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库**
5. 看到 `materializing` / `fetching` / `checkout` → 停手回报
6. `git add` 只加新文件。预算 ≤ 250 行。别整文件回读，只看错误行

## 3. 做不到怎么办

- §1 做不出来 → 说明「为什么单层不够」，这个结论本身很重要，**别硬凑**
- §2 删不掉 `hSlice` → 回报失败行

## 4. 汇报

行数 + commit + 定理名/行号/陈述 + `#print axioms` +
**§1 假设里有没有 `∀ N` / `∀ f`（grep 计数）** + §2 删没删掉 + token
