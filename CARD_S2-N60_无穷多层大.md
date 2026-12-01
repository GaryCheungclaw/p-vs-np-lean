# CARD_S2-N60 —— 只要求「无穷多层大」：把 `Large` 的全称拿掉

日期：2026-12-01 13:27
前置（**必须先读**）：
- `AUDIT2_自然性质三件套.md` §A（`LargeInf` 的两项机检结果）+ §C（诚实区）
- `PvsNP/BarrierFinal.lean`（`98fd227`）：`no_natural_property_dag_closed_final`
- `PvsNP/NaturalFinal.lean`：`Large` 的定义

---

## 0. 为什么

二轮审计的 §A 是**行**：把 `Large C`（每一层都不小）换成
`LargeInf C`（**存在无穷多个 `n` 那一层不小**），两条探针都机检通过。

这是实质改进，不是修饰：RW 那条屏障讲的本来就是「不小」，
而「每一层都不小」是它从没要求过的额外强度。拿掉它，头条的假设就再弱一档。

**只新建 `PvsNP/BarrierInf.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BarrierInf.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 300 行。

## 2. 要交的三块

### §1 `LargeInf` 的定义

**形状照抄审计 §A 里机检通过的那个**（`∃ c, ∀ N, ∃ n ≥ N, <large at c>`），
`c` 必须固定，不许在里面 `∃` 变化。

```lean
/-- 只要求「无穷多层不小」：`∃ c, ∀ N, ∃ n ≥ N, 2^(2^n) ≤ |C n| * 2^(c·n)`。 -/
def LargeInf (C : Property) : Prop := …
```

### §2 `LargeInf` 的单层用法

```lean
/-- 从 `LargeInf` 取出「某个足够大且够大的那一层」。 -/
theorem largeInf_above (h : LargeInf C) (N : ℕ) : ∃ n ≥ N, <large at that n> := …
```

（如果审计文档里已经有这个形状，直接照抄。）

### §3 **终局头条：弱判定 + 无补丁 + 只要求无穷多层大**

```lean
/-- 这道塌缩不要求 `C` 在每一层都大，只要求无穷多个 `n` 上大。 -/
theorem natural_barrier_inf (C : Property)
    (hNat : PvsNP.BridgeOpen.NaturalAgainstPPolyWeak C)  -- 弱判定
    (hInf : LargeInf C)                                   -- 只无穷多层
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1)         -- 从 m ≥ 1 起
    (F : BoolSeq) (hF : F ∈ PPoly) : False
```

⚠️ `NaturalAgainstPPolyWeak` 里已经含 `Large`。所以这条要**拆参**：
用 `ConstructiveWeak C` + `UsefulAgainstPPoly C` 当独立假设，
不要塞 `NaturalAgainstPPolyWeak` 再另给 `LargeInf`（那样 `Large` 还在，等于没拿掉）。

**验收三条**：
1. 证明里 `Large C` 出现了吗？（**必须是零次**，`grep` 报数）
2. `hasDagCircuitOfSize_testFn_zero` 出现了吗？（必须是零次）
3. `hsec` 的 `n₀` 是 `1` 吗？

## 3. 做不到怎么办

- 若拆参后凑不到同一层（审计 §C 担心的正是这个）→ **如实回报冲突点**，
  并给「保持 `LargeInf`、退回强 `hdec`」或「保持弱 `hdec`、让 `hInf` 也可以取一层」的**次优版**
- **不许用 `Large` 偷偷绕回来**（这是这张卡唯一的意义所在）

## 4. 明确不做

1. 不改任何已存在文件
2. 不碰代数化
3. 不同时尝试弱化 `Useful`（审计 §C：两条不能同时上，别浪费时间）

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**验收三条逐条回答（第一条要 `grep` 计数）** + token
