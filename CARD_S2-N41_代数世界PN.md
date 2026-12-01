# CARD_S2-N41 —— 把代数 oracle 插进 `P^A` / `NP^A`（三块零件第一次拼起来）

日期：2026-12-01 12:30
前置（都已提交，直接 import，别改）：
- `PvsNP/AlgModel.lean`（`db04d95`）：`mulExt` / `cubePt` / `Multilinear`
- `PvsNP/AlgOracleBit.lean`（`204fef2`）：`extPoly` / `encQuery` / `decQuery` / **`algOracleBit`**
- `PvsNP/OracleMono.lean`（`6400d9d`）：**`otm_congruent`** / `otm_congruent_accepts` / `AgreesOnRun`
- `PvsNP/Relativization.lean`：`OracleP` / `OracleNP` / `OTM`

---

## 0. 这张卡干什么

前三张卡各造了一个零件：多线性扩展、位编码代数 oracle、oracle 替换引理。
**这张卡把它们焊在一起**，交付「代数化世界里的 `P` 和 `NP`」+ 一条真正有内容的替换引理。

**只新建 `PvsNP/AlgClasses.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgClasses.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 500 行。**别整文件回读，只看错误行。**

## 2. 要交的四块

### §1 代数化世界里的 P 和 NP（定义）

```lean
/-- 代数 oracle 世界里的 `P`：`P` 的机器 + `f` 的低次扩展（位编码口径）。 -/
noncomputable def AlgP (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool) :
    Set Language :=
  OracleP (algOracleBit p nbits m f)

noncomputable def AlgNP (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool) :
    Set Language :=
  OracleNP (algOracleBit p nbits m f)

theorem AlgP_subset_AlgNP …
```

⚠️ `AlgP_subset_AlgNP` 是**定义级平凡**（`OracleNP = OracleP ∪ …`），
**必须在注释里写明这一点**，别包装成结构定理（N38 已经踩过这个坑）。

### §2 核心：两个函数的扩展在「会问到的点」上一致 ⇒ 同一个 oracle（**这条卡的重点**）

```lean
/-- 若 `f` 与 `g` 的低次扩展在所有 `M` 时间预算内会问到的点上取值相同，
    则 `M` 在两个代数 oracle 下的行为**逐字相同**。 -/
theorem algOracle_congruent {m : ℕ} (p nbits : ℕ) [Fact p.Prime] (hm : 0 < m) (hnb : 0 < nbits)
    (f g : (Fin m → Bool) → Bool) {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ)
    (h : ∀ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
           algOracleBit p nbits m f w = algOracleBit p nbits m g w) :
    M.orun (algOracleBit p nbits m f) t c = M.orun (algOracleBit p nbits m g) t c
```

**做法**：直接套 `otm_congruent`，前提就是 `h`。别重新证一遍。

### §3 语义版本（人能读的那句）

```lean
/-- 在立方体点上，位编码代数 oracle 的回答 = 布尔函数值那一位（`j = 0` 时就是 `f x` 本身）。 -/
theorem algOracle_at_cube_bit0 (hp : 0 < p) (hnb : 0 < nbits) (x : Fin m → Bool) :
    algOracleBit p nbits m f (encQuery p nbits m (cubePt x) 0) = f x
```

（如果 `f x` 和「第 0 位的 Bool」之间要一层 `if`，就照实写，别硬凑 `f x`。）

**外加一条诚实说明**：位编码的 `j=0` 分支回答的是 `(if f x then 1 else 0 : ZMod p).val.testBit 0`，
**不是** `f x` 本身。若两者在 Lean 里不等，就把 §3 写成它真实的样子，并在注释里点名这个差别。

### §4 边界登记（**必交**）

三条 `def`（命题，不是定理）：
```lean
def AlgCollapse (… : parameters) : Prop := AlgP … = AlgNP …   -- 不许当定理
def IsAlgebraicOracle (A : List Bool → Bool) : Prop := …      -- 「A 是某个布尔函数扩展的位编码」
def Algebrizes (statement : Prop) : Prop := …                 -- 代数化蕴含式的占位形状
```

每个都要一句话注释：**它现在是假设不是结论，什么时候可能变成定理**。

## 3. 做不到怎么办

- §2 如果 `otm_congruent` 的假设形状对不上（它是按 `asked` 写的），**允许改写成
  「`∀ w, A w = B w`（全域）」的弱化版并点名**，但优先做 `asked` 版
- §3/§4 必须交，不许省

## 4. 明确不做

1. 不改任何已存在文件
2. 不证 `AlgCollapse`（那是坍缩，是假设）
3. 不碰自然证明 / 相对化

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§3 最后写成什么样子（说清 `f x` 和「第 0 位」到底等不等）** + 哪块降级 + token
