# CARD_S2-N40 —— 代数 oracle 的位编码实现（把「域元素」压成一位一位问）

日期：2026-12-01 12:25
前置：
- `PvsNP/AlgModel.lean`（`db04d95`）：`cubePt` / `Multilinear` / **`mulExt`** / `mulExt_eval` / `multilinear_unique` / `algOracle`
- `PvsNP/Relativization.lean`：`OTM` / `.wr` / `OCfg`

---

## 0. 这张卡要解决的问题（**先看懂再开工**）

Aaronson–Wigderson 的代数 oracle 回答问题时要返回**一个域元素**，
可现有 `OTM` 的 oracle 回答类型**硬绑 `Bool`**（侦察报告：`.wr` 出现 777 次，改类型等于动地基）。

**唯一的诚实解法**：把「一次查询一个域元素」拆成「一次查询一位」——
机器问 `(点, 第几位)`，oracle 回答那一位。这样每个回答都是 `Bool`，模型不用改。

**只新建 `PvsNP/AlgOracleBit.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgOracleBit.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 600 行。**别整文件回读，只看错误行。**

## 2. 要交的五块

### §1 布尔函数的低次扩展（一行定义 + 一个语义）

```lean
/-- 布尔函数 `f` 的低次扩展：把 `true/false` 映成 `1/0`，再取多线性扩展。 -/
noncomputable def extPoly {m : ℕ} (R : Type) [CommRing R] (f : (Fin m → Bool) → Bool) :
    MvPolynomial (Fin m) R :=
  PvsNP.mulExt (fun x => if f x then (1 : R) else 0)

theorem extPoly_multilinear …
theorem extPoly_eval_cube (x : Fin m → Bool) :
    MvPolynomial.eval (cubePt x) (extPoly R f) = if f x then 1 else 0
```

### §2 域元素 ↔ 位串（**核心 1**）

固定 `p : ℕ`，`[Fact p.Prime]`（`ZMod p` 是域）。

```lean
/-- 把 `a : ZMod p` 编成 `nbits` 位（低位在前）。 -/
def encVal (p nbits : ℕ) (a : ZMod p) : List Bool

/-- 位串解回 `ZMod p`，越界（≥ p）返回 `none`。 -/
def decVal (p : ℕ) : List Bool → Option (ZMod p)

theorem decVal_encVal (hp : 0 < p) (nbits : ℕ) (a : ZMod p)
    (h : a.val < 2 ^ nbits) : decVal p (encVal p nbits a) = some a
theorem decVal_some_lt {p : ℕ} {w : List Bool} {a : ZMod p} (h : decVal p w = some a) :
    a.val < p
```

（`ZMod.val` 的 API 先 grep；`Nat.testBit` / `Nat.shiftRight` 在 `CircuitSim` 里已经用过，可参考。）

### §3 查询的编码：`(点, 第几位)` → 位串

```lean
/-- 一次查询 = `m` 个域元素 + 一个位下标，整体编成一条位串。 -/
def encQuery (p nbits m : ℕ) (x : Fin m → ZMod p) (j : ℕ) : List Bool

/-- 解码；格式不对返回 `none`。 -/
def decQuery (p nbits m : ℕ) : List Bool → Option ((Fin m → ZMod p) × ℕ)

theorem decQuery_encQuery … : decQuery p nbits m (encQuery p nbits m x j) = some (x, j)
```

### §4 代数 oracle（**核心 2**）

```lean
/-- **代数 oracle（位编码版）**：问 `(点, 第 j 位)`，回答该域元素的第 `j` 位。 -/
def algOracleBit (p nbits m : ℕ) [Fact p.Prime] (f : (Fin m → Bool) → Bool) :
    List Bool → Bool :=
  fun w => match decQuery p nbits m w with
    | none => false
    | some (x, j) => (extPoly (ZMod p) f).eval x 的第 j 位
```

然后交三条：

```lean
/-- ① 语义：在立方体点上，它和原函数一致。 -/
theorem algOracleBit_cube (hp : 0 < p) (x : Fin m → Bool) (j : ℕ) (hj : j < nbits) :
    algOracleBit p nbits m f (encQuery p nbits m (cubePt x) j) = (if f x then (1 : ZMod p) else 0).val.testBit j
/-- ② 它确实是 `Bool → Bool`，能塞进现成 `OTM`。 -/
theorem algOracleBit_isBool (…) : ∀ w, algOracleBit … w = true ∨ … = false
/-- ③ 形状检查：能直接喂 `OTM.ostep`。 -/
example … : OCfg Q Γ := M.ostep (algOracleBit p nbits m f) c
```

### §5 诚实边界（**必交**）

```lean
/-- 位编码不是无代价的：`m` 个域元素 × `nbits` 位，一次「域元素查询」要花 `m·nbits` 次位查询。
    这个因子必须在复杂度记账里出现。 -/
theorem query_count_factor (m nbits : ℕ) : m * nbits ≥ 1
-- 再补一条：多项式时间的位查询预算 ⇒ 多项式次的域元素查询（或反之），
-- 形状自定，但要写清「因子 `m·nbits` 不能被忽略」。
```

## 3. 做不到怎么办

- §2/§3 如果 `ZMod.val` 的位运算 API 太烂，**允许把编码写成 `Fin (2^nbits)` 上的显式函数**，
  只要 §4 的语义和 §1 的扩展接得上
- §5 必须交（哪怕只是一条不等式），它是「位编码不是免费的」的机器记录

## 4. 明确不做

1. 不改 `OTM`（`.wr` 出现 777 次，动它等于动地基）
2. 不做 `P^A` / `NP^A` 的代数版（下一张卡）
3. 不碰屏障

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§4 的 `algOracleBit` 实际定义抄一遍** + 哪块降级 + token
