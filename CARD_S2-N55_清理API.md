# CARD_S2-N55 —— 按审计结果清一遍 API：去掉装饰前提、用上可弱化形状

日期：2026-12-01 13:17
前置：`projects/frontier/p-vs-np-lean/AUDIT_假设账.md`（§A 装饰品、§B 可弱化）

---

## 0. 要干什么

审计查出来两件事：

- `algOracle_congruent` 的 `hm : 0 < m` 和 `hnb : 0 < nbits` 是**纯装饰**（删掉照样编译）
- 两条头条的 `hF : F ∈ PPoly` 能弱化成 `hF : ∃ F, F ∈ PPoly`

**这次不动旧文件**（旧签名留着，有下游在用）。做法是**在新的清爽文件里给干净版**，
这样对外材料可以只用干净版，库里的旧版继续服务老调用。

**只新建 `PvsNP/AlgClean.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AlgClean.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 200 行。**别整文件回读，只看错误行。**

## 2. 要交的三块

### §1 干净的代数 oracle 一致性（去掉 `hm` / `hnb`）

```lean
/-- `algOracle_congruent` 的无装饰版：不需要 `0 < m`、不需要 `0 < nbits`。 -/
theorem algOracle_congruent_clean {m : ℕ} (p nbits : ℕ) [Fact p.Prime]
    (f g : (Fin m → Bool) → Bool) {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ)
    (h : ∀ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
           algOracleBit p nbits m f w = algOracleBit p nbits m g w) :
    M.orun (algOracleBit p nbits m f) t c = M.orun (algOracleBit p nbits m g) t c
```

证明体应该是**一行**：直接调 `otm_congruent`（审计说旧版的证明体只调了它，压根没提 `hm`/`hnb`）。

### §2 用了 `∃F` 的两条头条

```lean
/-- `no_natural_property_dag_closed_ge1` 的弱 `hF` 版。 -/
theorem no_natural_property_dag_closed_ge1' (C : Property) (hNat : NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1) (hF : ∃ F : BoolSeq, F ∈ PPoly) : False

/-- 旧定理同名但 `hF` 弱化的版本（普通版）。 -/
theorem no_natural_property_dag_closed' (C : Property) (hNat : NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 0) (hF : ∃ F : BoolSeq, F ∈ PPoly) : False
```

证明体：从 `hF` 里 `obtain ⟨F, hF'⟩`，然后调旧定理。

⚠️ **注意**：这两条**其实是旧定理的直接推论**。这一点必须在注释里说清楚：
「弱化 `hF` 不是新内容，只是把签名整理成对外材料能用的形状」。
**不许包装成新结果。**

### §3 一张自查表（**必交，Lean 注释即可**）

列清楚：
1. 这个文件里哪几条是**真的新内容**（§1 去掉装饰前提算，因为签名变了）
2. 哪几条只是**旧定理的改写**（§2 那两条）
3. 有没有哪条其实能直接由旧版一行得到（如果有，就该合并进 §2 的说明）

## 3. 做不到怎么办

- §1 若一行证不出来（比如 `algOracleBit` 的定义里藏了 `hm` 的用法）→ 回报，指出具体位置
- §2 若 `BoolSeq` 的写法与 `∃` 不兼容 → 照实际类型写，并点名

## 4. 明确不做

1. **不改任何已存在文件**（旧签名全部保留）
2. 不碰 `hsec` 形状（等价陷阱）
3. 不碰求和机 / 自然证明的机器层

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**§3 自查表里「几真几改写」的结论** + token
