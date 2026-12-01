/-
  PvsNP/AlgClean.lean —— 按审计结果清理对外 API 形状（S2-N55）

来源：`AUDIT_假设账.md` §A（2 条装饰前提）、§B（4 处可弱化）。
本文件**不改任何已存在文件**，旧签名全部保留；这里只给"对外材料能直接引用的干净形状"。

三块内容：
  §1  `algOracle_congruent_clean` —— 去掉 `hm : 0 < m`、`hnb : 0 < nbits` 的版本
  §2  `no_natural_property_dag_closed_ge1'` / `no_natural_property_dag_closed'`
      —— `hF` 弱化成 `∃ F : BoolSeq, F ∈ PPoly` 的两个包装
  §3  自查表（哪条真新、哪条只是改写、有没有能一行得到的）

**本文件不含任何新数学内容。** §2 两条是旧定理对 `∃` 做一次 `obtain` 的直接推论，
不是新结果，不得包装成"弱化了假设的新屏障"。§1 的"新"仅仅是签名变短（陈述变了），
证明体与旧版逐字相同，仍是一行 `otm_congruent`。详见 §3。

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.AlgClasses
import PvsNP.NaturalNoPatch

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 代数 oracle 一致性：无装饰前提版 -/

/-- `algOracle_congruent` 的无装饰版：不需要 `0 < m`、不需要 `0 < nbits`。

    `AUDIT_假设账.md` §A 机检结论：这两条前提删掉后旧定理照样编译，
    证明体只调 `otm_congruent`、压根不提它们。这里给出去掉后的形状，
    对外材料可直接引用。证明体与旧版逐字相同（一行）。 -/
theorem algOracle_congruent_clean {m : ℕ} (p nbits : ℕ) [Fact p.Prime]
    (f g : (Fin m → Bool) → Bool) {Q Γ : Type} [DecidableEq Q]
    (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ)
    (h : ∀ w ∈ (M.unfold t c).asked (algOracleBit p nbits m f),
           algOracleBit p nbits m f w = algOracleBit p nbits m g w) :
    M.orun (algOracleBit p nbits m f) t c = M.orun (algOracleBit p nbits m g) t c :=
  otm_congruent M (algOracleBit p nbits m f) (algOracleBit p nbits m g) t c h

end PvsNP

namespace PvsNP.Natural

/-! ## §2 弱 `hF` 版头条（**只是签名整理，不是新内容**）

⚠️ 这两条**都是旧定理的直接推论**：把 `hF : ∃ F, F ∈ PPoly` 拆包、拿到具体 `F`，
再原样调旧定理。结论 `False` 一模一样，`hsec` / `hNat` 形状一个字没动。

弱化 `hF` 不是新内容，只是把签名整理成对外材料能用的形状：
不点名具体函数，只说"`P/poly` 里有个函数"。 -/

/-- `no_natural_property_dag_closed_ge1` 的弱 `hF` 版（`hsec` 仍从 `m ≥ 1` 起）。
    **改写，非新结果**：`obtain` 之后调旧定理。 -/
theorem no_natural_property_dag_closed_ge1' (C : Property) (hNat : NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1) (hF : ∃ F : BoolSeq, F ∈ PPoly) : False := by
  obtain ⟨F, hF'⟩ := hF
  exact no_natural_property_dag_closed_ge1 C hNat hsec F hF'

end PvsNP.Natural

namespace PvsNP.BridgeClosed

open PvsNP.Natural

/-- `no_natural_property_dag_closed` 的弱 `hF` 版（普通版，`hsec` 从 `m = 0` 起）。
    **改写，非新结果**：同上，拆包后调旧定理。 -/
theorem no_natural_property_dag_closed' (C : Property) (hNat : NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 0) (hF : ∃ F : BoolSeq, F ∈ PPoly) : False := by
  obtain ⟨F, hF'⟩ := hF
  exact no_natural_property_dag_closed C hNat hsec F hF'

end PvsNP.BridgeClosed

/-!
## §3 自查表

| # | 名字 | 归类 | 说明 |
|---|------|------|------|
| 1 | `PvsNP.algOracle_congruent_clean` | **真新（仅签名）** | 陈述变了：删掉 `hm`/`hnb`。证明体与旧版逐字相同，仍是一行 `otm_congruent`；数学内容零新增（审计 §A 已机检）。 |
| 2 | `PvsNP.Natural.no_natural_property_dag_closed_ge1'` | **纯改写** | 旧定理 + 一次 `obtain`。结论相同、其余前提相同。 |
| 3 | `PvsNP.BridgeClosed.no_natural_property_dag_closed'` | **纯改写** | 同上。 |

**能不能一行得到？** 能。若"一行"指 `exact 旧定理 …`，则 §2 两条都只差一个 `⟨F, hF'⟩` 的拆包：
`hF.elim fun F hF' => 旧定理 C hNat hsec F hF'`。
所以 §2 中**没有**任何一条可以算作独立结果——它们只在"不点名具体 `F`"这一点上比旧版好用。

**统计：真新 1 条（且仅签名），纯改写 2 条，独立新内容 0 条。**

**明确未做**（按卡片 §4）：不改旧文件；不碰 `hsec` 形状（审计 §C-2 判定 `c ≥ 1` 与 `c ≥ 0`
互相蕴含、不是弱化）；不碰求和机 / 自然证明的机器层。
-/

/-! ## 公理审计 -/

#print axioms PvsNP.algOracle_congruent_clean
#print axioms PvsNP.Natural.no_natural_property_dag_closed_ge1'
#print axioms PvsNP.BridgeClosed.no_natural_property_dag_closed'
