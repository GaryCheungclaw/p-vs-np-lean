/-
  PvsNP/AlgAskedFree.lean

  S2-N82：把审计 `AUDIT3_新定理账.md` §A 的两句话各变成一条定理。

  ## §1 `Asked` 是白送的

  `AlgAW.machineStatement_algebrizingOnAlgAsked` 对**任意**机器 `M, t, c` 无条件成立。
  所以两条「分离」定理里的 `Asked` 那半项，只要 `S` 是 `machineStatement M t c`，
  就是白贴的：整条陈述的全部信息在 `¬ AlgebrizingSharp` 上。

  `asked_free_pack` 的证明体就是「取任意机器 + 上游的无条件 Asked」（一行）。
  审计的 `a3_generic_pack` 判断成立。

  ⚠️ 形状说明（与卡片原稿不同；卡片写明「按上游实际参数调」）：
  `Asked` 是**机器相对**的（`AlgebrizingOnAlgAsked M t c S` 里 `S` 与 `M` 分开出现），
  「任意 `¬ Sharp` 的 `S`」并不自动配得上某台机器——若 `S` 依赖无限多个 oracle 点，
  任何有限步数的 `M, t, c` 都指不住它。白送性真正成立的层级是 `S = machineStatement M t c`
  （正是被审计那两条定理的形状），所以 §1 就写在这一层。

  ## §2 造一个**不**白送的谓词

  `AskedNonvac` = `Asked` + 「`Asked` 的前提真的有见证」：存在 `0 < nbits` 与 `f`，
  使 `S (alg f)` 为真。免费包装（`topEqStatement`：`S A ↔ A = ⊤`）的 `Asked`
  恰好是**空前提**——代数 oracle 在空串上永远答 `false`，到不了 `⊤`
  （`algOracleBit_ne_top`）——于是被第二条合取项整个挡掉。

  三条结论：
  * `asked_not_imply_askedNonvac`：存在 `S` 使 `Asked` 成立、`AskedNonvac` 不成立
    （卡片要求的「差异」定理，必须有）；
  * `asked_nonvac_not_free`：更强——存在**`¬ Sharp`** 的 `S`，使**任何**
    `M, t, c` 都满足不了 `AskedNonvac`（免费包装被彻底堵死）；
  * `askedNonvac_holds`：`AskedNonvac` 本身非恒假（在 `wMachine` 上成立）。

  零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.AlgAW
import PvsNP.AlgMachineSep2
import PvsNP.AlgAskedVsSoft

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 `Asked` 是白送的

`machineStatement_algebrizingOnAlgAsked`（AlgAW §3）是无条件的：
机器在 `t` 步内的输出只依赖被问到的点。所以任何以「机器接不接受」为内容的 `S`，
`Asked` 那一项都自动成立，与 `Sharp` 无关。 -/

/-- **`Asked` 对任意机器白送**：机器命题无条件满足 `Asked`。
    证明体就是上游那一句——取任意 `M, t, c` 即可。 -/
theorem asked_is_free {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (t : ℕ)
    (c : OCfg Q Γ) :
    AlgebrizingOnAlgAsked M t c (machineStatement M t c) :=
  machineStatement_algebrizingOnAlgAsked M t c

/-- **通用包装（审计 `a3_generic_pack`）**：只要某个机器命题不 Sharp，
    整条「`Asked ∧ ¬ Sharp`」就免费得到——`Asked` 半项没有任何输入。
    换句话说：被审计定理的全部信息量 =「存在一个不 Sharp 的机器命题」。 -/
theorem asked_free_pack {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (t : ℕ)
    (c : OCfg Q Γ) (h : ¬ AlgebrizingSharp (machineStatement M t c)) :
    ∃ (Q' Γ' : Type) (_ : DecidableEq Q') (M' : OTM Q' Γ') (t' : ℕ) (c' : OCfg Q' Γ'),
      AlgebrizingOnAlgAsked M' t' c' (machineStatement M' t' c') ∧
      ¬ AlgebrizingSharp (machineStatement M' t' c') :=
  ⟨Q, Γ, inferInstance, M, t, c, machineStatement_algebrizingOnAlgAsked M t c, h⟩

/-- 白送的确切含义：`Sharp` 那半项单独决定整条陈述。
    任取机器给出 `Asked`，`¬ Sharp` 直接继承。 -/
theorem asked_free_conj {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (t : ℕ)
    (c : OCfg Q Γ) :
    (¬ AlgebrizingSharp (machineStatement M t c)) →
      (AlgebrizingOnAlgAsked M t c (machineStatement M t c) ∧
        ¬ AlgebrizingSharp (machineStatement M t c)) :=
  fun h => ⟨machineStatement_algebrizingOnAlgAsked M t c, h⟩

/-! ## §2 一个**不**白送的谓词

强化思路（卡片允许的方向之一）：不仅要求 `Asked` 成立，还要求 `Asked` 的**前提**
在某个具体参数组上真的有见证——即机器在某个代数 oracle 上确实被「喂」到了
（对 `S = machineStatement M t c` 而言，就是机器在某组 `(p, nbits, m, f)` 下接受）。

这不是「`Asked ∧ True`」：`topEqStatement`（`S A ↔ A = ⊤`）满足 `Asked`
（前提恒假，`t = 0` 下空前提成立），但**永远**没有见证——代数 oracle 到不了 `⊤`。 -/

/-- **非真空版 `Asked`**：`Asked` 成立，且 `Asked` 的前提在 `0 < nbits` 下真有见证：
    存在素数 `p` 与 `f`，使 `S` 在 `algOracleBit p nbits m f` 上为真。
    免费包装的 `Asked`（空前提）在这里一律不成立。 -/
def AskedNonvac {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ)
    (S : OracleStatement) : Prop :=
  AlgebrizingOnAlgAsked M t c S ∧
    ∃ (p nbits m : ℕ) (_ : Fact p.Prime) (f : (Fin m → Bool) → Bool),
      0 < nbits ∧ S (algOracleBit p nbits m f)

/-- `AskedNonvac` 蕴含 `Asked`（投影；说明它是强化而不是另一个方向）。 -/
theorem askedNonvac_implies_asked {Q Γ : Type} [DecidableEq Q] {M : OTM Q Γ}
    {t : ℕ} {c : OCfg Q Γ} {S : OracleStatement} (h : AskedNonvac M t c S) :
    AlgebrizingOnAlgAsked M t c S :=
  h.1

/-- **差异定理（卡片要求）**：存在 `S`，`Asked` 成立但 `AskedNonvac` 不成立。
    取 `S := topEqStatement`、`t = 0`：`Asked` 因前提恒假而空真，
    但第二条合取项要 `S (alg f)` 为真，而 `alg f ≠ ⊤`，永远办不到。 -/
theorem asked_not_imply_askedNonvac {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (c : OCfg Q Γ) :
    ∃ S : OracleStatement, AlgebrizingOnAlgAsked M 0 c S ∧ ¬ AskedNonvac M 0 c S := by
  refine ⟨topEqStatement, topEqStatement_algebrizingOnAlgAsked M c, ?_⟩
  intro h
  obtain ⟨_, p, nbits, m, hp, f, hnb, hS⟩ := h
  exact algOracleBit_ne_top p nbits m hnb f hS

/-- **不白送（最强形式）**：存在 `¬ Sharp` 的 `S`，使**任何** `M, t, c` 都
    满足不了 `AskedNonvac`。也就是说 `topEqStatement` 这一类靠空前提白拿 `Asked`
    的命题，被 `AskedNonvac` 一个不剩地挡在门外。 -/
theorem asked_nonvac_not_free :
    ∃ S : OracleStatement, ¬ AlgebrizingSharp S ∧
      ∀ (Q Γ : Type) [DecidableEq Q] (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ),
        ¬ AskedNonvac M t c S := by
  refine ⟨topEqStatement, topStatement_not_algebrizingSharp, ?_⟩
  intro Q Γ _ M t c h
  obtain ⟨_, p, nbits, m, hp, f, hnb, hS⟩ := h
  exact algOracleBit_ne_top p nbits m hnb f hS

/-- **`AskedNonvac` 非恒假**：`wMachine`（问 `wQuery`）在 `t = 1` 上满足它。
    见证就是 `AlgMachineSep2` 里那组参数 `(p, nbits, m) = (3, 2, 1)`、
    `f = 坐标投影`：该点上代数 oracle 答 `true`，机器接受。
    所以 §2 的强化不是「拿恒假换掉白送」。 -/
theorem askedNonvac_holds :
    AskedNonvac wMachine 1 wCfg (machineStatement wMachine 1 wCfg) :=
  ⟨machineStatement_algebrizingOnAlgAsked wMachine 1 wCfg,
    3, 2, 1, ⟨Nat.prime_three⟩, (fun y : Fin 1 → Bool => y 0), by norm_num,
    (wMachine_statement_iff _).mpr algOracleBit_wQuery_true⟩

#print axioms asked_is_free
#print axioms asked_free_pack
#print axioms asked_not_imply_askedNonvac
#print axioms asked_nonvac_not_free
#print axioms askedNonvac_holds

end PvsNP
