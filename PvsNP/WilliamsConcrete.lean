/-
  PvsNP/WilliamsConcrete.lean — W3：把 Williams 骨架接到**真实电路语法**上

  ## 这一轮解决的问题

  `RouteWilliams3.williams_acc0_from_ew` 的陈述里，`Circuit` 是一个抽象字段
  `CircuitClass.Circuit : Nat → Type`，门集、求值、真值表都没有内容。
  `ACC0Concrete.lean`（commit `956c2ee`）给出了真的 `Gate n d` / `Circuit n d` /
  `eval` / `size` / `truthTable`，并把它们打包成 `toCircuitClass d`。

  本文件把两边接起来：**`williams_acc0_concrete` 的每一条电路论域
  （easy witness 的见证电路、refute 电路的输入输出、SAT 算法的判定器）
  都是 `ACC0Concrete.Circuit n d`，不再是抽象类型。**

  ## 接口差的审计（结论：差为零，且有 `rfl` 证据）

  `toCircuitClass d` 是**结构字面量**，五个字段分别定义为
  `fun n => Circuit n d`、`fun _ c => c.size`、`fun _ c x => c.eval x`、
  `fun _ c => truthTable c`、`fun _ c => truthTable_length c`。
  因此投影在具体类型上**逐点 definitionally equal**（`rfl` 可证），
  没有"差一点点"：`InterfaceGap d` 是四条逐点等式，`interfaceGap_holds` 用 `rfl` 关闭。

  ## 纪律
  只依赖 `PvsNP.ACC0Concrete`；零 `sorry` / 零 `admit` / 零新增 `axiom`。
  单文件编译：`lake env lean PvsNP/WilliamsConcrete.lean`。

  ## 不是
  没有证 `NEXP ⊄ ACC⁰`；剩下的 9 条假设逐条保留（见 `williams_acc0_concrete` 的文档）。
-/

import PvsNP.ACC0Concrete

set_option linter.unusedVariables false

namespace PvsNP
namespace WilliamsConcrete

open PvsNP.ACC0Concrete
open PvsNP.RouteWilliams3

/-! ## §1 接口差：`toCircuitClass` 与抽象接口逐点 definitionally equal -/

/-- **接口差**（本文件对"差在哪"的精确回答）。

    四条逐点等式：
    1. 类型族 `(toCircuitClass d).Circuit n = Circuit n d`；
    2. 规模 `(toCircuitClass d).size n c = c.size`；
    3. 求值 `(toCircuitClass d).eval n c x = c.eval x`；
    4. 真值表 `(toCircuitClass d).truthTable n c = truthTable c`。

    这不是假设，而是 `rfl` 可证的事实（见 `interfaceGap_holds`）。
    之所以写成 `def : Prop` 而不是 `structure`，是为了让"接口对齐"本身成为
    一条可被引用的命题，而不是散落在文档里的一句"看起来一样"。 -/
def InterfaceGap (d : Nat) : Prop :=
  (∀ n : Nat, (ACC0Concrete.toCircuitClass d).Circuit n = ACC0Concrete.Circuit n d) ∧
  (∀ (n : Nat) (c : ACC0Concrete.Circuit n d),
      (ACC0Concrete.toCircuitClass d).size n c = ACC0Concrete.Circuit.size c) ∧
  (∀ (n : Nat) (c : ACC0Concrete.Circuit n d) (x : List Bool),
      (ACC0Concrete.toCircuitClass d).eval n c x = ACC0Concrete.Circuit.eval c x) ∧
  (∀ (n : Nat) (c : ACC0Concrete.Circuit n d),
      (ACC0Concrete.toCircuitClass d).truthTable n c = ACC0Concrete.truthTable c)

/-- **接口差为零**：`toCircuitClass d` 的每个字段在具体电路上都是 `rfl` 级别相等。
    四条全部由 definitional equality 关闭，没有需要单独的桥引理。 -/
theorem interfaceGap_holds (d : Nat) : InterfaceGap d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n; rfl
  · intro n c; rfl
  · intro n c x; rfl
  · intro n c; rfl

/-- 具名形式（求值这一条最常用）：接口上的 `eval` 与直接 `Circuit.eval` 同值。 -/
theorem concrete_eval_agrees {d n : Nat} (c : ACC0Concrete.Circuit n d) (x : List Bool) :
    (ACC0Concrete.toCircuitClass d).eval n c x = ACC0Concrete.Circuit.eval c x := rfl

/-- 具名形式（规模这一条）。 -/
theorem concrete_size_agrees {d n : Nat} (c : ACC0Concrete.Circuit n d) :
    (ACC0Concrete.toCircuitClass d).size n c = ACC0Concrete.Circuit.size c := rfl

/-- 具名形式（真值表这一条）。 -/
theorem concrete_truthTable_agrees {d n : Nat} (c : ACC0Concrete.Circuit n d) :
    (ACC0Concrete.toCircuitClass d).truthTable n c = ACC0Concrete.truthTable c := rfl

/-! ## §2 SAT 算法的具体形态 + 到抽象接口的桥

  `ACCSATAlgorithm` 的 `decide` 字段签名是 `(n) → C.Circuit n → Bool`。
  在 `C = toCircuitClass d` 上，这就是 `(n) → Circuit n d → Bool`
  （definitionally）。下面的结构把签名直接写成真实电路，桥接是结构字面量。 -/

/-- **具体电路上的 ACC⁰-SAT 算法接口**：判定器吃 `ACC0Concrete.Circuit n d`。 -/
structure ConcreteACCSATAlgorithm (d : Nat) where
  /-- 规模门槛：只对 `size ≤ sizeLimit n` 的电路保证正确。 -/
  sizeLimit : Nat → Nat
  /-- 运行时间（关于变量数 n 的函数）。 -/
  time : Nat → Nat
  /-- 多项式节省指数，`≥ 1`。 -/
  saving : Nat
  saving_pos : 1 ≤ saving
  /-- 判定器：输入是**真电路**，不是抽象类型。 -/
  decide : (n : Nat) → ACC0Concrete.Circuit n d → Bool
  /-- 正确性：门槛内 `decide = true` 恰是可满足（`Satisfiable` 里的 `eval` 走接口，
      与 `Circuit.eval` 逐点相等，见 §1）。 -/
  correct : ∀ (n : Nat) (c : ACC0Concrete.Circuit n d),
    ACC0Concrete.Circuit.size c ≤ sizeLimit n →
    (decide n c = true ↔ Satisfiable (ACC0Concrete.toCircuitClass d) n c)
  /-- sub-2^n 时间界：`time n ≤ 2^n / (n+2)^k`。 -/
  time_spec : ∀ n : Nat, time n ≤ 2 ^ n / (n + 2) ^ saving

/-- 具体接口 ⇒ 抽象接口（字段逐个是 defeq，桥不需要引理）。 -/
def ConcreteACCSATAlgorithm.toAbstract {d : Nat} (A : ConcreteACCSATAlgorithm d) :
    ACCSATAlgorithm (ACC0Concrete.toCircuitClass d) where
  sizeLimit := A.sizeLimit
  time := A.time
  saving := A.saving
  saving_pos := A.saving_pos
  decide := A.decide
  correct := A.correct
  time_spec := A.time_spec

/-! ## §3 succinct refutation 的具体形态 + 桥 -/

/-- **把 `SuccinctRefutation` 写成真电路版本**：
    `refute` 吃、吐都是 `ACC0Concrete.Circuit (m n) d`。

    与抽象版的唯一差别是"类型名怎么写"，两边 Prop definitionally equal
    （`succinctRefutation_bridge` 双向用 `exact` 关闭）。 -/
def SuccinctRefutationConcrete (d : Nat)
    (W : Nat → List Bool → List Bool → Prop)
    (m Sew Sr : Nat → Nat) : Prop :=
  ∃ refute : (n : Nat) → List Bool → ACC0Concrete.Circuit (m n) d →
      ACC0Concrete.Circuit (m n) d,
    (∀ (n : Nat) (x : List Bool) (e : ACC0Concrete.Circuit (m n) d),
      ACC0Concrete.Circuit.size e ≤ Sew n →
        ACC0Concrete.Circuit.size (refute n x e) ≤ Sr n) ∧
    (∀ (n : Nat) (x : List Bool) (e : ACC0Concrete.Circuit (m n) d),
      Satisfiable (ACC0Concrete.toCircuitClass d) (m n) (refute n x e) ↔
        ¬ W n x (ACC0Concrete.truthTable e))

/-- **桥**：抽象版与具体版是同一个 Prop（definitional equality）。 -/
theorem succinctRefutation_bridge (d : Nat)
    (W : Nat → List Bool → List Bool → Prop) (m Sew Sr : Nat → Nat) :
    SuccinctRefutation (ACC0Concrete.toCircuitClass d) W m Sew Sr ↔
      SuccinctRefutationConcrete d W m Sew Sr := by
  unfold SuccinctRefutation SuccinctRefutationConcrete
  constructor
  · rintro ⟨refute, h1, h2⟩
    exact ⟨refute, h1, h2⟩
  · rintro ⟨refute, h1, h2⟩
    exact ⟨refute, h1, h2⟩

/-! ## §4 主定理：真电路陈述的 Williams（ACC⁰ SAT 算法 ⇒ ¬ NEXP ⊆ ACC⁰） -/

/-- **Williams（具体电路形态）**。

    与 `RouteWilliams3.williams_acc0_from_ew` 逐字对应，只把其中的电路论域换成
    `ACC0Concrete.Circuit · d`：

    * `hW`     ：`W` 是 NEXP 的可靠见证关系（无假阳性）；
    * `hEW'`   ：easy witness（电路形态）：正实例的见证是 `Circuit (n^c) d` 的真值表；
    * `hRed`   ：succinct refutation，`refute` 是**真电路 → 真电路**；
    * `hAlg`   ：`Circuit n d` 上的 sub-2^n SAT 算法（`decide` 吃真电路）；
    * `hSize`  ：归约电路规模落进门槛；
    * `hFits`  ：读输入 + 猜描述装进运行时间；
    * `hGuess` ：猜 + 判定 ⇒ NTIME（唯一还以 `toCircuitClass d` 出现的假设，
                 因为它是对 `C.Circuit` 量化的一阶命题，内部电路同样已是真电路）；
    * `hNTmono`：NTIME 单调性；
    * `hTier`  ：非确定时间层级实例。

    结论：`¬ NEXP ⊆ ACC⁰(d)`，其中 `ACC⁰(d)` 就是 `toCircuitClass d`。 -/
theorem williams_acc0_concrete
    (d : Nat) (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (Sew Sr : Nat → Nat)
    (hW : WitnessSystem NT W)
    (hEW' : ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n → L x →
      ∃ e : ACC0Concrete.Circuit (n ^ c) d,
        ACC0Concrete.Circuit.size e ≤ Sew n ∧ W n x (ACC0Concrete.truthTable e))
    (hRed : SuccinctRefutationConcrete d W (fun n : Nat => n ^ c) Sew Sr)
    (hAlg : ConcreteACCSATAlgorithm d)
    (hSize : ∀ n : Nat, Sr n ≤ hAlg.sizeLimit (n ^ c))
    (hFits : ∀ n : Nat, n + Sew n ≤ hAlg.time (n ^ c))
    (hGuess : GuessAndSolve NT (ACC0Concrete.toCircuitClass d) (fun n : Nat => n ^ c))
    (hNTmono : NTMonotone NT)
    (hTier : NEXPTierGap NT) :
    ¬ NEXPSubsetC NT (ACC0Concrete.toCircuitClass d) :=
  williams_acc0_from_ew (ACC0Concrete.toCircuitClass d) NT W c Sew Sr
    hW hEW'
    ((succinctRefutation_bridge d W (fun n : Nat => n ^ c) Sew Sr).mpr hRed)
    hAlg.toAbstract hSize hFits hGuess hNTmono hTier

/-- 只把 `hAlg` 留在抽象接口上的版本（`ACCSATAlgorithm (toCircuitClass d)`），
    便于和 `RouteWilliams3` / `WilliamsEngine` 那边已有的接口实例直接对接。
    其余电路论域仍然全是真电路。 -/
theorem williams_acc0_concrete_of_abstract
    (d : Nat) (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (Sew Sr : Nat → Nat)
    (hW : WitnessSystem NT W)
    (hEW' : ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n → L x →
      ∃ e : ACC0Concrete.Circuit (n ^ c) d,
        ACC0Concrete.Circuit.size e ≤ Sew n ∧ W n x (ACC0Concrete.truthTable e))
    (hRed : SuccinctRefutationConcrete d W (fun n : Nat => n ^ c) Sew Sr)
    (hAlg : ACCSATAlgorithm (ACC0Concrete.toCircuitClass d))
    (hSize : ∀ n : Nat, Sr n ≤ hAlg.sizeLimit (n ^ c))
    (hFits : ∀ n : Nat, n + Sew n ≤ hAlg.time (n ^ c))
    (hGuess : GuessAndSolve NT (ACC0Concrete.toCircuitClass d) (fun n : Nat => n ^ c))
    (hNTmono : NTMonotone NT)
    (hTier : NEXPTierGap NT) :
    ¬ NEXPSubsetC NT (ACC0Concrete.toCircuitClass d) :=
  williams_acc0_from_ew (ACC0Concrete.toCircuitClass d) NT W c Sew Sr
    hW hEW'
    ((succinctRefutation_bridge d W (fun n : Nat => n ^ c) Sew Sr).mpr hRed)
    hAlg hSize hFits hGuess hNTmono hTier

/-! ## §5 `#eval` 实测：接口 `eval` 与直接 `eval` 同值（真电路，n = 2 的 XNOR） -/

/-- 接口求值与直接求值，在 n = 2、输入 `[true, false]` 上逐值比较。 -/
def evalMainPath : Bool :=
  (ACC0Concrete.toCircuitClass 2).eval 2 ACC0Concrete.xnorCircuit [true, false]

/-- 直接求值（对照组）。 -/
def evalDirect : Bool :=
  ACC0Concrete.Circuit.eval ACC0Concrete.xnorCircuit [true, false]

/-- 全部 4 个输入上两路求值一致。 -/
def evalAllAgree : Bool :=
  (List.finRange 4).all (fun i =>
    let x := PvsNP.BitsOfN.bitsOf 2 i.val
    (ACC0Concrete.toCircuitClass 2).eval 2 ACC0Concrete.xnorCircuit x ==
      ACC0Concrete.Circuit.eval ACC0Concrete.xnorCircuit x)

/-- 真值表两路一致（含长度 4）。 -/
def truthTableAgree : Bool :=
  (ACC0Concrete.toCircuitClass 2).truthTable 2 ACC0Concrete.xnorCircuit ==
    ACC0Concrete.truthTable ACC0Concrete.xnorCircuit

#eval evalMainPath            -- 期望：false（输入 [true,false] 上 XNOR = false）
#eval evalDirect              -- 期望：false
#eval evalAllAgree            -- 期望：true（4 个输入全部一致）
#eval truthTableAgree         -- 期望：true
#eval (ACC0Concrete.truthTable ACC0Concrete.xnorCircuit)  -- 期望：[true, false, false, true]
#eval ((ACC0Concrete.toCircuitClass 2).truthTable 2 ACC0Concrete.xnorCircuit)  -- 同上
#eval (ACC0Concrete.xnorCircuit.size, ACC0Concrete.xnorCircuit.depth)  -- 期望：(7, 3)

/-- 定理级对照：接口真值表与具体真值表**逐位相等**（`rfl`，不是 `simp`）。 -/
theorem xnor_truthTable_rfl :
    (ACC0Concrete.toCircuitClass 2).truthTable 2 ACC0Concrete.xnorCircuit =
      ACC0Concrete.truthTable ACC0Concrete.xnorCircuit := rfl

/-- 非空性：§1 的接口差命题在具体电路上有真实例（不是空真的假接口）。 -/
example : Nonempty (ACC0Concrete.Circuit 2 2) := ⟨ACC0Concrete.xnorCircuit⟩

/-- 具体电路形态的 SAT 接口/主定理不是"没有电路"的空壳：
    `Circuit 2 2` 至少有 `xnorCircuit`，且 `size = 7` 是可算的具体数。 -/
example : (ACC0Concrete.toCircuitClass 2).size 2 ACC0Concrete.xnorCircuit = 7 := rfl

end WilliamsConcrete
end PvsNP
