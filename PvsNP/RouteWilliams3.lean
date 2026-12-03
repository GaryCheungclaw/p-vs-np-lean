/-
  PvsNP/RouteWilliams3.lean  —  E7：Williams 路线的第三步接口（ACC⁰ SAT 算法层）

  ## 本文件要修的那个洞

  E5（`RouteWilliams2.lean`）机器验证了一件负结果：把 easy witness 读成
  「枚举电路描述 + 暴力验证」时，搜索成本是 `2^(B n) × 2^(c n)`，要压过 `2^n`
  就必须 `B n + c n + 3 ≤ n`；而多项式规模电路描述必然 `n ≤ B n`，
  所以这条读法对 ACC⁰ 这类类**定量上死掉**。E5 的结论是「差的不是技巧，
  是搜索模型」，并把唯一出路（ACC⁰ 的 SAT 算法）指了出来，但没有形式化。

  本文件补的就是那一层：**不再枚举描述**。Williams 的真实机制是

    * 非确定机**猜一个**描述 `d`（猜测不计入运行时间）；
    * 用 ACC⁰ 的 SAT 算法在 `2^m / m^k` 时间内**判定**「`tt(d)` 不是 x 的见证」
      这件事对应的电路是否可满足（`m = n^c` 是见证下标/tableau 的变量数）；
    * 总时间 `2^m/m^k + poly(n)` 仍严格小于 `2^m`，于是 `NEXP ⊆ NTIME(2^m/m^k)`，
      撞非确定时间层级定理。

  关键差别：E5 的成本里有 `2^(B n)` 这个「枚举描述」因子；这里没有。
  所以 `B n ≥ n` 的障碍在这条路线上**根本不出现** —— 这正是 Williams 能过、
  E5 的暴力读法不能过的原因。本文件把这个接口写成可编译的骨架：

    `WitnessSystem`（W 是 NEXP 的见证关系）
  + `EasyWitnessCircuits`（IKW：NEXP ⊆ C ⇒ 见证是 size ≤ Sew 的 C-电路真值表）
  + `SuccinctRefutation`（Williams 的 succinct refutation 电路构造）
  + `ACCSATAlgorithm`（C-SAT 的 sub-2^n 算法，`2^n/(n+2)^k`）
  + `GuessAndSolve`（「猜 + 判定」⇒ NTIME 的机器接口）
  + `NTMonotone`（NTIME 对时间界的单调性）
  + `NEXPTierGap`（层级定理实例）
  ⇒ `¬ NEXP ⊆ C`。

  ## 不是什么（先说不好的）

  * **没有证 `NEXP ⊄ ACC⁰`**，也没有证 P ≠ NP。
  * ACC⁰ 的语法（常数深度、AND/OR/NOT/MOD 门、组合封闭）**没有形式化**；
    `CircuitClass` 是语义占位，`Circuit` 是抽象类型。
  * 上面六条假设一条都没证：IKW、tableau 构造、SAT 算法、NTM 时间类、
    层级定理、NTIME 单调性。它们是**显式命名**的假设，不在结论里。
  * 因此这是一条**条件式骨架**：它把「Williams 还差什么」精确到六个可陈述的
    数学命题，并让它们各自的职责互不重叠（见 §8 的账）。

  ## 纪律
  零 import（纯 Lean core）、零 `sorry`、零 `admit`、零新增 `axiom`。
  单文件编译：`lake env lean PvsNP/RouteWilliams3.lean`。
-/

set_option linter.unusedVariables false

namespace PvsNP
namespace RouteWilliams3

/-! ## §1 语言、电路、可满足性 -/

/-- 二进制串上的语言。 -/
abbrev BinLang : Type := List Bool → Prop

/-- 电路类的最小**语义**接口。

    * `Circuit n`       ：n 个输入的电路（抽象类型，不规定门集）；
    * `size n c`        ：门数（规模）；
    * `eval n c x`      ：在输入串 `x`（长度应为 n）上的取值；
    * `truthTable n c`  ：真值表（长度 `2^n`），见证就是它。

    `truthTable_length` 是唯一把真值表和 `2^n` 绑在一起的字段；
    「第 i 位等于第 i 个赋值上的 eval」这条语义**没有**形式化
    （本文件的证明不需要它，见 §8）。 -/
structure CircuitClass where
  Circuit : Nat → Type
  size : (n : Nat) → Circuit n → Nat
  eval : (n : Nat) → Circuit n → List Bool → Bool
  truthTable : (n : Nat) → Circuit n → List Bool
  truthTable_length : ∀ (n : Nat) (c : Circuit n), (truthTable n c).length = 2 ^ n

/-- 电路可满足：存在一个长度正确的输入使它输出真。 -/
def Satisfiable (C : CircuitClass) (n : Nat) (c : C.Circuit n) : Prop :=
  ∃ x : List Bool, x.length = n ∧ C.eval n c x = true

/-- `L ∈ C`：每个长度上都有一个 C-电路正确计算 `L` 的限制。 -/
def SubsetC (C : CircuitClass) (L : BinLang) : Prop :=
  ∀ n : Nat, ∃ c : C.Circuit n,
    ∀ x : List Bool, x.length = n → (L x ↔ C.eval n c x = true)

/-! ## §2 NEXP、目标时间类、NTIME 单调性 -/

/-- NEXP 的单指数切片：`∃ k, NTIME(2^(n+k+1))`。 -/
def NEXP (NT : (Nat → Nat) → BinLang → Prop) (L : BinLang) : Prop :=
  ∃ k : Nat, NT (fun n => 2 ^ (n + k + 1)) L

/-- `NEXP ⊆ C`。 -/
def NEXPSubsetC (NT : (Nat → Nat) → BinLang → Prop) (C : CircuitClass) : Prop :=
  ∀ L : BinLang, NEXP NT L → SubsetC C L

/-- `NEXP ⊆ NTIME(fast)`。 -/
def InFast (NT : (Nat → Nat) → BinLang → Prop) (fast : Nat → Nat) : Prop :=
  ∀ L : BinLang, NEXP NT L → NT fast L

/-- **NTIME 单调性**（机器模型事实的接口化）：时间界变大，类只增不减。
    标准证明要给机器加一个「计时器 + 补到更长」的包装；本仓库没有 NTM 形式化，
    所以这里是显式假设，且**不提及任何下界结论**。 -/
def NTMonotone (NT : (Nat → Nat) → BinLang → Prop) : Prop :=
  ∀ (f g : Nat → Nat), (∀ n : Nat, f n ≤ g n) → ∀ L : BinLang, NT f L → NT g L

/-! ## §3 Williams 第一步：ACC⁰ 的 SAT 算法接口

  这就是 E5 缺的那一层。与 E1 的 `NontrivialSAT` 不同，这里把
  **规模门槛** 和 **时间界** 分开写清楚：

  * `sizeLimit n`：只对规模 ≤ 它的电路保证正确性（Williams 要求门槛
    至少是归约产出的 `poly(n)`）；
  * `time n ≤ 2^n / (n+2)^k`：**严格 sub-2^n**，且带一个多项式因子的节省
    （`k ≥ 1`）。这就是文献里的 `2^n / n^ω(1)` 的单档形式。

  注意：`time` 是接口声明的运行时间上界，不是从 `decide` 的定义里算出来的
  —— Lean 里没有成本模型，这一点在 §8 里明说。 -/

/-- ACC⁰（更一般地：任意电路类 C）的 SAT 算法接口。 -/
structure ACCSATAlgorithm (C : CircuitClass) where
  /-- 规模门槛：只对 `size ≤ sizeLimit n` 的电路保证正确。 -/
  sizeLimit : Nat → Nat
  /-- 运行时间（关于变量数 n 的函数）。 -/
  time : Nat → Nat
  /-- 多项式节省指数，必须 ≥ 1（否则不是 sub-2^n）。 -/
  saving : Nat
  saving_pos : 1 ≤ saving
  /-- 判定器。 -/
  decide : (n : Nat) → C.Circuit n → Bool
  /-- 正确性 + 完备性：在门槛内，`decide = true` 恰好是可满足。 -/
  correct : ∀ (n : Nat) (c : C.Circuit n), C.size n c ≤ sizeLimit n →
    (decide n c = true ↔ Satisfiable C n c)
  /-- **sub-2^n 时间界**：`time n ≤ 2^n / (n+2)^k`，`k ≥ 1`。 -/
  time_spec : ∀ n : Nat, time n ≤ 2 ^ n / (n + 2) ^ saving

/-- 接口自洽性：`time_spec` 蕴含严格的 sub-2^n 界。
    这是本文件里少数**真正被证明**的算术事实之一（不是假设）。 -/
theorem accsat_sub_two_pow {C : CircuitClass} (alg : ACCSATAlgorithm C) :
    ∀ n : Nat, alg.time n < 2 ^ n := by
  intro n
  have hden : 1 < (n + 2) ^ alg.saving := by
    refine Nat.one_lt_pow (n := alg.saving) (a := n + 2) ?_ ?_
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) alg.saving_pos)
    · exact Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 n)
  have hlt : 2 ^ n / (n + 2) ^ alg.saving < 2 ^ n :=
    Nat.div_lt_self (Nat.two_pow_pos n) hden
  have hle : alg.time n ≤ 2 ^ n / (n + 2) ^ alg.saving := alg.time_spec n
  exact Nat.lt_of_le_of_lt hle hlt

/-! ## §4 见证关系与 easy witness（IKW）层

  `WitnessSystem NT W` 只说：`W` 是 NEXP 的**可靠**见证关系（无假阳性）。
  它不谈电路、不谈时间；完备性由下面的 `EasyWitnessCircuits.short` 提供。

  `EasyWitnessCircuits C NT W m Sew` 是 IKW easy witness lemma 的电路形态：
  若 `NEXP ⊆ C`，则每个正实例都有一个见证，它是某个 **m n 个输入、
  规模 ≤ Sew n 的 C-电路**的真值表。`m n = n^c` 是 Williams 的取法。 -/

/-- `W` 是 NEXP 的**可靠**见证关系（无假阳性）。

    这里**只放可靠性**：完备性（正实例有见证）在本文件里由 `hEW.short`
    直接提供（它给出的还是小电路真值表这种更强的见证），所以不重复假设。
    假设账要最小：多写一条用不上的字段只会让条件式看起来更强、其实更弱。 -/
structure WitnessSystem (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop) : Prop where
  sound : ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n →
    (∃ w : List Bool, W n x w) → L x

/-- **量化 easy witness（电路形态，IKW）**：
    `NEXP ⊆ C` ⇒ 正实例的见证可取成小 C-电路的真值表。 -/
structure EasyWitnessCircuits (C : CircuitClass)
    (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (m Sew : Nat → Nat) : Prop where
  short : NEXPSubsetC NT C →
    ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n → L x →
      ∃ d : C.Circuit (m n),
        C.size (m n) d ≤ Sew n ∧ W n x (C.truthTable (m n) d)

/-! ## §5 Williams 的 succinct refutation（tableau 电路）

  给定输入 `x`（长度 n）和一个候选电路 `d`（m n 个输入，描述一个真值表见证），
  构造一个 **m n 个变量的 C-电路** `refute n x d`，使得

    `refute n x d` 可满足  ↔  `tt(d)` **不是** x 的见证。

  这就是「把『验证 V(x, tt(d))』压成一个小 SAT 实例」的那一步：
  tableau 的每个格子用 m n 位下标寻址，`tt(d)` 的每一位由 d 求值，
  整个电路规模 ≤ `Sr n`。**这一步隐含 C 对组合封闭**（ACC⁰ 的关键性质）——
  本文件没有把封闭性单独拿出来，而是把它折进了这个假设（见 §8）。

  写成 `∃ refute, ...` 而不是带 `refute` 字段的 structure，
  是为了让它保持 `Prop`（structure 在 `Prop` 里不能带数据字段）。 -/
def SuccinctRefutation (C : CircuitClass)
    (W : Nat → List Bool → List Bool → Prop)
    (m Sew Sr : Nat → Nat) : Prop :=
  ∃ refute : (n : Nat) → List Bool → C.Circuit (m n) → C.Circuit (m n),
    (∀ (n : Nat) (x : List Bool) (d : C.Circuit (m n)),
      C.size (m n) d ≤ Sew n → C.size (m n) (refute n x d) ≤ Sr n) ∧
    (∀ (n : Nat) (x : List Bool) (d : C.Circuit (m n)),
      Satisfiable C (m n) (refute n x d) ↔ ¬ W n x (C.truthTable (m n) d))

/-- **猜 + 判定 ⇒ NTIME**（机器模型接口）。

    若 `L x` 等价于「存在一个规模 ≤ src n 的候选 `d` 使 `P n x d`」，
    且 `dec` 在 `t n` 步内正确判定 `P`（在门槛内），
    并且「读输入 + 猜候选」的长度 `n + src n` 不超过 `t n`，
    那么 `L ∈ NTIME(t)`。

    这就是非确定机「猜一个描述，再确定性地判定」这一条标准事实。
    它**不提**电路类包含关系、**不提**任何下界结论。
    （把描述位数按门数 `src n` 粗算，忽略了真实编码的 log 因子；
      这是本接口的已知粗糙处，见 §8。） -/
def GuessAndSolve (NT : (Nat → Nat) → BinLang → Prop) (C : CircuitClass)
    (m : Nat → Nat) : Prop :=
  ∀ (t src : Nat → Nat)
    (P : (n : Nat) → List Bool → C.Circuit (m n) → Prop)
    (dec : (n : Nat) → List Bool → C.Circuit (m n) → Bool)
    (L : BinLang),
    (∀ (n : Nat) (x : List Bool), x.length = n →
      (L x ↔ ∃ d : C.Circuit (m n), C.size (m n) d ≤ src n ∧ P n x d)) →
    (∀ (n : Nat) (x : List Bool) (d : C.Circuit (m n)), x.length = n →
      C.size (m n) d ≤ src n → (dec n x d = true ↔ P n x d)) →
    (∀ n : Nat, n + src n ≤ t n) →
    NT t L

/-- **第三步要撞的层级事实**（非确定时间层级定理的实例化形态）：
    `NEXP ⊄ NTIME(2^(n^c) / (n^c+2)^k)` 对每个 `c` 和 `k ≥ 1` 成立。

    为什么这是真的（不在 Lean 里证）：NEXP 含 `NTIME(2^(n^(c+1)))`，
    而 `2^(n^c)/poly` 比 `2^(n^(c+1))` 低一个指数档，层级定理分开它们。
    本文件只把它写成显式假设 `hTier`，**没有**把它混进结论。 -/
def NEXPTierGap (NT : (Nat → Nat) → BinLang → Prop) : Prop :=
  ∀ (c k : Nat), 1 ≤ k →
    ¬ InFast NT (fun n => 2 ^ (n ^ c) / (n ^ c + 2) ^ k)

/-! ## §6 主定理：算法层 + easy witness 层 + 层级层 ⇒ 下界 -/

/-- **Williams 条件式（E7 形态）**。

    假设逐条命名、互不重叠：

    * `hW`     ：`W` 是 NEXP 的可靠见证关系（无假阳性）；
    * `hEW`    ：IKW easy witness（电路形态，`m n = n^c`）；
    * `hRed`   ：succinct refutation 电路构造；
    * `hAlg`   ：C-SAT 的 sub-2^n 算法（`2^n/(n+2)^k`）；
    * `hSize`  ：归约电路落在算法的规模门槛内；
    * `hFits`  ：读输入 + 猜描述的长度不超过算法时间；
    * `hGuess` ：猜 + 判定 ⇒ NTIME；
    * `hNTmono`：NTIME 单调性；
    * `hTier`  ：层级定理实例。

    证明里 `hAlg.time_spec`、`hEW.short`、`hRed` 的 `spec`、`hW.sound`
    都被真正使用；结论 `¬ NEXP ⊆ C` 是推出来的。 -/
theorem williams_acc0
    (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (Sew Sr : Nat → Nat)
    (hW : WitnessSystem NT W)
    (hEW : EasyWitnessCircuits C NT W (fun n => n ^ c) Sew)
    (hRed : SuccinctRefutation C W (fun n => n ^ c) Sew Sr)
    (hAlg : ACCSATAlgorithm C)
    (hSize : ∀ n : Nat, Sr n ≤ hAlg.sizeLimit (n ^ c))
    (hFits : ∀ n : Nat, n + Sew n ≤ hAlg.time (n ^ c))
    (hGuess : GuessAndSolve NT C (fun n => n ^ c))
    (hNTmono : NTMonotone NT)
    (hTier : NEXPTierGap NT) :
    ¬ NEXPSubsetC NT C := by
  classical
  intro hsub
  -- 取出 refute 电路及其两条性质
  obtain ⟨refute, hRedSize, hRedSpec⟩ := hRed
  -- 目标：把 NEXP 压进 `2^(n^c)/(n^c+2)^k`，撞层级定理
  refine absurd ?_ (hTier c hAlg.saving hAlg.saving_pos)
  intro L hL
  -- 先得到 `NEXP ⊆ NTIME(fun n => alg.time (n^c))`
  have hf : NT (fun n => hAlg.time (n ^ c)) L := by
    refine hGuess (fun n => hAlg.time (n ^ c)) Sew
      (fun n x d => ¬ Satisfiable C (n ^ c) (refute n x d))
      (fun n x d => Bool.not (hAlg.decide (n ^ c) (refute n x d))) L ?_ ?_ ?_
    · -- 成员关系 ⇔ 存在候选使 refute 电路不可满足
      intro n x hx
      constructor
      · intro hLx
        obtain ⟨d, hd, hwit⟩ := hEW.short hsub L hL n x hx hLx
        exact ⟨d, hd, fun hsat => (hRedSpec n x d).mp hsat hwit⟩
      · rintro ⟨d, hd, hnsat⟩
        have hwit : W n x (C.truthTable (n ^ c) d) := by
          apply Classical.byContradiction
          intro hcon
          exact hnsat ((hRedSpec n x d).mpr hcon)
        exact hW.sound L hL n x hx ⟨_, hwit⟩
    · -- 判定器正确：`¬decide` 等于「不可满足」
      intro n x d _ hd
      have hsz : C.size (n ^ c) (refute n x d) ≤ hAlg.sizeLimit (n ^ c) :=
        Nat.le_trans (hRedSize n x d hd) (hSize n)
      have hcor := hAlg.correct (n ^ c) (refute n x d) hsz
      cases hb : hAlg.decide (n ^ c) (refute n x d) with
      | true =>
        have hsat : Satisfiable C (n ^ c) (refute n x d) := hcor.mp hb
        simp [hsat]
      | false =>
        have hnsat : ¬ Satisfiable C (n ^ c) (refute n x d) := by
          intro hsat
          have h1 : hAlg.decide (n ^ c) (refute n x d) = true := hcor.mpr hsat
          rw [hb] at h1
          exact Bool.false_ne_true h1
        simp [hnsat]
    · -- 猜的长度装得下
      intro n
      exact hFits n
  -- 用单调性把 `alg.time (n^c)` 放大到 `2^(n^c)/(n^c+2)^k`
  exact hNTmono (fun n => hAlg.time (n ^ c))
    (fun n => 2 ^ (n ^ c) / (n ^ c + 2) ^ hAlg.saving)
    (fun n => hAlg.time_spec (n ^ c)) L hf

/-- 把 easy witness 直接当假设的最简形态（不追它从哪来）。 -/
theorem williams_acc0_from_ew
    (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (Sew Sr : Nat → Nat)
    (hW : WitnessSystem NT W)
    (hEW' : ∀ (L : BinLang), NEXP NT L → ∀ (n : Nat) (x : List Bool), x.length = n → L x →
      ∃ d : C.Circuit (n ^ c),
        C.size (n ^ c) d ≤ Sew n ∧ W n x (C.truthTable (n ^ c) d))
    (hRed : SuccinctRefutation C W (fun n => n ^ c) Sew Sr)
    (hAlg : ACCSATAlgorithm C)
    (hSize : ∀ n : Nat, Sr n ≤ hAlg.sizeLimit (n ^ c))
    (hFits : ∀ n : Nat, n + Sew n ≤ hAlg.time (n ^ c))
    (hGuess : GuessAndSolve NT C (fun n => n ^ c))
    (hNTmono : NTMonotone NT)
    (hTier : NEXPTierGap NT) :
    ¬ NEXPSubsetC NT C :=
  williams_acc0 C NT W c Sew Sr hW ⟨fun _ => hEW'⟩ hRed hAlg hSize hFits
    hGuess hNTmono hTier

/-! ## §7 把 E5 的定量障碍拧紧：输入携带型描述

  E5 的 `no_gap_of_long_descriptions` 假设了 `∀ n, n ≤ B n`（描述不短于输入），
  然后把 gap 打掉。但那一步是**假设**。本节把它变成**结论**：

  任何「描述携带输入」的机制（`w = enc x d` 且 `|x| ≤ |enc x d|`，
  例如 `enc x d = x ++ d`），其见证长度界 `B` 都自动满足 `n ≤ B n`。
  于是 E5 的 gap 前提在这类机制下**不可实例化**，且这个结论覆盖
  任意见证关系 `W` 和任意这样的编码 —— 不再只针对「poly 规模电路」。

  这就是「按描述长度计数的候选枚举，描述长度 ≥ 输入长度」的机器可检验版本。 -/

/-- 具体的「携带输入」编码：输入原样出现在描述里。 -/
def carryEnc (x d : List Bool) : List Bool := x ++ d

theorem carryEnc_length (x d : List Bool) :
    (carryEnc x d).length = x.length + d.length := by
  simp [carryEnc]

/-- 编码不缩短输入。 -/
theorem carryEnc_ge_input (x d : List Bool) :
    x.length ≤ (carryEnc x d).length := by
  simp [carryEnc]

/-- **输入携带型机制**：见证 = 「输入 + 辅助串」的编码，且编码不缩短输入。 -/
structure InputCarrying (W : Nat → List Bool → List Bool → Prop) where
  enc : List Bool → List Bool → List Bool
  enc_ge_input : ∀ (x d : List Bool), x.length ≤ (enc x d).length
  represents : ∀ {n : Nat} {x w : List Bool}, W n x w → ∃ d : List Bool, w = enc x d

/-- **核心引理**：输入携带 ⇒ 见证长度界必满足 `n ≤ B n`。
    这正是 E5 里作为假设的 `hB : ∀ n, n ≤ B n`，现在是定理。 -/
theorem input_carrying_forces_bound
    {W : Nat → List Bool → List Bool → Prop} (M : InputCarrying W)
    {n : Nat} {x w : List Bool} (hx : x.length = n) (hw : W n x w)
    {B : Nat → Nat} (hB : w.length ≤ B n) : n ≤ B n := by
  obtain ⟨d, rfl⟩ := M.represents hw
  have h := M.enc_ge_input x d
  omega

/-- 全局形态：每个长度上都有见证时，`n ≤ B n` 对所有 n 成立。 -/
theorem input_carrying_forces_bound_uniformly
    {W : Nat → List Bool → List Bool → Prop} (M : InputCarrying W)
    (hNonempty : ∀ n : Nat, ∃ (x w : List Bool), x.length = n ∧ W n x w)
    {B : Nat → Nat}
    (hB : ∀ (n : Nat) (x w : List Bool), W n x w → w.length ≤ B n) :
    ∀ n : Nat, n ≤ B n := by
  intro n
  obtain ⟨x, w, hx, hw⟩ := hNonempty n
  exact input_carrying_forces_bound M hx hw (hB n x w hw)

/-- **逐长度的不可实例化定理**：只要该长度上存在一个见证，gap 就不成立。
    没有假设 `n ≤ B n` —— 它是从机制推出来的。 -/
theorem no_gap_of_input_carrying
    {W : Nat → List Bool → List Bool → Prop} (M : InputCarrying W)
    {n : Nat} {x w : List Bool} (hx : x.length = n) (hw : W n x w)
    {B c : Nat → Nat} (hB : ∀ (w : List Bool), W n x w → w.length ≤ B n) :
    ¬ (B n + c n + 3 ≤ n) := by
  have hle : n ≤ B n := input_carrying_forces_bound M hx hw (hB w hw)
  omega

/-- 全局形态：整条 gap 前提不可满足（不需要 poly 规模假设）。 -/
theorem no_gap_uniformly_of_input_carrying
    {W : Nat → List Bool → List Bool → Prop} (M : InputCarrying W)
    (hNonempty : ∀ n : Nat, ∃ (x w : List Bool), x.length = n ∧ W n x w)
    {B c : Nat → Nat}
    (hB : ∀ (n : Nat) (x w : List Bool), W n x w → w.length ≤ B n) :
    ¬ (∀ n : Nat, B n + c n + 3 ≤ n) := by
  intro hgap
  obtain ⟨x, w, hx, hw⟩ := hNonempty 0
  exact no_gap_of_input_carrying M hx hw (fun w' hw' => hB 0 x w' hw') (hgap 0)

/-- 具体实例：`enc = x ++ d` 的机制可用（结构不是空的）。 -/
def encW : Nat → List Bool → List Bool → Prop :=
  fun _ x w => ∃ d : List Bool, w = carryEnc x d

def encInputCarrying : InputCarrying encW where
  enc := carryEnc
  enc_ge_input := carryEnc_ge_input
  represents := by
    intro n x w h
    exact h

/-- 该实例每个长度上都有见证（所以上面的定理真的能用）。 -/
theorem encW_nonempty (n : Nat) :
    ∃ (x w : List Bool), x.length = n ∧ encW n x w :=
  ⟨List.replicate n false, List.replicate n false, by simp,
    ⟨[], by simp [carryEnc]⟩⟩

/-! ## §8 防退化 / 非空性检查

  如果 `SubsetC`、`WitnessSystem`、`ACCSATAlgorithm` 写退化了，主定理就会空转。
  下面把这些接口钉住：结论可以假（`topClass` / 空 NEXP），
  各接口本身可居住（`unitSAT` / `trivRefute` / `emptyWitnessSystem`）。 -/

/-- 恒假电路类（没有电路）。 -/
abbrev botClass : CircuitClass where
  Circuit := fun _ => Empty
  size := fun _ _ => 0
  eval := fun _ c _ => nomatch c
  truthTable := fun _ c => nomatch c
  truthTable_length := fun _ c => nomatch c

/-- 把自然数 i 写成 n 位的串（只用于 `topClass` 的真值表）。 -/
def bitOf (i j : Nat) : Bool := decide (i / 2 ^ j % 2 = 1)

def bitsOfLen (i n : Nat) : List Bool :=
  (List.range n).map (fun j => bitOf i j)

/-- 恒真电路类（玩具：电路直接是语言本身；不是 P/poly 的模型）。 -/
abbrev topClass : CircuitClass where
  Circuit := fun _ => List Bool → Bool
  size := fun _ _ => 0
  eval := fun _ c x => c x
  truthTable := fun n c => (List.range (2 ^ n)).map (fun i => c (bitsOfLen i n))
  truthTable_length := by
    intro n c
    simp

/-- `topClass` 里每个语言都在（结论可以为假 ⇒ 主定理不是恒真废话）。 -/
theorem subsetC_top (L : BinLang) : SubsetC topClass L := by
  classical
  intro n
  refine ⟨fun x => decide (L x), ?_⟩
  intro x _
  simp

theorem nexpSubsetC_top (NT : (Nat → Nat) → BinLang → Prop) :
    NEXPSubsetC NT topClass :=
  fun L _ => subsetC_top L

/-- 空 NEXP：`NEXP ⊆ C` 无条件成立（结论为假）。 -/
theorem nexpSubsetC_empty (C : CircuitClass) :
    NEXPSubsetC (fun (_ : Nat → Nat) (_ : BinLang) => False) C := by
  intro L h
  obtain ⟨k, hk⟩ := h
  exact hk.elim

/-- 空 NEXP 下 `WitnessSystem` 可居住（字段空真）。 -/
theorem emptyWitnessSystem (W : Nat → List Bool → List Bool → Prop) :
    WitnessSystem (fun (_ : Nat → Nat) (_ : BinLang) => False) W where
  sound := by
    intro L h
    obtain ⟨k, hk⟩ := h
    exact hk.elim

/-- `botClass` 上 `SubsetC` 为假（`SubsetC` 不是恒真）。 -/
theorem subsetC_bot (L : BinLang) : ¬ SubsetC botClass L := by
  intro h
  obtain ⟨c, _⟩ := h 0
  exact nomatch c

/-- 单点电路类：用来证明 `ACCSATAlgorithm` 可居住。 -/
abbrev unitClass : CircuitClass where
  Circuit := fun _ => Unit
  size := fun _ _ => 0
  eval := fun _ _ _ => true
  truthTable := fun n _ => List.replicate (2 ^ n) true
  truthTable_length := by
    intro n c
    simp

/-- **`ACCSATAlgorithm` 不是空接口**：单点类上的恒真 SAT 满足全部字段
    （含 `time_spec` 和 `saving_pos`）。 -/
def unitSAT : ACCSATAlgorithm unitClass where
  sizeLimit := fun _ => 0
  time := fun _ => 0
  saving := 1
  saving_pos := Nat.le_refl 1
  decide := fun _ _ => true
  correct := by
    intro n c _
    constructor
    · intro _
      exact ⟨List.replicate n false, by simp, rfl⟩
    · intro _
      rfl
  time_spec := by
    intro n
    exact Nat.zero_le _

/-- 恒假见证关系。 -/
def falseW : Nat → List Bool → List Bool → Prop := fun _ _ _ => False

/-- **`SuccinctRefutation` 不是空接口**：恒假见证下「恒可满足的 refute 电路」
    满足 spec（可满足 ↔ 不是见证）。 -/
theorem trivRefute :
    SuccinctRefutation unitClass falseW (fun n => n) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ _ _ => (), ?_, ?_⟩
  · intro n x d _
    exact Nat.le_refl 0
  · intro n x d
    constructor
    · intro _ h
      exact h
    · intro _
      exact ⟨List.replicate n false, by simp, rfl⟩

/-- `GuessAndSolve` 在全语言 NT 下可满足（接口不矛盾）。 -/
theorem guessAndSolve_top :
    GuessAndSolve (fun (_ : Nat → Nat) (_ : BinLang) => True) unitClass
      (fun n => n) := by
  intro t src P dec L _ _ _
  trivial

/-- `NTMonotone` 在全语言 NT 下成立。 -/
theorem ntMonotone_top :
    NTMonotone (fun (_ : Nat → Nat) (_ : BinLang) => True) := by
  intro f g h L hL
  trivial

/-! ## §9 诚实登记

  1. **没有证 `NEXP ⊄ ACC⁰`**，也没有证 P ≠ NP。本文件是条件式骨架。

  2. `hTier : NEXPTierGap NT` 是非确定时间层级定理的实例（
     `NEXP ⊄ NTIME(2^(n^c)/(n^c+2)^k)`，`k ≥ 1`）。数学上真，
     但需要 NTM 层级定理 + 时间类的形式化，仓库没有。

  3. `hEW`（IKW easy witness，电路形态）没有证。文献里它需要
     `NEXP ⊆ C ⊆ P/poly`、非确定机的见证枚举、以及「小电路真值表当见证」
     这条标准引理。本文件把它写成 `EasyWitnessCircuits`，
     **不出现** `InFast` / `NTIME` / 任何下界结论。

  4. `hRed`（succinct refutation）没有证。这是 Williams 论文的核心构造
     （tableau 电路 + 随机存取下标 + 组合 `V`）。它**隐含了 C 对组合封闭**
     （ACC⁰ 的关键性质），但本文件没有把「封闭性」单独形式化 —— 这是
     一个真实的语义缺口，不是笔误。

  5. `hAlg`（ACC⁰ SAT 算法）没有证。Williams 用代数化（多项式方法 /
     低次数扩展）证明 ACC⁰ 的 SAT 有 `2^n/n^ω(1)` 算法；本文件只留下
     运行时间与正确性的**接口**，`time` 与 `decide` 之间没有成本模型，
     这是 Lean 侧的已知限制。

  6. `hGuess`（猜 + 判定 ⇒ NTIME）与 `hNTmono`（NTIME 单调性）都是
     机器模型接口。前者把「猜描述」的代价按门数粗算（忽略 log 因子），
     且直接把 `C.Circuit (m n)` 当作猜测对象 —— 真实机器得先猜描述位再解码，
     这一步（编码/解码）没有形式化；后者忽略计时器开销。两者都是标准事实，
     但都需要 NTM 形式化。

  7. `hSize` / `hFits` 是具体算术条件。在真实参数下（`Sew n = n^d`、
     `Sr n = n^(d+O(1))`、`time n = 2^n/(n+2)^k`）对大 n 成立，
     但本文件没有给出具体函数并证明它们。

  8. **相对 E5 的实质进展**：E5 的障碍是「描述长度 ≥ 输入长度」，
     它杀死了「枚举 `2^(B n)` 个描述」的搜索模型。本文件的主定理
     **没有 `2^(B n)` 这个因子** —— 描述是猜的（免费的），
     验证只跑一次 SAT 算法。所以 `B n ≥ n` 在这条路线上不构成障碍。
     这是接口形状的真实区别（E5 的四层里没有 SAT 算法这一层，E7 有）；
     但接口形状对 ≠ 接口可实现，后者仍是全部未证。

  9. **没做的**：描述编码的单射性 / 计数版（「长度 ≤ B 的描述 ≤ 2^(B+1) 个，
     故覆盖 2^n 个输入需要 B ≥ n-1」）需要 pigeonhole（Fin 基数），
     本文件只做了「携带输入 ⇒ 长度 ≥ 输入」这条更强的长度论证，
     没有做计数论证。
-/

/-! ## §10 公理自检（编译时打印） -/

#print axioms accsat_sub_two_pow
#print axioms williams_acc0
#print axioms williams_acc0_from_ew
#print axioms input_carrying_forces_bound
#print axioms input_carrying_forces_bound_uniformly
#print axioms no_gap_of_input_carrying
#print axioms no_gap_uniformly_of_input_carrying
#print axioms subsetC_top
#print axioms nexpSubsetC_empty
#print axioms subsetC_bot

end RouteWilliams3
end PvsNP
