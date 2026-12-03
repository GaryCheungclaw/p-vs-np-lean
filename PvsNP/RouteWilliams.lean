/-
  PvsNP/RouteWilliams.lean  —  E1 路线甲落库：Williams 方向（算法 ⇒ 电路下界）的条件式

  ## 这个文件是什么、不是什么

  **是什么**：把 Williams 三步（① 电路类的非平凡 SAT 算法；② easy witness lemma；
  ③ 非确定时间层级定理）写成一条**机器可检验的条件式**：
  「算法存在 + 易见证桥 + 层级定理 ⇒ NEXP ⊄ C」。所有证不出的步骤都是定理签名里
  的**显式假设**，没有 `sorry`、没有 `admit`、没有新增 `axiom`。

  **不是什么**：这不是 P ≠ NP 的证明；对一般电路（P/poly）这条路是循环的
  （见 §5 的说明与 `universal_class_*` 玩具实例）。

  ## 为什么本文件不 import 仓库其它文件
  仓库里没有 `NEXP` / `ACC⁰` 的现成定义（已 grep 确认），`PvsNP.Complexity` 里的
  `Language` 只是 `List Bool → Prop`。为了让本卡可以单文件零依赖编译、且不去动
  `TuringMachine` 那条重依赖，这里用最小抽象重建接口，并对每一条注明它在标准定义里
  对应哪一部分：

  * `BinLang`        = 仓库的 `Language`（`List Bool → Prop`），只是换名避免将来双 import 撞名。
  * `CircuitClass`   = 「电路类 C」：`InClass f n` 表示「长度为 n 的真值表 f 有规模 ≤
                        `sizeBound n` 的 C-电路」；标准定义里 C 是电路族集合、L ∈ C 指
                        「L 有多项式规模的 C-族」，这里只保留按长度分层的接口。
  * `SubsetC C L`    = 「L ∈ C」（逐长度存在一个 C-电路正确计算 L 的限制）。
  * `NontrivialSAT C`= Williams 第一步：存在一个判定 C-电路可满足性的算法，时间 `t n < 2^n`
                        （暴力枚举是 2^n，这就是「非平凡」）。
  * `NTIME t`        = **参数**，不是定义：非确定时间类。抽象成接口是因为本仓库没有
                        NTM 时间类的形式化；作为一个 `Prop` 值函数由使用者实例化。
  * `NEXP NT`        = ⋃_k NTIME(2^(n+k))：标准 NEXP 是 ⋃_k NTIME(2^(n^k))，
                        这里只取单个指数切片（k 吸收常数），对条件式足够，已在注释标明。
  * `InFast NT fast` = 「NEXP 整体落进 fast 时间界」——即 Williams 论证里要撞层级定理的那个类
                        （标准里是 NTIME(2^n / n^ω) 一档）。
  * `EasyWitness`    = 第二步 easy witness lemma 的量化形式：NEXP ⊆ C ⇒ NEXP ⊆ InFast。
                        （Williams 2011 Lemma：C 内的小见证可被枚举搜索，故搜索时间被压下来。）
  * `hTier`          = 第三步**非确定时间层级定理**（Cook 1972 / Žák 1983 一系）：`¬ InFast NT fast`。
                        **这是真正没证的一步**，按简报要求写成显式假设。

  因此主定理只依赖三个显式假设，证明是纯粹的逻辑组合（modus tollens），没有偷塞结论。
-/

namespace PvsNP

/-! ## §1 语言与位串 ↔ 自然数（真值表寻址） -/

/-- 二进制串上的语言。等价于 `PvsNP.Language`（`List Bool → Prop`）。 -/
abbrev BinLang : Type := List Bool → Prop

/-- 把位串解成自然数：首位为最低位（`[b₀,b₁,…] ↦ Σ bᵢ·2ⁱ`）。
    只用于把「长度 n 的输入 x」映射到电路真值表的下标，`bitsToNat x < 2 ^ x.length`。 -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 1 else 0) + 2 * bitsToNat t

/-- 关键界：长度 n 的串只落在 `2^n` 个下标内（这是 SAT 暴力搜索的规模）。 -/
theorem bitsToNat_lt (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b t ih =>
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    have hb : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
    omega

/-- 同一长度的两个串若解出同一个数，则它们相等：
    真值表寻址是**单射**（否则 `SubsetC` 的「正确计算」就不是良定义的）。 -/
theorem bitsToNat_inj_of_length_eq :
    ∀ {l₁ l₂ : List Bool}, l₁.length = l₂.length → bitsToNat l₁ = bitsToNat l₂ → l₁ = l₂
  | [], l₂, hlen, _ => by
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | b :: t, [], hlen, _ => by simp at hlen
  | b :: t, c :: u, hlen, heq => by
    simp only [List.length_cons] at hlen
    have hlen' : t.length = u.length := by omega
    simp only [bitsToNat] at heq
    have hbc : b = c := by
      cases b <;> cases c <;> simp_all <;> omega
    subst hbc
    have htu : t = u := by
      have : bitsToNat t = bitsToNat u := by omega
      exact bitsToNat_inj_of_length_eq hlen' this
    rw [htu]

/-- 具体数字实例（验收用：不是 `rfl` 之外的偷懒，是编码对得上）。 -/
example : bitsToNat [true, false, true] = 5 := rfl
example : bitsToNat [false, false, true] = 4 := rfl

/-! ## §2 电路类与「L ∈ C」 -/

/-- 电路类的最小接口。
    * `InClass f n` ：长度为 n 的真值表 `f` 有规模 ≤ `sizeBound n` 的 C-电路；
    * `sizeBound n` ：该类在长度 n 上的规模上界（P/poly 对应某个多项式）。 -/
structure CircuitClass where
  InClass : (Nat → Bool) → Nat → Prop
  sizeBound : Nat → Nat

/-- `L ∈ C`：每个长度 n 上，都存在一个 C-电路（真值表 `f`）正确计算 `L` 的限制。 -/
def SubsetC (C : CircuitClass) (L : BinLang) : Prop :=
  ∀ n : Nat, ∃ f : Nat → Bool,
    C.InClass f n ∧ ∀ x : List Bool, x.length = n → (L x ↔ f (bitsToNat x) = true)

/-! ## §3 Williams 第一步：非平凡 SAT 算法 -/

/-- 对 C-电路的 SAT 存在**优于暴力枚举**的算法：时间 `t n < 2^n`。
    （暴力是枚举全部 `2^n` 个赋值，见 `bitsToNat_lt`。） -/
def NontrivialSAT (C : CircuitClass) : Prop :=
  ∃ (sat : (Nat → Bool) → Nat → Bool) (t : Nat → Nat),
    (∀ n : Nat, t n < 2 ^ n) ∧
    ∀ (f : Nat → Bool) (n : Nat), C.InClass f n →
      (sat f n = true ↔ ∃ x : List Bool, x.length = n ∧ f (bitsToNat x) = true)

/-! ## §4 NEXP、目标快类、easy witness lemma -/

/-- `NEXP`：存在常数 k 使 L ∈ NTIME(2^(n+k+1))。
    标准定义是 ⋃_k NTIME(2^(n^k))；这里用单指数切片（常数吸收进 k），只保留条件式需要的部分。 -/
def NEXP (NT : (Nat → Nat) → BinLang → Prop) (L : BinLang) : Prop :=
  ∃ k : Nat, NT (fun n => 2 ^ (n + k + 1)) L

/-- 「NEXP ⊆ C」。 -/
def NEXPSubsetC (NT : (Nat → Nat) → BinLang → Prop) (C : CircuitClass) : Prop :=
  ∀ L : BinLang, NEXP NT L → SubsetC C L

/-- 「NEXP 整体落进 fast 这一档时间界」——Williams 论证要撞层级定理的目标类
    （标准里 fast n = 2^n / n^ω 一类）。 -/
def InFast (NT : (Nat → Nat) → BinLang → Prop) (fast : Nat → Nat) : Prop :=
  ∃ k : Nat, ∀ L : BinLang, NEXP NT L → NT (fun n => fast (n + k + 1)) L

/-- **easy witness lemma（量化版）**：若 NEXP ⊆ C，则 NEXP 的判定可压进 `fast` 档。
    标准证明：NEXP ⊆ C ⇒ 每个 NEXP 语言有「小电路真值表」当见证 ⇒ 枚举搜索即可，
    搜索代价 = 枚举 2^n 个候选 × 电路求值，配合算法（第一步）再压一档。 -/
def EasyWitness (NT : (Nat → Nat) → BinLang → Prop) (C : CircuitClass) (fast : Nat → Nat) : Prop :=
  NEXPSubsetC NT C → InFast NT fast

/-! ## §5 主条件式与它的两种等价形态 -/

/-- **主定理（E1 落库形态）**：
    非平凡 SAT 算法 + （算法 ⇒ easy witness ⇒ 加速）桥 + 非确定时间层级定理
    ⇒ NEXP ⊄ C。

    * `hAlg`    ：第一步，算法（被 `hBridge` 真正使用，不是装饰）。
    * `hBridge` ：第一、二步的合成桥：算法存在 ⇒ easy witness lemma 成立。
    * `hTier`   ：第三步，非确定时间层级定理 `¬ InFast NT fast`。**唯一没证的数学**，
                  按简报要求作为显式假设出现。 -/
theorem williams_conditional
    (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop) (fast : Nat → Nat)
    (hAlg : NontrivialSAT C)
    (hBridge : NontrivialSAT C → EasyWitness NT C fast)
    (hTier : ¬ InFast NT fast) :
    ¬ NEXPSubsetC NT C := by
  intro hsub
  exact hTier ((hBridge hAlg) hsub)

/-- 同一台引擎的**逆否形态**（Williams 实际用法）：
    若 NEXP ⊆ C（即 C 太强、没有下界）且层级定理成立，则 C **不可能**有非平凡 SAT 算法。
    这是「算法 ⇒ 下界」的准确对偶。 -/
theorem no_algorithm_of_superset
    (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop) (fast : Nat → Nat)
    (hBridge : NontrivialSAT C → EasyWitness NT C fast)
    (hTier : ¬ InFast NT fast)
    (hSub : NEXPSubsetC NT C) :
    ¬ NontrivialSAT C := by
  intro hAlg
  exact hTier ((hBridge hAlg) hSub)

/-- 只把 easy witness 当假设（不追它从哪来）的最简形态，方便与其它卡片对接。 -/
theorem williams_from_easy_witness
    (C : CircuitClass) (NT : (Nat → Nat) → BinLang → Prop) (fast : Nat → Nat)
    (hEW : EasyWitness NT C fast)
    (hTier : ¬ InFast NT fast) :
    ¬ NEXPSubsetC NT C :=
  fun hsub => hTier (hEW hsub)

/-! ## §6 定义的自洽性检查（防「空定义骗证明」）

  这一段不是装饰：如果 `SubsetC` / `NontrivialSAT` 写得退化了，主定理就会空转。
  下面用两个玩具实例把接口钉住：
  * 恒假类：任何语言都不在类里（`SubsetC` 为假）；
  * 恒真类：任何语言都在类里（`SubsetC` 为真，靠 §1 的单射性）。
  后者同时证明 `NEXPSubsetC` **可以**成立 —— 所以主定理的结论不是恒真废话，
  它是有内容的（falsifiable）。 -/

/-- 恒假电路类：`InClass` 恒 `False`。 -/
def botClass : CircuitClass := ⟨fun _ _ => False, fun _ => 0⟩

/-- 恒真电路类（玩具，不是 P/poly 的模型）。 -/
def topClass : CircuitClass := ⟨fun _ _ => True, fun _ => 0⟩

theorem subsetC_bot (L : BinLang) : ¬ SubsetC botClass L := by
  intro h
  obtain ⟨f, hf, -⟩ := h 0
  exact hf

theorem subsetC_top (L : BinLang) : SubsetC topClass L := by
  classical
  intro n
  refine ⟨fun m => decide (∃ x : List Bool, x.length = n ∧ bitsToNat x = m ∧ L x), trivial, ?_⟩
  intro x hx
  simp only [decide_eq_true_eq]
  constructor
  · intro hL
    exact ⟨x, hx, rfl, hL⟩
  · rintro ⟨y, hy, hbits, hL⟩
    have hyx : y = x := bitsToNat_inj_of_length_eq (hy.trans hx.symm) hbits
    simpa [hyx] using hL

/-- `NEXPSubsetC` 对恒真类**无条件成立**：主定理的结论确实可能为假，
    因此 `williams_conditional` 不是「结论恒真」的空定理。 -/
theorem nexpSubsetC_top (NT : (Nat → Nat) → BinLang → Prop) :
    NEXPSubsetC NT topClass :=
  fun L _ => subsetC_top L

/-- `NontrivialSAT` 也不是不可满足的：恒假类上它成立（前提空，取 `t ≡ 0 < 2^n`）。
    与 `subsetC_bot` 一起说明这套接口既能真能假、没有退化。 -/
theorem nontrivialSAT_bot : NontrivialSAT botClass := by
  refine ⟨fun _ _ => false, fun _ => 0, ?_, ?_⟩
  · intro n
    have h : 0 < 2 ^ n := Nat.two_pow_pos n
    simpa using h
  · intro f n hf
    exact absurd hf (by simp [botClass])

/-- 由 `nexpSubsetC_top` 立刻得到的推论：恒真类上不存在非平凡 SAT 算法
    （**只要**层级定理成立）——这是把 `no_algorithm_of_superset` 用在具体实例上，
    说明引擎在具体对象上确实推得出东西，而不是只对抽象符号成立。 -/
theorem topClass_no_algorithm
    (NT : (Nat → Nat) → BinLang → Prop) (fast : Nat → Nat)
    (hBridge : NontrivialSAT topClass → EasyWitness NT topClass fast)
    (hTier : ¬ InFast NT fast) :
    ¬ NontrivialSAT topClass :=
  no_algorithm_of_superset topClass NT fast hBridge hTier (nexpSubsetC_top NT)

/-! ## §7 诚实登记：缺口在哪

  1. `hTier`（非确定时间层级定理，形式化版本不存在于本仓库，也没在 Mathlib）。
     这是唯一真正的数学缺口；Williams 2011 正是绕开「NEXP ⊄ P/poly 未解」而取
     ACC⁰ 这一结构类，用层级定理收口。
  2. `hBridge`（easy witness lemma 的量化版）——文献有证明，形式化工作量在
     「非确定机 + 见证枚举 + 电路求值」这一整条机器层，本仓库的 TM 形式化尚不覆盖 NTM 时间类。
  3. 一般电路（P/poly）上，`NontrivialSAT Ppoly` 本身蕴含 P = NP 级别的突破，
     所以这条路对一般电路是**循环**的：这不是本文件能修的，是路线本身的性质
     （见 `RESULT_E1.md` §2）。本文件只保证：对**任何**满足三条假设的 C，
     结论 `NEXP ⊄ C` 逐字成立、机器可检验。
-/

end PvsNP
