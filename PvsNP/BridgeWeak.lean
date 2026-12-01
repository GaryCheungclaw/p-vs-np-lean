/-
S2-N54 · 弱判定桥：桥真正吃的东西比 `DecidesInTime` 少得多

## 这个文件干什么

审计（`AUDIT_假设账.md` §B-1 / §B-2）实测：`polyTimeBridge_closed` 的 `hdec`
只被用在「长度 `2^n` 的真值表输入、在 `p.eval (2^n)` 步这一刻的状态」上，
**停机那一半从未进入证明**（`closedDag_eval_state` 只模拟 `T` 步，停机由保持层无条件保持）。

于是这里把这个事实落成定理，把头条假设真正收紧：

* §1 弱判定 `WeakDecidesInTime`：只对真值表输入、只在这一步上要求「状态 = accept ↔ 隶属」。
* §2 弱版桥 `polyTimeBridge_closed_weak` / `polyTimeBridge_closed_exists_weak`
     （证明体照抄 `BridgeClosed`，只换 `closedDag_eval` → `closedDag_eval_weak`）。
* §3 弱版头条 `no_natural_property_dag_closed_weak`：
     **陈述真的变了** —— 构造性条件从 `L ∈ P` 换成 `ConstructiveWeak`
     （只要有一个对真值表算对的机器，不要求它是判定器、不要求它在别处停机）。
     另给关系定理 `NaturalAgainstPPoly → NaturalAgainstPPolyWeak`，
     以及用它复证旧头条的 `no_natural_property_dag_closed_via_weak`。

`ConstructiveWeak` 里的机器直接取 `TM (Fin k) (Fin m)` 形：任何有限机器的判定器
都能经上游 `decidesInTime_finMachine` 搬到这个形状，所以「`L ∈ P` ⇒ 弱构造性」照常成立；
这样处理只是免去一条 `WeakDecidesInTime` 自身的换名字搬运（那部分已在 `BridgeClosed` 对
`DecidesInTime` 证过，这里不需要弱版）。

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.BridgeClosed

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace PvsNP.BridgeOpen

open PvsNP.Natural
open Classical
open Polynomial

/-! ## §1 弱判定：只要真值表那一步算对 -/

/-- **弱版判定**：只要求对「长度 `2^n` 的真值表输入」，在 `T (2^n)` 步这一刻，
    状态是否为 `accept` 与隶属关系一致。**不要求停机，不要求其他输入。**

    形状照抄审计 §B-1（`(M.run (p.eval (2^n)) (M.init (List.ofFn v))).state = M.accept`），
    这里把 `p.eval` 抽成一般的 `T : ℕ → ℕ`，代入 `T := fun n => p.eval n` 即得原形。 -/
def WeakDecidesInTime {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (L : Language)
    (T : ℕ → ℕ) : Prop :=
  ∀ n (v : Fin (2 ^ n) → Bool),
    (M.run (T (2 ^ n)) (M.init (List.ofFn v))).state = M.accept ↔ List.ofFn v ∈ L

/-- `DecidesInTime` ⇒ `WeakDecidesInTime`（丢弃停机那一半，只取 `2^n` 长度输入）。 -/
theorem weakDecidesInTime_of_decidesInTime {Q Γ : Type} [DecidableEq Q]
    (M : TM Q Γ) (L : Language) (T : ℕ → ℕ) (h : DecidesInTime M L T) :
    WeakDecidesInTime M L T := by
  intro n v
  have h2 := (h (List.ofFn v)).2
  have hlen : (List.ofFn v).length = 2 ^ n := by simp
  rw [hlen] at h2
  simpa only [TM.acceptsAt] using h2

/-- 弱版多项式时间：`T` 是某个多项式的值。 -/
def WeakPolyTimeDecides {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (L : Language) : Prop :=
  ∃ p : ℕ[X], WeakDecidesInTime M L (fun n => p.eval n)

/-! ## §2 弱版桥 -/

/-- **收口 DAG 的语义（弱版）**：证明体与 `BridgeClosed.closedDag_eval` 逐字相同，
只是 `hdec` 的消费点换成弱版（`T (2^n) = p.eval (2^n)` 正好对上）。 -/
theorem closedDag_eval_weak (p : ℕ[X]) (k m : ℕ) (M : TM (Fin k) (Fin m)) (L : Language)
    (hdec : WeakDecidesInTime M L (fun n => p.eval n)) (n : ℕ) (v : Fin (2 ^ n) → Bool) :
    (PvsNP.BridgeClosed.closedDag p k m M n).eval (PvsNP.DagModel.Dag.extend v)
      = some (decide (List.ofFn v ∈ L)) := by
  classical
  rw [PvsNP.BridgeClosed.closedDag_eval_state]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_iff]
  exact hdec n v

/-- **桥（弱判定版）**：`DecidesInTime` 换成 `WeakDecidesInTime`，结论不变。
证明体 = `polyTimeBridge_closed`，`closedDag_eval` → `closedDag_eval_weak`。 -/
theorem polyTimeBridge_closed_weak (C : Property) (L : Language) (k m : ℕ)
    (M : TM (Fin k) (Fin m)) (p : ℕ[X])
    (hdec : WeakDecidesInTime M L (fun n => p.eval n))
    (hC : ∀ n (f : PvsNP.Natural.BoolFn n), truthTable f ∈ L ↔ f ∈ C n)
    (K : ℕ)
    (hK : ∀ n, 20000 * (((p.eval (2 ^ n) + 1) * (k + 1) * (m + 1)) ^ 5)
        * (p.eval (2 ^ n) + 1) ≤ (2 ^ n) ^ K + K) :
    PolyTimeBridge C K := by
  intro n
  classical
  refine ⟨PvsNP.BridgeClosed.closedDag p k m M n, ?_, ?_⟩
  · exact le_trans (PvsNP.BridgeClosed.closedDag_size_le p k m M n) (hK n)
  · intro v
    show (PvsNP.BridgeClosed.closedDag p k m M n).evalFin v = some (testFn C n v)
    rw [PvsNP.DagModel.Dag.evalFin, closedDag_eval_weak p k m M L hdec n v]
    congr 1
    rw [PvsNP.Natural.testFn_eq_decider_list hC n v]

/-- **桥（弱判定、零假设版）**：`K` 由 `PolyGrowth.hK_holds` 显式给出。 -/
theorem polyTimeBridge_closed_exists_weak (C : Property) (L : Language) (k m : ℕ)
    (M : TM (Fin k) (Fin m)) (p : ℕ[X])
    (hdec : WeakDecidesInTime M L (fun n => p.eval n))
    (hC : ∀ n (f : PvsNP.Natural.BoolFn n), truthTable f ∈ L ↔ f ∈ C n) :
    ∃ K : ℕ, PolyTimeBridge C K := by
  obtain ⟨K, hK⟩ := PvsNP.PolyGrowth.hK_holds p k m
  exact ⟨K, polyTimeBridge_closed_weak C L k m M p hdec hC K hK⟩

/-! ## §3 弱版头条：构造性只要求「真值表算对」

**陈述真的变了**：`Constructive`（`∃ L ∈ P, ...`）换成 `ConstructiveWeak`
（存在一台 `Fin` 形状的机器，只对 `2^n` 长度真值表输入、在 `p.eval (2^n)` 步算对隶属；
不要求它是判定器，不要求任何别处停机）。这与 `Large` / `UsefulAgainstPPoly` 组合成
`NaturalAgainstPPolyWeak`，并给出 `NaturalAgainstPPoly → NaturalAgainstPPolyWeak`
（转换用上游 `decidesInTime_finMachine` + `weakDecidesInTime_of_decidesInTime`）。 -/

/-- **弱构造性**：真值表隶属由一个「只对真值表算对」的机器判定（不要求 `L ∈ P`）。 -/
def ConstructiveWeak (C : Property) : Prop :=
  ∃ (L : Language) (k m : ℕ) (M : TM (Fin k) (Fin m)) (p : ℕ[X]),
    WeakDecidesInTime M L (fun n => p.eval n) ∧
    ∀ n (f : BoolFn n), truthTable f ∈ L ↔ f ∈ C n

/-- 弱版自然性质：构造性取 `ConstructiveWeak`，其余两件不变。 -/
def NaturalAgainstPPolyWeak (C : Property) : Prop :=
  ConstructiveWeak C ∧ Large C ∧ UsefulAgainstPPoly C

/-- `Constructive` ⇒ `ConstructiveWeak`（判定器当然算对那一处；停机那半丢掉了）。 -/
theorem constructiveWeak_of_constructive {C : Property} (h : Constructive C) :
    ConstructiveWeak C := by
  obtain ⟨L, hLP, hC⟩ := h
  obtain ⟨Q, Γ, hQfin, hQdec, hΓfin, M, hPM⟩ := hLP
  letI := hQfin
  letI := hQdec
  letI := hΓfin
  obtain ⟨p, hdec⟩ := hPM
  classical
  exact ⟨L, Fintype.card Q, Fintype.card Γ, PvsNP.BridgeClosed.finMachine M, p,
    weakDecidesInTime_of_decidesInTime _
      L (fun n => p.eval n) (PvsNP.BridgeClosed.decidesInTime_finMachine M L _ hdec),
    hC⟩

/-- `NaturalAgainstPPoly` ⇒ `NaturalAgainstPPolyWeak`（只有构造性那一件变弱）。 -/
theorem naturalAgainstPPolyWeak_of {C : Property} (h : NaturalAgainstPPoly C) :
    NaturalAgainstPPolyWeak C :=
  ⟨constructiveWeak_of_constructive h.1, h.2.1, h.2.2⟩

/-- **自然证明屏障（弱判定版）**：构造性只要「真值表算对」，塌缩照样发生。

内部与 `no_natural_property_dag_closed` 同一路径：从 `ConstructiveWeak` 拆出机器，
`§2` 直接给 `∃ K, PolyTimeBridge C K`（机器已是 `Fin` 形状，无需再搬）；
`Large` 的常数 `c₀` 与 `K+1` 对齐到 `c*`，`hsec` 取在 `n₀ = 1`（比旧版的 `0` 更弱），
最后交给 `no_natural_proof_dag`。 -/
theorem no_natural_property_dag_closed_weak (C : Property) (hNat : NaturalAgainstPPolyWeak C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1) (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  obtain ⟨L, k, m, M, p, hdec, hC⟩ := hNat.1
  obtain ⟨K, hbridge⟩ := polyTimeBridge_closed_exists_weak C L k m M p hdec hC
  obtain ⟨c₀, n₀, hL₀⟩ := hNat.2.1
  -- 对齐常数：`c* = max c₀ (K+1)`；门槛：`n₁ = max n₀ 1`
  have hc : c₀ ≤ max c₀ (K + 1) := le_max_left _ _
  have hkc : K + 1 ≤ max c₀ (K + 1) := le_max_right _ _
  have hn : 1 ≤ max n₀ 1 := le_max_right _ _
  have hL₁ : ∀ n ≥ max n₀ 1,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ ((max c₀ (K + 1)) * n) :=
    fun n hn' => large_at_bigger_c hL₀ hc n (le_trans (le_max_left _ _) hn')
  have hsec₁ : SecureAgainstSmallDag C (max c₀ (K + 1)) (max n₀ 1) :=
    SecureAgainstSmallDag.mono (hsec (max c₀ (K + 1))) hn
  have hbridge₁ : TestHasSmallDag C (max c₀ (K + 1)) :=
    TestHasSmallDag.mono hkc (testHasSmallDag_of_polyBridge C K hbridge
      (PvsNP.BridgeClosed.hasDagCircuitOfSize_testFn_zero C))
  exact no_natural_proof_dag C hL₁ hbridge₁ hsec₁ hNat.2.2 F hF

/-- 用弱版头条复证旧口径：`NaturalAgainstPPoly` 的原头条（这里取更弱的 `hsec` 门槛 `n₀ = 1`）。 -/
theorem no_natural_property_dag_closed_via_weak (C : Property) (hNat : NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1) (F : BoolSeq) (hF : F ∈ PPoly) : False :=
  no_natural_property_dag_closed_weak C (naturalAgainstPPolyWeak_of hNat) hsec F hF

end PvsNP.BridgeOpen

/-! ## 公理审计 -/

#print axioms PvsNP.BridgeOpen.weakDecidesInTime_of_decidesInTime
#print axioms PvsNP.BridgeOpen.closedDag_eval_weak
#print axioms PvsNP.BridgeOpen.polyTimeBridge_closed_weak
#print axioms PvsNP.BridgeOpen.polyTimeBridge_closed_exists_weak
#print axioms PvsNP.BridgeOpen.constructiveWeak_of_constructive
#print axioms PvsNP.BridgeOpen.naturalAgainstPPolyWeak_of
#print axioms PvsNP.BridgeOpen.no_natural_property_dag_closed_weak
#print axioms PvsNP.BridgeOpen.no_natural_property_dag_closed_via_weak
