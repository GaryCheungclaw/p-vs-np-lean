/-
  PvsNP/HakenSpaceV4.lean — 把 SpaceV3 的 `hB` 消掉，并把 `B` 的口径改成 `2^n·3^(v-n)`

  ## 0. 为什么 `3^(v-n)` 不够（`B` 的口径）

  迭代下界用的宽阈值是 `W = n-1`（把残余归约为 `php (n-1)` 那一步）。在这个口径下，
  一条**宽 n** 的子句即使有 1 个变元被赋值，限制后宽度仍是 `n-1 ≥ W`，照样算「存活」：

  * 全部 `n` 个变元未定：`3^(v-n)` 条；
  * 恰有 1 个变元被赋值（n 个位置 × 2 种极性）：`2n·3^(v-n-1)` 条。

  合计 `(1 + 2n/3)·3^(v-n)`，`3^(v-n)` **装不下**（n = 8 时是 `1+2n = 17` 个单位）。
  正确的统一上界取 `B = 2^n · 3^(v-n)`（n ≥ 5 时 `1+2n ≤ 2^n`）。

  证明用的是一条更松但仍够用的计数：宽存留 ⇒ 被赋值的子句变元至多 1 个 ⇒
  `wideSet ⊆ ⋃_{x∈S} {S\{x} 上全未定}`，逐项 `3^(v-|S|+1)`，总计 `n·3^(v-n+1) = 3n·3^(v-n) ≤ 2^n·3^(v-n)`（`3n ≤ 2^n`，n ≥ 4）。

  与之配套的 `hcard` 变成 `4·2^n·3^(v-n)·2^(n/4) ≤ 3^v`，等价于
  `4·2^n·2^(n/4) ≤ 3^n`；`n = 4k` 时即 `4·2^(5k) ≤ 3^(4k)`（`HakenIterate` 已有）。

  ## 1. 为什么必须换族才谈得上 `hB`

  SpaceV3 的族是 `(Fin (n(n+1)) → RV) × (Fin (n+1) → RV)`，经
  `HakenNoDropCount.toPartial`（只给 `phpVar` **像**上的坐标赋值，不是区间 `[0,v)`）
  铺成 `Partial`；`WideSetCount` 的计数却是对「窗口 `[0,v)` 三值全自由」的族算的。
  两族不同 ⇒ 计数不可通用。本文件改用**同一族** `ι = Fin (3^v)`、`ρ = WideSetCount.rhoOf`，
  于是 `hB` 由 §5 在本文件证掉（不再作为假设），`hno` 由 §3 重算。

  ## 2. 诚实的剩余缺口：两处「正常形」+ 一处 `hnotbad`

  * `hvars`：`π` 每条子句每个变元都 `< v`；
  * `hwidth`：`π` 每条子句宽 `≤ n`；
  * `hnotbad`：`¬ BadBound n ρ₀ (n-1) π ρ`（坏集不满员，W = n-1）。

  前两条**不能**从 `IsRefutation π (php n)` 直接推：`ResStep.Legal` 只要求
  `out ⊇ resolventLits`（允许 weakening），反驳可以塞越窗变元、或把结论句加宽；
  这两类子句的 `wideSet` 都超过 `B`，所以「对任意反驳成立」的 `hB` 是假命题，
  能证的只是「无 weakening 的标准反驳」上的 `hB`（Haken/BW 反驳都可规范成此形）。

  `hnotbad` **不是**「全族都坏」的自动事实：`BadBound` 说坏集满员，`¬BadBound`
  说存在一条限制既让 μ 严格降、又把每条子句打到宽 `< n-1`。这正是 Haken 迭代 /
  单发论证要证的那一步（§3–§5 只给坏集**上界**，不给「上界 < 全族」）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`；只读 import 三个既有文件；只写本文件。
-/
import PvsNP.HakenSpaceV3
import PvsNP.HakenWideSetCount
import PvsNP.HakenEncode

set_option linter.unusedVariables false

namespace PvsNP.HakenSpaceV4

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure
open PvsNP.HakenWideSetCount (toPartialV)
open PvsNP.ResolutionWidth (clauseWidth clauseVars)
open PvsNP.ResolutionRestriction (restrictClause mem_restrictClause)
open PvsNP.HakenSurvival (RV)

/-! ## §1 窗口、族、变元编号 -/

/-- 窗口宽度：`v = (n+1)^2`（与 `HakenEncode.vOf` 同一定义，`WideSetCount` 用的也是它）。 -/
abbrev vOf (n : ℕ) : ℕ := PvsNP.HakenEncode.vOf n

/-- 全窗口限制族 `Fin (3^v)`（与 `HakenWideSetCount.rhoOf` 的指标同一型）。 -/
abbrev iotaOf4 (n : ℕ) : Type := Fin (3 ^ vOf n)

/-- 标准限制族：第 `i` 个三值串铺成的 `Partial`。 -/
noncomputable abbrev rhoOf4 (n : ℕ) : iotaOf4 n → Partial :=
  PvsNP.HakenWideSetCount.rhoOf n

theorem vOf_eq_sq (n : ℕ) : vOf n = (n + 1) ^ 2 := by
  simp [vOf, PvsNP.HakenEncode.vOf]

theorem le_vOf4 (n : ℕ) : n ≤ vOf n := by
  have hv : vOf n = (n + 1) ^ 2 := vOf_eq_sq n
  rw [hv]
  have h : n + 1 ≤ (n + 1) ^ 2 := by
    rw [pow_two]
    calc n + 1 = (n + 1) * 1 := by ring
      _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem vOf_eq_vars (n : ℕ) : vOf n = n * (n + 1) + (n + 1) := by
  have hv : vOf n = (n + 1) ^ 2 := vOf_eq_sq n
  rw [hv]; ring

theorem vOf_sub_vars (n : ℕ) : vOf n - n * (n + 1) = n + 1 := by
  rw [vOf_eq_vars, Nat.add_sub_cancel_left]

/-- `Fin (n(n+1))`（洞 × 鸽子）编号的变元，落在 `Fin v` 窗口里。 -/
noncomputable def varFin (n : ℕ) (x : Fin (n * (n + 1))) : Fin (vOf n) :=
  ⟨PvsNP.HakenNoDropCount.varOf x, by
    have hp : (PvsNP.HakenNoDropCount.pairOf x).2.val < n + 1 :=
      (PvsNP.HakenNoDropCount.pairOf x).2.isLt
    have hh : (PvsNP.HakenNoDropCount.pairOf x).1.val < n :=
      (PvsNP.HakenNoDropCount.pairOf x).1.isLt
    have h := PvsNP.HakenEncode.phpVar_lt_vOf
      (p := (PvsNP.HakenNoDropCount.pairOf x).2.val)
      (h := (PvsNP.HakenNoDropCount.pairOf x).1.val) (n := n) hp hh
    simpa [PvsNP.HakenNoDropCount.varOf, vOf, PvsNP.HakenEncode.vOf] using h⟩

theorem varFin_injective (n : ℕ) : Function.Injective (varFin n) := by
  intro x y hxy
  have hval : PvsNP.HakenNoDropCount.varOf x = PvsNP.HakenNoDropCount.varOf y :=
    show _ = _ from congrArg Fin.val hxy
  exact PvsNP.HakenNoDropCount.varOf_injective hval

/-! ## §2 noDrop 的语义桥（`→` 族具体形态 → 「没有 phpVar 取 some true」） -/

/-- `μ` 满值 ⇔ 没有鸽子被钉死。 -/
theorem mu_eq_succ_iff (n : ℕ) (ρ : Partial) :
    mu n ρ = n + 1 ↔ ∀ p, p < n + 1 → ¬ pinned n ρ p := by
  constructor
  · intro hμ p hp hpin
    have := mu_le_of_pinned hp hpin
    omega
  · intro h
    have halive : alive n ρ = Finset.range (n + 1) := by
      ext p
      rw [mem_alive, Finset.mem_range]
      exact ⟨fun hq => hq.1, fun hp => ⟨hp, h p hp⟩⟩
    unfold mu
    rw [halive, Finset.card_range]

/-- `noDropB` 在 `toPartialV` 上的语义：μ 没降 ⇔ 所有 `phpVar` 坐标不取 `some true`。 -/
theorem noDropB_toPartialV_iff {n : ℕ} {g : Fin (vOf n) → RV} :
    noDropB n (fun _ => (none : Option Bool)) (toPartialV (vOf n) g) = true ↔
      ∀ p, p < n + 1 → ∀ h, h < n → toPartialV (vOf n) g (phpVar p h) ≠ some true := by
  have hμ0 : mu n (fun _ => (none : Option Bool)) = n + 1 := mu_empty n
  have hle : mu n (toPartialV (vOf n) g) ≤ n + 1 := mu_le_succ n _
  unfold noDropB
  rw [hμ0]
  constructor
  · intro hb
    have hnot : ¬ (mu n (toPartialV (vOf n) g) < n + 1) := by
      intro hlt
      have hf : (!(decide (mu n (toPartialV (vOf n) g) < n + 1)) : Bool) = false := by
        rw [decide_eq_true hlt]; rfl
      rw [hf] at hb
      exact Bool.false_ne_true hb
    have heq : mu n (toPartialV (vOf n) g) = n + 1 := by omega
    intro p hp h hh
    exact fun hv => (mu_eq_succ_iff n _).mp heq p hp ⟨h, hh, hv⟩
  · intro hall
    have heq : mu n (toPartialV (vOf n) g) = n + 1 :=
      (mu_eq_succ_iff n _).mpr (fun p hp hpin => by
        obtain ⟨h, hh, hv⟩ := hpin
        exact hall p hp h hh hv)
    rw [heq]
    simp

/-- 「`∀ x : Fin (n(n+1))`」与「`∀ 鸽子 p、洞 h`」两种写法的桥。 -/
theorem forall_varFin_iff {n : ℕ} {g : Fin (vOf n) → RV} :
    (∀ x : Fin (n * (n + 1)), g (varFin n x) ≠ some true) ↔
      ∀ p, p < n + 1 → ∀ h, h < n → toPartialV (vOf n) g (phpVar p h) ≠ some true := by
  constructor
  · intro hx p hp h hh
    set x : Fin (n * (n + 1)) :=
      finProdFinEquiv (m := n) (n := n + 1) (⟨h, hh⟩, ⟨p, hp⟩) with hxdef
    have hpair : PvsNP.HakenNoDropCount.pairOf x = (⟨h, hh⟩, ⟨p, hp⟩) := by
      simp [hxdef, PvsNP.HakenNoDropCount.pairOf]
    have hv : (varFin n x).val = phpVar p h := by
      simp [varFin, PvsNP.HakenNoDropCount.varOf, hpair]
    have hg : toPartialV (vOf n) g ((varFin n x).val) = g (varFin n x) :=
      PvsNP.HakenWideSetCount.toPartialV_of_lt g (varFin n x).isLt
    rw [← hv, hg]
    exact hx x
  · intro hall x
    have hp : (PvsNP.HakenNoDropCount.pairOf x).2.val < n + 1 :=
      (PvsNP.HakenNoDropCount.pairOf x).2.isLt
    have hh : (PvsNP.HakenNoDropCount.pairOf x).1.val < n :=
      (PvsNP.HakenNoDropCount.pairOf x).1.isLt
    have hv : (varFin n x).val =
        phpVar (PvsNP.HakenNoDropCount.pairOf x).2.val
          (PvsNP.HakenNoDropCount.pairOf x).1.val := rfl
    have hg : toPartialV (vOf n) g ((varFin n x).val) = g (varFin n x) :=
      PvsNP.HakenWideSetCount.toPartialV_of_lt g (varFin n x).isLt
    rw [← hg, hv]
    exact hall _ hp _ hh

/-! ## §3 `hno`：`|noDrop| = 2^(n(n+1))·3^(v-n(n+1))` -/

/-- **noDrop 的精确基数**（全窗口族）。 -/
theorem card_noDropSet4 (n : ℕ) :
    (noDropSet n (fun _ => (none : Option Bool)) (rhoOf4 n)).card
      = 2 ^ (n * (n + 1)) * 3 ^ (vOf n - n * (n + 1)) := by
  classical
  let ρ₀ : Partial := fun _ => (none : Option Bool)
  let P : iotaOf4 n → Prop := fun i => noDropB n ρ₀ (rhoOf4 n i) = true
  let cond : (Fin (vOf n) → RV) → Prop := fun g => ∀ x, g (varFin n x) ≠ some true
  have hPeq : ∀ i : iotaOf4 n,
      P i ↔ cond (PvsNP.HakenWideSetCount.decode (vOf n) i) := by
    intro i
    have h1 : noDropB n ρ₀ (rhoOf4 n i) = true ↔
        (∀ p, p < n + 1 → ∀ h, h < n →
          toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) (phpVar p h)
            ≠ some true) := by
      have hr : rhoOf4 n i =
          toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) := by
        simp [rhoOf4, PvsNP.HakenWideSetCount.rhoOf, vOf, PvsNP.HakenEncode.vOf]
      rw [hr]
      exact noDropB_toPartialV_iff (n := n)
    exact h1.trans (forall_varFin_iff (n := n)).symm
  have hsp : Nat.card {i : iotaOf4 n // P i}
      = (noDropSet n ρ₀ (rhoOf4 n)).card :=
    Nat.subtype_card (noDropSet n ρ₀ (rhoOf4 n)) (fun i => by simp [noDropSet, P])
  rw [← hsp, Nat.card_congr ((PvsNP.HakenWideSetCount.decode (vOf n)).subtypeEquiv hPeq)]
  simpa [cond] using PvsNP.HakenSurvival.card_surv_gen (v := vOf n) (w := n * (n + 1))
    (varFin n) (varFin_injective n) (fun _ => true)

/-- **`hno_all4`**：`4·|noDrop| ≤ |ι| = 3^v`（两边约掉 `3^(n+1)` 后是 `4·2^(n(n+1)) ≤ 3^(n(n+1))`）。 -/
theorem hno_all4 (n : ℕ) (hn : 2 ≤ n) :
    4 * (noDropSet n (fun _ => (none : Option Bool)) (rhoOf4 n)).card
      ≤ Fintype.card (iotaOf4 n) := by
  rw [card_noDropSet4 n]
  have hc : Fintype.card (iotaOf4 n) = 3 ^ vOf n := Fintype.card_fin _
  rw [hc, vOf_sub_vars, vOf_eq_vars]
  have hkey : 4 * 2 ^ (n * (n + 1)) ≤ 3 ^ (n * (n + 1)) :=
    PvsNP.HakenNoDropCount.four_mul_two_pow_le_three_pow_of_ge
      (PvsNP.HakenNoDropCount.six_le_vars hn)
  calc 4 * (2 ^ (n * (n + 1)) * 3 ^ (n + 1))
      = (4 * 2 ^ (n * (n + 1))) * 3 ^ (n + 1) := by ring
    _ ≤ 3 ^ (n * (n + 1)) * 3 ^ (n + 1) := Nat.mul_le_mul_right _ hkey
    _ = 3 ^ (n * (n + 1) + (n + 1)) :=
        (pow_add 3 (n * (n + 1)) (n + 1)).symm

/-! ## §4 `hcard`：`4·(2^n·3^(v-n))·2^(n/4) ≤ 3^v` -/

/-- `3n ≤ 2^n`（`n ≥ 4`）：`hB` 收口用的纯算术。 -/
theorem three_mul_le_two_pow_add : ∀ m, 3 * (4 + m) ≤ 2 ^ (4 + m) := by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
      have h3 : 3 ≤ 2 ^ (4 + m) := by
        have h16 : 2 ^ 4 ≤ 2 ^ (4 + m) := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      calc 3 * (4 + (m + 1)) = 3 * (4 + m) + 3 := by ring
        _ ≤ 2 ^ (4 + m) + 3 := Nat.add_le_add_right ih 3
        _ ≤ 2 ^ (4 + m) + 2 ^ (4 + m) := Nat.add_le_add_left h3 _
        _ = 2 ^ (4 + m) * 2 := by ring
        _ = 2 ^ (4 + (m + 1)) := (pow_succ 2 (4 + m)).symm

/-- `3n ≤ 2^n`（`n ≥ 4`）。 -/
theorem three_mul_le_two_pow {n : ℕ} (hn : 4 ≤ n) : 3 * n ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact three_mul_le_two_pow_add m

theorem hcard_space4 {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) :
    4 * (2 ^ n * 3 ^ (vOf n - n)) * 2 ^ (n / 4) ≤ 3 ^ vOf n := by
  have hkn : n / 4 = k := by omega
  have harith : 4 * 2 ^ n * 2 ^ (n / 4) ≤ 3 ^ n := by
    have h5 : 4 * 2 ^ n * 2 ^ (n / 4) = 4 * 2 ^ (5 * k) := by
      rw [hkn, hn]
      have hp : 2 ^ (4 * k) * 2 ^ k = 2 ^ (5 * k) := by
        rw [← pow_add]
        congr 1
        ring
      calc 4 * 2 ^ (4 * k) * 2 ^ k = 4 * (2 ^ (4 * k) * 2 ^ k) := by ring
        _ = 4 * 2 ^ (5 * k) := by rw [hp]
    rw [h5, hn]
    exact PvsNP.HakenIterate.four_mul_two_pow_le_three_pow k hk
  calc 4 * (2 ^ n * 3 ^ (vOf n - n)) * 2 ^ (n / 4)
      = 3 ^ (vOf n - n) * (4 * 2 ^ n * 2 ^ (n / 4)) := by ring
    _ ≤ 3 ^ (vOf n - n) * 3 ^ n := Nat.mul_le_mul_left _ harith
    _ = 3 ^ (vOf n - n + n) := by rw [pow_add]
    _ = 3 ^ vOf n := by rw [Nat.sub_add_cancel (le_vOf4 n)]

theorem hcard_card4 {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) :
    4 * (2 ^ n * 3 ^ (vOf n - n)) * 2 ^ (n / 4) ≤ Fintype.card (iotaOf4 n) := by
  have hc : Fintype.card (iotaOf4 n) = 3 ^ vOf n := Fintype.card_fin _
  rw [hc]
  exact hcard_space4 hk hn

/-! ## §5 `hB`：`2^n · 3^(v-n)`（W = n-1，含「1 个变元被赋值」的限制） -/

/-- `wideSet (n-1)` 的成员刻画（把指标 `i` 换成三值串 `decode i`）。 -/
theorem wideSet_ge {c : Clause} {i : iotaOf4 n}
    (hi : i ∈ wideSet (n - 1) (rhoOf4 n) c) :
    n - 1 ≤ clauseWidth (restrictClause
      (toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i)) c) := by
  have h1 : wideSurvivesB (n - 1) (rhoOf4 n i) c = true := by simpa [wideSet] using hi
  simpa [wideSurvivesB, rhoOf4, PvsNP.HakenWideSetCount.rhoOf, vOf,
    PvsNP.HakenEncode.vOf] using h1

/-- 限制把 `S` 上全部未定：`3^(v-|S|)` 条（按指标数）。 -/
theorem card_unsetOn (S : Finset (Fin (vOf n))) :
    (Finset.univ.filter (fun i : iotaOf4 n => ∀ y ∈ S,
      toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) y.val = none)).card
      = 3 ^ (vOf n - S.card) := by
  classical
  let Q : iotaOf4 n → Prop := fun i => ∀ y ∈ S,
    toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) y.val = none
  have hsp : Nat.card {i : iotaOf4 n // Q i} = (Finset.univ.filter Q).card :=
    Nat.subtype_card (Finset.univ.filter Q) (fun i => by simp)
  rw [← hsp]
  have hb : Nat.card {i : iotaOf4 n // Q i}
      = Nat.card {g : Fin (vOf n) → RV // ∀ y ∈ S, g y = none} := by
    refine Nat.card_congr ?_
    exact (PvsNP.HakenWideSetCount.decode (vOf n)).subtypeEquiv (fun i => by
      constructor
      · intro h y hy
        have h' := h y hy
        rwa [PvsNP.HakenWideSetCount.toPartialV_of_lt
          (PvsNP.HakenWideSetCount.decode (vOf n) i) y.isLt] at h'
      · intro h y hy
        rw [PvsNP.HakenWideSetCount.toPartialV_of_lt
          (PvsNP.HakenWideSetCount.decode (vOf n) i) y.isLt]
        exact h y hy)
  rw [hb]
  exact PvsNP.HakenWideSetCount.card_free S

/-- **被赋值的子句变元数 + 限制后宽度 ≤ 原子句宽度**（存活变元必然未赋值）。 -/
theorem card_assigned_add_width_le (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n)
    (g : Fin (vOf n) → RV) :
    ((PvsNP.HakenWideSetCount.varSet (n := n) c).filter (fun x =>
        toPartialV (vOf n) g x.val ≠ none)).card
      + clauseWidth (restrictClause (toPartialV (vOf n) g) c)
      ≤ (PvsNP.HakenWideSetCount.varSet (n := n) c).card := by
  classical
  set S := PvsNP.HakenWideSetCount.varSet (n := n) c
  set A := S.filter (fun x => toPartialV (vOf n) g x.val ≠ none)
  set CV := PvsNP.HakenWideSetCount.varSet (n := n)
    (restrictClause (toPartialV (vOf n) g) c)
  have hCVcard : CV.card = clauseWidth (restrictClause (toPartialV (vOf n) g) c) :=
    PvsNP.HakenWideSetCount.varSet_card (fun l hl =>
      hin l ((PvsNP.ResolutionRestriction.mem_restrictClause
        (toPartialV (vOf n) g) c l).mp hl).1)
  have hAsub : A ⊆ S \ CV := by
    intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨(Finset.mem_filter.mp hx).1, ?_⟩
    intro hxCV
    have hxV : x.val ∈ clauseVars (restrictClause (toPartialV (vOf n) g) c) :=
      PvsNP.HakenWideSetCount.mem_varSet.mp hxCV
    rw [PvsNP.HakenWideSetCount.mem_clauseVars] at hxV
    obtain ⟨l, hl, hlv⟩ := hxV
    have hnone := ((PvsNP.ResolutionRestriction.mem_restrictClause
      (toPartialV (vOf n) g) c l).mp hl).2
    have hz : toPartialV (vOf n) g x.val = none := by rw [← hlv]; exact hnone
    exact (Finset.mem_filter.mp hx).2 hz
  have hCVsub : CV ⊆ S :=
    fun x hx => PvsNP.HakenWideSetCount.mem_varSet.mpr
      (PvsNP.HakenWideSetCount.clauseVars_restrict_subset (toPartialV (vOf n) g) c
        (PvsNP.HakenWideSetCount.mem_varSet.mp hx))
  have hScard : S.card = clauseWidth c := PvsNP.HakenWideSetCount.varSet_card hin
  have hwle : clauseWidth (restrictClause (toPartialV (vOf n) g) c) ≤ clauseWidth c :=
    PvsNP.HakenWideSetCount.clauseWidth_restrict_le (toPartialV (vOf n) g) c
  have h1 : A.card ≤ (S \ CV).card := Finset.card_le_card hAsub
  rw [Finset.card_sdiff_of_subset hCVsub, hCVcard] at h1
  omega

/-- **`hB`（不再是假设）**：`|wideSet (n-1) ρ c| ≤ 2^n · 3^(v-n)`。 -/
theorem hB_wideSet4 {n : ℕ} (hn : 4 ≤ n) (c : Clause)
    (hin : ∀ l ∈ c, l.1 < vOf n) (hk : clauseWidth c ≤ n) :
    (wideSet (n - 1) (rhoOf4 n) c).card ≤ 2 ^ n * 3 ^ (vOf n - n) := by
  classical
  set S := PvsNP.HakenWideSetCount.varSet (n := n) c with hSdef
  have hScard : S.card = clauseWidth c := PvsNP.HakenWideSetCount.varSet_card hin
  have hexp : vOf n - (n - 1) = (vOf n - n) + 1 := by
    have := le_vOf4 n; omega
  have hthree : 3 ≤ 2 ^ n := by
    have h2 : 2 ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    calc 3 ≤ 4 := by norm_num
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := h2
  by_cases hsmall : clauseWidth c ≤ n - 2
  · have hempty : wideSet (n - 1) (rhoOf4 n) c = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hge := wideSet_ge hi
      have hle := PvsNP.HakenWideSetCount.clauseWidth_restrict_le
        (toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i)) c
      omega
    rw [hempty]
    exact Nat.zero_le _
  · by_cases hwn : clauseWidth c = n - 1
    · -- 宽 n-1：一个变元都不能被赋值
      have hsub : wideSet (n - 1) (rhoOf4 n) c ⊆
          Finset.univ.filter (fun i : iotaOf4 n => ∀ y ∈ S,
            toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) y.val = none) := by
        intro i hi
        have hge := wideSet_ge hi
        have hA0 : (S.filter (fun x =>
            toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) x.val ≠ none)).card
            = 0 := by
          have h := card_assigned_add_width_le (n := n) c hin
            (PvsNP.HakenWideSetCount.decode (vOf n) i)
          rw [← hSdef] at h
          omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro y hy
        by_contra hne
        have hyA : y ∈ S.filter (fun x =>
            toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) x.val ≠ none) :=
          Finset.mem_filter.mpr ⟨hy, hne⟩
        rw [Finset.card_eq_zero.mp hA0] at hyA
        exact absurd hyA (by simp)
      calc (wideSet (n - 1) (rhoOf4 n) c).card
          ≤ (Finset.univ.filter (fun i : iotaOf4 n => ∀ y ∈ S,
              toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) y.val = none)).card :=
            Finset.card_le_card hsub
        _ = 3 ^ (vOf n - S.card) := card_unsetOn (n := n) S
        _ = 3 ^ (vOf n - (n - 1)) := by rw [hScard, hwn]
        _ = 3 ^ ((vOf n - n) + 1) := by rw [hexp]
        _ = 3 ^ (vOf n - n) * 3 := pow_succ _ _
        _ ≤ 3 ^ (vOf n - n) * 2 ^ n := Nat.mul_le_mul_left _ hthree
        _ = 2 ^ n * 3 ^ (vOf n - n) := by ring
    · -- 宽 n：至多 1 个变元被赋值
      have hweq : clauseWidth c = n := by omega
      have hcover : wideSet (n - 1) (rhoOf4 n) c ⊆
          S.biUnion (fun x => Finset.univ.filter (fun i : iotaOf4 n =>
            ∀ y ∈ S.erase x,
              toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) y.val = none)) := by
        intro i hi
        have hge := wideSet_ge hi
        have hAc : (S.filter (fun x =>
            toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) x.val ≠ none)).card
            ≤ 1 := by
          have h := card_assigned_add_width_le (n := n) c hin
            (PvsNP.HakenWideSetCount.decode (vOf n) i)
          rw [← hSdef] at h
          omega
        rcases Finset.eq_empty_or_nonempty (S.filter (fun x =>
          toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) x.val ≠ none)) with
          hAe | ⟨x0, hx0⟩
        · have hSne : S.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hSe
            have h0 : S.card = 0 := by rw [hSe]; rfl
            omega
          obtain ⟨x, hxS⟩ := hSne
          refine Finset.mem_biUnion.mpr ⟨x, hxS, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro y hy
          by_contra hne
          have hyA : y ∈ S.filter (fun x =>
              toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) x.val ≠ none) :=
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy, hne⟩
          rw [hAe] at hyA
          exact absurd hyA (by simp)
        · have huniq := Finset.card_le_one.mp hAc
          refine Finset.mem_biUnion.mpr ⟨x0, (Finset.mem_filter.mp hx0).1, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro y hy
          by_contra hne
          have hyA : y ∈ S.filter (fun x =>
              toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) x.val ≠ none) :=
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy, hne⟩
          exact Finset.ne_of_mem_erase hy (huniq y hyA x0 hx0)
      calc (wideSet (n - 1) (rhoOf4 n) c).card
          ≤ (S.biUnion (fun x => Finset.univ.filter (fun i : iotaOf4 n =>
              ∀ y ∈ S.erase x,
                toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) y.val = none))).card :=
            Finset.card_le_card hcover
        _ ≤ S.sum (fun x => (Finset.univ.filter (fun i : iotaOf4 n =>
              ∀ y ∈ S.erase x,
                toPartialV (vOf n) (PvsNP.HakenWideSetCount.decode (vOf n) i) y.val = none)).card) :=
            Finset.card_biUnion_le
        _ ≤ S.sum (fun _ => 3 ^ (vOf n - (n - 1))) := by
            apply Finset.sum_le_sum
            intro x hx
            rw [card_unsetOn (n := n) (S.erase x), Finset.card_erase_of_mem hx, hScard, hweq]
        _ = S.card * 3 ^ (vOf n - (n - 1)) := Finset.sum_const_nat (fun x _ => rfl)
        _ = n * 3 ^ (vOf n - (n - 1)) := by rw [hScard, hweq]
        _ = n * (3 ^ (vOf n - n) * 3) := by rw [hexp, pow_succ]
        _ = (3 * n) * 3 ^ (vOf n - n) := by ring
        _ ≤ 2 ^ n * 3 ^ (vOf n - n) :=
            Nat.mul_le_mul_right _ (three_mul_le_two_pow (by omega))

/-! ## §6 主定理 -/

/-- **`hB`（逐子句，W = n-1）**。 -/
theorem hB_of_clauses {n : ℕ} (hn : 4 ≤ n) {π : ResProof}
    (hvars : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hwidth : ∀ c ∈ clausesOf π, clauseWidth c ≤ n) :
    ∀ c ∈ clausesOf π, (wideSet (n - 1) (rhoOf4 n) c).card ≤ 2 ^ n * 3 ^ (vOf n - n) :=
  fun c hc => hB_wideSet4 hn c (hvars c hc) (hwidth c hc)

/-- **PHP 空间口径的 noDrop 下界（`hB` 已消，`B = 2^n·3^(v-n)`）**：

    `n = 4k`、`k ≥ 2`。若 `π` 是 `php n` 的反驳，且（正常形）
    * 每条子句变元 `< v`（`hvars`），
    * 每条子句宽 `≤ n`（`hwidth`），
    * 坏集不满员（`hnotbad`，W = n-1），

    则 `2^(n/4) ≤ proofSize π`。`hB` 由 `hB_of_clauses` 内部供给。 -/
theorem php_size_lower_noDrop_final {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k)
    {π : ResProof}
    (href : IsRefutation π (php n))
    (hvars : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hwidth : ∀ c ∈ clausesOf π, clauseWidth c ≤ n)
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n
      (fun _ => (none : Option Bool)) (n - 1) π (rhoOf4 n)) :
    2 ^ (n / 4) ≤ proofSize π := by
  have hn2 : 2 ≤ n := by omega
  exact PvsNP.HakenWidthWFix.size_lower_of_iteration_noDrop
    (ι := iotaOf4 n) n (fun _ => (none : Option Bool)) (n - 1) (php n) π (rhoOf4 n)
    (B := 2 ^ n * 3 ^ (vOf n - n)) (t := n / 4)
    href (hB_of_clauses (by omega) hvars hwidth) (hcard_card4 hk hn) (by positivity)
    (hno_all4 n hn2) hnotbad

/-! ## §7 具体数字（`#eval`，非证明） -/

-- n = 8（k = 2）：v = 81；B = 2^8·3^(81-8)；hcard 约掉 3^73 后是 4·2^8·2^2 = 4096 ≤ 6561
#eval (vOf 8, 3 ^ 8, 4 * 2 ^ 8 * 2 ^ (8 / 4), vOf 8 - 8)
-- n = 8：宽 n 子句在 W = n-1 下「1+2n」= 17 ≤ 256 = 2^8
#eval (1 + 2 * 8, 2 ^ 8, decide (1 + 2 * 8 ≤ 2 ^ 8))
-- n = 8：noDrop 计数 2^72·3^9；全族 3^81；4·(2^72·3^9) ≤ 3^81 ?
#eval (decide (4 * (2 ^ (8 * 9) * 3 ^ (81 - 8 * 9)) ≤ 3 ^ 81))

end PvsNP.HakenSpaceV4
