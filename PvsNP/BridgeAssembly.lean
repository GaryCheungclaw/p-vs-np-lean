/-
S2-N31 · 总装：`StepsSimulates` ⇒ `HasDagCircuitOfSize (testFn C m) (多项式)`

## 结构

* §0 `dirTraj` / `headTraj` 的加法与一致性（N30 交 `eval_steps` 时直接对应）。
* §1 具名谓词 `StepsSimulates`（**以 `TapeWindow.headTraj` + `dirTraj` 陈述**）
     与其「任意方向序列」版本 `stepsSimulates_of_dir`（N30 若用别的 `d` 写法，一步接上）；
     以及 Kleisli 迭代 `evalPow` 版 `stepsSimulates_evalPow`。
* §2 规模记账：`rowW_le` / `size_idFam2` / `size_iterateS_le` / `size_total_le`
     （常数按上游实际界重算；`(T+1)^4 (k+1)^4 (m+1)^5 (TB+1)` 型）。
* §3 `bridgeDag`（入口 + TB 层 + 出口的单 `Dag`）：`bridgeDag_eval`（要 `StepsSimulates` +
     单层良构 `WF`）、`bridgeDag_size_le`。
* §4 `polyTimeBridge_of_steps`：接到 `PolyTimeBridge C K`，`K` 显式给出；
     唯余纯算术缺口 `hK`（具名假设，见 §4 注释）。

零 `sorry` / `admit` / 新 `axiom`；结尾 `#print axioms` 审计。
-/
import PvsNP.RowIO
import PvsNP.DagLayer2
import PvsNP.NaturalFinal

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace PvsNP.BridgeAssembly

open PvsNP.DagModel
open PvsNP.DagLayer
open PvsNP.DagLayer2
open PvsNP.RowIO
open PvsNP.CfgRowMove
open PvsNP.TapeWindow
open PvsNP.CircuitOneHot
open PvsNP.DagBridge
open PvsNP.Natural

/-! ## §0 头轨迹：方向序列的加法与一致性 -/

/-- 机器从 `c` 出发的方向序列（`δ` 的第三个分量）。 -/
def dirTraj {k m : ℕ} (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) : ℕ → Dir :=
  fun t => (M.δ (M.run t c).state (M.run t c).head).2.2

/-- 头轨迹的加法：先走 `m` 步，再从那里按「后移过的方向序列」走 `n` 步。 -/
theorem headTraj_add (W : ℕ) (d : ℕ → Dir) (hp : Fin W) (m : ℕ) :
    ∀ n : ℕ, headTraj W d hp (m + n)
      = headTraj W (fun t => d (t + m)) (headTraj W d hp m) n := by
  intro n
  induction n with
  | zero => simp [headTraj]
  | succ n ih =>
      rw [Nat.add_succ, headTraj, ih, headTraj]
      congr 2
      omega

/-- 两个方向序列在前 `t` 步一致 ⇒ 第 `t` 步的头位置一致。 -/
theorem headTraj_congr (W : ℕ) (hp : Fin W) {d₁ d₂ : ℕ → Dir} :
    ∀ t : ℕ, (∀ i, i < t → d₁ i = d₂ i) → headTraj W d₁ hp t = headTraj W d₂ hp t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      rw [headTraj, headTraj,
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-! ## §1 具名谓词 `StepsSimulates` -/

/-- **T 层模拟**：迭代 `TB` 层 `dagStepRow` = 真机跑 `TB` 步（行编码意义下），
头轨迹是 `headTraj (2T+1) (dirTraj M c) h`（`TapeWindow.headTraj`，不另造坐标）。

前提：
* `TB ≤ T`（窗口半步数够跑完）；
* `∀ t < TB, ¬ M.halted (M.run t c)`（跑之前没停 —— 停机后一步电路语义未定义）。 -/
def StepsSimulates (k m : ℕ) (M : TM (Fin k) (Fin m)) (T : ℕ) : Prop :=
  ∀ (TB : ℕ) (c : Cfg (Fin k) (Fin m)) (h : Fin (2 * T + 1)),
    TB ≤ T →
    (∀ t, t < TB → ¬ M.halted (M.run t c)) →
    (PvsNP.DagLayer2.iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB).eval (toRowB T M h c)
      = some (toRowB T M (headTraj (2 * T + 1) (dirTraj M c) h TB) (M.run TB c))

/-- **N30 的接入口**：证明对「任意与前缀 `dirTraj` 一致的方向序列」成立即可。 -/
theorem stepsSimulates_of_dir {k m T : ℕ} {M : TM (Fin k) (Fin m)}
    (H : ∀ (TB : ℕ) (c : Cfg (Fin k) (Fin m)) (h : Fin (2 * T + 1)) (d : ℕ → Dir),
      TB ≤ T →
      (∀ t, t < TB → ¬ M.halted (M.run t c)) →
      (∀ t, t < TB → d t = dirTraj M c t) →
      (PvsNP.DagLayer2.iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB).eval (toRowB T M h c)
        = some (toRowB T M (headTraj (2 * T + 1) d h TB) (M.run TB c))) :
    StepsSimulates k m M T := by
  intro TB c h hle hno
  exact H TB c h (dirTraj M c) hle hno (fun _ _ => rfl)

/-- **Kleisli 迭代版**：`TB` 次 `evalPow` = 真机 `TB` 步（带任意起点）。 -/
theorem stepsSimulates_evalPow {k m T : ℕ} {M : TM (Fin k) (Fin m)}
    (h : StepsSimulates k m M T) (hWF : WF (PvsNP.DagLayer.dagStepRow T k m M)) :
    ∀ (TB : ℕ) (c : Cfg (Fin k) (Fin m)) (hw : Fin (2 * T + 1)),
      TB ≤ T →
      (∀ t, t < TB → ¬ M.halted (M.run t c)) →
      evalPow (PvsNP.DagLayer.dagStepRow T k m M) TB (toRowB T M hw c)
        = some (toRowB T M (headTraj (2 * T + 1) (dirTraj M c) hw TB) (M.run TB c)) := by
  intro TB
  induction TB with
  | zero =>
      intro c hw _ _
      have h0 : M.run 0 c = c := rfl
      rw [h0]
      show some (toRowB T M hw c) = some (toRowB T M (headTraj (2 * T + 1) (dirTraj M c) hw 0) c)
      rw [headTraj]
  | succ n ih =>
      intro c hw hle hno
      -- 第一步（`TB := 1`）
      have hle1 : 1 ≤ T := by omega
      have hno1 : ∀ t, t < 1 → ¬ M.halted (M.run t c) := by
        intro t ht
        exact hno t (by omega)
      have h1 := h 1 c hw hle1 hno1
      rw [eval_iterateS (PvsNP.DagLayer.dagStepRow T k m M) hWF 1 (toRowB T M hw c)] at h1
      have hstep : (PvsNP.DagLayer.dagStepRow T k m M).eval (toRowB T M hw c)
          = some (toRowB T M (headTraj (2 * T + 1) (dirTraj M c) hw 1) (M.run 1 c)) := by
        simpa [evalPow, Option.bind_some] using h1
      show ((PvsNP.DagLayer.dagStepRow T k m M).eval (toRowB T M hw c)).bind
          (evalPow (PvsNP.DagLayer.dagStepRow T k m M) n) = _
      rw [hstep]
      show evalPow (PvsNP.DagLayer.dagStepRow T k m M) n
          (toRowB T M (headTraj (2 * T + 1) (dirTraj M c) hw 1) (M.run 1 c)) = _
      -- 剩余 `n` 步，起点 `run 1 c`
      have hle' : n ≤ T := by omega
      have hno' : ∀ t, t < n → ¬ M.halted (M.run t (M.run 1 c)) := by
        intro t ht
        rw [show M.run t (M.run 1 c) = M.run (1 + t) c from (M.run_add 1 t c).symm]
        exact hno (1 + t) (by omega)
      have hih := ih (M.run 1 c) (headTraj (2 * T + 1) (dirTraj M c) hw 1) hle' hno'
      rw [hih]
      -- 头轨迹拼起来 + 运行时间拼起来
      have hd : ∀ t, t < n →
          dirTraj M (M.run 1 c) t = (fun s => dirTraj M c (s + 1)) t := by
        intro t _
        show (M.δ (M.run t (M.run 1 c)).state (M.run t (M.run 1 c)).head).2.2
          = (M.δ (M.run (t + 1) c).state (M.run (t + 1) c).head).2.2
        rw [show M.run t (M.run 1 c) = M.run (t + 1) c from by
          rw [show M.run t (M.run 1 c) = M.run (1 + t) c from (M.run_add 1 t c).symm]
          congr 1
          omega]
      have hhead : headTraj (2 * T + 1) (dirTraj M (M.run 1 c))
            (headTraj (2 * T + 1) (dirTraj M c) hw 1) n
          = headTraj (2 * T + 1) (dirTraj M c) hw (n + 1) := by
        rw [headTraj_congr (2 * T + 1) (headTraj (2 * T + 1) (dirTraj M c) hw 1) n hd]
        rw [← headTraj_add (2 * T + 1) (dirTraj M c) hw 1 n]
        congr 1
        omega
      have hrun : M.run n (M.run 1 c) = M.run (n + 1) c := by
        rw [show M.run n (M.run 1 c) = M.run (1 + n) c from (M.run_add 1 n c).symm]
        congr 1
        omega
      rw [hhead, hrun]

/-! ## §2 规模记账（常数按上游实际界重算）

记 `X = (T+1)(k+1)(m+1)`（所有因子 ≥ 1）。上游实际界：
入口 `≤ RowW·10(T+1)(m+1)`、单层 `≤ (RowW+1)·400(T+1)²(k+1)²(m+1)³`、
出口 `≤ 10(k+1)`，而 `RowW ≤ 5X`。于是

* 入口（乘输出位数）`≤ 250 X³`，
* `TB` 层（`size_iterateS_le` 是**线性**的）`≤ 5X + 12000·TB·X⁵`，
* 出口 `≤ 10X`，

总和 `≤ 20000 X⁵ (TB+1)`。 -/

/-- 幂的展开（`ring` 辅助）。 -/
theorem pow2_expand (a b c : ℕ) : (a * b * c) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by ring
theorem pow3_expand (a b c : ℕ) : (a * b * c) ^ 3 = a ^ 3 * b ^ 3 * c ^ 3 := by ring
theorem pow4_expand (a b c : ℕ) : (a * b * c) ^ 4 = a ^ 4 * b ^ 4 * c ^ 4 := by ring
theorem pow5_expand (a b c : ℕ) : (a * b * c) ^ 5 = a ^ 5 * b ^ 5 * c ^ 5 := by ring

/-- 同底幂单调（`a ≥ 0`）。 -/
theorem pow_mono' {a : ℕ} (ha : 1 ≤ a) {p q : ℕ} (h : p ≤ q) : a ^ p ≤ a ^ q :=
  pow_le_pow_right' ha h

/-- `(T+1)(k+1)(m+1) ≥ 1`。 -/
theorem one_le_X (T k m : ℕ) : 1 ≤ (T + 1) * (k + 1) * (m + 1) := by
  have h1 : 1 ≤ T + 1 := Nat.succ_le_succ (Nat.zero_le T)
  have h2 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have h3 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  calc (1 : ℕ) = 1 * 1 * 1 := by ring
    _ ≤ (T + 1) * (k + 1) * (m + 1) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-- **`RowW ≤ 5X`**（唯一需要拆三段的一段）。 -/
theorem rowW_le (T k m : ℕ) :
    RowW T k m ≤ 5 * ((T + 1) * (k + 1) * (m + 1)) := by
  have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hT1 : 1 ≤ T + 1 := Nat.succ_le_succ (Nat.zero_le T)
  -- ① `(2T+1)(m+1) ≤ 2X`
  have ha : (2 * T + 1) * (m + 1) ≤ 2 * ((T + 1) * (k + 1) * (m + 1)) := by
    have hstep : (T + 1) * (m + 1) ≤ (T + 1) * (k + 1) * (m + 1) := by
      calc (T + 1) * (m + 1) = (T + 1) * (m + 1) * 1 := by ring
        _ ≤ (T + 1) * (m + 1) * (k + 1) := Nat.mul_le_mul_left _ hk1
        _ = (T + 1) * (k + 1) * (m + 1) := by ring
    calc (2 * T + 1) * (m + 1) ≤ (2 * (T + 1)) * (m + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((T + 1) * (m + 1)) := by ring
      _ ≤ 2 * ((T + 1) * (k + 1) * (m + 1)) := Nat.mul_le_mul_left 2 hstep
  -- ② `k ≤ X`
  have hb : k ≤ (T + 1) * (k + 1) * (m + 1) := by
    calc k ≤ k + 1 := Nat.le_succ k
      _ = 1 * (k + 1) := (Nat.one_mul _).symm
      _ ≤ (T + 1) * (k + 1) := Nat.mul_le_mul_right _ hT1
      _ = (T + 1) * (k + 1) * 1 := by ring
      _ ≤ (T + 1) * (k + 1) * (m + 1) := Nat.mul_le_mul_left _ hm1
  -- ③ `2T+1 ≤ 2X`
  have hc : 2 * T + 1 ≤ 2 * ((T + 1) * (k + 1) * (m + 1)) := by
    have h1 : 2 * T + 1 ≤ 2 * (T + 1) := by omega
    have h2 : (T + 1) * 1 ≤ (T + 1) * (k + 1) * (m + 1) := by
      calc (T + 1) * 1 = (T + 1) * 1 * 1 := by ring
        _ ≤ (T + 1) * (k + 1) * (m + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hk1) hm1
    calc 2 * T + 1 ≤ 2 * (T + 1) := h1
      _ = 2 * ((T + 1) * 1) := by ring
      _ ≤ 2 * ((T + 1) * (k + 1) * (m + 1)) := Nat.mul_le_mul_left 2 h2
  unfold RowW
  calc (2 * T + 1) * (m + 1) + k + (2 * T + 1)
      ≤ 2 * ((T + 1) * (k + 1) * (m + 1)) + (T + 1) * (k + 1) * (m + 1)
          + 2 * ((T + 1) * (k + 1) * (m + 1)) := Nat.add_le_add (Nat.add_le_add ha hb) hc
    _ = 5 * ((T + 1) * (k + 1) * (m + 1)) := by ring

/-- `RowW + 1 ≤ 6X`。 -/
theorem rowW_succ_le (T k m : ℕ) : RowW T k m + 1 ≤ 6 * ((T + 1) * (k + 1) * (m + 1)) := by
  have h := rowW_le T k m
  have h1 := one_le_X T k m
  calc RowW T k m + 1 ≤ 5 * ((T + 1) * (k + 1) * (m + 1)) + 1 := Nat.add_le_add_right h 1
    _ ≤ 5 * ((T + 1) * (k + 1) * (m + 1)) + (T + 1) * (k + 1) * (m + 1) :=
        Nat.add_le_add_left h1 _
    _ = 6 * ((T + 1) * (k + 1) * (m + 1)) := by ring

/-- 恒等层的规模就是位数。 -/
theorem size_idFam2 (N : ℕ) : (idFam2 N).size ≤ N := by
  have h : (idFam2 N).size = N := by
    rw [DagFamily.size]
    calc ∑ i : Fin N, ((idFam2 N).bits i).size = ∑ _i : Fin N, 1 := by
          apply Finset.sum_congr rfl
          intro i _
          exact Dag.size_var i.val
      _ = N * 1 := PvsNP.CircuitLayer.sum_const_fin 1
      _ = N := by omega
  omega

/-- **`iterateS` 的规模是 `TB` 的一次式**：`≤ N + TB * (N * F.size)`。 -/
theorem size_iterateS_le {N : ℕ} (F : DagFamily N) :
    ∀ n : ℕ, (iterateS F n).size ≤ N + n * (N * F.size)
  | 0 => by
      show (idFam2 N).size ≤ N + 0 * (N * F.size)
      rw [Nat.zero_mul, Nat.add_zero]
      exact size_idFam2 N
  | n + 1 => by
      have hrec := size_iterateS_le F n
      have hsq : (iterateS F (n + 1)).size = N * F.size + (iterateS F n).size := by
        rw [iterateS, size_compS_eq]
      have harith : N * F.size + (N + n * (N * F.size)) = N + (n + 1) * (N * F.size) := by
        ring
      rw [hsq]
      exact le_trans (Nat.add_le_add_left hrec _) (le_of_eq harith)

/-- **入口规模**：`≤ 50 X²`。 -/
theorem size_initFam_le (k m : ℕ) (M : TM (Fin k) (Fin m)) (T n : ℕ) :
    (initFam T M n).size ≤ 50 * ((T + 1) * (k + 1) * (m + 1)) ^ 2 := by
  have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  calc (initFam T M n).size ≤ RowW T k m * (10 * (T + 1) * (m + 1)) :=
        initFam_size_le (M := M) T n
    _ ≤ (5 * ((T + 1) * (k + 1) * (m + 1))) * (10 * (T + 1) * (m + 1)) :=
        Nat.mul_le_mul_right _ (rowW_le T k m)
    _ = 50 * ((T + 1) ^ 2 * (k + 1) * (m + 1) ^ 2) := by ring
    _ ≤ 50 * ((T + 1) * (k + 1) * (m + 1)) ^ 2 := by
        apply Nat.mul_le_mul_left
        rw [pow2_expand]
        calc (T + 1) ^ 2 * (k + 1) * (m + 1) ^ 2
            ≤ (T + 1) ^ 2 * (k + 1) ^ 2 * (m + 1) ^ 2 := by
              refine Nat.mul_le_mul_right _ ?_
              calc (T + 1) ^ 2 * (k + 1) = (T + 1) ^ 2 * (k + 1) ^ 1 := by ring
                _ ≤ (T + 1) ^ 2 * (k + 1) ^ 2 :=
                    Nat.mul_le_mul_left _ (pow_mono' (Nat.succ_le_succ (Nat.zero_le _)) (by omega))

/-- **单层规模**：`≤ 2400 X⁴`。 -/
theorem size_step_le (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    (PvsNP.DagLayer.dagStepRow T k m M).size
      ≤ 2400 * ((T + 1) * (k + 1) * (m + 1)) ^ 4 := by
  calc (PvsNP.DagLayer.dagStepRow T k m M).size
      ≤ (RowW T k m + 1) *
          (400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1)) :=
        PvsNP.DagLayer.dagStepRow_size_le T k m M
    _ ≤ (6 * ((T + 1) * (k + 1) * (m + 1))) *
          (400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1)) :=
        Nat.mul_le_mul_right _ (rowW_succ_le T k m)
    _ = 2400 * ((T + 1) ^ 3 * (k + 1) ^ 3 * (m + 1) ^ 4) := by ring
    _ ≤ 2400 * ((T + 1) * (k + 1) * (m + 1)) ^ 4 := by
        apply Nat.mul_le_mul_left
        rw [pow4_expand]
        calc (T + 1) ^ 3 * (k + 1) ^ 3 * (m + 1) ^ 4
            = ((T + 1) ^ 3 * (k + 1) ^ 3) * (m + 1) ^ 4 := by ring
          _ ≤ ((T + 1) ^ 4 * (k + 1) ^ 4) * (m + 1) ^ 4 := by
              refine Nat.mul_le_mul_right _ ?_
              exact Nat.mul_le_mul
                (pow_mono' (Nat.succ_le_succ (Nat.zero_le _)) (by omega))
                (pow_mono' (Nat.succ_le_succ (Nat.zero_le _)) (by omega))

/-- 入口（乘输出位数）：`≤ 250 X³`。 -/
theorem size_entry_le (k m : ℕ) (M : TM (Fin k) (Fin m)) (T n : ℕ) :
    RowW T k m * (initFam T M n).size ≤ 250 * ((T + 1) * (k + 1) * (m + 1)) ^ 3 := by
  calc RowW T k m * (initFam T M n).size
      ≤ (5 * ((T + 1) * (k + 1) * (m + 1))) * (50 * ((T + 1) * (k + 1) * (m + 1)) ^ 2) :=
        Nat.mul_le_mul (rowW_le T k m) (size_initFam_le k m M T n)
    _ = 250 * ((T + 1) * (k + 1) * (m + 1)) ^ 3 := by ring

/-- `TB` 层：`≤ 5X + 12000 TB X⁵`。 -/
theorem size_layer_le (k m TB : ℕ) (M : TM (Fin k) (Fin m)) (T : ℕ) :
    (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB).size
      ≤ 5 * ((T + 1) * (k + 1) * (m + 1))
          + TB * (12000 * ((T + 1) * (k + 1) * (m + 1)) ^ 5) := by
  refine le_trans (size_iterateS_le (PvsNP.DagLayer.dagStepRow T k m M) TB) ?_
  have h1 : RowW T k m ≤ 5 * ((T + 1) * (k + 1) * (m + 1)) := rowW_le T k m
  have h2 : RowW T k m * (PvsNP.DagLayer.dagStepRow T k m M).size
      ≤ 12000 * ((T + 1) * (k + 1) * (m + 1)) ^ 5 := by
    calc RowW T k m * (PvsNP.DagLayer.dagStepRow T k m M).size
        ≤ (5 * ((T + 1) * (k + 1) * (m + 1))) * (2400 * ((T + 1) * (k + 1) * (m + 1)) ^ 4) :=
          Nat.mul_le_mul h1 (size_step_le T k m M)
      _ = 12000 * ((T + 1) * (k + 1) * (m + 1)) ^ 5 := by ring
  exact Nat.add_le_add h1 (Nat.mul_le_mul_left TB h2)

/-- 出口：`≤ 10X`。 -/
theorem size_accept_le (k m : ℕ) (M : TM (Fin k) (Fin m)) (T : ℕ) :
    (acceptDag T M).size ≤ 10 * ((T + 1) * (k + 1) * (m + 1)) := by
  refine le_trans (acceptDag_size_le (T := T) (M := M)) ?_
  refine Nat.mul_le_mul_left 10 ?_
  calc k + 1 = (k + 1) * 1 := by ring
    _ ≤ (k + 1) * (T + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le T))
    _ = (T + 1) * (k + 1) * 1 := by ring
    _ ≤ (T + 1) * (k + 1) * (m + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le m))

/-- 纯算术（`Y ≥ 1`）：把三段合成一个多项式界。 -/
theorem arith_Y (Y TB : ℕ) (hY : 1 ≤ Y) :
    250 * Y ^ 3 + (5 * Y + TB * (12000 * Y ^ 5)) + 10 * Y
      ≤ 20000 * Y ^ 5 * (TB + 1) := by
  have hY35 : Y ^ 3 ≤ Y ^ 5 := pow_le_pow_right' hY (by omega)
  have hY15' : Y ≤ Y ^ 5 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 5 := pow_le_pow_right' hY (by omega)
  have h3 : 250 * Y ^ 3 ≤ 250 * Y ^ 5 := Nat.mul_le_mul_left 250 hY35
  have h5 : 5 * Y ≤ 5 * Y ^ 5 := Nat.mul_le_mul_left 5 hY15'
  have h10 : 10 * Y ≤ 10 * Y ^ 5 := Nat.mul_le_mul_left 10 hY15'
  have hs1 : 5 * Y + TB * (12000 * Y ^ 5) ≤ 5 * Y ^ 5 + TB * (12000 * Y ^ 5) :=
    Nat.add_le_add_right h5 _
  have hs2 : 250 * Y ^ 3 + (5 * Y + TB * (12000 * Y ^ 5))
      ≤ 250 * Y ^ 5 + (5 * Y ^ 5 + TB * (12000 * Y ^ 5)) := Nat.add_le_add h3 hs1
  have hs3 : 250 * Y ^ 3 + (5 * Y + TB * (12000 * Y ^ 5)) + 10 * Y
      ≤ 250 * Y ^ 5 + (5 * Y ^ 5 + TB * (12000 * Y ^ 5)) + 10 * Y ^ 5 :=
    Nat.add_le_add hs2 h10
  refine le_trans hs3 ?_
  have hcoef : 265 + 12000 * TB ≤ 20000 * (TB + 1) := by omega
  calc 250 * Y ^ 5 + (5 * Y ^ 5 + TB * (12000 * Y ^ 5)) + 10 * Y ^ 5
      = (265 + 12000 * TB) * Y ^ 5 := by ring
    _ ≤ (20000 * (TB + 1)) * Y ^ 5 := Nat.mul_le_mul_right _ hcoef
    _ = 20000 * Y ^ 5 * (TB + 1) := by ring

/-- **总装规模**：入口 + TB 层 + 出口 `≤ 20000 X⁵ (TB+1)`，`X = (T+1)(k+1)(m+1)`。 -/
theorem size_total_le (T k m TB n : ℕ) (M : TM (Fin k) (Fin m)) :
    RowW T k m * (initFam T M n).size
        + (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB).size
        + (acceptDag T M).size
      ≤ 20000 * ((T + 1) * (k + 1) * (m + 1)) ^ 5 * (TB + 1) := by
  have hsum : RowW T k m * (initFam T M n).size
        + (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB).size
        + (acceptDag T M).size
      ≤ 250 * ((T + 1) * (k + 1) * (m + 1)) ^ 3
          + (5 * ((T + 1) * (k + 1) * (m + 1))
              + TB * (12000 * ((T + 1) * (k + 1) * (m + 1)) ^ 5))
          + 10 * ((T + 1) * (k + 1) * (m + 1)) :=
    Nat.add_le_add
      (Nat.add_le_add (size_entry_le k m M T n) (size_layer_le k m TB M T))
      (size_accept_le k m M T)
  exact le_trans hsum (arith_Y _ TB (one_le_X T k m))

/-! ## §3 单 `Dag` 总装：入口 + TB 层 + 出口 -/

/-- `Src` 的变量合法性对 `shift` / `compose` 都不变（后者把 `var` 变 `gate`）。 -/
theorem srcVarOK_shift {n k : ℕ} {s : Src} (h : SrcVarOK n s) : SrcVarOK n (s.shift k) := by
  cases s with
  | var i => simpa [Src.shift, SrcVarOK] using h
  | gate j => simp [Src.shift, SrcVarOK]

theorem srcVarOK_compose {n k : ℕ} {f : ℕ → ℕ} {s : Src} (h : SrcVarOK n s) :
    SrcVarOK n (s.compose f k) := by
  cases s with
  | var i => simp [Src.compose, SrcVarOK]
  | gate j => simp [Src.compose, SrcVarOK]

theorem gateVarOK_shift {n k : ℕ} {g : DGate} (h : GateVarOK n g) :
    GateVarOK n (g.shift k) :=
  ⟨srcVarOK_shift h.1, srcVarOK_shift h.2⟩

theorem gateVarOK_compose {n k : ℕ} {f : ℕ → ℕ} {g : DGate} (h : GateVarOK n g) :
    GateVarOK n (g.compose f k) :=
  ⟨srcVarOK_compose h.1, srcVarOK_compose h.2⟩

theorem gatesVarOK_append {n : ℕ} :
    ∀ {l₁ l₂ : List DGate}, GatesVarOK n l₁ → GatesVarOK n l₂ → GatesVarOK n (l₁ ++ l₂)
  | [], l₂, _, h₂ => h₂
  | _ :: l₁, l₂, h₁, h₂ => ⟨h₁.1, gatesVarOK_append h₁.2 h₂⟩

theorem gatesVarOK_map_shift {n k : ℕ} :
    ∀ {l : List DGate}, GatesVarOK n l → GatesVarOK n (l.map (DGate.shift k))
  | [], _ => trivial
  | _ :: l, h => ⟨gateVarOK_shift h.1, gatesVarOK_map_shift h.2⟩

theorem gatesVarOK_map_compose {n k : ℕ} {f : ℕ → ℕ} :
    ∀ {l : List DGate}, GatesVarOK n l → GatesVarOK n (l.map (DGate.compose f k))
  | [], _ => trivial
  | _ :: l, h => ⟨gateVarOK_compose h.1, gatesVarOK_map_compose h.2⟩

theorem gatesVarOK_snoc {n : ℕ} {gs : List DGate} (h : GatesVarOK n gs) (g : DGate)
    (h1 : SrcVarOK n g.l) (h2 : SrcVarOK n g.r) : GatesVarOK n (gs ++ [g]) := by
  induction gs with
  | nil => exact ⟨⟨h1, h2⟩, trivial⟩
  | cons x xs ih => exact ⟨h.1, ih h.2⟩

/-- `Dag.compose` 的门表也只在原变量范围内读。 -/
theorem gatesVarOK_composeDag {n : ℕ} {D₁ D₂ : Dag} {f : ℕ → ℕ}
    (h₁ : GatesVarOK n D₁.gates) (h₂ : GatesVarOK n D₂.gates) :
    GatesVarOK n (Dag.compose D₁ f D₂).gates := by
  rw [Dag.compose]
  exact gatesVarOK_append h₁ (gatesVarOK_map_compose h₂)

/-- **`ofCircuit` 的门表只读前 `n` 位变量**（`0 < n`）。 -/
theorem gatesVarOK_ofCircuit {n : ℕ} (c : Circuit n) (hn : 0 < n) :
    GatesVarOK n (ofCircuit c).gates := by
  induction c with
  | var i => exact ⟨⟨i.isLt, i.isLt⟩, trivial⟩
  | const b => exact ⟨⟨hn, hn⟩, trivial⟩
  | «not» c ih =>
      exact gatesVarOK_snoc ih { kind := .not, l := .gate ((ofCircuit c).size - 1), r := .var 0 }
        (by simp [SrcVarOK]) (by simp [SrcVarOK, hn])
  | «and» c d ihc ihd =>
      exact gatesVarOK_snoc
        (gatesVarOK_append ihc (gatesVarOK_map_shift ihd))
        { kind := .and, l := .gate ((ofCircuit c).size - 1),
          r := .gate ((ofCircuit c).size + (ofCircuit d).size - 1) }
        (by simp [SrcVarOK]) (by simp [SrcVarOK])
  | «or» c d ihc ihd =>
      exact gatesVarOK_snoc
        (gatesVarOK_append ihc (gatesVarOK_map_shift ihd))
        { kind := .or, l := .gate ((ofCircuit c).size - 1),
          r := .gate ((ofCircuit c).size + (ofCircuit d).size - 1) }
        (by simp [SrcVarOK]) (by simp [SrcVarOK])

/-- **`toDagS` 的门表只读前 `N` 位变量**（`WF` 给）。 -/
theorem gatesVarOK_toDagS {N : ℕ} {F : DagFamily N} (h : WF F) :
    GatesVarOK N (toDagS F).gates :=
  gatesVarOK_of_gateListOK N 0 (gateListOK_toDagS F h)

/-- **`toDagS` 的整段求值**（`x : ℕ → Bool` 口径，入口层可直接用）。 -/
theorem evalList_toDagS_of_bits {N : ℕ} (F : DagFamily N) (x : ℕ → Bool) (y : Fin N → Bool)
    (hbits : ∀ i, (F.bits i).eval x = some (y i)) :
    ∃ v : Fin N → List Bool,
      evalList x [] (toDagS F).gates = some (resCat (List.ofFn v)) ∧
      (∀ i, (v i).length = (F.bits i).size) ∧
      (∀ i, (v i).getLast? = some (y i)) := by
  have hbit : ∀ i : Fin N, evalList x [] (F.bits i).gates
      = some ((evalList x [] (F.bits i).gates).getD []) := by
    intro i
    obtain ⟨vs, hvs, -⟩ := (Dag.eval_iff (F.bits i) x (y i)).mp (hbits i)
    rw [hvs]
    rfl
  refine ⟨fun i => (evalList x [] (F.bits i).gates).getD [], ?_, ?_, ?_⟩
  · have hblocks : evalBlocks x (List.ofFn F.bits)
        = some (List.ofFn (fun i => (evalList x [] (F.bits i).gates).getD [])) := by
      refine evalBlocks_ext x (List.ofFn F.bits) _ ?_ ?_
      · exact (List.length_ofFn).trans (List.length_ofFn).symm
      · intro p hp
        rw [List.getElem_ofFn (f := F.bits) (by simpa using hp)]
        rw [List.getElem_ofFn (f := fun i => (evalList x [] (F.bits i).gates).getD [])
          (by simpa using hp)]
        exact hbit ⟨p, by simpa using hp⟩
    rw [toDagS, evalList_concatShift_nil, hblocks]
    rfl
  · intro i
    obtain ⟨vs, hvs, -⟩ := (Dag.eval_iff (F.bits i) x (y i)).mp (hbits i)
    have hlen := evalList_length x (F.bits i).gates [] vs hvs
    rw [Dag.size]
    show ((evalList x [] (F.bits i).gates).getD []).length = (F.bits i).gates.length
    rw [show (evalList x [] (F.bits i).gates).getD [] = vs by rw [hvs]; rfl]
    simpa using hlen
  · intro i
    obtain ⟨vs, hvs, hlast⟩ := (Dag.eval_iff (F.bits i) x (y i)).mp (hbits i)
    show ((evalList x [] (F.bits i).gates).getD []).getLast? = some (y i)
    rw [show (evalList x [] (F.bits i).gates).getD [] = vs by rw [hvs]; rfl]
    exact hlast

/-- 出口 + `TB` 层（以 `RowW` 为输入宽度）。 -/
noncomputable def layerDag (k m : ℕ) (M : TM (Fin k) (Fin m)) (T TB : ℕ) : Dag :=
  Dag.compose
    (toDagS (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB))
    (compSrcS (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB))
    (acceptDag T M)

/-- **总装 DAG**：入口 → `TB` 层 → 出口，接成单个 `Dag`（`n` 位输入 → 1 位输出）。 -/
noncomputable def bridgeDag (k m : ℕ) (M : TM (Fin k) (Fin m)) (T TB n : ℕ) : Dag :=
  Dag.compose (toDagS (initFam T M n)) (compSrcS (initFam T M n)) (layerDag k m M T TB)

/-- 总装 DAG 的初始行：`M` 在 `List.ofFn x` 上的初始配置、头在 `0`。 -/
noncomputable def startRow {k m : ℕ} (M : TM (Fin k) (Fin m)) (T n : ℕ)
    (x : Fin n → Bool) : Fin (RowW T k m) → Bool :=
  toRowB T M ⟨0, by omega⟩ (M.init (List.ofFn x))

theorem startRow_eq_initRow {k m : ℕ} (M : TM (Fin k) (Fin m)) (T n : ℕ)
    (x : Fin n → Bool) : startRow M T n x = initRow T M (List.ofFn x) := by
  rw [startRow, initRow_eq_toRowB]

/-- `TB` 步之后的那个行（头轨迹 = `headTraj`）。 -/
noncomputable def endRow {k m : ℕ} (M : TM (Fin k) (Fin m)) (T TB n : ℕ)
    (x : Fin n → Bool) : Fin (RowW T k m) → Bool :=
  toRowB T M (headTraj (2 * T + 1) (dirTraj M (M.init (List.ofFn x))) ⟨0, by omega⟩ TB)
    (M.run TB (M.init (List.ofFn x)))

/-- 入口每一位电路的规模是正的（`ofCircuit` 不改规模，公式规模 ≥ 1）。 -/
theorem size_initFam_bits_pos (k m : ℕ) (M : TM (Fin k) (Fin m)) (T n : ℕ)
    (i : Fin (RowW T k m)) : 0 < ((initFam T M n).bits i).size := by
  show 0 < (ofCircuit (initRowCirc T M n i)).size
  rw [size_ofCircuit]
  exact Circuit.size_pos _

/-- **总装 DAG 的语义**：`StepsSimulates` 一交，这里就是「接受位」。 -/
theorem bridgeDag_eval (k m T TB n : ℕ) (M : TM (Fin k) (Fin m))
    (hsteps : StepsSimulates k m M T)
    (hWF : WF (PvsNP.DagLayer.dagStepRow T k m M))
    (hTB : TB ≤ T) (x : Fin n → Bool)
    (hno : ∀ t, t < TB → ¬ M.halted (M.run t (M.init (List.ofFn x)))) :
    (bridgeDag k m M T TB n).eval (Dag.extend x)
      = some ((M.run TB (M.init (List.ofFn x))).state == M.accept) := by
  have hWFmid : WF (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB) :=
    WF_iterateS _ hWF TB
  -- ① 入口：每位的语义
  have hentry : ∀ i, ((initFam T M n).bits i).eval (Dag.extend x) = some (startRow M T n x i) := by
    intro i
    rw [startRow_eq_initRow]
    simpa [Dag.evalFin] using initFam_evalBit T M n x i
  obtain ⟨v₁, hV₁, hlen₁, hlast₁⟩ :=
    evalList_toDagS_of_bits (initFam T M n) (Dag.extend x) (startRow M T n x) hentry
  have hir₁ : ∀ i, i < RowW T k m → (resCat (List.ofFn v₁))[compSrcS (initFam T M n) i]?
      = some (Dag.extend (startRow M T n x) i) := by
    intro i hi
    have hcs : compSrcS (initFam T M n) i = outIdxS (initFam T M n) ⟨i, hi⟩ := by
      simp [compSrcS, hi]
    rw [hcs]
    have hpos : 0 < (v₁ ⟨i, hi⟩).length := by
      rw [hlen₁ ⟨i, hi⟩]
      exact size_initFam_bits_pos k m M T n ⟨i, hi⟩
    rw [resCat_outIdxS _ v₁ (startRow M T n x) hlen₁ hlast₁ ⟨i, hi⟩ hpos]
    congr 1
    simp [Dag.extend, hi]
  -- ② TB 层：Kleisli 迭代
  have hmid : (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB).eval (startRow M T n x)
      = some (endRow M T TB n x) := by
    rw [eval_iterateS _ hWF TB]
    exact stepsSimulates_evalPow hsteps hWF TB (M.init (List.ofFn x)) ⟨0, by omega⟩ hTB hno
  have hbits₂ : ∀ i, ((iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB).bits i).eval
      (Dag.extend (startRow M T n x)) = some (endRow M T TB n x i) := by
    intro i
    have h := (DagFamily.eval_eq_some_iff _ (startRow M T n x) (endRow M T TB n x)).mp hmid i
    exact h
  obtain ⟨v₂, hV₂, hlen₂, hlast₂⟩ :=
    evalList_toDagS_of_bits (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB)
      (Dag.extend (startRow M T n x)) (endRow M T TB n x) hbits₂
  have hir₂ : ∀ i, i < RowW T k m →
      (resCat (List.ofFn v₂))[compSrcS (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB) i]?
        = some (Dag.extend (endRow M T TB n x) i) := by
    intro i hi
    have hcs : compSrcS (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB) i
        = outIdxS (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB) ⟨i, hi⟩ := by
      simp [compSrcS, hi]
    rw [hcs]
    have hpos : 0 < (v₂ ⟨i, hi⟩).length := by
      rw [hlen₂ ⟨i, hi⟩]
      exact (hWFmid ⟨i, hi⟩).1
    rw [resCat_outIdxS _ v₂ (endRow M T TB n x) hlen₂ hlast₂ ⟨i, hi⟩ hpos]
    congr 1
    simp [Dag.extend, hi]
  -- ③ 出口
  have hb₂ : GatesVarOK (RowW T k m) (acceptDag T M).gates :=
    gatesVarOK_ofCircuit (acceptBit T M) (by unfold RowW; omega)
  have hne₂ : 0 < (acceptDag T M).size :=
    Dag.eval_pos (acceptDag T M) (Dag.extend (endRow M T TB n x))
      (acceptDag_eval_toRowB T M _ (M.run TB (M.init (List.ofFn x))))
  -- ④ 层 + 出口
  have hinner : (layerDag k m M T TB).eval (Dag.extend (startRow M T n x))
      = some ((M.run TB (M.init (List.ofFn x))).state == M.accept) := by
    rw [layerDag,
      eval_compose_eq (toDagS (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB))
        (acceptDag T M) (compSrcS (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB))
        (RowW T k m) (Dag.extend (startRow M T n x)) (Dag.extend (endRow M T TB n x))
        (resCat (List.ofFn v₂)) hV₂ hir₂ hb₂ hne₂]
    exact acceptDag_eval_toRowB T M _ (M.run TB (M.init (List.ofFn x)))
  -- ⑤ 入口 + (层 + 出口)
  have hbInner : GatesVarOK (RowW T k m) (layerDag k m M T TB).gates := by
    rw [layerDag]
    exact gatesVarOK_composeDag (gatesVarOK_toDagS hWFmid) hb₂
  have hneInner : 0 < (layerDag k m M T TB).size := by
    rw [layerDag, Dag.size_compose]
    omega
  rw [bridgeDag,
    eval_compose_eq (toDagS (initFam T M n)) (layerDag k m M T TB) (compSrcS (initFam T M n))
      (RowW T k m) (Dag.extend x) (Dag.extend (startRow M T n x)) (resCat (List.ofFn v₁))
      hV₁ hir₁ hbInner hneInner]
  exact hinner

/-- 总装 DAG 的规模（精确式）。 -/
theorem bridgeDag_size (k m T TB n : ℕ) (M : TM (Fin k) (Fin m)) :
    (bridgeDag k m M T TB n).size
      = (initFam T M n).size
          + (iterateS (PvsNP.DagLayer.dagStepRow T k m M) TB).size
          + (acceptDag T M).size := by
  rw [bridgeDag, layerDag, Dag.size_compose, Dag.size_compose, toDagS_size, toDagS_size]
  omega

/-- **总装 DAG 的规模界**。 -/
theorem bridgeDag_size_le (k m T TB n : ℕ) (M : TM (Fin k) (Fin m)) :
    (bridgeDag k m M T TB n).size
      ≤ 20000 * ((T + 1) * (k + 1) * (m + 1)) ^ 5 * (TB + 1) := by
  have h := size_total_le T k m TB n M
  have hR : RowW T k m * (initFam T M n).size ≥ (initFam T M n).size := by
    have : 1 ≤ RowW T k m := by unfold RowW; omega
    calc (initFam T M n).size = 1 * (initFam T M n).size := (Nat.one_mul _).symm
      _ ≤ RowW T k m * (initFam T M n).size := Nat.mul_le_mul_right _ this
  rw [bridgeDag_size]
  omega

/-! ## §4 接到 `PolyTimeBridge` -/

/-- **总装结论**：`StepsSimulates` + 多项式步数 ⇒ `PolyTimeBridge C K`。

* `hL`：`C` 是 `L` 的真值表性质（`NaturalFinal.testFn_eq_decider_list` 的前提）；
* `hdec`：`M` 在 `p.eval n` 步内判定 `L`（`P` 的定义口径，无显式次数）；
* `hsteps` / `hWF`：N30 的两块（任意 `T` 的 T 层模拟 + 单层良构）；
* `hno`：跑到时界之前没停机（`DecidesInTime` 只说「恰好到 `p.eval` 时停」，见汇报）；
* `hK`：纯算术缺口 —— §2 的界 `≤ (2^m)^K + K`（`K` 由调用方显式给出）。 -/
theorem polyTimeBridge_of_steps (C : Property) (L : Language) {k mm : ℕ}
    (M : TM (Fin k) (Fin mm)) (p : Polynomial ℕ) (K : ℕ)
    (hL : ∀ n (f : PvsNP.Natural.BoolFn n), truthTable f ∈ L ↔ f ∈ C n)
    (hdec : PvsNP.DecidesInTime M L (fun n => p.eval n))
    (hWF : ∀ T, WF (PvsNP.DagLayer.dagStepRow T k mm M))
    (hsteps : ∀ T, StepsSimulates k mm M T)
    (hno : ∀ m (v : Fin (2 ^ m) → Bool) (t : ℕ), t < p.eval (2 ^ m) →
      ¬ M.halted (M.run t (M.init (List.ofFn v))))
    (hK : ∀ m, 20000 * ((p.eval (2 ^ m) + 1) * (k + 1) * (mm + 1)) ^ 5 * (p.eval (2 ^ m) + 1)
      ≤ (2 ^ m) ^ K + K) :
    PvsNP.Natural.PolyTimeBridge C K := by
  intro m
  let T : ℕ := p.eval (2 ^ m)
  refine ⟨bridgeDag k mm M T T (2 ^ m), ?_, ?_⟩
  · refine le_trans (bridgeDag_size_le k mm T T (2 ^ m) M) ?_
    exact hK m
  · intro v
    classical
    show (bridgeDag k mm M T T (2 ^ m)).evalFin v = some (testFn C m v)
    rw [Dag.evalFin, bridgeDag_eval k mm T T (2 ^ m) M (hsteps T) (hWF T) (le_refl T) v
      (hno m v)]
    congr 1
    rw [PvsNP.Natural.testFn_eq_decider_list hL m v]
    -- `(state == accept) = decide (List.ofFn v ∈ L)`
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_iff]
    have hlen : (List.ofFn v).length = 2 ^ m := by simp
    have hmem := (hdec (List.ofFn v)).2
    rw [hlen] at hmem
    exact hmem

/-! ## §5 公理审计 -/

#print axioms PvsNP.BridgeAssembly.headTraj_add
#print axioms PvsNP.BridgeAssembly.headTraj_congr
#print axioms PvsNP.BridgeAssembly.stepsSimulates_of_dir
#print axioms PvsNP.BridgeAssembly.stepsSimulates_evalPow
#print axioms PvsNP.BridgeAssembly.rowW_le
#print axioms PvsNP.BridgeAssembly.rowW_succ_le
#print axioms PvsNP.BridgeAssembly.size_idFam2
#print axioms PvsNP.BridgeAssembly.size_iterateS_le
#print axioms PvsNP.BridgeAssembly.size_initFam_le
#print axioms PvsNP.BridgeAssembly.size_step_le
#print axioms PvsNP.BridgeAssembly.size_entry_le
#print axioms PvsNP.BridgeAssembly.size_layer_le
#print axioms PvsNP.BridgeAssembly.size_accept_le
#print axioms PvsNP.BridgeAssembly.arith_Y
#print axioms PvsNP.BridgeAssembly.size_total_le
#print axioms PvsNP.BridgeAssembly.gatesVarOK_ofCircuit
#print axioms PvsNP.BridgeAssembly.gatesVarOK_toDagS
#print axioms PvsNP.BridgeAssembly.gatesVarOK_composeDag
#print axioms PvsNP.BridgeAssembly.evalList_toDagS_of_bits
#print axioms PvsNP.BridgeAssembly.size_initFam_bits_pos
#print axioms PvsNP.BridgeAssembly.bridgeDag_eval
#print axioms PvsNP.BridgeAssembly.bridgeDag_size
#print axioms PvsNP.BridgeAssembly.bridgeDag_size_le
#print axioms PvsNP.BridgeAssembly.polyTimeBridge_of_steps

end PvsNP.BridgeAssembly
