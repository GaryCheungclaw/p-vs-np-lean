import PvsNP.MulVarHornerTMOk

/-!
# L186 · 一般系数表 Horner：每轮用不同的 `c_k`

L177 的 `hornerTM b c K` 把**加数 `c` 固定**跑 `K` 轮。多项式
`((…((0*b+c₁)*b+c₂)…)*b+c_K)` 需要**每轮换一个系数**。

本文件造 `hornerPolyTM cs b`（`cs : List ℕ` = 系数表 `[c₁,…,c_K]`，`K = cs.length`）：

* 状态沿用 `HSt`（`running r inner`，`r` = 还剩几轮）；
* `δ` 在乘法相按**剩余轮数** `r` 查表：本轮系数 `c_k = cs.getD (cs.length - r) 0`
  （`k = cs.length - r` 就是当前下标，**不把整张表塞进状态空间**，只用下标 + `getD`）；
* 复制相 / 切换 / 终态与 `hornerTM` 逐字相同（与 `c` 无关）。

## 本文件交付（分层）

| 定理 | 内容 |
|---|---|
| `hornerPolyTM` | 一般系数表 Horner 单机 |
| `poly_delta_eq` | **换 `c` 桥（δ 层）**：`r` 相同、`c = cs.getD (cs.length - r) 0` 时，两机 `δ` 逐字一致 |
| `poly_step_eq` | **换 `c` 桥（step 层）**：同上前提下，两机 `step` 逐字一致（状态形状不变） |

判据：零 sorry / 零 admit。
-/

namespace PvsNP
namespace MulVarHornerPoly

open PvsNP.HeadTM3
open PvsNP.MulVarRound
open PvsNP.MulVarHornerTM

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 机械：系数表 Horner 单机 -/

/-- **`hornerPolyTM cs b`**：系数表 `cs = [c₁,…,c_K]`，`b` = 基数。
`start = running K mulEntry`（`K = cs.length`），`accept = running 0 (Sum.inr 0)`。

δ 的乘法相按剩余轮数 `r` 取 `c_k = cs.getD (cs.length - r) 0`；其余相与 `hornerTM` 相同、与 `c` 无关。 -/
def hornerPolyTM (cs : List ℕ) (b : ℕ) : TM HSt ΓH where
  start := HSt.running cs.length mulEntry
  accept := HSt.running 0 (Sum.inr 0)
  reject := HSt.bad
  blank := hz
  inp := fun x => PvsNP.TranscodeU.c2h (some x)
  δ := fun s g =>
    match s with
    | HSt.running r inner =>
        match inner with
        | Sum.inl ms =>
            let c := cs.getD (cs.length - r) 0
            if ms = (mulRound c).accept then
              (HSt.running r (Sum.inr 9), g, Dir.stay)
            else
              let t := (mulRound c).δ ms g
              (HSt.running r (Sum.inl t.1), t.2.1, t.2.2)
        | Sum.inr q =>
            if q = 0 then
              (if r ≤ 1 then HSt.running 0 (Sum.inr 0)
               else HSt.running (r - 1) mulEntry, g, Dir.stay)
            else
              let t := (PvsNP.MulVarHorner.dupT b).δ q g
              (HSt.running r (Sum.inr t.1), t.2.1, t.2.2)
    | HSt.bad => (HSt.bad, g, Dir.stay)

/-! ## 2. 换 `c` 桥（δ 层）：`r` 相同 + 系数对齐 ⇒ `δ` 逐字一致 -/

/-- **`poly_delta_eq`（核心桥）**：在状态 `running r inner` 上，若 `c = cs.getD (cs.length - r) 0`
（即本轮该用的系数），则 `hornerPolyTM cs b` 与 `hornerTM b c K'` 的 `δ` **逐字相同**。

这就是「换 `c` 不改状态形状」的 δ 层版本：换系数只改查表结果，状态的相结构（`Sum.inl`/`Sum.inr`、
`r`）原样保留。注意对任意 `K'` 都成立（`hornerTM` 的 `δ` 不依赖 `K`）。 -/
theorem poly_delta_eq (cs : List ℕ) (b K' r : ℕ) (inner : (ℕ ⊕ (SepSt ⊕ ℕ)) ⊕ ℕ)
    (c : ℕ) (hc : c = cs.getD (cs.length - r) 0) (g : ΓH) :
    (hornerPolyTM cs b).δ (HSt.running r inner) g =
      (hornerTM b c K').δ (HSt.running r inner) g := by
  subst hc
  cases inner with
  | inl ms =>
      cases ms with
      | inl n => simp only [hornerPolyTM, hornerTM]
      | inr x => cases x with
        | inl s => simp only [hornerPolyTM, hornerTM]
        | inr n => simp only [hornerPolyTM, hornerTM]
  | inr q => cases q with
    | zero => simp only [hornerPolyTM, hornerTM]
    | succ q => simp only [hornerPolyTM, hornerTM]

/-- **`move_eq`**：两机 `move` 只差 `blank`（都 `hz`），逐字相同（对任意 `d`）。 -/
theorem move_eq (cs : List ℕ) (b c K' : ℕ) (s : HSt)
    (l : List ΓH) (a : ΓH) (R : List ΓH) (d : Dir) :
    (hornerPolyTM cs b).move s l a R d = (hornerTM b c K').move s l a R d := by
  cases d <;> cases l <;> cases R <;> rfl

/-! ## 3. 换 `c` 桥（step 层）：`halted` 一致 + `δ` 一致 ⇒ `step` 一致 -/

/-- **`poly_step_eq`（核心桥，step 层）**：状态 `running r inner` 上，`c = cs.getD (cs.length - r) 0`
时，两机 `step` 逐字相同。证明：`halted` 只依赖 `accept/reject`（两机相同）与状态（相同），
未停机分支 `move` 只依赖 `blank`（两机都 `hz`）+ `δ`（`poly_delta_eq`）。 -/
theorem poly_step_eq (cs : List ℕ) (b K' r : ℕ) (inner : (ℕ ⊕ (SepSt ⊕ ℕ)) ⊕ ℕ)
    (c : ℕ) (hc : c = cs.getD (cs.length - r) 0)
    (l : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerPolyTM cs b).step ⟨HSt.running r inner, l, g, R⟩ =
      (hornerTM b c K').step ⟨HSt.running r inner, l, g, R⟩ := by
  have hhalt : (hornerPolyTM cs b).halted ⟨HSt.running r inner, l, g, R⟩
      = (hornerTM b c K').halted ⟨HSt.running r inner, l, g, R⟩ := by
    simp only [TM.halted, hornerPolyTM, hornerTM]
  have hδ := poly_delta_eq cs b K' r inner c hc g
  simp only [TM.step, hhalt]
  split
  · rfl
  · change (hornerPolyTM cs b).move ((hornerPolyTM cs b).δ (HSt.running r inner) g).1 l
        ((hornerPolyTM cs b).δ (HSt.running r inner) g).2.1 R
        ((hornerPolyTM cs b).δ (HSt.running r inner) g).2.2
      = (hornerTM b c K').move ((hornerTM b c K').δ (HSt.running r inner) g).1 l
        ((hornerTM b c K').δ (HSt.running r inner) g).2.1 R
        ((hornerTM b c K').δ (HSt.running r inner) g).2.2
    rw [hδ]
    exact move_eq cs b c K' _ l _ R _

/-! ## 4. 本轮的系数 `pc cs r` 与累积器（按「剩余轮数」递归） -/

/-- 当前剩余 `r` 轮时该用的系数：`cs.getD (cs.length - r) 0`。
`r = cs.length` 时取 `c₁`，逐轮递减到 `r = 1` 时取 `c_K`。 -/
def pc (cs : List ℕ) (r : ℕ) : ℕ := cs.getD (cs.length - r) 0

/-- 多项式值：从 `a` 起，剩余 `r, r-1, …, 1` 轮依次 `a ↦ a*b + pc cs r`。
`valR cs b cs.length 0 = (((…(0*b+c₁)*b+c₂)…)*b+c_K)`。 -/
def valR (cs : List ℕ) (b : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | (r + 1), a => valR cs b r (a * b + pc cs (r + 1))

/-- 左带空白前缀累计宽度（每轮加 `a + b + 2`）。 -/
def blankR (cs : List ℕ) (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | (r + 1), a => (a + b + 2) + blankR cs b r (a * b + pc cs (r + 1))

/-- 总步数（每轮 `mulRoundSteps + 1 + dupTSteps + 1`）。 -/
def runLenR (cs : List ℕ) (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | (r + 1), a =>
      (mulRoundSteps a b (pc cs (r + 1)) + 1
        + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs (r + 1)) b + 1)
      + runLenR cs b r (a * b + pc cs (r + 1))

/-- `poly_step_eq` 的 `cfS` 入口版（与 `hstep_*` 的 `cfS` 形对齐）。 -/
theorem poly_step_eq_cfS (cs : List ℕ) (b K' r : ℕ) (inner : (ℕ ⊕ (SepSt ⊕ ℕ)) ⊕ ℕ)
    (c : ℕ) (hc : c = cs.getD (cs.length - r) 0)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerPolyTM cs b).step (cfS (HSt.running r inner) L (g :: R)) =
      (hornerTM b c K').step (cfS (HSt.running r inner) L (g :: R)) := by
  rw [cfS_cons]
  exact poly_step_eq cs b K' r inner c hc L g R

/-! ## 5. 各相的单步（经 `poly_step_eq` 换到 horner 版） -/

/-- 乘法相单步（poly 版）：与 `mulRound (pc cs r)` 逐字一致。 -/
theorem poly_hstep_mul (cs : List ℕ) (b K' r a : ℕ)
    (ms : ℕ ⊕ (SepSt ⊕ ℕ))
    (hacc : ms ≠ (mulRound (pc cs r)).accept) (hrej : ms ≠ (mulRound (pc cs r)).reject)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerPolyTM cs b).step (cfS (HSt.running r (Sum.inl ms)) L (g :: R)) =
      ⟨HSt.running r (Sum.inl ((mulRound (pc cs r)).step ⟨ms, L, g, R⟩).state),
        ((mulRound (pc cs r)).step ⟨ms, L, g, R⟩).left,
        ((mulRound (pc cs r)).step ⟨ms, L, g, R⟩).head,
        ((mulRound (pc cs r)).step ⟨ms, L, g, R⟩).right⟩ := by
  rw [poly_step_eq_cfS cs b K' r (Sum.inl ms) (pc cs r) rfl L g R]
  exact hstep_mul b (pc cs r) K' r ms hacc hrej L g R

/-- 乘法相出口（poly 版）：一步切复制相。 -/
theorem poly_hstep_bridge (cs : List ℕ) (b K' r : ℕ) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerPolyTM cs b).step (cfS (HSt.running r (Sum.inl ((mulRound (pc cs r)).accept))) L (g :: R)) =
      cfS (HSt.running r (Sum.inr 9)) L (g :: R) := by
  rw [poly_step_eq_cfS cs b K' r (Sum.inl ((mulRound (pc cs r)).accept)) (pc cs r) rfl L g R]
  exact hstep_bridge b (pc cs r) K' r L g R

theorem poly_hstep_bridge_list (cs : List ℕ) (b K' r : ℕ) (L R : List ΓH) :
    (hornerPolyTM cs b).step (cfS (HSt.running r (Sum.inl (Sum.inr (Sum.inr 9)))) L R) =
      cfS (HSt.running r (Sum.inr 9)) L R := by
  cases R with
  | nil =>
    rw [show cfS (HSt.running r (Sum.inl (Sum.inr (Sum.inr 9)))) L ([] : List ΓH)
        = cfS (HSt.running r (Sum.inl (Sum.inr (Sum.inr 9)))) L [hz] from rfl]
    exact poly_hstep_bridge cs b K' r L hz []
  | cons g R' => exact poly_hstep_bridge cs b K' r L g R'

/-- 复制相单步（poly 版）：`q ≠ 0` 时与 `dupT` 逐字一致。 -/
theorem poly_hstep_dup (cs : List ℕ) (b K' r : ℕ) (q : ℕ) (hq : q ≠ 0) (hq9 : 9 ≤ q)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerPolyTM cs b).step (cfS (HSt.running r (Sum.inr q)) L (g :: R)) =
      ⟨HSt.running r (Sum.inr ((PvsNP.MulVarHorner.dupT b).step ⟨q, L, g, R⟩).state),
        ((PvsNP.MulVarHorner.dupT b).step ⟨q, L, g, R⟩).left,
        ((PvsNP.MulVarHorner.dupT b).step ⟨q, L, g, R⟩).head,
        ((PvsNP.MulVarHorner.dupT b).step ⟨q, L, g, R⟩).right⟩ := by
  rw [poly_step_eq_cfS cs b K' r (Sum.inr q) (pc cs r) rfl L g R]
  exact hstep_dup b (pc cs r) K' r q hq hq9 L g R

/-- 复制相出口（poly 版）：一步切下一轮 / 终态。 -/
theorem poly_hstep_reset (cs : List ℕ) (b K' r : ℕ) (hr : 1 ≤ r)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerPolyTM cs b).step (cfS (HSt.running r (Sum.inr 0)) L (g :: R)) =
      (if r ≤ 1 then cfS (HSt.running 0 (Sum.inr 0)) L (g :: R)
       else cfS (HSt.running (r - 1) mulEntry) L (g :: R)) := by
  rw [poly_step_eq_cfS cs b K' r (Sum.inr 0) (pc cs r) rfl L g R]
  exact hstep_reset b (pc cs r) K' r hr L g R

theorem poly_hstep_reset_list (cs : List ℕ) (b K' r : ℕ) (hr : 1 ≤ r) (L R : List ΓH) :
    (hornerPolyTM cs b).step (cfS (HSt.running r (Sum.inr 0)) L R) =
      (if r ≤ 1 then cfS (HSt.running 0 (Sum.inr 0)) L R
       else cfS (HSt.running (r - 1) mulEntry) L R) := by
  cases R with
  | nil =>
    rw [show cfS (HSt.running r (Sum.inr 0)) L ([] : List ΓH)
        = cfS (HSt.running r (Sum.inr 0)) L [hz] from rfl]
    rw [poly_hstep_reset cs b K' r hr L hz []]
    rfl
  | cons g R' => exact poly_hstep_reset cs b K' r hr L g R'

/-! ## 6. 整相 `run` 与 `hornerTM` 逐字同步 -/

/-- 乘法相整段（poly 版）。 -/
theorem poly_run_mul (cs : List ℕ) (b K' r a : ℕ) (L : List ΓH) :
    ∀ (t : ℕ), t ≤ mulRoundSteps a b (pc cs r) →
      (hornerPolyTM cs b).run t (cfS (HSt.running r mulEntry) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))) =
        ⟨HSt.running r (Sum.inl ((mulRound (pc cs r)).run t
            (cfS (Sum.inl 0) L
              (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state),
          ((mulRound (pc cs r)).run t (cfS (Sum.inl 0) L
            (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).left,
          ((mulRound (pc cs r)).run t (cfS (Sum.inl 0) L
            (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).head,
          ((mulRound (pc cs r)).run t (cfS (Sum.inl 0) L
            (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).right⟩
  | 0, _ => by
    simp only [TM.run, cfS_state', cfS_left, cfS_head', cfS_right', cfS_hdTl, mulEntry]
  | (t + 1), ht => by
    rw [TM.run_succ (M := hornerPolyTM cs b) t, poly_run_mul cs b K' r a L t (by omega)]
    rw [← cfS_cons]
    obtain ⟨hacc, hrej⟩ :=
      not_halted_pair (mulRound (pc cs r)) ((mulRound (pc cs r)).run t (cfS (Sum.inl 0) L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))))
        (mulRound_noHalt a b (pc cs r) L t (by omega))
    rw [poly_hstep_mul cs b K' r a _ hacc hrej]
    rw [← TM.run_succ (M := mulRound (pc cs r)) t]

/-- 复制相整段（poly 版）。 -/
theorem poly_run_dup (cs : List ℕ) (b K' r : ℕ) (q0 m₁ : ℕ) (Lo Ro : List ΓH) :
    ∀ (t : ℕ), t ≤ PvsNP.MulVarHorner.dupTSteps m₁ b →
      (∀ i, i < t → 9 ≤ ((PvsNP.MulVarHorner.dupT b).run i
        (cfS q0 Lo Ro)).state) →
      (hornerPolyTM cs b).run t (cfS (HSt.running r (Sum.inr q0)) Lo Ro) =
        ⟨HSt.running r (Sum.inr ((PvsNP.MulVarHorner.dupT b).run t
            (cfS q0 Lo Ro)).state),
          ((PvsNP.MulVarHorner.dupT b).run t (cfS q0 Lo Ro)).left,
          ((PvsNP.MulVarHorner.dupT b).run t (cfS q0 Lo Ro)).head,
          ((PvsNP.MulVarHorner.dupT b).run t (cfS q0 Lo Ro)).right⟩
  | 0, _, _ => by
    simp only [TM.run, cfS_state', cfS_left, cfS_head', cfS_right', cfS_hdTl]
  | (t + 1), ht, hge => by
    rw [TM.run_succ (M := hornerPolyTM cs b) t,
      poly_run_dup cs b K' r q0 m₁ Lo Ro t (by omega) (fun i hi => hge i (by omega))]
    rw [← cfS_cons]
    have hq9 := hge t (by omega)
    have hq0 : ((PvsNP.MulVarHorner.dupT b).run t (cfS q0 Lo Ro)).state ≠ 0 :=
      fun hc => by rw [hc] at hq9; omega
    rw [poly_hstep_dup cs b K' r _ hq0 hq9]
    rw [← TM.run_succ (M := PvsNP.MulVarHorner.dupT b) t]

/-! ## 7. 一轮：`mulRound ▸ 切换 ▸ dup ▸ 切换`（poly 版） -/

theorem poly_round_run (cs : List ℕ) (b K' r a : ℕ) (hr : 1 ≤ r) (L : List ΓH)
    (hge : ∀ i, i < PvsNP.MulVarHorner.dupTSteps (a * b + pc cs r) b →
      9 ≤ ((PvsNP.MulVarHorner.dupT b).run i
        (cfH 9 (hz :: (List.replicate (a + b + 1) hz ++ L))
          (List.replicate (a * b + pc cs r) hw ++ [hz]))).state) :
    (hornerPolyTM cs b).run
        (mulRoundSteps a b (pc cs r) + 1 + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs r) b + 1)
        (cfS (HSt.running r mulEntry) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = (if r ≤ 1 then
          cfS (HSt.running 0 (Sum.inr 0))
            (hz :: (List.replicate (a + b + 1) hz ++ L))
            (List.replicate (a * b + pc cs r) hw ++ (hx :: (List.replicate b hw ++ [hz])))
         else
          cfS (HSt.running (r - 1) mulEntry)
            (hz :: (List.replicate (a + b + 1) hz ++ L))
            (List.replicate (a * b + pc cs r) hw ++ (hx :: (List.replicate b hw ++ [hz])))) := by
  have hsplit : mulRoundSteps a b (pc cs r) + 1 + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs r) b + 1
      = mulRoundSteps a b (pc cs r) + (1 + (PvsNP.MulVarHorner.dupTSteps (a * b + pc cs r) b + 1)) := by omega
  rw [hsplit]
  rw [TM.run_add (m := mulRoundSteps a b (pc cs r))]
  rw [poly_run_mul cs b K' r a L (mulRoundSteps a b (pc cs r)) le_rfl]
  have hmr := PvsNP.MulVarRoundHalt.mulRound_run_uncond a b (pc cs r) L
  rw [hmr]
  rw [cfS_state', cfS_left, cfS_head', cfS_right', ← cfS_hdTl]
  rw [TM.run_add (m := 1)]
  rw [run_one' (M := hornerPolyTM cs b)]
  rw [poly_hstep_bridge_list cs b K' r]
  rw [TM.run_add (m := PvsNP.MulVarHorner.dupTSteps (a * b + pc cs r) b)]
  rw [poly_run_dup cs b K' r 9 (a * b + pc cs r)
      (hz :: (List.replicate (a + b + 1) hz ++ L))
      (List.replicate (a * b + pc cs r) hw ++ [hz])
      (PvsNP.MulVarHorner.dupTSteps (a * b + pc cs r) b) le_rfl hge]
  rw [dupT_spec_cfS (a * b + pc cs r) b (List.replicate (a + b + 1) hz ++ L)]
  rw [cfS_state', cfS_left, cfS_head', cfS_right', ← cfS_hdTl]
  rw [run_one' (M := hornerPolyTM cs b)]
  rw [poly_hstep_reset_list cs b K' r hr]

/-! ## 8. `r` 轮（按「剩余轮数」归纳，单机不换表） -/

theorem hornerPoly_runR (cs : List ℕ) (b : ℕ) :
    ∀ (r' : ℕ) (a : ℕ) (L : List ΓH),
      (hornerPolyTM cs b).run (runLenR cs b (r' + 1) a)
          (cfS (HSt.running (r' + 1) mulEntry) L
            (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
        = cfS (HSt.running 0 (Sum.inr 0))
            (List.replicate (blankR cs b (r' + 1) a) hz ++ L)
            (List.replicate (valR cs b (r' + 1) a) hw
              ++ (hx :: (List.replicate b hw ++ [hz]))) := by
  intro r'
  induction r' with
  | zero =>
    intro a L
    have hge := (PvsNP.MulVarHornerTMOk.COk_all b (pc cs 1) 1 a L).1
    rw [show runLenR cs b (0 + 1) a
        = (mulRoundSteps a b (pc cs (0 + 1)) + 1
            + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs (0 + 1)) b + 1) from rfl]
    rw [poly_round_run cs b 0 (0 + 1) a (le_refl 1) L hge, if_pos (by omega)]
    rw [show blankR cs b (0 + 1) a = a + b + 2 from by simp [blankR],
        show valR cs b (0 + 1) a = a * b + pc cs 1 from by simp [valR]]
    rw [left_shift a b L]
  | succ r' ih =>
    intro a L
    have hge := (PvsNP.MulVarHornerTMOk.COk_all b (pc cs (r' + 2)) 1 a L).1
    rw [show runLenR cs b (r' + 2) a
        = (mulRoundSteps a b (pc cs (r' + 2)) + 1
            + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs (r' + 2)) b + 1)
          + runLenR cs b (r' + 1) (a * b + pc cs (r' + 2)) from rfl,
      TM.run_add (m := mulRoundSteps a b (pc cs (r' + 2)) + 1
        + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs (r' + 2)) b + 1)]
    rw [poly_round_run cs b 0 (r' + 2) a (by omega) L hge, if_neg (by omega)]
    rw [show r' + 2 - 1 = r' + 1 from by omega, left_shift a b L]
    rw [show blankR cs b (r' + 2) a
          = (a + b + 2) + blankR cs b (r' + 1) (a * b + pc cs (r' + 2)) from rfl,
        show valR cs b (r' + 2) a
          = valR cs b (r' + 1) (a * b + pc cs (r' + 2)) from rfl]
    rw [ih (a * b + pc cs (r' + 2)) (List.replicate (a + b + 2) hz ++ L)]
    rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]

/-- **`hornerPoly_run`**：`hornerPolyTM (c :: cs') b` 从 `running (c::cs').length mulEntry`、
初值 `a`、带子 `hw^a x hw^b z` 出发，跑 `runLenR` 步后落到接受态，值为
`valR (c::cs') b (c::cs').length a = (((…(a*b+c₁)*b+c₂)…)*b+c_K)`，空白前缀 `blankR`。 -/
theorem hornerPoly_run (c : ℕ) (cs' : List ℕ) (b : ℕ) (a : ℕ) (L : List ΓH) :
    (hornerPolyTM (c :: cs') b).run (runLenR (c :: cs') b (c :: cs').length a)
        (cfS (HSt.running (c :: cs').length mulEntry) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = cfS (HSt.running 0 (Sum.inr 0))
          (List.replicate (blankR (c :: cs') b (c :: cs').length a) hz ++ L)
          (List.replicate (valR (c :: cs') b (c :: cs').length a) hw
            ++ (hx :: (List.replicate b hw ++ [hz]))) := by
  have h := hornerPoly_runR (c :: cs') b cs'.length a L
  simpa [List.length_cons] using h

end MulVarHornerPoly
end PvsNP
