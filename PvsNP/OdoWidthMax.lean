import PvsNP.OdoPolyBound
import PvsNP.SpaceBoundTM

/-!
# L65 · 里程表机器（`odoTM d`）的**全程带宽上界**

`NOTES_L21_ODO.md` §I.3 / `OdoPolyBound` NOTES §5 留的缺口是「全程带宽 max」：
现有材料只给**分段口径**（设置段出口 `d+n+2`、复制段出口 `d(n+2)`、tick 段出口
`d(n+2)+1`、`tickCfgJ_width` 取等），但没有「跑到任意步 `i` 都不超界」的陈述。

本文件把它补上，用的不是逐相位带形归纳，而是一条更硬的**单调性**事实：

> 单带 TM 的带子只增不减 ⇒ `space`（= `odoWidth`）沿时间是**单调不降**的，
> 于是「整趟的 max」就等于「**终点**的带宽」，而终点带宽恰 `d(n+2)+1`（`odoExitWidth`）。

于是全程 `≤ d(n+2)+1` 一步到位，且**无需**逐相位估中间态（`NOTES_L21_ODO.md` §I.3
担心的「右扫进新格 +1」在单调性下自动被终点值吃掉——因为那些 `+1` 都发生在**终点之前**，
而带宽全程不减，终点的带宽已经包含了它们）。

## 交付

* §1 `odoWidth = Cfg.space`；单步 `odoWidth` 不减（`odoWidth_ostep_le`）；
* §2 `orun` 上带宽单调（`odoWidth_orun_mono`）；
* §3 终点带宽恰 `d(n+2)+1`（`odoExitWidth`）；
* §4 **整机带宽 max**（`odoWidth_max_orun`）：`∀ i ≤ odoTotalSteps d n, width ≤ d(n+2)+1`；
* §5 `orun` 与 `toTM.run` 在「终点前无询问」时同步（`orun_cfg_eq_toTM_upto`），
  并证终点前确无询问（`odo_no_ask_before`）；
* §6 **`SpaceAccount` 逐字形状**（`odo_space_toTM`）：
  `∀ i ≤ odoTotalSteps d n, (toTM.run i (init 1^n)).space ≤ d(n+2)+1` ——
  这正是 `TM.acceptsInSpace_of_run` 的 `hspace` 前提的逐字形状
  （停机那一半另给；`odoTM d` 在 `t` 步停在**询问态**而非停机态，故只有空间这一半归本文件）。

判据：零 sorry / 零假定理；只 import `OdoPolyBound`（→ `ExactBlockOdo`）与 `SpaceBoundTM`，
不改任何已存在文件。
-/

namespace PvsNP

/-! ## §1 `odoWidth` 即 `Cfg.space`；单步不减 -/

/-- 带宽就是带子格数（`Cfg.space` 的逐字同义）。 -/
theorem odoWidth_eq_space {Q : Type} (c : OCfg Q Γ₅) : odoWidth c = c.cfg.space := rfl

/-- **单步带宽不减（通用 OTM）**：`ostep` 之后带子格数 ≥ 之前。
三支：停机 → 恒等；询问 → `answer` 只改状态（带子不动）；否则 → 单带 TM 一步（`space` 不减）。 -/
theorem space_ostep_le {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (c : OCfg Q Γ) : c.cfg.space ≤ (M.ostep O c).cfg.space := by
  unfold OTM.ostep
  by_cases hh : M.toTM.halted c.cfg
  · rw [if_pos hh]
  · rw [if_neg hh]
    by_cases ha : c.cfg.state = M.ask
    · rw [if_pos ha]
      show c.cfg.space ≤ (OTM.answer (M := M) c (O c.buf)).cfg.space
      simp [OTM.answer, Cfg.space]
    · rw [if_neg ha]
      exact space_le_step_space M.toTM c.cfg

/-- `odoWidth` 的版本。 -/
theorem odoWidth_ostep_le {d : ℕ} (O : List Bool → Bool) (c : OCfg (Fin (2 * d + 31)) Γ₅) :
    odoWidth c ≤ odoWidth ((odoTM d).ostep O c) := by
  rw [odoWidth_eq_space, odoWidth_eq_space]
  exact space_ostep_le (odoTM d) O c

/-! ## §2 `orun` 上带宽单调不降 -/

/-- `orun` 的可加性（本地版，避免拉入 `SliceFamilyOracle`）。 -/
theorem orun_addO {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool) :
    ∀ (a b : ℕ) (c : OCfg Q Γ), M.orun O (a + b) c = M.orun O b (M.orun O a c)
  | 0, b, c => by simp [OTM.orun]
  | a + 1, b, c => by
      rw [Nat.succ_add, OTM.orun]
      exact orun_addO M O a b (M.ostep O c)

/-- **带宽沿 `orun` 单调不降**：`i ≤ t ⇒ width(i) ≤ width(t)`。 -/
theorem odoWidth_orun_mono {d : ℕ} (O : List Bool → Bool) (c : OCfg (Fin (2 * d + 31)) Γ₅) :
    ∀ {i t : ℕ}, i ≤ t →
      odoWidth ((odoTM d).orun O i c) ≤ odoWidth ((odoTM d).orun O t c) := by
  intro i t h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction e with
  | zero => simp
  | succ e ih =>
    have hstep : (odoTM d).orun O (i + (e + 1)) c
        = (odoTM d).ostep O ((odoTM d).orun O (i + e) c) := by
      rw [show i + (e + 1) = (i + e) + 1 by omega, orun_addO]
      simp [OTM.orun]
    rw [hstep]
    exact le_trans ih (odoWidth_ostep_le O ((odoTM d).orun O (i + e) c))

/-! ## §3 终点带宽恰 `d(n+2)+1` -/

/-- `oQ26` 出口（左带 `X^n ++ tickL d n (d-1)`、头在空白、右带空）的带宽恰 `d(n+2)+1`。
（缓冲不计入带宽，故 `buf` 任意。） -/
theorem odoExitWidth (d n : ℕ) (hd : 1 ≤ d) (buf : List Bool) :
    odoWidth (⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩, buf⟩ :
      OCfg (Fin (2 * d + 31)) Γ₅) = d * (n + 2) + 1 := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h1 : d' + 1 - 1 = d' := by omega
  rw [h1]
  simp only [odoWidth, List.length_append, List.length_replicate, List.length_nil]
  rw [tickL_length (by omega : 1 ≤ d' + 1) d']
  simp only [Nat.succ_eq_add_one]
  ring

/-! ## §4 整机带宽 max（主交付） -/

/-- **全程带宽上界**（`d ≥ 3`、`n ≥ 2`）：整趟 `odoTotalSteps d n` 步里，
任一步 `i` 的带宽都 `≤ d(n+2)+1`。

证明：单调性（`odoWidth_orun_mono`）把「全程 max」压成「终点带宽」，
再用 `odo_run_gen` 认出终点 = `oQ26` 出口、`odoExitWidth` 认出它的带宽恰 `d(n+2)+1`。 -/
theorem odoWidth_max_orun {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) (O : List Bool → Bool) :
    ∀ i ≤ odoTotalSteps d n,
      odoWidth ((odoTM d).orun O i ((odoTM d).oinit (List.replicate n true)))
        ≤ d * (n + 2) + 1 := by
  intro i hi
  have hfin : (odoTM d).orun O (odoTotalSteps d n) ((odoTM d).oinit (List.replicate n true))
      = ⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩,
          List.replicate n true ++ [false] ++ List.replicate n true
            ++ List.replicate (n ^ d + d) true ++ [false]⟩ := by
    have h := odo_run_gen (x := List.replicate n true) hd (by simpa using hn) O
    simpa [List.length_replicate, ← odoTotalSteps_eq_run, Nat.add_assoc] using h
  calc odoWidth ((odoTM d).orun O i ((odoTM d).oinit (List.replicate n true)))
      ≤ odoWidth ((odoTM d).orun O (odoTotalSteps d n)
          ((odoTM d).oinit (List.replicate n true))) :=
        odoWidth_orun_mono O _ hi
    _ = d * (n + 2) + 1 := by rw [hfin]; exact odoExitWidth d n (by omega) _

/-! ## §5 `orun` 与 `toTM.run` 在「终点前无询问」时同步

`orun` 只在询问态与 `toTM.run` 分道（`answer` 复位缓冲并把状态踢到 yes/no）。
一旦证明「终点 `t` 之前从不进询问态」，两条路的带形就逐步一致。 -/

/-- 一步 `step` 与 `run` 交换：`step (run i c) = run i (step c)`。 -/
theorem step_run {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (i : ℕ) (c : Cfg Q Γ) :
    M.step (M.run i c) = M.run i (M.step c) := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih =>
    show M.step (M.run i (M.step c)) = M.run i (M.step (M.step c))
    exact ih (M.step c)

/-- **非询问态一步 = 单带 TM 一步**：`state ≠ ask ⇒ ostep 的 cfg = toTM.step`。 -/
theorem ostep_cfg_of_ne_ask {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (c : OCfg Q Γ) (h : c.cfg.state ≠ M.ask) :
    (M.ostep O c).cfg = M.toTM.step c.cfg := by
  unfold OTM.ostep
  by_cases hh : M.toTM.halted c.cfg
  · simp only [hh, if_true]
    exact (TM.step_of_halted M.toTM hh).symm
  · simp only [hh, if_false]
    rw [if_neg h]
    rfl

/-- **同步（到首次询问为止）**：若 `orun` 在前 `i` 步从未进询问态，
则 `orun i` 的 cfg 与 `toTM.run i` 相同。 -/
theorem orun_cfg_eq_toTM_upto {d : ℕ} (O : List Bool → Bool)
    (c : OCfg (Fin (2 * d + 31)) Γ₅) :
    ∀ i, (∀ j < i, ((odoTM d).orun O j c).cfg.state ≠ (odoTM d).ask) →
      ((odoTM d).orun O i c).cfg = (odoTM d).toTM.run i c.cfg := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    have hi : ∀ j < i, ((odoTM d).orun O j c).cfg.state ≠ (odoTM d).ask :=
      fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hsi : ((odoTM d).orun O i c).cfg.state ≠ (odoTM d).ask := h i (Nat.lt_succ_self i)
    have hcfgi : ((odoTM d).orun O i c).cfg = (odoTM d).toTM.run i c.cfg := ih hi
    have hstep : (odoTM d).orun O (i + 1) c
        = (odoTM d).ostep O ((odoTM d).orun O i c) := by
      rw [orun_addO]
      simp [OTM.orun]
    rw [hstep, ostep_cfg_of_ne_ask (odoTM d) O ((odoTM d).orun O i c) hsi, hcfgi]
    show (odoTM d).toTM.step ((odoTM d).toTM.run i c.cfg)
        = (odoTM d).toTM.run i ((odoTM d).toTM.step c.cfg)
    exact step_run (odoTM d).toTM i c.cfg

/-- `orun` 从停机格局出发恒等（本地版）。 -/
theorem orun_halted {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    {c : OCfg Q Γ} (h : M.toTM.halted c.cfg) : ∀ m, M.orun O m c = c := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have hs : M.ostep O c = c := by simp [OTM.ostep, h]
    rw [OTM.orun, hs, ih]

/-- **一旦进询问态就冻结**：`state = ask` 时，跑 `m ≥ 1` 步恒等于把缓冲交给 oracle
后 `answer` 的格局（之后停在 `accept/reject`）。 -/
theorem odo_orun_of_ask {d : ℕ} (O : List Bool → Bool) {c : OCfg (Fin (2 * d + 31)) Γ₅}
    (h : c.cfg.state = (odoTM d).ask) :
    ∀ m, 1 ≤ m →
      (odoTM d).orun O m c = OTM.answer (M := odoTM d) c (O c.buf) := by
  intro m hm
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hh : ¬ (odoTM d).toTM.halted c.cfg := by
    intro hhalt
    unfold TM.halted at hhalt
    rcases hhalt with ha | hr
    · exact odo_ask_ne_accept d (h ▸ ha)
    · exact odo_ask_ne_reject d (h ▸ hr)
  have hstep : (odoTM d).ostep O c = OTM.answer (M := odoTM d) c (O c.buf) := by
    simp only [OTM.ostep, if_neg hh, h, if_true]
  rw [OTM.orun, hstep]
  refine orun_halted (odoTM d) O ?_ m'
  unfold TM.halted
  by_cases hb : O c.buf
  · left; simp only [OTM.answer, if_pos hb]; exact odo_yes d
  · right; simp only [OTM.answer, if_neg hb]; exact odo_no d

/-- `answer` 的状态：`if b then oQ27 else oQ28`。 -/
theorem odo_answer_state {d : ℕ} (c : OCfg (Fin (2 * d + 31)) Γ₅) (b : Bool) :
    (OTM.answer (M := odoTM d) c b).cfg.state = if b then oQ27 d else oQ28 d := rfl

/-- **终点前无询问**：`t = odoTotalSteps d n` 之前，`orun` 从不进询问态。
（否则从首次询问起冻结在 `oQ27/oQ28`，与 `odo_run_gen` 给出的终点状态 `oQ26` 矛盾。） -/
theorem odo_no_ask_before {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) (O : List Bool → Bool) :
    ∀ j < odoTotalSteps d n,
      (((odoTM d).orun O j ((odoTM d).oinit (List.replicate n true))).cfg.state
        ≠ (odoTM d).ask) := by
  intro j hj hcon
  have hex : ∃ k, k < odoTotalSteps d n ∧
      (((odoTM d).orun O k ((odoTM d).oinit (List.replicate n true))).cfg.state
        = (odoTM d).ask) := ⟨j, hj, hcon⟩
  let k := Nat.find hex
  have hkspec : k < odoTotalSteps d n ∧
      (((odoTM d).orun O k ((odoTM d).oinit (List.replicate n true))).cfg.state
        = (odoTM d).ask) := Nat.find_spec hex
  obtain ⟨hklt, hkask⟩ := hkspec
  have hkmin : ∀ m < k,
      (((odoTM d).orun O m ((odoTM d).oinit (List.replicate n true))).cfg.state
        ≠ (odoTM d).ask) := by
    intro m hm hst
    exact Nat.find_min hex hm ⟨by omega, hst⟩
  have hsplit : (odoTM d).orun O (odoTotalSteps d n) ((odoTM d).oinit (List.replicate n true))
      = (odoTM d).orun O (odoTotalSteps d n - k)
          ((odoTM d).orun O k ((odoTM d).oinit (List.replicate n true))) := by
    have h := orun_addO (odoTM d) O k (odoTotalSteps d n - k)
      ((odoTM d).oinit (List.replicate n true))
    rw [show k + (odoTotalSteps d n - k) = odoTotalSteps d n by omega] at h
    exact h
  have htk : 1 ≤ odoTotalSteps d n - k := by omega
  have hstuck := odo_orun_of_ask (d := d) O hkask (odoTotalSteps d n - k) htk
  have hgen : (odoTM d).orun O (odoTotalSteps d n) ((odoTM d).oinit (List.replicate n true))
      = ⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩,
          List.replicate n true ++ [false] ++ List.replicate n true
            ++ List.replicate (n ^ d + d) true ++ [false]⟩ := by
    have h := odo_run_gen (x := List.replicate n true) hd (by simpa using hn) O
    simpa [List.length_replicate, ← odoTotalSteps_eq_run, Nat.add_assoc] using h
  have hA : ((odoTM d).orun O (odoTotalSteps d n)
      ((odoTM d).oinit (List.replicate n true))).cfg
      = (OTM.answer (M := odoTM d) ((odoTM d).orun O k ((odoTM d).oinit (List.replicate n true)))
          (O ((odoTM d).orun O k ((odoTM d).oinit (List.replicate n true))).buf)).cfg := by
    rw [hsplit, hstuck]
  have hstate26 : ((odoTM d).orun O (odoTotalSteps d n)
      ((odoTM d).oinit (List.replicate n true))).cfg.state = oQ26 d := by
    rw [hgen]
  rw [hA, odo_answer_state] at hstate26
  by_cases hb : O ((odoTM d).orun O k ((odoTM d).oinit (List.replicate n true))).buf
  · rw [if_pos hb] at hstate26
    have hv : (oQ27 d).val = (oQ26 d).val := by rw [hstate26]
    simp [oQ27_val, oQ26_val] at hv
  · rw [if_neg hb] at hstate26
    have hv : (oQ28 d).val = (oQ26 d).val := by rw [hstate26]
    simp [oQ28_val, oQ26_val] at hv

/-! ## §6 `SpaceAccount` 逐字形状（`hspace` 前提） -/

/-- **整机空间（`toTM` 版，`SpaceAccount` 的 `hspace` 形状）**：
`odoTM d` 的**单带 TM** 从 `1^n` 起跑，`odoTotalSteps d n` 步内每步带子格数
（`Cfg.space`）都 `≤ d(n+2)+1`。

这就是 `TM.acceptsInSpace_of_run` 里 `hspace : ∀ i ≤ t, (M.run i (M.init x)).space ≤ b`
的逐字形状（取 `M = (odoTM d).toTM`、`x = 1^n`、`b = d(n+2)+1`、`t = odoTotalSteps d n`）。
proof 用 `init_run_space_le_of_final`：先证终点空间，再由单调性铺到全程。 -/
theorem odo_space_toTM {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) (O : List Bool → Bool) :
    ∀ i ≤ odoTotalSteps d n,
      ((odoTM d).toTM.run i ((odoTM d).toTM.init (List.replicate n true))).space
        ≤ d * (n + 2) + 1 := by
  refine init_run_space_le_of_final _ _ (le_of_eq ?_)
  -- 终点空间 = `d(n+2)+1`
  have hnoask := odo_no_ask_before hd hn O
  have hbr := orun_cfg_eq_toTM_upto O ((odoTM d).oinit (List.replicate n true))
      (odoTotalSteps d n) (fun m hm => hnoask m hm)
  have hgen : (odoTM d).orun O (odoTotalSteps d n) ((odoTM d).oinit (List.replicate n true))
      = ⟨⟨oQ26 d, List.replicate n cX ++ tickL d n (d - 1), c0, []⟩,
          List.replicate n true ++ [false] ++ List.replicate n true
            ++ List.replicate (n ^ d + d) true ++ [false]⟩ := by
    have h := odo_run_gen (x := List.replicate n true) hd (by simpa using hn) O
    simpa [List.length_replicate, ← odoTotalSteps_eq_run, Nat.add_assoc] using h
  have e1 : (odoTM d).toTM.run (odoTotalSteps d n) ((odoTM d).toTM.init (List.replicate n true))
      = ((odoTM d).orun O (odoTotalSteps d n)
          ((odoTM d).oinit (List.replicate n true))).cfg := by
    simpa only [OTM.oinit] using hbr.symm
  rw [e1, ← odoWidth_eq_space, hgen, odoExitWidth d n (by omega)]

end PvsNP
