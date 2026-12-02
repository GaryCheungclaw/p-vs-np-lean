import PvsNP.WriteStateV3TM
import PvsNP.RewindV3TM
import PvsNP.ShiftRightV3TM
import PvsNP.WriteRewindShift
import PvsNP.WriteHeadV3TM

/-!
# L7ap · 三连 `writeStateRewindShift`（写状态 → 回首页 → 右挪头）

```
writeStateRewindShift k s = seqTM (seqTM (writeStateV3TM k s) rewindV3TM) (shiftRightV3TM k)
```

结构照 `PvsNP/WriteRewindShift.lean`（右向三连，已证），只把头一段从 `writeHeadTM` 换成
`writeStateV3TM`：写状态机把 `endCfg` 右侧的 k 位覆盖成 `bits k s` 后读头压在 `sep` 上，
回首页机把它拉回最左 `start`，右挪头机再把读头推过一格。

## 前提对账（两层各四条）

* 第一层（`writeStateV3TM k s` ∘ `rewindV3TM`）：
  - `hb`：`blank` 两边都是 `none` ⇒ `rfl`；
  - `hwf`：`RewindV3TM.rewindV3_wf`；
  - `hne`：`acceptS k ≠ rejectS k`（`Fin` 值 `k+2 ≠ k+3`）；
  - `hinp`：**不成立** —— `writeStateV3TM.inp = fun b => some (b …)`，而
    `rewindV3TM.inp = fun _ => none`。
* 第二层（`seqTM 写读∘回` ∘ `shiftRightV3TM`）：
  - `hb`/`hwf`（`shiftRightV3TM_wf`）/`hne`（`inl ≠ inr`）均成立；
  - `hinp`：两边都是 `fun _ => none`，成立。

`hinp` 只在 `seqTM_init` / `haltsWithin` 路线里用；本文件**全程走显式配置**
（`entryW` / `entryCfg`，不用 `TM.init`），所以 `seqTM_run` 只需 `hb`/`hwf`/`hne`。
第一层 `hinp` 不匹配这件事已记在本节，不影响下述定理。

零 `sorry`、零新 axiom、零 `native_decide`。
-/

namespace PvsNP
namespace WriteStateTriple

open PvsNP.TapeV3
open PvsNP.WriteStateV3TM

/-- 带面（左带反序 + 读头格 + 右带）。 -/
def tape {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 三连机。 -/
def writeStateRewindShift (k s : ℕ) :
    TM ((Q k ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St) Γ :=
  SeqTM.seqTM (SeqTM.seqTM (writeStateV3TM k s) RewindV3TM.rewindV3TM)
    (ShiftRightV3TM.shiftRightV3TM k)

/-! ## 1. 入口形态

写状态机的入口 `initCfg k pre old rest` 里 `pre` 是 `endCfg` 之前整段带面；`old` 是会被
覆盖的老 k 位（长度必须 = k），`rest` 是 `sep` 之后的带子（本文件只接 `[endSt]`）。 -/

/-- `endCfg` 之前那一段（含最左 `start`，与 `StateRoundTripV3.pre3` 同形）。 -/
def pre (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) : List V3Sym :=
  V3Sym.start :: (cells k L.reverse ++ (V3Sym.hd :: (cell k h ++ cells k R)))

/-- `sep` 之后的带子：只剩 `endSt`。 -/
def restT : List Γ := [some V3Sym.endSt]

/-- 写状态机（内层）入口。 -/
def entryW (k s : ℕ) (L R : List ℕ) (h y : ℕ) : Cfg (Q k) Γ :=
  initCfg k (pre k L h (y :: R)) (bits k s) restT

/-- 三连的入口（两层 `inl` 包装）。 -/
def entryCfg (k s : ℕ) (L R : List ℕ) (h y : ℕ) :
    Cfg ((Q k ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St) Γ :=
  SeqTM.mapState
    (Sum.inl : (Q k ⊕ RewindV3TM.St) → ((Q k ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St))
    (SeqTM.mapState (Sum.inl : Q k → (Q k ⊕ RewindV3TM.St)) (entryW k s L R h y))

/-- 回首页机的左带入参：`bits k s` 反序 + `endCfg` + `pre` 去 `start` 反序。 -/
def xsA (k s : ℕ) : List Γ := (bits k s).reverse.map (fun b => some (V3Sym.b b))

def xsB (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) : List Γ :=
  (pre k L h R).tail.reverse.map some

def xs (k s : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) : List Γ :=
  xsA k s ++ (some V3Sym.endCfg :: xsB k L h R)

/-- 写状态段步数。 -/
def tW (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) : ℕ := (pre k L h R).length + k + 2

/-- 三连总步数。 -/
def steps (k s : ℕ) (L : List ℕ) (h y : ℕ) (R : List ℕ) : ℕ :=
  (tW k L h (y :: R) + 1 + ((xs k s L h (y :: R)).length + 2)) + 1 +
    (L.length * (k + 1) + 4 * k + 5)

/-! ## 2. 扫描相：`pre` 的每个符号都过得了 `ScanPass` -/

theorem cell_scan (k n : ℕ) : ∀ x ∈ cell k n, ScanPass x := by
  intro x hx
  rw [cell_eq] at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp h
    exact Or.inr (Or.inl ⟨b, rfl⟩)
  · rw [List.mem_singleton] at h
    subst h
    exact Or.inr (Or.inr (Or.inl rfl))

theorem cells_scan (k : ℕ) (vs : List ℕ) : ∀ x ∈ cells k vs, ScanPass x := by
  intro x hx
  simp only [cells, List.mem_flatMap] at hx
  obtain ⟨v, -, hv⟩ := hx
  exact cell_scan k v x hv

theorem pre_pass (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) :
    ∀ x ∈ pre k L h R, ScanPass x := by
  intro x hx
  simp only [pre, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | rfl | hx | hx
  · exact Or.inl rfl
  · exact cells_scan k L.reverse x hx
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact cell_scan k h x hx
  · exact cells_scan k R x hx

/-! ## 3. 写状态机在 accept 之前的状态（只看 `Fin` 值） -/

/-- 写段进行中：从 `writeS k i` 出发、剩 `k - i` 位，跑 `j` 步后状态值是 `i+j+1`
（写满时是 `checkS k`，值也是 `k+1`）。 -/
theorem run_state_val (k s : ℕ) :
    ∀ (j i : ℕ) (hi : i ≤ k), i + j ≤ k → ∀ (l r : List Γ),
      ((writeStateV3TM k s).run j
        (zc k (writeS k i hi) l
          (((bits k s).drop i).map (fun b => some (V3Sym.b b)) ++ r))).state.val
        = i + j + 1
  | 0, i, hi, _, l, r => rfl
  | j + 1, i, hi, hij, l, r => by
      have hik : i < k := by omega
      have hdrop : (bits k s).drop i
          = bitAt k s i :: (bits k s).drop (i + 1) := bits_drop_succ k s i hik
      have hhead : ((bits k s).drop i).map (fun b => some (V3Sym.b b)) ++ r
          = some (V3Sym.b (bitAt k s i)) ::
              (((bits k s).drop (i + 1)).map (fun b => some (V3Sym.b b)) ++ r) := by
        rw [hdrop, List.map_cons]
        rfl
      rw [show j + 1 = 1 + j from by omega, TM.run_add (m := 1) (n := j)]
      show ((writeStateV3TM k s).run j
          ((writeStateV3TM k s).step
            (zc k (writeS k i hi) l
              (((bits k s).drop i).map (fun b => some (V3Sym.b b)) ++ r)))).state.val
        = i + (1 + j) + 1
      rw [hhead]
      show ((writeStateV3TM k s).run j
          ((writeStateV3TM k s).step
            (⟨writeS k i hi, l, some (V3Sym.b (bitAt k s i)),
              (((bits k s).drop (i + 1)).map (fun b => some (V3Sym.b b)) ++ r)⟩ :
                Cfg (Q k) Γ))).state.val = i + (1 + j) + 1
      rw [step_write (k := k) (s := s) hik (bitAt k s i) l
        (((bits k s).drop (i + 1)).map (fun b => some (V3Sym.b b)) ++ r)]
      have hres := run_state_val k s j (i + 1) (Nat.succ_le_of_lt hik) (by omega)
        (some (V3Sym.b (bitAt k s i)) :: l) r
      exact hres.trans (by omega)

/-- 首次进 `accept` 之前（写状态机单独跑）：状态值 ≠ `k+2`。 -/
theorem run_state_ne_accept (k s : ℕ) (L R : List ℕ) (h y : ℕ) {t : ℕ}
    (ht : t < (pre k L h (y :: R)).length + k + 2) :
    ((writeStateV3TM k s).run t (entryW k s L R h y)).state ≠ acceptS k := by
  intro heq
  have hv : ((writeStateV3TM k s).run t (entryW k s L R h y)).state.val = k + 2 := by
    rw [heq]; rfl
  set P : List V3Sym := pre k L h (y :: R) with hP
  have hpp : ∀ x ∈ P, ScanPass x := pre_pass k L h (y :: R)
  have hinit : entryW k s L R h y = zc k (scanS k) []
      (P.map some ++ (some V3Sym.endCfg ::
        ((bits k s).map (fun b => some (V3Sym.b b)) ++ (some V3Sym.sep :: restT)))) := rfl
  by_cases hle : t ≤ P.length
  · have hlen : (P.take t).length = t := by rw [List.length_take]; omega
    have hscan := run_scan k s (P.take t) []
      ((P.drop t).map some ++ (some V3Sym.endCfg ::
        ((bits k s).map (fun b => some (V3Sym.b b)) ++ (some V3Sym.sep :: restT))))
      (fun x hx => hpp x (List.mem_of_mem_take hx))
    rw [List.append_nil, hlen] at hscan
    have hsplit : (P.take t).map some ++ ((P.drop t).map some ++
        (some V3Sym.endCfg ::
          ((bits k s).map (fun b => some (V3Sym.b b)) ++ (some V3Sym.sep :: restT))))
        = P.map some ++ (some V3Sym.endCfg ::
          ((bits k s).map (fun b => some (V3Sym.b b)) ++ (some V3Sym.sep :: restT))) := by
      rw [← List.append_assoc, ← List.map_append, List.take_append_drop]
    rw [hinit, ← hsplit, hscan] at hv
    simp [zc, scanS] at hv
  · have hPlt : P.length < t := Nat.lt_of_not_ge hle
    set j : ℕ := t - P.length - 1 with hjdef
    have htj : t = P.length + 1 + j := by omega
    have hjle : j ≤ k := by omega
    have hscan := run_scan k s P []
      (some V3Sym.endCfg ::
        ((bits k s).map (fun b => some (V3Sym.b b)) ++ (some V3Sym.sep :: restT))) hpp
    rw [List.append_nil] at hscan
    have hstep := step_enter_zc k s (P.reverse.map some)
      ((bits k s).map (fun b => some (V3Sym.b b)) ++ (some V3Sym.sep :: restT))
    have hval := run_state_val k s j 0 (Nat.zero_le k) (by omega)
      (some V3Sym.endCfg :: P.reverse.map some) (some V3Sym.sep :: restT)
    rw [htj, show P.length + 1 + j = P.length + (1 + j) from by omega,
      TM.run_add (m := P.length) (n := 1 + j), hinit, hscan] at hv
    rw [TM.run_add (m := 1) (n := j)] at hv
    rw [show (writeStateV3TM k s).run 1
          (zc k (scanS k) (P.reverse.map some)
            (some V3Sym.endCfg ::
              ((bits k s).map (fun b => some (V3Sym.b b)) ++
                (some V3Sym.sep :: restT))))
        = (writeStateV3TM k s).step
          (zc k (scanS k) (P.reverse.map some)
            (some V3Sym.endCfg ::
              ((bits k s).map (fun b => some (V3Sym.b b)) ++
                (some V3Sym.sep :: restT)))) from rfl] at hv
    rw [hstep] at hv
    have hval' : ((writeStateV3TM k s).run j
        (zc k (writeS k 0 (Nat.zero_le k)) (some V3Sym.endCfg :: P.reverse.map some)
          ((bits k s).map (fun b => some (V3Sym.b b)) ++
            (some V3Sym.sep :: restT)))).state.val = 0 + j + 1 := by
      simpa using hval
    rw [hval'] at hv
    omega

/-! ## 4. 回首页的入参符号检查 -/

theorem xs_mem (k s : ℕ) (L R : List ℕ) (h y : ℕ) :
    ∀ x ∈ xs k s L h (y :: R), x ≠ some V3Sym.start ∧ x ≠ none := by
  intro x hx
  rw [xs, List.mem_append] at hx
  rcases hx with hx | hx
  · rw [xsA, List.mem_map] at hx
    obtain ⟨n, -, rfl⟩ := hx
    exact ⟨(by intro hh; cases hh), (by simp)⟩
  · rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨(by intro hh; cases hh), (by intro hh; cases hh)⟩
    · rw [xsB, List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      rw [List.mem_reverse] at ht
      have htail : t ∈ cells k L.reverse ++
          (V3Sym.hd :: (cell k h ++ cells k (y :: R))) := by
        simpa [pre] using ht
      rcases List.mem_append.mp htail with h1 | h1
      · rcases PvsNP.WriteHeadV3TM.mem_cells h1 with ⟨n, rfl⟩ | rfl <;>
          exact ⟨(by intro hh; cases hh), (by simp)⟩
      · rw [List.mem_cons] at h1
        rcases h1 with rfl | h1
        · exact ⟨(by intro hh; cases hh), (by intro hh; cases hh)⟩
        · rcases List.mem_append.mp h1 with h2 | h2
          · rw [cell_eq] at h2
            rcases List.mem_append.mp h2 with h3 | h3
            · obtain ⟨n, -, rfl⟩ := List.mem_map.mp h3
              exact ⟨(by intro hh; cases hh), (by simp)⟩
            · rw [List.mem_singleton] at h3
              subst h3
              exact ⟨(by intro hh; cases hh), (by simp)⟩
          · rcases PvsNP.WriteHeadV3TM.mem_cells h2 with ⟨n, rfl⟩ | rfl <;>
              exact ⟨(by intro hh; cases hh), (by simp)⟩

/-- 写状态机终点的带面配置 = 回首页机的入口（`start` 在最左）。 -/
theorem rewind_entry_eq (k s : ℕ) (L R : List ℕ) (h y : ℕ) :
    (⟨RewindV3TM.St.go,
        (xsA k s ++ (some V3Sym.endCfg :: (pre k L h (y :: R)).reverse.map some)),
        some V3Sym.sep, restT⟩ : Cfg RewindV3TM.St Γ)
      = ⟨RewindV3TM.St.go, xs k s L h (y :: R) ++ some V3Sym.start :: [],
          some V3Sym.sep, restT⟩ := by
  have hpre_rev : (pre k L h (y :: R)).reverse.map some
      = xsB k L h (y :: R) ++ [some V3Sym.start] := by
    simp [xsB, pre, List.reverse_cons, List.map_append]
  rw [hpre_rev]
  simp [xs, List.append_assoc]

/-! ## 5. 内层二连的 `run` -/

theorem writeState_hne (k s : ℕ) :
    (writeStateV3TM k s).accept ≠ (writeStateV3TM k s).reject := by
  intro h
  have hv : k + 2 = k + 3 := by
    have h' : (acceptS k).val = (rejectS k).val := congrArg Fin.val h
    rwa [acceptS_val, rejectS_val] at h'
  omega

theorem inner_hne (k s : ℕ) :
    (SeqTM.seqTM (writeStateV3TM k s) RewindV3TM.rewindV3TM).accept
      ≠ (SeqTM.seqTM (writeStateV3TM k s) RewindV3TM.rewindV3TM).reject := by
  intro hh; nomatch hh

theorem inner_run (k s : ℕ) (L R : List ℕ) (h y : ℕ) :
    (SeqTM.seqTM (writeStateV3TM k s) RewindV3TM.rewindV3TM).run
        (tW k L h (y :: R) + 1 + ((xs k s L h (y :: R)).length + 2))
        (SeqTM.mapState Sum.inl (entryW k s L R h y))
      = SeqTM.mapState Sum.inr
          ⟨RewindV3TM.St.done, [], some V3Sym.start,
            (xs k s L h (y :: R)).reverse ++ some V3Sym.sep :: restT⟩ := by
  have h1 : (writeStateV3TM k s).run (tW k L h (y :: R)) (entryW k s L R h y)
      = ⟨acceptS k,
          xsA k s ++ (some V3Sym.endCfg :: (pre k L h (y :: R)).reverse.map some),
          some V3Sym.sep, restT⟩ := by
    rw [tW, entryW]
    simpa [zc, xsA, headOpt] using
      writeStateV3_run k s (pre k L h (y :: R)) (bits k s) restT
        (pre_pass k L h (y :: R)) (bits_length k s)
  have hrun := SeqTM.seqTM_run (M₁ := writeStateV3TM k s) (M₂ := RewindV3TM.rewindV3TM)
    rfl RewindV3TM.rewindV3_wf (writeState_hne k s) (entryW k s L R h y)
    (tW k L h (y :: R)) ((xs k s L h (y :: R)).length + 2)
    ⟨acceptS k, xsA k s ++ (some V3Sym.endCfg :: (pre k L h (y :: R)).reverse.map some),
      some V3Sym.sep, restT⟩
    h1 rfl
    (fun t' ht' => run_state_ne_accept k s L R h y (by rw [tW] at ht'; exact ht'))
  rw [hrun, show RewindV3TM.rewindV3TM.start = RewindV3TM.St.go from rfl,
    rewind_entry_eq k s L R h y,
    RewindV3TM.rewindV3_run (xs k s L h (y :: R)) (some V3Sym.sep) [] restT
      (xs_mem k s L R h y) (by simp) (by simp)]

/-! ## 6. 内层的首次 accept -/

theorem inner_first (k s : ℕ) (L R : List ℕ) (h y : ℕ) :
    ∀ t < tW k L h (y :: R) + 1 + ((xs k s L h (y :: R)).length + 2),
      ((SeqTM.seqTM (writeStateV3TM k s) RewindV3TM.rewindV3TM).run t
        (SeqTM.mapState Sum.inl (entryW k s L R h y))).state
      ≠ (SeqTM.seqTM (writeStateV3TM k s) RewindV3TM.rewindV3TM).accept := by
  intro t ht
  set t₁ : ℕ := tW k L h (y :: R) with ht1
  have ht1' : t₁ = (pre k L h (y :: R)).length + k + 2 := by rw [ht1, tW]
  by_cases hlt : t < t₁
  · have hrun := SeqTM.run_inl (M₁ := writeStateV3TM k s) (M₂ := RewindV3TM.rewindV3TM)
      rfl t (entryW k s L R h y)
      (fun t' ht' => run_state_ne_accept k s L R h y (by omega))
    rw [hrun]
    simp
  · by_cases h2 : t < t₁ + 1
    · have ht_eq : t = t₁ := by omega
      have hrun := SeqTM.run_inl (M₁ := writeStateV3TM k s) (M₂ := RewindV3TM.rewindV3TM)
        rfl t₁ (entryW k s L R h y)
        (fun t' ht' => run_state_ne_accept k s L R h y (by omega))
      rw [ht_eq, hrun]
      simp
    · have hj : t - (t₁ + 1) ≤ (xs k s L h (y :: R)).length + 1 := by
        rw [ht1, tW] at ht; omega
      have h1 : (writeStateV3TM k s).run t₁ (entryW k s L R h y)
          = ⟨acceptS k,
              xsA k s ++ (some V3Sym.endCfg :: (pre k L h (y :: R)).reverse.map some),
              some V3Sym.sep, restT⟩ := by
        rw [ht1, tW, entryW]
        simpa [zc, xsA, headOpt] using
          writeStateV3_run k s (pre k L h (y :: R)) (bits k s) restT
            (pre_pass k L h (y :: R)) (bits_length k s)
      have hrn := SeqTM.run_handoff (M₁ := writeStateV3TM k s) (M₂ := RewindV3TM.rewindV3TM)
        rfl (writeState_hne k s) (entryW k s L R h y) t₁
        ⟨acceptS k,
          xsA k s ++ (some V3Sym.endCfg :: (pre k L h (y :: R)).reverse.map some),
          some V3Sym.sep, restT⟩
        h1 rfl
        (fun t' ht' => run_state_ne_accept k s L R h y (by omega))
      have hgo := PvsNP.WriteRewindShift.rewindV3_run_go (xs k s L h (y :: R))
        (some V3Sym.sep) [] restT (t - (t₁ + 1)) (xs_mem k s L R h y)
        (by intro hh; cases hh) (by intro hh; cases hh) hj
      have ht_eq : t = (t₁ + 1) + (t - (t₁ + 1)) := by omega
      rw [ht_eq, TM.run_add (m := t₁ + 1) (n := t - (t₁ + 1)), hrn,
        SeqTM.run_inr RewindV3TM.rewindV3_wf,
        show RewindV3TM.rewindV3TM.start = RewindV3TM.St.go from rfl,
        rewind_entry_eq k s L R h y]
      simp only [SeqTM.mapState]
      rw [hgo, show (SeqTM.seqTM (writeStateV3TM k s) RewindV3TM.rewindV3TM).accept
        = Sum.inr RewindV3TM.St.done from rfl]
      simp

/-! ## 7. 三连的端到端 `run` -/

/-- 回首页出口的带子恰是右挪头机的入口配置。 -/
theorem shiftEntry_eq (k s : ℕ) (L R : List ℕ) (h y : ℕ) :
    (⟨ShiftRightV3TM.St.go, ([] : List Γ), some V3Sym.start,
        (xs k s L h (y :: R)).reverse ++ some V3Sym.sep :: restT⟩ :
        Cfg ShiftRightV3TM.St Γ)
      = ShiftRightV3TM.mkCfg ShiftRightV3TM.St.go (encodeV3 k ⟨L, h, y :: R, s⟩) := by
  rw [encodeV3_mk, ShiftRightV3TM.mkCfg_cons, ShiftRightV3TM.emb]
  simp only [xs, xsA, xsB, pre, restT, cell_eq, List.map_append, List.reverse_append,
    List.map_reverse, List.reverse_reverse, List.reverse_cons, List.tail_cons,
    List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.append_assoc,
    List.cons_append, List.nil_append]

theorem writeStateRewindShift_run (k s : ℕ) (L R : List ℕ) (h y : ℕ) :
    ((writeStateRewindShift k s).run (steps k s L h y R) (entryCfg k s L R h y)).state
      = (writeStateRewindShift k s).accept ∧
    tape ((writeStateRewindShift k s).run (steps k s L h y R) (entryCfg k s L R h y))
      = ShiftRightV3TM.emb (encodeV3 k ⟨h :: L, y, R, s⟩) := by
  have hrun := SeqTM.seqTM_run
    (M₁ := SeqTM.seqTM (writeStateV3TM k s) RewindV3TM.rewindV3TM)
    (M₂ := ShiftRightV3TM.shiftRightV3TM k)
    rfl (ShiftRightV3TM.shiftRightV3TM_wf k) (inner_hne k s)
    (SeqTM.mapState Sum.inl (entryW k s L R h y))
    (tW k L h (y :: R) + 1 + ((xs k s L h (y :: R)).length + 2))
    (L.length * (k + 1) + 4 * k + 5)
    ⟨Sum.inr RewindV3TM.St.done, [], some V3Sym.start,
      (xs k s L h (y :: R)).reverse ++ some V3Sym.sep :: restT⟩
    (by simpa [SeqTM.mapState] using inner_run k s L R h y) rfl (inner_first k s L R h y)
  constructor
  · rw [writeStateRewindShift, steps, entryCfg, hrun]
    simp only [SeqTM.mapState]
    rw [show (ShiftRightV3TM.shiftRightV3TM k).start = ShiftRightV3TM.St.go from rfl,
      shiftEntry_eq k s L R h y, (ShiftRightV3TM.shiftRightV3TM_run k L R h y s).1]
    rfl
  · rw [writeStateRewindShift, steps, entryCfg, hrun]
    simp only [SeqTM.mapState]
    rw [show (ShiftRightV3TM.shiftRightV3TM k).start = ShiftRightV3TM.St.go from rfl,
      shiftEntry_eq k s L R h y]
    simpa [tape, ShiftRightV3TM.tapeΓ] using
      (ShiftRightV3TM.shiftRightV3TM_run k L R h y s).2

/-! ## 8. 带面长度（格数）不变 -/

theorem tape_entryCfg (k s : ℕ) (L R : List ℕ) (h y : ℕ) :
    tape (entryCfg k s L R h y) = (encodeV3 k ⟨L, h, y :: R, s⟩).map some := by
  simp [entryCfg, entryW, tape, SeqTM.mapState, initCfg, zc, headOpt, pre, restT,
    cell_eq, List.map_append]

theorem writeStateRewindShift_cells_eq (k s : ℕ) (L R : List ℕ) (h y : ℕ) :
    SeqTM.cells ((writeStateRewindShift k s).run (steps k s L h y R) (entryCfg k s L R h y))
      = SeqTM.cells (entryCfg k s L R h y) := by
  have hcell : ∀ c : Cfg ((Q k ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St) Γ,
      SeqTM.cells c + 1 = (tape c).length := by
    intro c; simp [SeqTM.cells, tape]; omega
  have hrun := writeStateRewindShift_run k s L R h y
  have e1 : (tape ((writeStateRewindShift k s).run (steps k s L h y R)
      (entryCfg k s L R h y))).length
      = 4 + (((h :: L).length + R.length + 2) * (k + 1)) := by
    rw [hrun.2, ShiftRightV3TM.emb, List.length_map, encodeV3_length]
  have e2 : (tape (entryCfg k s L R h y)).length
      = 4 + ((L.length + (y :: R).length + 2) * (k + 1)) := by
    rw [tape_entryCfg, List.length_map, encodeV3_length]
  have e : (tape ((writeStateRewindShift k s).run (steps k s L h y R)
      (entryCfg k s L R h y))).length
      = (tape (entryCfg k s L R h y)).length := by
    rw [e1, e2]
    simp only [List.length_cons]
    ring
  have h1 := hcell ((writeStateRewindShift k s).run (steps k s L h y R) (entryCfg k s L R h y))
  have h2 := hcell (entryCfg k s L R h y)
  rw [e] at h1
  omega

/-! ## 9. `decide` 小测：k = 1、s = 1（步数 29 = 9 + 1 + 9 + 1 + 9） -/

/-- 步数 `33 = 11 + 1 + 11 + 1 + 9`。 -/
example : steps 1 1 [] 0 0 [0] = 33 := by decide

set_option maxRecDepth 100000 in
example :
    ((writeStateRewindShift 1 1).run 33 (entryCfg 1 1 [] [0] 0 0)).state
      = (writeStateRewindShift 1 1).accept := by decide

set_option maxRecDepth 100000 in
example :
    tape ((writeStateRewindShift 1 1).run 33 (entryCfg 1 1 [] [0] 0 0))
      = ShiftRightV3TM.emb (encodeV3 1 ⟨[0], 0, [0], 1⟩) := by decide

/-! ## 10. 公理表 -/

#print axioms PvsNP.WriteStateTriple.run_state_ne_accept
#print axioms PvsNP.WriteStateTriple.inner_run
#print axioms PvsNP.WriteStateTriple.inner_first
#print axioms PvsNP.WriteStateTriple.writeStateRewindShift_run
#print axioms PvsNP.WriteStateTriple.writeStateRewindShift_cells_eq

end WriteStateTriple
end PvsNP
