/-
# L7z · 补桥：`writeHeadV3` 的 zipper 三件套 + 原语的「不提前停」

交接卡：`CARD_L7z_补桥.md`。依赖 `PvsNP.StepTMV2Run`（不改它、不改四台原语文件）。

## 结构

1. **通用位置引理**（`TM.*`）：`move` / `step` / `run` 每步最多把读头往右挪一格
   ⇒ `|left| ≤ |left₀| + n`。于是「停机配置」必须已经走到足够远：
   若 `run (m+1) c` 的 `left` 恰好长 `m+1`、且入口 `left = []`，则前 `m` 步不可能撞
   任何停机态（`accept`/`reject` 都是 `halted`，而 `halted` 是**不动点**）。
2. `writeHeadV3_run_cfg`：`runW` 终局显式 `left / head / right` 三件套。
3. `writeHeadV3_not_halted_before`：前 `d+k` 步不撞停机态（`hne` 要的那一半）。
4. `writeStateV3_run_check` / `writeStateV3_run_cfg` / `writeStateV3_not_halted_before`：
   同上（`checkS` 那一步单独处理，因为终点 `left` 只长到 `m+1` 的临界值）。
5. `readHeadV3_run_cfg` / `readStateV3_run_cfg`：把已有 `wcf` 终局展开成三件套
   （两台读机带子不动、读头回走，位置界不能用来卡「不提前停」，见文件末缺口）。
-/

import PvsNP.StepTMV2Run

set_option autoImplicit false

namespace PvsNP
namespace StepBridges

open PvsNP.TapeV3

variable {Q Γ : Type}

/-! ## 1. 通用位置引理 -/

namespace TM

variable [DecidableEq Q] (M : TM Q Γ)

omit [DecidableEq Q] in
/-- `move` 每步最多把读头往右挪一格。 -/
theorem move_left_len_le (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (M.move s l a r d).left.length ≤ l.length + 1 := by
  cases d with
  | stay => simp [TM.move]
  | left =>
      cases l with
      | nil => simp [TM.move]
      | cons b l' => simp [TM.move]; omega
  | right =>
      cases r with
      | nil => simp [TM.move]
      | cons b r' => simp [TM.move]

/-- 单步位置界。 -/
theorem step_left_len_le (c : Cfg Q Γ) :
    (M.step c).left.length ≤ c.left.length + 1 := by
  by_cases h : M.halted c
  · rw [TM.step, ite_eq_left h]; omega
  · rw [TM.step, ite_eq_right h]
    obtain ⟨s', a', d'⟩ : Q × Γ × Dir := M.δ c.state c.head
    exact move_left_len_le M s' c.left a' c.right d'

/-- `n` 步位置界。 -/
theorem run_left_len_le (n : ℕ) (c : Cfg Q Γ) :
    (M.run n c).left.length ≤ c.left.length + n := by
  induction n generalizing c with
  | zero => simp [TM.run]
  | succ n ih =>
      rw [show M.run (n + 1) c = M.run n (M.step c) from rfl]
      have h1 := ih (M.step c)
      have h2 := step_left_len_le M c
      omega

/-- **「不提前停」的核心桥**：入口 `left = []`、`m+1` 步后的 `left` 恰长 `m+1`
⇒ 前 `m` 步都不撞停机态。 -/
theorem not_halted_before (c F : Cfg Q Γ) (m : ℕ)
    (h0 : c.left.length = 0) (hF : M.run (m + 1) c = F) (hFlen : F.left.length = m + 1) :
    ∀ i, i ≤ m → ¬ M.halted (M.run i c) := by
  intro i hi hh
  have hstab : M.run (m + 1 - i) (M.run i c) = M.run i c :=
    TM.run_of_halted M hh (m + 1 - i)
  have heq : F = M.run i c := by
    rw [← hF, show m + 1 = i + (m + 1 - i) from by omega, TM.run_add]
    exact hstab
  have hlen : F.left.length ≤ i := by
    rw [heq]
    have := run_left_len_le M i c
    omega
  omega

end TM

/-! ## 2. `writeHeadV3` 的 zipper 三件套 -/

/-- `runW` 终局左侧带面：写满的头值格（反序）+ `hd` + `start · 左带格`（反序）。 -/
def whLeft (k v : ℕ) (L : List ℕ) : List (Option V3Sym) :=
  (bits k v).reverse.map WriteHeadV3TM.bitSym ++
    (some V3Sym.hd :: (WriteHeadV3TM.prehd k L).reverse.map some)

theorem whLeft_length (k v : ℕ) (L : List ℕ) :
    (whLeft k v L).length = (WriteHeadV3TM.prehd k L).length + 1 + k := by
  simp [whLeft, bits_length, WriteHeadV3TM.prehd_length]
  omega

/-- **桥 ②**：`runW` 的终局配置（`left / head / right` 全显式）。 -/
theorem writeHeadV3_run_cfg (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ) (R : List ℕ)
    (s : ℕ) (tail : List (Option V3Sym)) :
    WriteHeadV3TM.runW k v L h R s tail
      = ⟨WriteHeadV3TM.acceptS k, whLeft k v L,
          some V3Sym.sep, WriteHeadV3TM.restAfter k R s tail⟩ := by
  have hinit : WriteHeadV3TM.initCfg k L h R s tail
      = WriteHeadV3TM.zc k (WriteHeadV3TM.scanS k) []
          ((WriteHeadV3TM.prehd k L).map some ++
            ((WriteHeadV3TM.posthd k h R s).map some ++ tail)) := by
    show WriteHeadV3TM.zc k (WriteHeadV3TM.scanS k) []
        ((encodeV3 k ⟨L, h, R, s⟩).map some ++ tail) = _
    rw [WriteHeadV3TM.encodeV3_eq k L h R s, List.map_append, List.append_assoc]
  unfold WriteHeadV3TM.runW
  rw [hinit]
  have hscan := WriteHeadV3TM.run_scan k v (WriteHeadV3TM.scanS k) (by simp)
    (WriteHeadV3TM.prehd k L) [] ((WriteHeadV3TM.posthd k h R s).map some ++ tail)
    (WriteHeadV3TM.prehd_scan k L)
  rw [List.append_nil] at hscan
  rw [WriteHeadV3TM.posthd_map k h R s tail] at hscan
  rw [show (WriteHeadV3TM.prehd k L).length + 1 + (bits k v).length
      = (WriteHeadV3TM.prehd k L).length + (1 + (bits k v).length) from by omega,
    TM.run_add (m := (WriteHeadV3TM.prehd k L).length)]
  rw [WriteHeadV3TM.posthd_map k h R s tail]
  rw [hscan]
  have hstep1 : (WriteHeadV3TM.writeHeadTM k v).run 1
      (WriteHeadV3TM.zc k (WriteHeadV3TM.scanS k)
        ((WriteHeadV3TM.prehd k L).reverse.map some)
        (some V3Sym.hd :: ((bits k h).map WriteHeadV3TM.bitSym ++
          (some V3Sym.sep :: WriteHeadV3TM.restAfter k R s tail))))
      = WriteHeadV3TM.zc k (WriteHeadV3TM.writeS k 0 (Nat.zero_le k))
          (some V3Sym.hd :: (WriteHeadV3TM.prehd k L).reverse.map some)
          ((bits k h).map WriteHeadV3TM.bitSym ++
            (some V3Sym.sep :: WriteHeadV3TM.restAfter k R s tail)) := by
    simp only [TM.run]
    rw [WriteHeadV3TM.step_hd (v := v) hk (by simp) _ _]
  rw [TM.run_add (m := 1) (n := (bits k v).length), hstep1]
  have hbits : ∀ j, (hj : j < (bits k v).length) →
      (bits k v)[j]'hj = v / 2 ^ (0 + j) % 2 := by
    intro j hj
    rw [WriteHeadV3TM.bits_getElem k v j (by simpa [bits_length] using hj)]
    simp
  have hrun := WriteHeadV3TM.run_write k v 0 (bits k v) (bits k h)
      (some V3Sym.hd :: (WriteHeadV3TM.prehd k L).reverse.map some)
      (some V3Sym.sep :: WriteHeadV3TM.restAfter k R s tail) (by simp [bits_length])
      hbits (by simp [bits_length])
  rw [hrun]
  simp only [WriteHeadV3TM.zc]
  rw [Cfg.mk.injEq]
  refine ⟨?_, rfl, rfl, rfl⟩
  apply Fin.ext
  simp [WriteHeadV3TM.acceptS_val, bits_length]
  omega

/-- **`hne` 的那一半**：`runW` 之前的 `d+k` 步都不撞 `accept`/`reject`。 -/
theorem writeHeadV3_not_halted_before (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ)
    (R : List ℕ) (s : ℕ) (tail : List (Option V3Sym)) :
    ∀ i, i ≤ (WriteHeadV3TM.prehd k L).length + k →
      ¬ (WriteHeadV3TM.writeHeadTM k v).halted
          ((WriteHeadV3TM.writeHeadTM k v).run i (WriteHeadV3TM.initCfg k L h R s tail)) := by
  have hF : (WriteHeadV3TM.writeHeadTM k v).run
      (((WriteHeadV3TM.prehd k L).length + k) + 1) (WriteHeadV3TM.initCfg k L h R s tail)
      = (⟨WriteHeadV3TM.acceptS k, whLeft k v L, some V3Sym.sep,
          WriteHeadV3TM.restAfter k R s tail⟩ :
          Cfg (WriteHeadV3TM.Q k) (Option V3Sym)) := by
    rw [show (WriteHeadV3TM.prehd k L).length + k + 1
        = (WriteHeadV3TM.prehd k L).length + 1 + (bits k v).length from by
      simp [bits_length]; omega]
    exact writeHeadV3_run_cfg k v hk L h R s tail
  have hFlen : (⟨WriteHeadV3TM.acceptS k, whLeft k v L, some V3Sym.sep,
      WriteHeadV3TM.restAfter k R s tail⟩ :
        Cfg (WriteHeadV3TM.Q k) (Option V3Sym)).left.length
      = ((WriteHeadV3TM.prehd k L).length + k) + 1 := by
    show (whLeft k v L).length = _
    rw [whLeft_length]; omega
  exact TM.not_halted_before (WriteHeadV3TM.writeHeadTM k v)
    (WriteHeadV3TM.initCfg k L h R s tail)
    (⟨WriteHeadV3TM.acceptS k, whLeft k v L, some V3Sym.sep,
      WriteHeadV3TM.restAfter k R s tail⟩ : Cfg (WriteHeadV3TM.Q k) (Option V3Sym))
    ((WriteHeadV3TM.prehd k L).length + k) rfl hF hFlen

/-! ## 3. `writeStateV3` 的 zipper 三件套与「不提前停」 -/

/-- `writeState` 终局左侧带面。 -/
def wsLeft (k s : ℕ) (pre : List V3Sym) : List (Option V3Sym) :=
  (bits k s).reverse.map (fun b => some (V3Sym.b b)) ++
    (some V3Sym.endCfg :: pre.reverse.map some)

/-- 写满 `k` 位、`checkS` 那一步之前（`pre.length + k + 1` 步）的配置。 -/
theorem writeStateV3_run_check (k s : ℕ) (pre : List V3Sym) (old : List ℕ)
    (rest : List (Option V3Sym)) (hpre : ∀ x ∈ pre, WriteStateV3TM.ScanPass x) (hold : old.length = k) :
    (WriteStateV3TM.writeStateV3TM k s).run (pre.length + k + 1)
        (WriteStateV3TM.initCfg k pre old rest)
      = ⟨WriteStateV3TM.checkS k, wsLeft k s pre, some V3Sym.sep, rest⟩ := by
  rw [show pre.length + k + 1 = pre.length + (1 + k) from by omega,
    TM.run_add (m := pre.length)]
  rw [show WriteStateV3TM.initCfg k pre old rest
      = WriteStateV3TM.zc k (WriteStateV3TM.scanS k) []
          (pre.map some ++ (some V3Sym.endCfg ::
            (old.map (fun x => some (V3Sym.b x)) ++ (some V3Sym.sep :: rest)))) from rfl]
  rw [WriteStateV3TM.run_scan k s pre [] _ hpre, List.append_nil]
  rw [TM.run_add (m := 1) (n := k)]
  rw [show (WriteStateV3TM.writeStateV3TM k s).run 1
        (WriteStateV3TM.zc k (WriteStateV3TM.scanS k)
          (pre.reverse.map some)
          (some V3Sym.endCfg ::
            (old.map (fun x => some (V3Sym.b x)) ++ (some V3Sym.sep :: rest))))
      = (WriteStateV3TM.writeStateV3TM k s).step
        (WriteStateV3TM.zc k (WriteStateV3TM.scanS k)
          (pre.reverse.map some)
          (some V3Sym.endCfg ::
            (old.map (fun x => some (V3Sym.b x)) ++ (some V3Sym.sep :: rest)))) from rfl]
  rw [WriteStateV3TM.step_enter_zc]
  rw [WriteStateV3TM.run_write_k k s old (some V3Sym.endCfg :: pre.reverse.map some)
    (some V3Sym.sep :: rest) hold]
  rfl

/-- 桥 ②：`writeStateV3_run` 的三件套形态。 -/
theorem writeStateV3_run_cfg (k s : ℕ) (pre : List V3Sym) (old : List ℕ)
    (rest : List (Option V3Sym)) (hpre : ∀ x ∈ pre, WriteStateV3TM.ScanPass x) (hold : old.length = k) :
    (WriteStateV3TM.writeStateV3TM k s).run (pre.length + k + 2)
        (WriteStateV3TM.initCfg k pre old rest)
      = ⟨WriteStateV3TM.acceptS k, wsLeft k s pre, some V3Sym.sep, rest⟩ := by
  rw [WriteStateV3TM.writeStateV3_run k s pre old rest hpre hold]
  rfl

theorem wsLeft_length (k s : ℕ) (pre : List V3Sym) :
    (wsLeft k s pre).length = pre.length + 1 + k := by
  simp [wsLeft, bits_length]
  omega

theorem checkS_ne_accept (k : ℕ) : WriteStateV3TM.checkS k ≠ WriteStateV3TM.acceptS k := by
  intro h
  have hv := congrArg Fin.val h
  simp [WriteStateV3TM.checkS_val, WriteStateV3TM.acceptS_val] at hv

theorem checkS_ne_reject (k : ℕ) : WriteStateV3TM.checkS k ≠ WriteStateV3TM.rejectS k := by
  intro h
  have hv := congrArg Fin.val h
  simp [WriteStateV3TM.checkS_val, WriteStateV3TM.rejectS_val] at hv

/-- **`hne` 的那一半**：`writeState` 在 accept 之前的 `pre.length + k + 1` 步不撞停机态。 -/
theorem writeStateV3_not_halted_before (k s : ℕ) (pre : List V3Sym) (old : List ℕ)
    (rest : List (Option V3Sym)) (hpre : ∀ x ∈ pre, WriteStateV3TM.ScanPass x) (hold : old.length = k) :
    ∀ i, i ≤ pre.length + k + 1 →
      ¬ (WriteStateV3TM.writeStateV3TM k s).halted
          ((WriteStateV3TM.writeStateV3TM k s).run i
            (WriteStateV3TM.initCfg k pre old rest)) := by
  have hF : (WriteStateV3TM.writeStateV3TM k s).run ((pre.length + k) + 1)
      (WriteStateV3TM.initCfg k pre old rest)
      = (⟨WriteStateV3TM.checkS k, wsLeft k s pre, some V3Sym.sep, rest⟩ :
          Cfg (WriteStateV3TM.Q k) (Option V3Sym)) := by
    rw [show (pre.length + k) + 1 = pre.length + k + 1 from rfl]
    exact writeStateV3_run_check k s pre old rest hpre hold
  have hFlen : (⟨WriteStateV3TM.checkS k, wsLeft k s pre, some V3Sym.sep, rest⟩ :
        Cfg (WriteStateV3TM.Q k) (Option V3Sym)).left.length
      = (pre.length + k) + 1 := by
    show (wsLeft k s pre).length = _
    rw [wsLeft_length]; omega
  intro i hi hh
  rcases Nat.lt_or_ge i (pre.length + k + 1) with hlt | hge
  · exact TM.not_halted_before (WriteStateV3TM.writeStateV3TM k s)
      (WriteStateV3TM.initCfg k pre old rest)
      (⟨WriteStateV3TM.checkS k, wsLeft k s pre, some V3Sym.sep, rest⟩ :
        Cfg (WriteStateV3TM.Q k) (Option V3Sym))
      (pre.length + k) rfl hF hFlen i (by omega) hh
  · have hi' : i = pre.length + k + 1 := by omega
    subst hi'
    rw [writeStateV3_run_check k s pre old rest hpre hold] at hh
    rcases hh with h | h
    · exact checkS_ne_accept k h
    · exact checkS_ne_reject k h

/-! ## 4. 两台读机的 zipper 三件套（带子不动，读头回走） -/

/-- `readHead` 终局三件套：`left = junk`、头在 `hd`、右面是走过的全部符号。 -/
theorem readHeadV3_run_cfg (k : ℕ) (h : ℕ) (L : List ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hn : h < 2 ^ k) (hR : ∀ v ∈ R, v < 2 ^ k) :
    (ReadHeadV3TM.readHeadV3TM k).run
        ((ReadHeadV3TM.preList k L h R).length + R.length * (k + 1) + k + 3)
        (ReadHeadV3TM.initCfg k L h R s tail)
      = ⟨ReadHeadV3TM.acceptS k, (ReadHeadV3TM.junk k L).map some, some V3Sym.hd,
          ReadHeadV3TM.seen k h R s tail⟩ := by
  rw [ReadHeadV3TM.readHeadV3_acceptcfg k h L R s tail hn hR]
  rfl

/-- `readState` 终局三件套：头在 `endCfg`、左面是 `preList` 反序。 -/
theorem readStateV3_run_cfg (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ)
    (tail : List (Option V3Sym)) (hs : s < 2 ^ k) :
    (ReadStateV3TM.readStateV3TM k).run
        ((ReadStateV3TM.preVal k L h R s).length + 1 + (cell k s).length + 1)
        (ReadStateV3TM.initCfg k L h R s tail)
      = ⟨ReadStateV3TM.acceptS k, (ReadStateV3TM.preList k L h R).reverse.map some,
          some V3Sym.endCfg,
          (bits k s).map (fun b => some (V3Sym.b b)) ++
            (some V3Sym.sep :: (some V3Sym.endSt :: tail))⟩ := by
  rw [ReadStateV3TM.readStateV3_acceptcfg k L h R s tail hs]
  rfl

/-! ## 5. decide 小测 -/

/-- `writeHead` 在 `k = 2, v = 3`：`d = 1`，前 `3` 步不撞停机态，第 `4` 步 accept。 -/
example : ¬ (WriteHeadV3TM.writeHeadTM 2 3).halted
    ((WriteHeadV3TM.writeHeadTM 2 3).run 3 (WriteHeadV3TM.initCfg 2 [] 0 [] 0 [])) := by
  decide

example : ¬ (WriteHeadV3TM.writeHeadTM 2 3).halted
    ((WriteHeadV3TM.writeHeadTM 2 3).run 0 (WriteHeadV3TM.initCfg 2 [] 0 [] 0 [])) := by
  decide

example : (WriteHeadV3TM.writeHeadTM 2 3).halted
    ((WriteHeadV3TM.writeHeadTM 2 3).run 4 (WriteHeadV3TM.initCfg 2 [] 0 [] 0 [])) := by
  decide

/-- 三件套小测：`whLeft 2 3 []` 逐字等于手算的终局左带。 -/
example : whLeft 2 3 [] =
    [some (V3Sym.b 1), some (V3Sym.b 1), some V3Sym.hd, some V3Sym.start] := by
  decide

/-- `writeState` 在 `k = 2, s = 1`、`pre = [start, b1, sep]`：前 6 步不撞停机态、第 7 步 accept。 -/
example : ¬ (WriteStateV3TM.writeStateV3TM 2 1).halted
    ((WriteStateV3TM.writeStateV3TM 2 1).run 6
      (WriteStateV3TM.initCfg 2 [V3Sym.start, V3Sym.b 1, V3Sym.sep] [0, 0] [])) := by
  decide

example : (WriteStateV3TM.writeStateV3TM 2 1).run 7
    (WriteStateV3TM.initCfg 2 [V3Sym.start, V3Sym.b 1, V3Sym.sep] [0, 0] []) =
    ⟨WriteStateV3TM.acceptS 2,
      wsLeft 2 1 [V3Sym.start, V3Sym.b 1, V3Sym.sep], some V3Sym.sep, []⟩ := by
  decide

/-! ## 6. 公理表 -/

#print axioms TM.not_halted_before
#print axioms writeHeadV3_run_cfg
#print axioms writeHeadV3_not_halted_before
#print axioms writeStateV3_run_cfg
#print axioms writeStateV3_not_halted_before
#print axioms readHeadV3_run_cfg
#print axioms readStateV3_run_cfg

end StepBridges
end PvsNP
