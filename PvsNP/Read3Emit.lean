import PvsNP.ReadToWriteBridge

/-!
# L7bi · 读机变体：发带相位直接吐「写机入口帧」

接 `SealTape`（`61087f6`）两条硬结论：
1. `seal_from_reader_lb`：从读机出口走到「左带为空」至少 `3(k+1)+|La|` 步
   ⇒ 封口机只能是整带重扫，不能是常数步。
2. `entry_cfg_ext`：写机入口由（`scanS k` + 左空 + 头 `start` + 右带 = encode 尾）唯一确定。

所以缺的不是「封口机」，而是读机**发带相位的目标形态**。本文件做变体
`read3EmitTM`：读三字段的相位与 `Read3Fixed.read3FixedTM` 逐字相同，**只改
`phDone` 那一步**（原机是 `stay` 卡住，这里改成向左开步，开始整带回扫去写
入口帧）。

给出：
- `read3Emit_q`：段 1 出口与 `read3Fixed_qa` 逐字一致（读相位未被牵动）。
- `read3Emit_first_emit`：出口后第一发带步（实算）。
- `emitFrame_flat` / `emit_gap`：目标帧与读机出口带面的**逐字差**：
  只有「首 `sep`→`start`、第 4 个分隔 `sep`→`hd`、尾部补
  `endCfg·cell s·endSt`、以及走回左端」这些活。
-/

namespace PvsNP
namespace Read3Emit

set_option maxHeartbeats 1000000

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge (flat)

/-- 读机字母表（与 V3 同层）。 -/
abbrev Γ : Type := Option V3Sym

/-! ## 1. 变体机器：只改 `phDone` 一步 -/

/-- 变体转移：读相位照抄 `r3fδ`；`phDone` 上不再 `stay`，改为向左开步
（发带相位的第一步：整带回扫）。 -/
def r3eδ (k : ℕ) (q : PvsNP.Read3Fixed.QF k) (g : Γ) :
    PvsNP.Read3Fixed.QF k × Γ × Dir :=
  if q.2.2.2.1 = PvsNP.Read3Fixed.phDone then (q, g, Dir.left)
  else PvsNP.Read3Fixed.r3fδ k q g

/-- **读机变体**。 -/
def read3EmitTM (k : ℕ) : TM (PvsNP.Read3Fixed.QF k) Γ where
  start := PvsNP.Read3Fixed.startQf k
  accept := PvsNP.Read3Fixed.accQf k
  reject := PvsNP.Read3Fixed.rejQf k
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := fun q g => r3eδ k q g

abbrev E (k : ℕ) : TM (PvsNP.Read3Fixed.QF k) Γ := read3EmitTM k
abbrev R3 (k : ℕ) : TM (PvsNP.Read3Fixed.QF k) Γ := PvsNP.Read3Fixed.M k

/-- 非 `phDone` 相位上，变体与原机转移逐字相同。 -/
theorem r3eδ_agree (k : ℕ) (q : PvsNP.Read3Fixed.QF k) (g : Γ)
    (hph : q.2.2.2.1 ≠ PvsNP.Read3Fixed.phDone) :
    (E k).δ q g = (R3 k).δ q g := by
  simp [read3EmitTM, r3eδ, PvsNP.Read3Fixed.read3FixedTM, hph]

/-- `phDone` 上原机转移 = 原地 `stay`。 -/
theorem r3fδ_done (k : ℕ) (q : PvsNP.Read3Fixed.QF k) (g : Γ)
    (hph : q.2.2.2.1 = PvsNP.Read3Fixed.phDone) :
    (R3 k).δ q g = (q, g, Dir.stay) := by
  show PvsNP.Read3Fixed.r3fδ k q g = (q, g, Dir.stay)
  unfold PvsNP.Read3Fixed.r3fδ
  dsimp only
  rw [ite_eq_left hph]

/-- `phDone` 上原机一步不动。 -/
theorem r3f_step_done (k : ℕ) (q : PvsNP.Read3Fixed.QF k)
    (hph : q.2.2.2.1 = PvsNP.Read3Fixed.phDone) (l : List Γ) (g : Γ) (r : List Γ) :
    (R3 k).step ⟨q, l, g, r⟩ = ⟨q, l, g, r⟩ := by
  by_cases hh : (R3 k).halted ⟨q, l, g, r⟩
  · exact TM.step_of_halted (M := R3 k) hh
  · have hh' : ¬ (R3 k).halted ⟨q, l, g, r⟩ := hh
    rw [TM.step, ite_eq_right hh', r3fδ_done k q g hph]
    rfl

/-- `phDone` 上原机卡死：任意步数都原地不动。 -/
theorem r3f_stuck_done (k : ℕ) (q : PvsNP.Read3Fixed.QF k)
    (hph : q.2.2.2.1 = PvsNP.Read3Fixed.phDone) (l : List Γ) (g : Γ) (r : List Γ) :
    ∀ t : ℕ, (R3 k).run t ⟨q, l, g, r⟩ = ⟨q, l, g, r⟩ := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show (R3 k).run t ((R3 k).step ⟨q, l, g, r⟩) = ⟨q, l, g, r⟩
    rw [r3f_step_done k q hph l g r, ih]

/-- 若终点相位不是 `phDone`，则途中相位也都不是 `phDone`。 -/
theorem phase_ne_done_along (k T : ℕ) (c : Cfg (PvsNP.Read3Fixed.QF k) Γ)
    (hT : ((R3 k).run T c).state.2.2.2.1 ≠ PvsNP.Read3Fixed.phDone) :
    ∀ i, i ≤ T → ((R3 k).run i c).state.2.2.2.1 ≠ PvsNP.Read3Fixed.phDone := by
  intro i hi hdone
  cases hri : (R3 k).run i c with
  | mk q l g r =>
    rw [hri] at hdone
    have hst : (R3 k).run T c = ⟨q, l, g, r⟩ := by
      rw [show T = i + (T - i) from (Nat.add_sub_of_le hi).symm, TM.run_add, hri]
      rw [r3f_stuck_done k q hdone l g r (T - i)]
    have hph := congrArg
      (fun c' : Cfg (PvsNP.Read3Fixed.QF k) Γ => c'.state.2.2.2.1) hst
    exact hT (hph.trans hdone)

/-- 相位沿途都不是 `phDone` ⇒ 变体与原机任意步数一致。 -/
theorem run_agree (k T : ℕ) :
    ∀ (c : Cfg (PvsNP.Read3Fixed.QF k) Γ),
      (∀ i, i < T → ((R3 k).run i c).state.2.2.2.1 ≠ PvsNP.Read3Fixed.phDone) →
      (E k).run T c = (R3 k).run T c := by
  induction T with
  | zero => intro c _; rfl
  | succ t ih =>
    intro c hph
    have hstep : (E k).step c = (R3 k).step c := by
      by_cases hh : (R3 k).halted c
      · rw [TM.step_of_halted (M := R3 k) hh]
        apply TM.step_of_halted (M := E k)
        simpa [TM.halted, read3EmitTM, PvsNP.Read3Fixed.M,
          PvsNP.Read3Fixed.read3FixedTM] using hh
      · have hh' : ¬ (R3 k).halted c := hh
        have hhE : ¬ (E k).halted c := by
          simpa [TM.halted, read3EmitTM, PvsNP.Read3Fixed.M,
            PvsNP.Read3Fixed.read3FixedTM] using hh'
        have hd : (E k).δ c.state c.head = (R3 k).δ c.state c.head :=
          r3eδ_agree k c.state c.head (by
            have h0 := hph 0 (by omega)
            rw [show (R3 k).run 0 c = c from rfl] at h0
            exact h0)
        rw [TM.step, TM.step, ite_eq_right hhE, ite_eq_right hh', hd]
        rfl
    show (E k).run t ((E k).step c) = (R3 k).run t ((R3 k).step c)
    rw [hstep]
    exact ih ((R3 k).step c) (fun i hi => hph (i + 1) (by omega))

/-! ## 2. 段 1：读相位没有被发带改动牵动 -/

/-- **定理 1（段 1 出口）**：变体跑 `3k+4` 步与 `read3Fixed_qa` 逐字一致。 -/
theorem read3Emit_q (k nq na na' : ℕ) (hk : 1 ≤ k) (L' R : List Γ) :
    (E k).run (3 * k + 4)
        ⟨PvsNP.Read3Fixed.startQf k,
          PvsNP.Read3Fixed.pref k nq (some V3Sym.sep)
            (PvsNP.Read3Fixed.pref k na (some V3Sym.sep) L'),
          some V3Sym.sep,
          PvsNP.Read3Fixed.cellm k na' ++ R⟩
      = ⟨(PvsNP.Read3Fixed.mkVal k (nq % 2 ^ k), PvsNP.Read3Fixed.mkVal k 0,
            PvsNP.Read3Fixed.mkVal k 0, PvsNP.Read3Fixed.phReadA,
            PvsNP.Read3Fixed.mkCnt k 0),
          PvsNP.Read3Fixed.pref k na' (some V3Sym.sep)
            (PvsNP.Read3Fixed.pref k nq (some V3Sym.sep)
              (PvsNP.Read3Fixed.pref k na (some V3Sym.sep) L')),
          some V3Sym.sep, R⟩ := by
  have hbase := PvsNP.Read3Fixed.read3Fixed_qa k nq na na' hk L' R
  rw [← hbase]
  apply run_agree k (3 * k + 4)
  intro i _
  exact phase_ne_done_along k (3 * k + 4)
    ⟨PvsNP.Read3Fixed.startQf k,
      PvsNP.Read3Fixed.pref k nq (some V3Sym.sep)
        (PvsNP.Read3Fixed.pref k na (some V3Sym.sep) L'),
      some V3Sym.sep, PvsNP.Read3Fixed.cellm k na' ++ R⟩
    (by rw [hbase]; simp [PvsNP.Read3Fixed.phReadA, PvsNP.Read3Fixed.phDone]) i (by omega)

/-! ## 3. 发带第一步（实算） -/

/-- 出口帧（读机 `read3Fixed_full` 的末态，`La = []`，`R = []` 时）。 -/
def readerExit (k _nq na nq' na' nd : ℕ) : Cfg (PvsNP.Read3Fixed.QF k) Γ :=
  ⟨(PvsNP.Read3Fixed.mkVal k (nq' % 2 ^ k), PvsNP.Read3Fixed.mkVal k (na' % 2 ^ k),
      PvsNP.Read3Fixed.mkVal k (nd % 2 ^ k), PvsNP.Read3Fixed.phDone,
      PvsNP.Read3Fixed.mkCnt k 0),
    PvsNP.Read3Fixed.pref k na' (some V3Sym.sep)
      (PvsNP.Read3Fixed.pref k nq' (some V3Sym.sep)
        (PvsNP.Read3Fixed.pref k na (some V3Sym.sep) [])),
    some V3Sym.sep, PvsNP.Read3Fixed.cellm k nd⟩

/-- **发带第一笔（转移级）**：出口处在 `phDone`，变体的 δ 是「保持带面、向左开步」——
原机在这一相位是 `stay`，所以这是变体唯一改动的转移。 -/
theorem read3Emit_emit_delta (k nq na nq' na' nd : ℕ) :
    (E k).δ ((readerExit k nq na nq' na' nd).state) (some V3Sym.sep)
      = ((readerExit k nq na nq' na' nd).state, some V3Sym.sep, Dir.left) := by
  simp [E, read3EmitTM, r3eδ, readerExit, PvsNP.Read3Fixed.phDone]

/-- 原机同一位移是 `stay`（对比项）。 -/
theorem read3Fixed_emit_delta (k nq na nq' na' nd : ℕ) :
    (R3 k).δ ((readerExit k nq na nq' na' nd).state) (some V3Sym.sep)
      = ((readerExit k nq na nq' na' nd).state, some V3Sym.sep, Dir.stay) := by
  simp [R3, PvsNP.Read3Fixed.M, PvsNP.Read3Fixed.read3FixedTM,
    PvsNP.Read3Fixed.r3fδ, readerExit, PvsNP.Read3Fixed.phDone]

/-! ## 4. 目标帧 = 写机入口帧（逐字） -/

/-- 目标帧：左带空、头 `start`、右带 = `cells ++ posthd`。 -/
def emitFrame (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) (tail : List Γ) : Cfg (PvsNP.Read3Fixed.QF k) Γ :=
  ⟨PvsNP.Read3Fixed.accQf k, [],
    some V3Sym.start,
    (PvsNP.TapeV3.cells k L.reverse).map some
      ++ ((PvsNP.WriteHeadV3TM.posthd k h R s).map some ++ tail)⟩

/-- **定理 2（入口帧）**：目标帧的带面就是 `write_entry_flat` 的右端逐字。 -/
theorem emitFrame_flat (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) (tail : List Γ) :
    flat (emitFrame k L h R s tail)
      = some V3Sym.start ::
        ((PvsNP.TapeV3.cells k L.reverse).map some
          ++ ((PvsNP.WriteHeadV3TM.posthd k h R s).map some ++ tail)) := by
  simp [flat, emitFrame]

/-- 目标帧与写机入口（同字段）逐字同为入口帧。 -/
theorem emitFrame_eq_entry (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) (tail : List Γ) :
    flat (emitFrame k L h R s tail)
      = flat (PvsNP.WriteHeadV3TM.initCfg k L h R s tail) := by
  rw [emitFrame_flat, PvsNP.ReadToWriteBridge.write_entry_flat]

/-! ## 5. 逐字差：出口带面 vs 入口帧 -/

/-- `cells` 的 `some` 提升按块拼开（这里只用 3 块的情形）。 -/
theorem cells3_map (k a b c : ℕ) :
    (PvsNP.TapeV3.cells k [a, b, c]).map some
      = PvsNP.Read3Fixed.cellm k a ++ PvsNP.Read3Fixed.cellm k b
        ++ PvsNP.Read3Fixed.cellm k c := by
  simp [PvsNP.TapeV3.cells, PvsNP.TapeV3.cell,
    PvsNP.Read3Fixed.cellm, PvsNP.TapeV3.blk, List.flatMap, List.map_append]

/-- `posthd` 展开（`R = []` 时）。 -/
theorem posthd_nil (k h s : ℕ) :
    (PvsNP.WriteHeadV3TM.posthd k h [] s).map some
      = some V3Sym.hd :: (PvsNP.Read3Fixed.cellm k h
        ++ (some V3Sym.endCfg :: (PvsNP.Read3Fixed.cellm k s ++ [some V3Sym.endSt]))) := by
  simp [PvsNP.WriteHeadV3TM.posthd, PvsNP.WriteHeadV3TM.postRest,
    PvsNP.Read3Fixed.cellm, PvsNP.TapeV3.cells, List.map_append]

/-- **逐字差**：读机出口带面 vs 入口帧。只差四处：
首 `sep`→`start`；第 3 块后的 `sep`→`hd`；尾部补 `endCfg·cell s·endSt`；
以及把读头从左端挪回（入口要求左带空）。 -/
theorem emit_gap (k nq na nq' na' nd s : ℕ) :
    flat (readerExit k nq na nq' na' nd)
        = some V3Sym.sep ::
          ((PvsNP.Read3Fixed.cellm k na ++ PvsNP.Read3Fixed.cellm k nq'
            ++ PvsNP.Read3Fixed.cellm k na')
            ++ PvsNP.Read3Fixed.cellm k nd) ∧
      flat (emitFrame k [na', nq', na] nd [] s [])
        = some V3Sym.start ::
          ((PvsNP.Read3Fixed.cellm k na ++ PvsNP.Read3Fixed.cellm k nq'
            ++ PvsNP.Read3Fixed.cellm k na')
            ++ (some V3Sym.hd :: (PvsNP.Read3Fixed.cellm k nd
              ++ (some V3Sym.endCfg :: (PvsNP.Read3Fixed.cellm k s
                ++ [some V3Sym.endSt]))))) := by
  constructor
  · simp [flat, readerExit, PvsNP.ReadToWriteBridge.pref_rev,
      PvsNP.ReadToWriteBridge.blkm, PvsNP.Read3Fixed.cellm, PvsNP.TapeV3.cell,
      PvsNP.TapeV3.blk, List.map_append, List.append_assoc]
  · rw [emitFrame_flat,
      show ([na', nq', na] : List ℕ).reverse = [na, nq', na'] from rfl,
      cells3_map, posthd_nil, List.append_assoc, List.append_nil]
    simp only [List.append_assoc]

#print axioms read3Emit_q
#print axioms read3Emit_emit_delta
#print axioms emitFrame_eq_entry
#print axioms emitFrame_flat
#print axioms emit_gap

end Read3Emit
end PvsNP
