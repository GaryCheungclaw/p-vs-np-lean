import PvsNP.Read3Fields

/-!
# L7aj · `read3TM` 第一条 run（读 `q'` 进第一槽）+ 状态嵌入模拟引理

交接卡：`CARD_L7aj_读三字段续.md`。

## 做法

不重证读相位：把 `ReadBlkOut.readBlkOutTM` 的整段读块论证**按状态嵌入**搬过来。
嵌入 `emb1 k av dv c : Q k → Q3 k` 把「值态 `acc`」放到第一槽、其余两槽与相位固定：

* `emb1 k av dv c q = (valFin q.val, av, dv, phReadQ, c)`

逐位模拟引理 `step_sim_bit` / 起始 `sep` 的 `step_sim_sep`：两台机在**读相位**单步完全
一致（同左移、同 Horner 累积），只在「状态投影」上不同。于是 `run_sim` 结构复制
`ReadBlkOut.run_cons`，`read3_q` 复制 `readBlkOut_run`。

判据：零 `sorry` / `admit` / 新 `axiom` / `native_decide`。
-/

set_option autoImplicit false

namespace PvsNP
namespace Read3Run

open PvsNP.TapeV3
open PvsNP.HornerLemmas
open PvsNP.ReadBlockTM

abbrev Γ : Type := Option V3Sym

abbrev Q3 (k : ℕ) := Read3Fields.Q3 k

abbrev mkVal (k n : ℕ) : Fin (2 ^ k) := Read3Fields.mkVal k n

abbrev phReadQ : Fin 7 := Read3Fields.phReadQ

/-- 把 `readBlkOutTM` 的机器当成本机的读相位子机。 -/
abbrev M3 (k : ℕ) : TM (Q3 k) Γ := Read3Fields.read3TM k

/-- 值 → `Fin (2^k)`（模 `2^k`）。与 `mkVal` 同义，便于陈述嵌入。 -/
def valFin (k n : ℕ) : Fin (2 ^ k) := ⟨n % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-- **状态嵌入**：`readBlkOut` 值态 `q` ↦ 第一槽 `q.val`，第二/三槽与相位固定。 -/
def emb1 (k : ℕ) (av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3))
    (q : ReadBlkOut.Q k) : Q3 k :=
  (valFin k q.val, av, dv, phReadQ, c)

/-! ## 1. 读相位不停机 -/

theorem not_halted_readQ (k : ℕ) (a1 a2 a3 : Fin (2 ^ k)) (c : Fin (2 * k + 3))
    (l : List Γ) (g : Γ) (r : List Γ) :
    ¬ (M3 k).halted ⟨(a1, a2, a3, phReadQ, c), l, g, r⟩ := by
  rintro (h | h)
  · have hph := congrArg (fun q : Q3 k => q.2.2.2.1) h
    simp [M3, Read3Fields.read3TM, Read3Fields.accQ, phReadQ] at hph
    exact absurd hph (by decide)
  · have hph := congrArg (fun q : Q3 k => q.2.2.2.1) h
    simp [M3, Read3Fields.read3TM, Read3Fields.rejQ, phReadQ] at hph
    exact absurd hph (by decide)

/-! ## 2. 单步模拟（读相位） -/

/-- 读一位：两机同左移、同 Horner；本机只把结果投到第一槽。 -/
theorem step_sim_bit (k : ℕ) (acc x : ℕ) (haccK : acc < 2 ^ k) (hx : x ≤ 1)
    (hz : acc * 2 + x < 2 ^ k) (l r : List Γ) (av dv : Fin (2 ^ k))
    (c : Fin (2 * k + 3)) :
    (M3 k).step ⟨emb1 k av dv c (ReadBlkOut.mkQ k acc), l, ReadBlkOut.bsym x, r⟩
      = ⟨emb1 k av dv c (ReadBlkOut.mkQ k (acc * 2 + x)), l.tail, l.headD none,
          ReadBlkOut.bsym x :: r⟩ := by
  have hb : acc < 2 ^ k + 2 := ReadBlkOut.lt_bound haccK
  have hqval : (ReadBlkOut.mkQ k acc).val = acc := ReadBlkOut.mkQ_val hb
  have hb2 : acc * 2 + x < 2 ^ k + 2 := by omega
  have hqval2 : (ReadBlkOut.mkQ k (acc * 2 + x)).val = acc * 2 + x :=
    ReadBlkOut.mkQ_val hb2
  have hmod : acc % 2 ^ k = acc := Nat.mod_eq_of_lt haccK
  have hmv : (mkVal k acc).val = acc := by simp [mkVal, Read3Fields.mkVal, hmod]
  have hemb : emb1 k av dv c (ReadBlkOut.mkQ k acc) = (mkVal k acc, av, dv, phReadQ, c) := by
    simp [emb1, valFin, mkVal, Read3Fields.mkVal, hqval]
  rw [SeqTM.step_def, hemb]
  rw [ite_eq_right (not_halted_readQ k _ av dv c l (ReadBlkOut.bsym x) r)]
  show (M3 k).move
      (Read3Fields.r3δ k (mkVal k acc, av, dv, phReadQ, c) (some (V3Sym.b x))).1 l
      (Read3Fields.r3δ k (mkVal k acc, av, dv, phReadQ, c) (some (V3Sym.b x))).2.1 r
      (Read3Fields.r3δ k (mkVal k acc, av, dv, phReadQ, c) (some (V3Sym.b x))).2.2 = _
  rw [Read3Fields.step_bit_readQ k (mkVal k acc) av dv c x hx]
  rw [hmv]
  have hmk : Read3Fields.mkVal k (acc * 2 + x) =
      valFin k (ReadBlkOut.mkQ k (acc * 2 + x)).val := by
    apply Fin.ext
    simp [Read3Fields.mkVal, valFin, hqval2, Nat.mod_eq_of_lt hz]
  rw [hmk]
  cases l <;> rfl

/-- 起始步：读 `sep` 左移一格，状态不变。 -/
theorem step_sim_sep (k : ℕ) (l r : List Γ) (av dv : Fin (2 ^ k))
    (c : Fin (2 * k + 3)) :
    (M3 k).step ⟨emb1 k av dv c (ReadBlkOut.startS k), l, some V3Sym.sep, r⟩
      = ⟨emb1 k av dv c (ReadBlkOut.startS k), l.tail, l.headD none,
          some V3Sym.sep :: r⟩ := by
  have hemb : emb1 k av dv c (ReadBlkOut.startS k) = (mkVal k 0, av, dv, phReadQ, c) := by
    simp [emb1, valFin, mkVal, Read3Fields.mkVal, ReadBlkOut.startS]
  rw [SeqTM.step_def, hemb]
  rw [ite_eq_right (not_halted_readQ k _ av dv c l (some V3Sym.sep) r)]
  show (M3 k).move
      (Read3Fields.r3δ k (mkVal k 0, av, dv, phReadQ, c) (some V3Sym.sep)).1 l
      (Read3Fields.r3δ k (mkVal k 0, av, dv, phReadQ, c) (some V3Sym.sep)).2.1 r
      (Read3Fields.r3δ k (mkVal k 0, av, dv, phReadQ, c) (some V3Sym.sep)).2.2 = _
  rw [Read3Fields.step_sep_readQ k (mkVal k 0) av dv c]
  cases l <;> rfl

/-! ## 3. 多步模拟（结构复制 `ReadBlkOut.run_cons`） -/

@[simp] theorem run_zero3 (k : ℕ) (c : Cfg (Q3 k) Γ) : (M3 k).run 0 c = c := rfl

theorem run_succ3 (k t : ℕ) (c : Cfg (Q3 k) Γ) :
    (M3 k).run (t + 1) c = (M3 k).run t ((M3 k).step c) := rfl

theorem run_sim (k : ℕ) (_hk : 1 ≤ k) :
    ∀ (j acc x : ℕ) (t : List ℕ) (pre L R : List Γ) (av dv : Fin (2 ^ k))
      (c : Fin (2 * k + 3)),
      j + (x :: t).length = k → acc < 2 ^ j → x ≤ 1 → (∀ y ∈ t, y ≤ 1) →
      (M3 k).run (x :: t).length
        ⟨emb1 k av dv c (ReadBlkOut.mkQ k acc), ((x :: t).tail.map ReadBlkOut.bsym) ++ L,
          ReadBlkOut.bsym x, pre ++ (some V3Sym.sep :: R)⟩
      = ⟨emb1 k av dv c (ReadBlkOut.mkQ k (walkVal acc (x :: t))), L.tail,
          L.headD none, ((x :: t).reverse.map ReadBlkOut.bsym) ++ pre ++
            (some V3Sym.sep :: R)⟩ := by
  intro j acc x t
  induction t generalizing j acc x with
  | nil =>
    intro pre L R av dv c hjk hacc hx _
    have hcnt : j + 1 = k := by simpa using hjk
    have haccK : acc < 2 ^ k := by
      have hp : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hz' : acc * 2 + x < 2 ^ (j + 1) := by
      have hp : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
      rw [hp]; omega
    have hz : acc * 2 + x < 2 ^ k := by rw [hcnt] at hz'; exact hz'
    rw [show (x :: []).length = 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl,
      run_succ3, run_zero3]
    rw [step_sim_bit k acc x haccK hx hz (((x :: []).tail.map ReadBlkOut.bsym) ++ L)
      (pre ++ (some V3Sym.sep :: R)) av dv c]
    simp [walkVal]
  | cons y t' ih =>
    intro pre L R av dv c hjk hacc hx hgood
    have hy : y ≤ 1 := hgood y (by simp)
    have hgood' : ∀ z ∈ t', z ≤ 1 := fun z hz => hgood z (by simp [hz])
    have hlen : j + 1 + (y :: t').length = k := by
      simp only [List.length_cons] at hjk ⊢; omega
    have haccK : acc < 2 ^ k := by
      have hp : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hacc' : acc * 2 + x < 2 ^ (j + 1) := by
      have hp : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
      rw [hp]; omega
    have hz : acc * 2 + x < 2 ^ k :=
      lt_of_lt_of_le hacc' (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [show (x :: y :: t').length = (y :: t').length + 1 from rfl, run_succ3,
      step_sim_bit k acc x haccK hx hz (((x :: y :: t').tail.map ReadBlkOut.bsym) ++ L)
        (pre ++ (some V3Sym.sep :: R)) av dv c]
    have htail : (List.map ReadBlkOut.bsym (x :: y :: t').tail ++ L).tail =
        (t'.map ReadBlkOut.bsym) ++ L := by
      rw [List.tail_append_of_ne_nil (by simp), ← List.map_tail]
      rfl
    have hhead : (List.map ReadBlkOut.bsym (x :: y :: t').tail ++ L).headD none =
        ReadBlkOut.bsym y := by simp
    rw [htail, hhead]
    simpa only [List.tail_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.singleton_append, List.cons_append, List.append_assoc, List.nil_append, walkVal] using
      ih (j + 1) (acc * 2 + x) y (ReadBlkOut.bsym x :: pre) L R av dv c hlen hacc' hy hgood'

/-! ## 4. 段 1：读 `q'` 进第一槽 -/

/-- 从格尾 `sep` 起恰 `k+1` 步：第一槽 = `n % 2^k`，读头落在左侧一格 `l0`，带面复原。 -/
theorem read3_q_run (k n : ℕ) (hk : 1 ≤ k) (l0 : Γ) (L' R : List Γ)
    (av dv : Fin (2 ^ k)) (c : Fin (2 * k + 3)) :
    (M3 k).run (k + 1)
        ⟨emb1 k av dv c (ReadBlkOut.startS k),
          (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
      = ⟨emb1 k av dv c (ReadBlkOut.mkQ k (n % 2 ^ k)), L', l0,
          (blk k n).map some ++ (some V3Sym.sep :: R)⟩ := by
  have hlen : ((bits k n).reverse).length = k := by simp [bits_length]
  have hne : (bits k n).reverse ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hvs : (blk k n).reverse.map some = (bits k n).reverse.map ReadBlkOut.bsym := by
    simp [blk, List.map_reverse, List.map_map, Function.comp_def]
  have hbits : ∀ b ∈ (bits k n).reverse, b ≤ 1 := by
    intro b hb
    have hb' : b ∈ bits k n := List.mem_reverse.mp hb
    simp only [bits, List.mem_map, List.mem_range] at hb'
    obtain ⟨i, _, rfl⟩ := hb'
    have h2 : n / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  have hval : walkVal 0 ((bits k n).reverse) = n % 2 ^ k := by
    rw [walkVal_zero, valList_rev_bits]
  have hdecomp : (bits k n).reverse =
      (bits k n).reverse.headD 0 :: (bits k n).reverse.tail :=
    (ReadBlkOut.cons_headD_tail 0 hne).symm
  have hlen' : 0 + ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).length = k := by
    rw [← hdecomp]; simpa using hlen
  rw [show k + 1 = 1 + k from by omega, TM.run_add]
  rw [show (M3 k).run 1
      ⟨emb1 k av dv c (ReadBlkOut.startS k),
        (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
      = (M3 k).step
        ⟨emb1 k av dv c (ReadBlkOut.startS k),
          (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩ from
    (by rw [show (1:ℕ) = 0 + 1 from rfl, run_succ3, run_zero3])]
  have hmain := run_sim k hk 0 0 ((bits k n).reverse.headD 0) ((bits k n).reverse.tail)
    [] (l0 :: L') R av dv c hlen' (by norm_num : (0:ℕ) < 2 ^ 0)
    (hbits _ (by rw [hdecomp]; exact List.mem_cons_self ..))
    (fun z hz => hbits z (by rw [hdecomp]; exact List.mem_cons_of_mem _ hz))
  rw [show ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).length = k from by omega]
    at hmain
  rw [step_sim_sep k ((blk k n).reverse.map some ++ (l0 :: L')) R av dv c,
    hvs, hdecomp, ReadBlkOut.startS_eq_mkQ]
  have hrevX : ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).reverse = bits k n := by
    rw [← hdecomp, List.reverse_reverse]
  rw [hrevX, ← hdecomp, hval] at hmain
  rw [show List.map ReadBlkOut.bsym (bits k n) = List.map some (blk k n) from by
    simp [blk, List.map_map, Function.comp_def]] at hmain
  simp only [List.nil_append, List.append_nil] at hmain
  exact hmain

/-- **段 1（正题）**：从 `startQ` 起、读头在 `q'` 格尾 `sep`，恰 `k+1` 步后第一槽 = `q'`，
其余两槽仍 0、相位仍在读 `q'`；读头落在左侧一格 `l0`，带面逐格复原。 -/
theorem read3_q (k n : ℕ) (hk : 1 ≤ k) (l0 : Γ) (L' R : List Γ) :
    (M3 k).run (k + 1)
        ⟨Read3Fields.startQ k,
          (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
      = ⟨(mkVal k (n % 2 ^ k), mkVal k 0, mkVal k 0, phReadQ, Read3Fields.mkCnt k 0),
          L', l0, (blk k n).map some ++ (some V3Sym.sep :: R)⟩ := by
  have hstart : emb1 k (mkVal k 0) (mkVal k 0) (Read3Fields.mkCnt k 0)
      (ReadBlkOut.startS k) = Read3Fields.startQ k := by
    simp [emb1, valFin, mkVal, Read3Fields.mkVal, ReadBlkOut.startS, Read3Fields.startQ]
  rw [← hstart]
  rw [read3_q_run k n hk l0 L' R (mkVal k 0) (mkVal k 0) (Read3Fields.mkCnt k 0)]
  have hb : n % 2 ^ k < 2 ^ k + 2 := by
    have := Nat.mod_lt n (Nat.two_pow_pos k); omega
  have hq : (ReadBlkOut.mkQ k (n % 2 ^ k)).val = n % 2 ^ k := ReadBlkOut.mkQ_val hb
  simp [emb1, valFin, Read3Fields.mkVal, hq,
    Nat.mod_eq_of_lt (Nat.mod_lt n (Nat.two_pow_pos k))]

/-! ## 5. 公理检查 -/

#print axioms step_sim_bit
#print axioms step_sim_sep
#print axioms run_sim
#print axioms read3_q_run
#print axioms read3_q

end Read3Run
end PvsNP
