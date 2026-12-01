/- PvsNP/AlgOraclePilot.lean — S2-N49 样板：`p = 3, m = 1, nbits = 2`。
   只验接线（输入位串 → 回答那一位 → 判定机），不验算术。零 sorry。 -/
import PvsNP.AlgOracleCompute
import PvsNP.Complexity
set_option autoImplicit false
set_option linter.unusedVariables false
namespace PvsNP
/-! ## §1 算死那 16 个答案 -/
noncomputable def pilotOracle (f : (Fin 1 → Bool) → Bool) (w : List Bool) : Bool :=
  algOracleBit 3 2 1 f w
/-- 显式真值表：`fb = f false`、`ft = f true`，`b0 b1` 是坐标、`b2 b3` 是位下标的两位。
`x = 0 → fb`、`x = 1 → ft`、`x = 2 → 2·fb + 2·ft (mod 3)`、`x = 3` 出域 → `false`。 -/
def pilotTable (fb ft : Bool) (w : List Bool) : Bool :=
  match w with
  | [b0, b1, b2, b3] =>
    if b0 && b1 then false
    else if !b0 && !b1 then (!b2 && !b3) && fb
    else if b0 && !b1 then (!b2 && !b3) && ft
    else (!b2 && !b3 && (fb && ft)) || (b2 && !b3 && (fb != ft))
  | _ => false
/-- 坐标 `x = b0 + 2·b1`（`x = 3` 出域）与位下标 `j = b2 + 2·b3`。 -/
def pilotPoint (b0 b1 : Bool) : Fin 1 → ZMod 3 :=
  fun _ => (((if b0 then 1 else 0) + (if b1 then 2 else 0) : ℕ) : ZMod 3)
def pilotIdx (b2 b3 : Bool) : ℕ := (if b2 then 1 else 0) + (if b3 then 2 else 0)
/-- 编码这一头是死的：`encQuery` 在 4 × 4 种查询上还原成那 4 位。 -/
theorem encQuery_four (b0 b1 b2 b3 : Bool) (h : ¬(b0 = true ∧ b1 = true)) :
    encQuery 3 2 1 (pilotPoint b0 b1) (pilotIdx b2 b3) = [b0, b1, b2, b3] := by
  rcases b0 <;> rcases b1 <;> rcases b2 <;> rcases b3 <;> first | decide | exact absurd ⟨rfl, rfl⟩ h
/-- `m = 1` 时立方体只有两点，`cubeSum` 化成两项。 -/
theorem cubeSum_one (f : (Fin 1 → Bool) → Bool) (x : Fin 1 → ZMod 3) :
    cubeSum (p := 3) (m := 1) f x
      = (if f (fun _ => false) then 1 else 0) * (1 - x 0)
        + (if f (fun _ => true) then 1 else 0) * (x 0) := by
  simp only [cubeSum]
  rw [show (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} by decide,
    Finset.sum_pair (by decide)]
  simp
/-- **§1 主定理**：`pilotOracle` 在 4 位输入上就是 `pilotTable`。 -/
theorem pilotOracle_four (f : (Fin 1 → Bool) → Bool) (b0 b1 b2 b3 : Bool) :
    pilotOracle f [b0, b1, b2, b3] =
      pilotTable (f (fun _ => false)) (f (fun _ => true)) [b0, b1, b2, b3] := by
  by_cases h : b0 = true ∧ b1 = true
  · obtain ⟨rfl, rfl⟩ := h
    unfold pilotOracle algOracleBit
    rw [show decQuery 3 2 1 [true, true, b2, b3] = none by rcases b2 <;> rcases b3 <;> decide]
    simp [pilotTable]
  · have hn : (if b0 then 1 else 0) + (if b1 then 2 else 0) < 3 := by rcases b0 <;> rcases b1 <;> simp_all
    have hx : ∀ i : Fin 1, (pilotPoint b0 b1 i).val < 2 ^ 2 := by
      intro i; simp only [pilotPoint]; rw [ZMod.val_cast_of_lt hn]; omega
    have hj : pilotIdx b2 b3 < 2 ^ 2 := by
      simp only [pilotIdx]; rcases b2 <;> rcases b3 <;> decide
    conv_lhs => rw [← encQuery_four b0 b1 b2 b3 h]
    simp only [pilotOracle]
    rw [algOracleBit_eq_cubeSum (p := 3) (nbits := 2) (m := 1) (by decide) f _ _ hx hj, cubeSum_one]
    simp only [pilotPoint, pilotIdx]
    rcases b0 <;> rcases b1 <;> rcases b2 <;> rcases b3 <;>
      first
        | (rcases h1 : f (fun _ => false) <;> rcases h2 : f (fun _ => true) <;>
           simp [pilotTable, h1, h2] <;> decide)
        | (exfalso; exact h ⟨rfl, rfl⟩)
/-- 按输入的 4 位分量分情况：`w` 长度为 4 时表就是真值表。 -/
theorem pilotOracle_eq_table (f : (Fin 1 → Bool) → Bool) (w : List Bool) (hw : w.length = 4) :
    pilotOracle f w = pilotTable (f (fun _ => false)) (f (fun _ => true)) w := by
  match w, hw with
  | [b0, b1, b2, b3], _ => exact pilotOracle_four f b0 b1 b2 b3
/-- 长度不对时两端都塌成 `false`：`decQuery` 的长度闸 / `pilotTable` 的默认分支。 -/
theorem pilotTable_short (fb ft : Bool) (w : List Bool) (h : w.length ≠ 4) :
    pilotTable fb ft w = false := by
  match w with
  | [] | [_] | [_, _] | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ => rfl
theorem pilotOracle_short (f : (Fin 1 → Bool) → Bool) (w : List Bool) (hw : w.length ≠ 4) :
    pilotOracle f w = false := by
  have h : ¬ (w.length = (1 + 1) * 2) := by
    rw [show (1 + 1) * 2 = 4 by norm_num]; exact hw
  simp only [pilotOracle, algOracleBit, decQuery]
  rw [dif_neg h]
/-! ## §2 判定语言的机器（重点） -/
/-- 带字母表 `0 = blank`、`1 ↦ false`、`2 ↦ true` 与状态（已读前缀，阶段 0 读 / 1 accept / 2 reject）。 -/
abbrev pilotΓ : Type := Fin 3
def pilotBlank : pilotΓ := 0
noncomputable def pilotInp (b : Bool) : pilotΓ := if b then 2 else 1
def symBit (s : pilotΓ) : Bool := s = 2
abbrev pilotQ : Type := List pilotΓ × Fin 3
theorem symBit_inp (b : Bool) : symBit (pilotInp b) = b := by rcases b <;> rfl
theorem inp_ne_blank (b : Bool) : pilotInp b ≠ pilotBlank := by rcases b <;> decide
def stayAt (p : pilotQ) (a : pilotΓ) : pilotQ × pilotΓ × Dir := (p, a, Dir.stay)
def goR (p : pilotQ) (a : pilotΓ) : pilotQ × pilotΓ × Dir := (p, a, Dir.right)
/-- **样板判据**：读 4 位；恰好 4 位且真值表为 `true` → accept，其余一律 reject。 -/
noncomputable def pilotTM (f : (Fin 1 → Bool) → Bool) : TM pilotQ pilotΓ where
  start := ([], 0)
  accept := ([], 1)
  reject := ([], 2)
  blank := pilotBlank
  inp := pilotInp
  δ := fun q a =>
    if q.2 = 0 then
      if q.1.length < 4 then
        if a = pilotBlank then stayAt ([], 2) a else goR (q.1 ++ [a], 0) a
      else if a = pilotBlank then
        (if pilotTable (f (fun _ => false)) (f (fun _ => true)) (q.1.map symBit) then
          stayAt ([], 1) a else stayAt ([], 2) a)
      else stayAt ([], 2) a
    else stayAt q a
theorem not_halted (f : (Fin 1 → Bool) → Bool) (p L R : List pilotΓ) (a : pilotΓ) :
    ¬ (pilotTM f).halted ⟨(p, 0), L, a, R⟩ := by
  rintro (h | h) <;> exact absurd (congrArg (fun q : pilotQ => q.2) h) (by simp [pilotTM])
theorem step_read (f : (Fin 1 → Bool) → Bool) (p L R : List pilotΓ) (a : pilotΓ)
    (h4 : p.length < 4) (ha : a ≠ pilotBlank) :
    (pilotTM f).step ⟨(p, 0), L, a, R⟩ = (pilotTM f).move (p ++ [a], 0) L a R Dir.right := by
  rw [TM.step, if_neg (not_halted f p L R a)]
  simp [pilotTM, goR, stayAt, h4, ha]
theorem step_short (f : (Fin 1 → Bool) → Bool) (p L R : List pilotΓ) (h4 : p.length < 4) :
    (pilotTM f).step ⟨(p, 0), L, pilotBlank, R⟩ = (pilotTM f).move ([], 2) L pilotBlank R Dir.stay := by
  rw [TM.step, if_neg (not_halted f p L R pilotBlank)]
  simp [pilotTM, goR, stayAt, h4]

theorem step_end (f : (Fin 1 → Bool) → Bool) (p L R : List pilotΓ) (h4 : p.length = 4) :
    (pilotTM f).step ⟨(p, 0), L, pilotBlank, R⟩ =
      (if pilotTable (f (fun _ => false)) (f (fun _ => true)) (p.map symBit) then
        (pilotTM f).move ([], 1) L pilotBlank R Dir.stay
       else (pilotTM f).move ([], 2) L pilotBlank R Dir.stay) := by
  rw [TM.step, if_neg (not_halted f p L R pilotBlank)]
  simp only [pilotTM, goR, stayAt, h4, if_true, if_false, dif_pos, lt_irrefl, reduceCtorEq, Prod.mk.eta]
  split <;> rfl
theorem step_past (f : (Fin 1 → Bool) → Bool) (p L R : List pilotΓ) (a : pilotΓ)
    (h4 : 4 ≤ p.length) (ha : a ≠ pilotBlank) :
    (pilotTM f).step ⟨(p, 0), L, a, R⟩ = (pilotTM f).move ([], 2) L a R Dir.stay := by
  rw [TM.step, if_neg (not_halted f p L R a)]
  have h4' : ¬ p.length < 4 := by omega
  simp [pilotTM, stayAt, h4', ha]@[simp] theorem move_stay {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) : M.move s l a r Dir.stay = ⟨s, l, a, r⟩ := rfl
@[simp] theorem move_right_cons {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (s : Q) (l : List Γ) (a b : Γ) (r : List Γ) : M.move s l a (b :: r) Dir.right = ⟨s, a :: l, b, r⟩ := rfl
@[simp] theorem move_right_nil {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) : M.move s l a [] Dir.right = ⟨s, a :: l, M.blank, []⟩ := rfl
/-- 扫描不变式：走 `k ≤ 4` 步后，左带是已读前缀、状态记着同一前缀。 -/
theorem run_scan (f : (Fin 1 → Bool) → Bool) (l : List pilotΓ)
    (hnb : ∀ a ∈ l, a ≠ pilotBlank) :
    ∀ (k : ℕ), k ≤ l.length → k ≤ 4 →
      (pilotTM f).run k ⟨([], 0), [], l.headD pilotBlank, l.tail⟩
        = ⟨(l.take k, 0), (l.take k).reverse, (l.drop k).headD pilotBlank, (l.drop k).tail⟩
  | 0, _, _ => rfl
  | k + 1, hk, hk4 => by
    have hk' : k ≤ l.length := by omega
    have hkl : k < l.length := by omega
    have hnbk : l[k] ≠ pilotBlank := hnb _ (List.get_mem l ⟨k, hkl⟩)
    have hk4' : (l.take k).length < 4 := by
      simp only [List.length_take, Nat.min_eq_left hk']; omega
    rw [TM.run_add (pilotTM f) k 1, run_scan f l hnb k hk' (by omega),
      List.drop_eq_getElem_cons (l := l) hkl]
    simp only [List.headD_cons, List.tail_cons]
    show (pilotTM f).step ⟨(l.take k, 0), (l.take k).reverse, l[k], List.drop (k + 1) l⟩ = _
    rw [step_read f _ _ _ _ hk4' hnbk]
    cases hd : List.drop (k + 1) l with
    | nil =>
      simp only [hd, List.headD_nil, List.tail_nil]
      rw [List.take_add_one, List.getElem?_eq_getElem hkl, Option.toList_some, List.reverse_append]
      rfl
    | cons b r =>
      simp only [hd, List.headD_cons, List.tail_cons]
      rw [List.take_add_one, List.getElem?_eq_getElem hkl, Option.toList_some, List.reverse_append]
      rfl
/-- **§2 主定理**：`pilotTM f` 判定 `{w | pilotOracle f w = true}`，时间上界 5。 -/
theorem pilotTM_decides (f : (Fin 1 → Bool) → Bool) :
    DecidesInTime (pilotTM f) {w | pilotOracle f w = true} (fun _ => 5) := by
  intro x
  set l := x.map pilotInp with hl
  set n := min x.length 4 with hn
  have hmap : l.map symBit = x := by rw [hl, List.map_map]; simp [Function.comp_def, symBit_inp]
  have hnb : ∀ a ∈ l, a ≠ pilotBlank := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (hl ▸ ha)
    exact inp_ne_blank b
  have hxl : l.length = x.length := by simp [hl]
  have hnl : n ≤ l.length := by omega
  have hn4 : n ≤ 4 := by rw [hn]; exact Nat.min_le_right _ _
  have hneq : x.length ≤ 4 → n = x.length := by intro h; rw [hn]; exact Nat.min_eq_left h
  have hscan : (pilotTM f).run n ((pilotTM f).init x)
      = ⟨(l.take n, 0), (l.take n).reverse, (l.drop n).headD pilotBlank, (l.drop n).tail⟩ := by
    have hi : (pilotTM f).init x = ⟨([], 0), [], l.headD pilotBlank, l.tail⟩ := by cases x <;> rfl
    rw [hi]; exact run_scan f l hnb n hnl hn4
  have hstep : ((pilotTM f).run (n + 1) ((pilotTM f).init x)).state
      = (if pilotTable (f (fun _ => false)) (f (fun _ => true)) x then ([], 1) else ([], 2)) := by
    have run_one : ∀ c : Cfg pilotQ pilotΓ, (pilotTM f).run 1 c = (pilotTM f).step c := fun c => rfl
    rw [TM.run_add (pilotTM f) n 1, hscan]
    cases hd : l.drop n with
    | nil =>
      have hnl' : n = l.length := by
        have h0 : l.length ≤ n := List.drop_eq_nil_iff.mp hd
        omega
      have htake : l.take n = l := by rw [hnl', List.take_length]
      rw [List.headD_nil, List.tail_nil, run_one]
      by_cases hn4' : n = 4
      · rw [step_end f _ _ _ (by rw [htake, ← hnl', hn4']), htake, hmap]
        split <;> rfl
      · have hx4' : x.length ≠ 4 := by rw [← hxl, ← hnl']; exact hn4'
        have hp : (l.take n).length = n := by rw [List.length_take, hnl', Nat.min_self]
        rw [pilotTable_short _ _ x hx4', step_short f _ _ _ (by rw [hp]; omega)]
        simp
    | cons b r =>
      have hmem : b ∈ l := List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self ..)
      have hne : l.drop n ≠ [] := by rw [hd]; simp
      have hgt : n < l.length := by simpa [List.drop_eq_nil_iff] using hne
      have hgt4 : 4 < x.length := by
        by_contra hcon
        have h2 : n = x.length := hneq (by omega)
        omega
      have hn4' : n = 4 := by rw [hn]; exact Nat.min_eq_right (by omega)
      have hlen4 : (l.take n).length = 4 := by
        rw [List.length_take, hn4']; exact Nat.min_eq_left (by omega)
      rw [List.headD_cons, List.tail_cons, run_one,
        pilotTable_short _ _ x (by omega), step_past f _ _ _ b (by rw [hlen4]) (hnb b hmem)]
      simp
  have hstop : (pilotTM f).haltsWithin x (n + 1) := by
    rw [TM.haltsWithin]; simp only [TM.halted, hstep]; split <;> simp [pilotTM]
  have hstable := TM.run_stable (pilotTM f) hstop (by omega : n + 1 ≤ 5)
  refine ⟨?_, ?_⟩
  · rw [TM.haltsWithin, hstable]; exact hstop
  · rw [TM.acceptsAt, hstable, hstep, Set.mem_setOf_eq]
    have e : (pilotTM f).accept = (([], 1) : pilotQ) := rfl
    by_cases hc : pilotTable (f (fun _ => false)) (f (fun _ => true)) x
    · rw [if_pos hc, e]
      constructor
      · intro _
        by_cases hx4 : x.length = 4
        · rw [pilotOracle_eq_table f x hx4]; exact hc
        · rw [pilotTable_short (f (fun _ => false)) (f (fun _ => true)) x hx4] at hc; simp at hc
      · intro _; rfl
    · rw [if_neg hc, e]
      constructor
      · intro h; exact absurd h (by simp)
      · intro ho
        by_cases hx4 : x.length = 4
        · rw [pilotOracle_eq_table f x hx4] at ho; exact absurd ho (by simp [hc])
        · rw [pilotOracle_short f x hx4] at ho; exact absurd ho (by simp)
/-! ## §3 交接给全量的清单
**① 真定理 vs 写死**
- 真定理（原样带入全量）：`algOracleBit_eq_cubeSum`（「oracle 那一位 = `cubeSum` 的第 j 位」的唯一通道）、
  `cubeSum_eq_eval`、`decQuery_encQuery`（本次未直接用，全量必用）、`run_scan` 的模式（与 p/m/nbits 无关）。
- 写死的（全量必须换掉）：`pilotTable`（16 答案查表）、`pilotTable_short`、`pilotOracle_four` 里
  3 × 4 组 `decide` 出的 ZMod 3 数值、`decQuery ... = none`（出域，`decide`）、
  `pilotPoint/pilotIdx`（`nbits = 2` 的拼接）、状态常数 `4` 与时间界 `5`。
**② 全量要替掉的位置（逐行）**
1. `pilotTable` → `decQuery` 解出 `(x, j)` 后算 `(cubeSum f x).val.testBit j`；
2. `pilotTable_short` / `pilotOracle_short` → `decQuery` 的长度闸与在域闸（真证明）；
3. `pilotOracle_four` 的 16 组 `decide` → `decQuery_encQuery` + `cubeSum_one` 的 `Fin m → Bool` 推广；
4. `hstep` 的 `min x.length 4` → `min x.length ((m+1)*nbits)`；状态里的 `4` 同理；
5. 时间界 `5` → `(m+1)*nbits + 1`（再叠查询记账）。
**③ 全量要新建**
- 域算术：先**加法**（模加 + 进位），再**乘法**（移位加），最后**模 p 归约**；顺序反了位数会炸。
- 位算术：`ofBits` 推广到 `nbits` 位、`testBit` 读数扫（这次只证了 2 位）。
- `cubeSum` 的机器版：`2^m` 项枚举 + 每项 `m` 次乘法（`cubeSum_cost` 已登记 `m·2^m`）。
- `encQuery` 的扫描：一次查询读 `m·nbits + nbits` 位（`encQuery_bit_cost` 已登记）。
**④ 全量行数修正**
样板实测：§1（4 位数查表）60 行；§2（扫描 + 停机 + `DecidesInTime`）130 行，其中扫描只占
`run_scan` + 4 个 `step_*` ≈ 60 行。全量把查表换成域算术、`nbits = 2` 换 `nbits`、`m = 1` 换 `m`：
域算术每步 300–500 行 × 6–8 步 → **原估 2,600 行偏低**，按样板外推应为 **3,200–3,800 行**
（§1 类引理 ~900、机器与不变式 ~1,200、域算术 ~1,200–1,600）。
-/
end PvsNP
