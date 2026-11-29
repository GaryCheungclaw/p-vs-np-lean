import PvsNP.UniversalFinS1

/-!
# L22 · 第 2 段：定宽重编码 + 取指机

第 1 段（`PvsNP/UniversalFinS1.lean`）已有：变长一元编码 `Code` / `encCode` / `decode`、
取指函数 `fetchDelta`（对任意 `TM (Fin k) (Fin m)` 正确）、状态号读写、4 台走位原语、账本。

本段交：

## §1 定宽重编码

每个一元段补成**定宽 `w` 位**：`padU w n = 1^(n+1) 0^(w-(n+1))`（`n+1 < w` 时首格 `1`、
共 `w` 格、自定界）。定宽解码 `readUw` 读完一元段后**按位置跳过** `w-(n+1)` 格补零，
于是变长解码协议**逐条照搬**：`readUw_padU` / `readEntW_padEnt` / `readEntsW_flatten` /
`readRowsW_flatten` / `readNW_flatten` / `decodeW_fixedEnc`。
**语义等价** `fixed_iff_orig`：两份编码解出**同一个** `Code`。

## §2 取指机 `fetchTM`（状态数 `2m+27`，项相位）

定宽码在带上：「项」= 3 个定宽段（`3w` 格），项与项之间**一格空白 `none`** 隔开。
`fetchTM m` 从某项首格出发，按 `a` 数着跳（计数器装在控制里，`m` 个状态），停在目标项首格
（`fetchTM_run`），且停下的位置**正好是 `entryOf M q a` 的定宽编码**（`fetchTM_entry`）。
步数 `= a·(3w+1) + 1`；空间 `= 走过的格数 + 1`。

## §3 `refixTM`：把变长码区改写成定宽码区（常数显式）

旧码在带上、新码是常数（`M` 固定 ⇒ 码是常数）⇒ 擦掉旧区 + 写下常数区。
步数 `= |旧码| + |定宽码| + 1`；空间 `= |定宽码| + |旧码| + 2`。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace PvsNP
namespace UnivFinS2
open UnivFinS1

/-! ## §1 定宽一元段 -/

/-- 定宽一元段：`1^(n+1) 0^(w-(n+1))`。 -/
def padU (w n : ℕ) : List Bool :=
  List.replicate (n + 1) true ++ List.replicate (w - (n + 1)) false

/-- 补零后的段 = 原一元段 ++ 补零（`w` 至少比 `n+1` 大 1）。 -/
theorem padU_eq (w n : ℕ) (h : n + 1 < w) :
    padU w n = encU n ++ List.replicate (w - n - 2) false := by
  have hk : w - (n + 1) = (w - n - 2) + 1 := by omega
  have key : List.replicate (w - (n + 1)) false
      = false :: List.replicate (w - n - 2) false := by rw [hk, List.replicate_succ]
  unfold padU encU
  rw [key, List.append_assoc, List.singleton_append]

theorem padU_length (w n : ℕ) (h : n + 1 ≤ w) : (padU w n).length = w := by
  unfold padU
  rw [List.length_append, List.length_replicate, List.length_replicate]
  omega

/-- 首格是 `1`（`padU` 恒非空）。 -/
theorem padU_cons (w n : ℕ) :
    padU w n = true :: (List.replicate n true ++ List.replicate (w - (n + 1)) false) := by
  unfold padU
  rw [List.replicate_succ, List.cons_append]

/-- 从 `k` 个 `a` 接 `rest` 里跳掉前 `k` 格。 -/
theorem drop_replicate_append : ∀ (k : ℕ) (a : Bool) (rest : List Bool),
    (List.replicate k a ++ rest).drop k = rest
  | 0, _, _ => rfl
  | k + 1, a, rest => by
      rw [List.replicate_succ, List.cons_append]
      exact drop_replicate_append k a rest

/-- 读一个定宽段：读一元段，再**按位置**跳过 `w-n-2` 格补零。 -/
def readUw (w : ℕ) (l : List Bool) : Option (ℕ × List Bool) :=
  match readU l with
  | none => none
  | some (n, r) => some (n, r.drop (w - n - 2))

/-- **定宽段往返**：`readUw w (padU w n ++ rest) = some (n, rest)`。 -/
theorem readUw_padU (w n : ℕ) (h : n + 1 < w) (rest : List Bool) :
    readUw w (padU w n ++ rest) = some (n, rest) := by
  unfold readUw
  rw [padU_eq w n h, List.append_assoc, readU_encU]
  simp only [drop_replicate_append]

/-- 定宽段的长度只由 `w` 决定。 -/
theorem readUw_length {w n : ℕ} (h : n + 1 < w) : (padU w n).length = w :=
  padU_length w n (by omega)

/-! ### §1.1 定宽表项 / 行 / 整份代码 -/

def padEnt (w : ℕ) (e : Ent) : List Bool := padU w e.dst ++ padU w e.sym ++ padU w e.dir

/-- 表项各段都装得进 `w` 位。 -/
def EntFits (w : ℕ) (e : Ent) : Prop :=
  e.dst + 1 < w ∧ e.sym + 1 < w ∧ e.dir + 1 < w

theorem padEnt_length (w : ℕ) (e : Ent) (h : EntFits w e) : (padEnt w e).length = 3 * w := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold padEnt
  rw [List.length_append, List.length_append, padU_length w e.dst (by omega),
    padU_length w e.sym (by omega), padU_length w e.dir (by omega)]
  omega

/-- 定宽表项必以 `1` 开头（所以带上一眼能认出「项首」）。 -/
theorem padEnt_cons (w : ℕ) (e : Ent) :
    padEnt w e = true :: (List.replicate e.dst true ++ List.replicate (w - (e.dst + 1)) false
      ++ padU w e.sym ++ padU w e.dir) := by
  unfold padEnt
  simp only [padU_cons, List.cons_append, List.append_assoc]

def readEntW (w : ℕ) (l : List Bool) : Option (Ent × List Bool) :=
  match readUw w l with
  | none => none
  | some (q, r1) =>
    match readUw w r1 with
    | none => none
    | some (s, r2) =>
      match readUw w r2 with
      | none => none
      | some (d, r3) => some (⟨q, s, d⟩, r3)

theorem readEntW_padEnt (w : ℕ) (e : Ent) (h : EntFits w e) (rest : List Bool) :
    readEntW w (padEnt w e ++ rest) = some (e, rest) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [readEntW, padEnt, List.append_assoc, readUw_padU w e.dst h1,
    readUw_padU w e.sym h2, readUw_padU w e.dir h3]

/-- 带燃料读 `n` 个定宽表项。 -/
def readEntsW (w : ℕ) : ℕ → List Bool → List Ent × List Bool
  | 0, l => ([], l)
  | n + 1, l =>
    match readEntW w l with
    | none => ([], l)
    | some (e, r) =>
      let p := readEntsW w n r
      (e :: p.1, p.2)

/-- **定宽表项串解析**：燃料正好是项数。 -/
theorem readEntsW_flatten : ∀ (w : ℕ) (r : List Ent) (rest : List Bool),
    (∀ e ∈ r, EntFits w e) →
    readEntsW w r.length ((r.map (padEnt w)).flatten ++ rest) = (r, rest)
  | _, [], _, _ => by simp [readEntsW]
  | w, e :: r, rest, h => by
      rw [List.map_cons, List.flatten_cons, List.length_cons, List.append_assoc]
      show readEntsW w (r.length + 1) (padEnt w e ++ ((r.map (padEnt w)).flatten ++ rest))
        = (e :: r, rest)
      simp only [readEntsW, readEntW_padEnt w e (h e (by simp)) _]
      rw [readEntsW_flatten w r rest (fun x hx => h x (by simp [hx]))]

/-- 定宽行：段数前缀 + 定宽表项串。 -/
def padRow (w : ℕ) (r : List Ent) : List Bool := padU w r.length ++ (r.map (padEnt w)).flatten

theorem readRowW_padRow (w : ℕ) (r : List Ent) (hlen : r.length + 1 < w)
    (h : ∀ e ∈ r, EntFits w e) (rest : List Bool) :
    readEntsW w r.length ((r.map (padEnt w)).flatten ++ rest) = (r, rest) :=
  readEntsW_flatten w r rest h

/-- 读一行定宽码（段数前缀 + 项串）。 -/
def readRowW (w : ℕ) (l : List Bool) : List Ent × List Bool :=
  match readUw w l with
  | none => ([], l)
  | some (n, r') => readEntsW w n r'

theorem readRowW_padRow' (w : ℕ) (r : List Ent) (hlen : r.length + 1 < w)
    (h : ∀ e ∈ r, EntFits w e) (rest : List Bool) :
    readRowW w (padRow w r ++ rest) = (r, rest) := by
  unfold readRowW padRow
  rw [List.append_assoc, readUw_padU w r.length hlen]
  exact readEntsW_flatten w r rest h

/-- 带燃料读 `k` 行。 -/
def readRowsW (w : ℕ) : ℕ → List Bool → List (List Ent) × List Bool
  | 0, l => ([], l)
  | k + 1, l =>
      let p := readRowW w l
      let q := readRowsW w k p.2
      (p.1 :: q.1, q.2)

theorem readRowsW_flatten : ∀ (w : ℕ) (rows : List (List Ent)) (rest : List Bool),
    (∀ r ∈ rows, r.length + 1 < w) → (∀ r ∈ rows, ∀ e ∈ r, EntFits w e) →
    readRowsW w rows.length ((rows.map (padRow w)).flatten ++ rest) = (rows, rest)
  | _, [], _, _, _ => by simp [readRowsW]
  | w, row :: rows, rest, hlen, hf => by
      rw [List.map_cons, List.flatten_cons, List.length_cons, List.append_assoc]
      show readRowsW w (rows.length + 1) (padRow w row ++ ((rows.map (padRow w)).flatten ++ rest))
        = (row :: rows, rest)
      have hstep : readRowW w (padRow w row ++ ((rows.map (padRow w)).flatten ++ rest))
          = (row, ((rows.map (padRow w)).flatten ++ rest)) :=
        readRowW_padRow' w row (hlen row (by simp)) (hf row (by simp)) _
      simp only [readRowsW, hstep]
      rw [readRowsW_flatten w rows rest (fun r hr => hlen r (by simp [hr]))
        (fun r hr => hf r (by simp [hr]))]

/-- 定宽头部：8 个定宽数。 -/
def padN (w : ℕ) (ns : List ℕ) : List Bool := (ns.map (padU w)).flatten

/-- 带燃料读 `n` 个定宽数。 -/
def readNW (w : ℕ) : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, l => some ([], l)
  | n + 1, l =>
    match readUw w l with
    | none => none
    | some (v, r) => (readNW w n r).map (fun p => (v :: p.1, p.2))

theorem readNW_flatten : ∀ (w : ℕ) (ns : List ℕ) (hn : ∀ n ∈ ns, n + 1 < w) (rest : List Bool),
    readNW w ns.length ((ns.map (padU w)).flatten ++ rest) = some (ns, rest)
  | w, [], _, rest => by simp [readNW]
  | w, v :: ns, hn, rest => by
      rw [List.map_cons, List.flatten_cons, List.length_cons, List.append_assoc]
      show readNW w (ns.length + 1) (padU w v ++ ((ns.map (padU w)).flatten ++ rest))
        = some (v :: ns, rest)
      simp only [readNW, readUw_padU w v (hn v (by simp)) _,
        readNW_flatten w ns (fun x hx => hn x (by simp [hx])) rest]
      rfl

/-- **定宽整份代码**：8 个定宽头部数 + `k` 行（每行定宽段数前缀 + 定宽表项串）。 -/
def fixedEnc (c : Code) (w : ℕ) : List Bool :=
  padN w c.header ++ (c.rows.map (padRow w)).flatten

/-- 定宽解码（协议与 `decode` 逐条一致，只是段换成定宽段）。 -/
def decodeW (w : ℕ) (l : List Bool) : Option Code :=
  match readNW w 8 l with
  | none => none
  | some (ns, rest) =>
    match ns with
    | [k, m, st, ac, rj, bl, i0, i1] =>
      some ⟨k, m, st, ac, rj, bl, i0, i1, (readRowsW w k rest).1⟩
    | _ => none

/-- 一份代码「装得进定宽 `w`」。 -/
def PadFits (w : ℕ) (c : Code) : Prop :=
  (∀ n ∈ c.header, n + 1 < w) ∧ (∀ r ∈ c.rows, r.length + 1 < w) ∧
  (∀ r ∈ c.rows, ∀ e ∈ r, EntFits w e)

/-- **定宽码解码还原**（`rows` 与 `k` 相符时）。 -/
theorem decodeW_fixedEnc (c : Code) (w : ℕ) (hrows : c.rows.length = c.k) (hfit : PadFits w c) :
    decodeW w (fixedEnc c w) = some c := by
  obtain ⟨k, m, st, ac, rj, bl, i0, i1, rows⟩ := c
  obtain ⟨h1, h2, h3⟩ := hfit
  have h8 : (8 : ℕ) = ([k, m, st, ac, rj, bl, i0, i1] : List ℕ).length := rfl
  unfold decodeW fixedEnc Code.header padN
  rw [h8, readNW_flatten w [k, m, st, ac, rj, bl, i0, i1] ?_]
  · rw [show k = rows.length from hrows.symm]
    dsimp only
    rw [← List.append_nil ((rows.map (padRow w)).flatten),
      readRowsW_flatten w rows [] (fun r hr => h2 r hr) (fun r hr => h3 r hr)]
  · intro n hn
    exact h1 n (by simpa [Code.header] using hn)

/-- **语义等价**：变长编码与定宽编码解出**同一个** `Code`。 -/
theorem fixed_iff_orig (c : Code) (w : ℕ) (hrows : c.rows.length = c.k) (hfit : PadFits w c) :
    (decode (encCode c) = some c) ↔ (decodeW w (fixedEnc c w) = some c) :=
  ⟨fun _ => decodeW_fixedEnc c w hrows hfit, fun _ => decode_encCode c hrows⟩

/-! ### §1.2 定宽整份代码的长度（精确式 + 多项式） -/

theorem padN_length (w : ℕ) (ns : List ℕ) (h : ∀ n ∈ ns, n + 1 < w) :
    ((ns.map (padU w)).flatten).length = ns.length * w := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, padU_length w n (by have := h n (by simp); omega),
        ih (fun x hx => h x (by simp [hx])), List.length_cons]
      ring

theorem padEnts_length (w : ℕ) (r : List Ent) (h : ∀ e ∈ r, EntFits w e) :
    ((r.map (padEnt w)).flatten).length = r.length * (3 * w) := by
  induction r with
  | nil => simp
  | cons e es ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, padEnt_length w e (h e (by simp)),
        ih (fun x hx => h x (by simp [hx])), List.length_cons]
      ring

theorem padRow_length (w : ℕ) (r : List Ent) (hlen : r.length + 1 < w)
    (h : ∀ e ∈ r, EntFits w e) : (padRow w r).length = w + r.length * (3 * w) := by
  unfold padRow
  rw [List.length_append, padU_length w r.length (by omega), padEnts_length w r h]

/-- 一串定宽行的总长。 -/
theorem padRows_length (w : ℕ) (rows : List (List Ent)) (m : ℕ)
    (hlen : ∀ r ∈ rows, r.length = m) (h1 : ∀ r ∈ rows, r.length + 1 < w)
    (h2 : ∀ r ∈ rows, ∀ e ∈ r, EntFits w e) :
    ((rows.map (padRow w)).flatten).length = rows.length * (w + m * (3 * w)) := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append,
        padRow_length w r (by have := h1 r (by simp); omega) (fun e he => h2 r (by simp) e he),
        ih (fun x hx => hlen x (by simp [hx])) (fun x hx => h1 x (by simp [hx]))
           (fun x hx => h2 x (by simp [hx])),
        List.length_cons, hlen r (by simp)]
      ring

/-- **定宽码长度**：`8w + k·(w + m·3w)`（`k` 行、每行 `m` 项时）。 -/
theorem fixedEnc_length (c : Code) (w : ℕ) (hfit : PadFits w c)
    (hlen : ∀ r ∈ c.rows, r.length = c.m) :
    (fixedEnc c w).length = 8 * w + c.rows.length * (w + c.m * (3 * w)) := by
  obtain ⟨h1, h2, h3⟩ := hfit
  unfold fixedEnc padN
  rw [List.length_append, padN_length w c.header h1, header_length,
    padRows_length w c.rows c.m hlen h2 h3]

/-! ## §2 取指机 `fetchTM`：项相位（按 `a` 数着跳）

带上看码：**项 = 3 个定宽段（`3w` 格）**，项与项之间**一格空白 `none`**。
机器状态：`3+i` = 「还剩 `i` 项要跳、头正好在某项首格」，`1` = 接受，`2` = 拒绝。
-/

/-- 一个定宽表项在带上的 `3w` 格。 -/
def itemCells (w : ℕ) (e : Ent) : List (Option Bool) := (padEnt w e).map some

theorem itemCells_length (w : ℕ) (e : Ent) (h : EntFits w e) : (itemCells w e).length = 3 * w := by
  unfold itemCells
  rw [List.length_map, padEnt_length w e h]

/-- 项串：每项后跟一格空白。 -/
def itemsCells (w : ℕ) (items : List Ent) : List (Option Bool) :=
  (items.map (fun e => itemCells w e ++ [none])).flatten

theorem itemsCells_cons (w : ℕ) (e : Ent) (es : List Ent) :
    itemsCells w (e :: es) = itemCells w e ++ none :: itemsCells w es := by
  simp [itemsCells, List.append_assoc]

/-- **项相位取指机**（状态数 `2m+27`；实际只用到 `m+4` 个）。 -/
def fetchTM (m : ℕ) : TM (Fin (2 * m + 27)) (Option Bool) where
  start := ⟨3, by omega⟩
  accept := ⟨1, by omega⟩
  reject := ⟨2, by omega⟩
  blank := none
  inp := some
  δ := fun q a =>
    let i : ℕ := (q : ℕ)
    if h : 3 ≤ i ∧ i ≤ 3 + m then
      if i = 3 then (⟨1, by omega⟩, a, Dir.stay)
      else
        match a with
        | none => (⟨3 + (i - 3 - 1), by omega⟩, a, Dir.right)
        | some _ => (⟨i, by omega⟩, a, Dir.right)
    else (⟨2, by omega⟩, a, Dir.stay)

/-- 状态数账：活状态 `m+4` 个，装进 `2m+27` 个状态里。 -/
theorem fetchTM_usedStates (m : ℕ) : m + 4 ≤ 2 * m + 27 := by omega

/-! ### §2.1 单步的三个形态 -/

/-- `δ` 在「走路」状态：读到 `some` 就右移、状态不变。 -/
theorem fetchTM_delta_some {m i : ℕ} (hi4 : 4 ≤ i) (him : i ≤ 3 + m) (b : Bool) :
    (fetchTM m).δ ⟨i, by omega⟩ (some b) = (⟨i, by omega⟩, some b, Dir.right) := by
  have h3m : 3 ≤ i ∧ i ≤ 3 + m := ⟨by omega, him⟩
  simp only [fetchTM]
  rw [dite_eq_left h3m]
  rw [if_neg (show i ≠ 3 by omega)]

/-- 走一格（读到 `some`，状态不变，右移）。 -/
theorem step_some {m i : ℕ} (hi4 : 4 ≤ i) (him : i ≤ 3 + m) (b : Bool)
    (l : List (Option Bool)) (c' : Option Bool) (r' : List (Option Bool)) :
    (fetchTM m).step ⟨⟨i, by omega⟩, l, some b, c' :: r'⟩
      = ⟨⟨i, by omega⟩, some b :: l, c', r'⟩ := by
  have hh : ¬ (fetchTM m).halted ⟨⟨i, by omega⟩, l, some b, c' :: r'⟩ := by
    simp only [TM.halted, fetchTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [if_neg hh, fetchTM_delta_some hi4 him b]
  simp only [TM.move]

/-- `δ` 在「跨空白」状态：读 `none` 降一格、右移。 -/
theorem fetchTM_delta_none {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (fetchTM m).δ ⟨3 + k, by omega⟩ (none : Option Bool)
      = (⟨3 + (k - 1), by omega⟩, none, Dir.right) := by
  have h3m : 3 ≤ 3 + k ∧ 3 + k ≤ 3 + m := ⟨by omega, by omega⟩
  simp only [fetchTM]
  rw [dite_eq_left h3m]
  rw [if_neg (show 3 + k ≠ 3 by omega)]
  refine Prod.ext (Fin.ext ?_) rfl
  simp

/-- 跨过项间空白（`k ≥ 1`：状态 `3+k` 降成 `3+(k-1)`，右移）。 -/
theorem step_none {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (l : List (Option Bool)) (c' : Option Bool) (r' : List (Option Bool)) :
    (fetchTM m).step ⟨⟨3 + k, by omega⟩, l, none, c' :: r'⟩
      = ⟨⟨3 + (k - 1), by omega⟩, none :: l, c', r'⟩ := by
  have hh : ¬ (fetchTM m).halted ⟨⟨3 + k, by omega⟩, l, none, c' :: r'⟩ := by
    simp only [TM.halted, fetchTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [if_neg hh, fetchTM_delta_none hk hkm]
  simp only [TM.move]

/-- 零项剩余（状态 3）：就地接受。 -/
theorem step_accept (m : ℕ) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) :
    (fetchTM m).step ⟨⟨3, by omega⟩, l, a, r⟩ = ⟨⟨1, by omega⟩, l, a, r⟩ := by
  have hh : ¬ (fetchTM m).halted ⟨⟨3, by omega⟩, l, a, r⟩ := by
    simp only [TM.halted, fetchTM, Fin.mk.injEq]
    omega
  have h3m : 3 ≤ 3 ∧ 3 ≤ 3 + m := ⟨by omega, by omega⟩
  have hδ : (fetchTM m).δ ⟨3, by omega⟩ a = (⟨1, by omega⟩, a, Dir.stay) := by
    cases a with
    | none =>
        simp only [fetchTM]
        rw [dite_eq_left h3m]
        simp
    | some b =>
        simp only [fetchTM]
        rw [dite_eq_left h3m]
        simp
  unfold TM.step
  rw [if_neg hh, hδ]
  rfl

/-- 接受态是停机态，不再动。 -/
theorem run_accept (m : ℕ) (n : ℕ) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) :
    (fetchTM m).run n ⟨⟨1, by omega⟩, l, a, r⟩ = ⟨⟨1, by omega⟩, l, a, r⟩ :=
  TM.run_of_halted _ (Or.inl rfl) n

/-! ### §2.2 走位：在 `some` 串上走到下一个空白 -/

theorem walk_some_go (m i : ℕ) (hi4 : 4 ≤ i) (him : i ≤ 3 + m) (b : Bool) :
    ∀ (bs : List Bool) (l : List (Option Bool)) (rest : List (Option Bool)),
    (fetchTM m).run (bs.length + 1) ⟨⟨i, by omega⟩, l, some b, bs.map some ++ none :: rest⟩
      = ⟨⟨i, by omega⟩, (b :: bs).reverse.map some ++ l, none, rest⟩
  | [], l, rest => by
      rw [show ([].length + 1 : ℕ) = 1 from rfl]
      rw [show (fetchTM m).run 1 ⟨⟨i, by omega⟩, l, some b, ([].map some : List (Option Bool)) ++ none :: rest⟩
            = (fetchTM m).step ⟨⟨i, by omega⟩, l, some b, none :: rest⟩ from rfl]
      rw [step_some hi4 him b l none rest]
      rfl
  | c :: cs, l, rest => by
      rw [show (c :: cs).length + 1 = (cs.length + 1) + 1 from rfl]
      rw [show (fetchTM m).run ((cs.length + 1) + 1)
            ⟨⟨i, by omega⟩, l, some b, (c :: cs).map some ++ none :: rest⟩
          = (fetchTM m).run (cs.length + 1)
              ((fetchTM m).step ⟨⟨i, by omega⟩, l, some b, (c :: cs).map some ++ none :: rest⟩)
          from rfl]
      rw [show (c :: cs).map some ++ none :: rest = some c :: (cs.map some ++ none :: rest) from rfl]
      rw [step_some hi4 him b l (some c) (cs.map some ++ none :: rest)]
      rw [walk_some_go m i hi4 him c cs (some b :: l) rest]
      simp [List.reverse_cons, List.append_assoc]

/-! ### §2.3 跳一项（走到下一项首格） -/

theorem padEnt_length_of_cons {w : ℕ} {e : Ent} {b : Bool} {bs : List Bool}
    (hb : padEnt w e = b :: bs) (h : EntFits w e) : bs.length + 2 = 3 * w + 1 := by
  have hlen := padEnt_length w e h
  rw [hb] at hlen
  simp at hlen
  omega

theorem skipOne_go (m k w : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (e : Ent) (he : EntFits w e)
    (b : Bool) (bs : List Bool) (hb : padEnt w e = b :: bs)
    (l : List (Option Bool)) (c' : Option Bool) (r' : List (Option Bool)) :
    (fetchTM m).run (3 * w + 1)
      ⟨⟨3 + k, by omega⟩, l, some b, bs.map some ++ none :: c' :: r'⟩
      = ⟨⟨3 + (k - 1), by omega⟩, none :: (b :: bs).reverse.map some ++ l, c', r'⟩ := by
  rw [← padEnt_length_of_cons hb he]
  rw [show bs.length + 2 = (bs.length + 1) + 1 from rfl]
  rw [TM.run_add, walk_some_go m (3 + k) (by omega) (by omega) b bs l (c' :: r')]
  rw [show (fetchTM m).run 1 ⟨⟨3 + k, by omega⟩, (b :: bs).reverse.map some ++ l, none, c' :: r'⟩
        = (fetchTM m).step ⟨⟨3 + k, by omega⟩, (b :: bs).reverse.map some ++ l, none, c' :: r'⟩
        from rfl]
  rw [step_none hk hkm]
  simp only [List.cons_append]

/-! ### §2.4 按 `a` 数着跳 `a` 项 -/

theorem skipItems_go (m : ℕ) :
    ∀ (a : ℕ) (ha : a ≤ m) (w : ℕ) (items : List Ent) (hfit : ∀ e ∈ items, EntFits w e),
    a < items.length →
    ∀ (l : List (Option Bool)) (c : Option Bool) (r : List (Option Bool)),
    itemsCells w items = c :: r →
    ∃ (c' : Option Bool) (r' : List (Option Bool)),
      itemsCells w (items.drop a) = c' :: r' ∧
      (fetchTM m).run (a * (3 * w + 1) + 1) ⟨⟨3 + a, by omega⟩, l, c, r⟩
        = ⟨⟨1, by omega⟩, (itemsCells w (items.take a)).reverse ++ l, c', r'⟩
  | 0, _, w, items, _, _, l, c, r, hcells => by
      refine ⟨c, r, by simpa using hcells, ?_⟩
      have htake : itemsCells w (items.take 0) = ([] : List (Option Bool)) := by
        simp [itemsCells]
      rw [htake]
      simp only [List.reverse_nil, List.nil_append, Nat.zero_mul, Nat.zero_add]
      rw [show (fetchTM m).run 1 ⟨⟨3, by omega⟩, l, c, r⟩
            = (fetchTM m).step ⟨⟨3, by omega⟩, l, c, r⟩ from rfl, step_accept]
  | a + 1, ha, w, items, hfit, hlen, l, c, r, hcells => by
      obtain ⟨e, es, rfl⟩ : ∃ e es, items = e :: es := by
        cases items with
        | nil => simp at hlen
        | cons e es => exact ⟨e, es, rfl⟩
      have hlen' : a < es.length := by simpa using hlen
      obtain ⟨e2, es2, rfl⟩ : ∃ e2 es2, es = e2 :: es2 := by
        cases es with
        | nil => simp at hlen'
        | cons e2 es2 => exact ⟨e2, es2, rfl⟩
      have he : EntFits w e := hfit e (by simp)
      obtain ⟨b, bs, hb⟩ : ∃ b bs, padEnt w e = b :: bs :=
        ⟨true, _, padEnt_cons w e⟩
      obtain ⟨b2, bs2, hb2⟩ : ∃ b2 bs2, padEnt w e2 = b2 :: bs2 :=
        ⟨true, _, padEnt_cons w e2⟩
      rw [itemsCells_cons] at hcells
      have hc1 : itemsCells w (e2 :: es2)
          = some b2 :: (bs2.map some ++ none :: itemsCells w es2) := by
        rw [itemsCells_cons]
        unfold itemCells
        rw [hb2, List.map_cons]
        rfl
      have hsplit : itemCells w e ++ none :: (some b2 :: (bs2.map some ++ none :: itemsCells w es2))
          = some b :: (bs.map some ++ none :: some b2 :: (bs2.map some ++ none :: itemsCells w es2)) := by
        unfold itemCells
        rw [hb, List.map_cons]
        rfl
      have hcr : c :: r = some b :: (bs.map some ++ none :: some b2
          :: (bs2.map some ++ none :: itemsCells w es2)) := by
        rw [← hcells, hc1]
        exact hsplit
      simp only [List.cons.injEq] at hcr
      obtain ⟨rfl, rfl⟩ := hcr
      -- 第一相位：跳掉项 `e`
      have h1 : (fetchTM m).run (3 * w + 1) ⟨⟨3 + (a + 1), by omega⟩, l, some b,
            bs.map some ++ none :: some b2 :: (bs2.map some ++ none :: itemsCells w es2)⟩
          = ⟨⟨3 + a, by omega⟩, none :: (b :: bs).reverse.map some ++ l,
              some b2, bs2.map some ++ none :: itemsCells w es2⟩ :=
        skipOne_go m (a + 1) w (by omega) (by omega) e he b bs hb l
          (some b2) (bs2.map some ++ none :: itemsCells w es2)
      -- 第二相位：归纳（`a < es.length`）
      obtain ⟨c', r', hdrop, hrun⟩ := skipItems_go m a (by omega) w (e2 :: es2)
        (fun x hx => hfit x (by simp [hx])) hlen'
        (none :: (b :: bs).reverse.map some ++ l) (some b2)
        (bs2.map some ++ none :: itemsCells w es2) hc1
      refine ⟨c', r', ?_, ?_⟩
      · rw [show (e :: e2 :: es2).drop (a + 1) = (e2 :: es2).drop a from rfl]; exact hdrop
      · rw [show (a + 1) * (3 * w + 1) + 1 = (3 * w + 1) + (a * (3 * w + 1) + 1) from by ring]
        rw [TM.run_add, h1, hrun]
        simp only [List.take_succ_cons, itemsCells_cons, List.reverse_append, List.reverse_cons,
          List.singleton_append, List.append_assoc, itemCells, hb, List.map_cons,
          List.map_reverse, List.map_append, List.map_nil]

/-! ### §2.5 主定理：`fetchTM_run`（走 `a` 项、停在目标项首格） -/

/-- **取指机主定理**：从某项串首格出发、状态 `3+a`，走 `a·(3w+1)+1` 步后停在第 `a` 项首格。 -/
theorem fetchTM_run (m : ℕ) (a : ℕ) (ha : a ≤ m) (w : ℕ) (items : List Ent)
    (hfit : ∀ e ∈ items, EntFits w e) (hlen : a < items.length)
    (l : List (Option Bool)) (c : Option Bool) (r : List (Option Bool))
    (hcells : itemsCells w items = c :: r) :
    ∃ (c' : Option Bool) (r' : List (Option Bool)),
      itemsCells w (items.drop a) = c' :: r' ∧
      (fetchTM m).run (a * (3 * w + 1) + 1) ⟨⟨3 + a, by omega⟩, l, c, r⟩
        = ⟨⟨1, by omega⟩, (itemsCells w (items.take a)).reverse ++ l, c', r'⟩ :=
  skipItems_go m a ha w items hfit hlen l c r hcells

theorem itemsCells_append (w : ℕ) (l1 l2 : List Ent) :
    itemsCells w (l1 ++ l2) = itemsCells w l1 ++ itemsCells w l2 := by
  simp [itemsCells, List.map_append, List.flatten_append]

theorem itemsCells_take_drop (w : ℕ) (items : List Ent) (a : ℕ) :
    itemsCells w (items.take a) ++ itemsCells w (items.drop a) = itemsCells w items := by
  rw [← itemsCells_append, List.take_append_drop]

/-- 项串的格数：每项 `3w` 格 + 一格空白。 -/
theorem itemsCells_length (w : ℕ) (items : List Ent) (h : ∀ e ∈ items, EntFits w e) :
    (itemsCells w items).length = items.length * (3 * w + 1) := by
  induction items with
  | nil => simp [itemsCells]
  | cons e es ih =>
      rw [itemsCells_cons, List.length_append, List.length_cons,
        itemCells_length w e (h e (by simp)), ih (fun x hx => h x (by simp [hx])),
        List.length_cons]
      ring

/-- **步数账本**：`a·(3w+1)+1 = |走过的格| + 1`。 -/
theorem fetchTM_steps_eq (m a w : ℕ) (items : List Ent) (hfit : ∀ e ∈ items, EntFits w e)
    (hlen : a ≤ items.length) :
    a * (3 * w + 1) + 1 = (itemsCells w (items.take a)).length + 1 := by
  rw [itemsCells_length w (items.take a)
    (fun e he => hfit e (List.mem_of_mem_take he)), List.length_take,
    Nat.min_eq_left hlen]

/-- **空间账本**：跑完的「已记录宽度」≤ `|左带| + |整个项串|`。 -/
theorem fetchTM_space_le (m : ℕ) (a : ℕ) (ha : a ≤ m) (w : ℕ) (items : List Ent)
    (hfit : ∀ e ∈ items, EntFits w e) (hlen : a < items.length)
    (l : List (Option Bool)) (c : Option Bool) (r : List (Option Bool))
    (hcells : itemsCells w items = c :: r) :
    ∃ (c' : Option Bool) (r' : List (Option Bool)),
      PvsNP.UniversalSim.Cfg.width
        ((fetchTM m).run (a * (3 * w + 1) + 1) ⟨⟨3 + a, by omega⟩, l, c, r⟩)
        ≤ l.length + (itemsCells w items).length := by
  obtain ⟨c', r', hdrop, hrun⟩ := fetchTM_run m a ha w items hfit hlen l c r hcells
  refine ⟨c', r', ?_⟩
  have hw : PvsNP.UniversalSim.Cfg.width
      ((fetchTM m).run (a * (3 * w + 1) + 1) ⟨⟨3 + a, by omega⟩, l, c, r⟩)
      = (itemsCells w (items.take a)).length + l.length + r'.length := by
    rw [hrun, PvsNP.UniversalSim.Cfg.width, List.length_append, List.length_reverse]
  rw [hw]
  have h1 : (itemsCells w (items.take a)).length + (itemsCells w (items.drop a)).length
      = (itemsCells w items).length := by
    rw [← List.length_append, itemsCells_take_drop]
  have h2 : r'.length + 1 = (itemsCells w (items.drop a)).length := by
    rw [hdrop, List.length_cons]
  omega

/-! ### §2.6 语义：停在目标项首格后，定宽解码器读出的就是 `entryOf M q a` -/

/-- 把 `Option Bool` 带子还原成位串（`none → false`，只在码区用，那里没有空白）。 -/
def deOption (l : List (Option Bool)) : List Bool := l.map (fun o => o.getD false)

theorem deOption_map_some : ∀ (l : List Bool), deOption (l.map some) = l
  | [] => rfl
  | b :: bs => by
      change (some b).getD false :: deOption (bs.map some) = b :: bs
      rw [deOption_map_some bs]
      rfl

theorem deOption_itemCells (w : ℕ) (e : Ent) : deOption (itemCells w e) = padEnt w e :=
  deOption_map_some _

theorem deOption_append (l1 l2 : List (Option Bool)) :
    deOption (l1 ++ l2) = deOption l1 ++ deOption l2 := List.map_append ..

/-- 项串 → 位串 = 各定宽表项首尾相接（空白变 `false`）。 -/
theorem deOption_itemsCells_cons (w : ℕ) (e : Ent) (es : List Ent) :
    deOption (itemsCells w (e :: es)) = padEnt w e ++ false :: deOption (itemsCells w es) := by
  rw [itemsCells_cons, deOption_append, deOption_itemCells]
  rfl

/-- **停在项 `a` 的首格时，定宽解码器读出的就是 `items[a]`。 -/
theorem itemsCells_readEntW (w : ℕ) (items : List Ent) (hfit : ∀ e ∈ items, EntFits w e)
    (a : ℕ) (ha : a < items.length) :
    readEntW w (deOption (itemsCells w (items.drop a)))
      = some (items.get ⟨a, ha⟩, false :: deOption (itemsCells w (items.drop (a + 1)))) := by
  rw [List.drop_eq_getElem_cons ha, deOption_itemsCells_cons]
  rw [readEntW_padEnt w _ (hfit _ (List.getElem_mem ha))]
  rfl

/-! ### §2.7 接到真机上：行 `q` 的项串 -/

/-- 行 `q` 的项串（`m` 项，`q` 行的整行）。 -/
def rowItems {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) : List Ent :=
  List.ofFn fun a : Fin m => entryOf M q a

theorem rowItems_length {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) :
    (rowItems M q).length = m := List.length_ofFn

theorem rowItems_get {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m) :
    (rowItems M q).get ⟨(a : ℕ), by rw [rowItems_length]; exact a.isLt⟩ = entryOf M q a :=
  List.getElem_ofFn ..

theorem rowItems_fits {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (w : ℕ)
    (hw1 : k + 1 < w) (hw2 : m + 1 < w) (hw3 : 3 < w) :
    ∀ e ∈ rowItems M q, EntFits w e := by
  intro e he
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp he
  obtain ⟨h1, h2, h3⟩ := entryOf_bounds M q a
  exact ⟨by omega, by omega, by omega⟩

/-- **`fetchTM_run` 的真机版**：行 `q` 的项串上，走 `a` 项，停在 `entryOf M q a` 的首格。 -/
theorem fetchTM_run_codeOf {k m : ℕ} (M : TM (Fin k) (Fin m)) (w : ℕ)
    (hw1 : k + 1 < w) (hw2 : m + 1 < w) (hw3 : 3 < w) (q : Fin k) (a : Fin m)
    (l : List (Option Bool)) (c : Option Bool) (r : List (Option Bool))
    (hcells : itemsCells w (rowItems M q) = c :: r) :
    ∃ (c' : Option Bool) (r' : List (Option Bool)),
      itemsCells w ((rowItems M q).drop (a : ℕ)) = c' :: r' ∧
      (fetchTM m).run ((a : ℕ) * (3 * w + 1) + 1)
          ⟨⟨3 + (a : ℕ), by omega⟩, l, c, r⟩
        = ⟨⟨1, by omega⟩, (itemsCells w ((rowItems M q).take (a : ℕ))).reverse ++ l, c', r'⟩ :=
  fetchTM_run m (a : ℕ) (by have := a.isLt; omega) w (rowItems M q)
    (rowItems_fits M q w hw1 hw2 hw3) (by rw [rowItems_length]; exact a.isLt) l c r hcells

/-- **取指的语义**（`q a → entryOf M q a`）：机器停下的位置，定宽解码器读出的正是该表项。 -/
theorem fetchTM_entry {k m : ℕ} (M : TM (Fin k) (Fin m)) (w : ℕ)
    (hw1 : k + 1 < w) (hw2 : m + 1 < w) (hw3 : 3 < w) (q : Fin k) (a : Fin m) :
    readEntW w (deOption (itemsCells w ((rowItems M q).drop (a : ℕ))))
      = some (entryOf M q a,
          false :: deOption (itemsCells w ((rowItems M q).drop ((a : ℕ) + 1)))) := by
  rw [itemsCells_readEntW w (rowItems M q) (rowItems_fits M q w hw1 hw2 hw3) (a : ℕ)
    (by simpa [rowItems_length] using a.isLt)]
  rw [rowItems_get]

/-! ## §3 定宽代码对象 + `refixTM`（把码写成定宽形式的机器） -/

/-- 定宽代码：一份 `Code` + 定宽宽度。 -/
structure FixedCode where
  w : ℕ
  code : Code

/-- 定宽代码的位串。 -/
def FixedCode.bits (f : FixedCode) : List Bool := fixedEnc f.code f.w

theorem FixedCode.decode_bits (f : FixedCode) (hrows : f.code.rows.length = f.code.k)
    (hfit : PadFits f.w f.code) : decodeW f.w f.bits = some f.code :=
  decodeW_fixedEnc f.code f.w hrows hfit

/-- 被模拟机 `M` 的定宽代码。 -/
def fixedCodeOf {k m : ℕ} (M : TM (Fin k) (Fin m)) (w : ℕ) : FixedCode := ⟨w, codeOf M⟩

theorem fixedCodeOf_decode {k m : ℕ} (M : TM (Fin k) (Fin m)) (w : ℕ)
    (hfit : PadFits w (codeOf M)) :
    decodeW w (fixedCodeOf M w).bits = some (codeOf M) :=
  FixedCode.decode_bits _ (codeOf_wellFormed M) hfit

/-- **`codeOf` 装得进 `w`**（`w` 比 `k`、`m`、3 都大）。 -/
theorem padFits_codeOf {k m : ℕ} (M : TM (Fin k) (Fin m)) (w : ℕ)
    (hw1 : k + 1 < w) (hw2 : m + 1 < w) (hw3 : 3 < w) : PadFits w (codeOf M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hle : n ≤ max k m := by
      simp only [Code.header, codeOf, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
      rcases hn with h | h | h | h | h | h | h | h <;> rw [h] <;> simp
    omega
  · intro r hr
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hr
    rw [List.length_ofFn]
    omega
  · intro r hr e he
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hr
    exact rowItems_fits M q w hw1 hw2 hw3 e he

/-! ### §3.1 `writeBitsTM`：往空白区写常数位串 -/

/-- 写常数位串（状态 `3+j` 写 `bs[j]`），`K = |bs| + 4`。 -/
def writeBitsTM (bs : List Bool) : TM (Fin (bs.length + 4)) (Option Bool) where
  start := ⟨3, by omega⟩
  accept := ⟨1, by omega⟩
  reject := ⟨2, by omega⟩
  blank := none
  inp := some
  δ := fun q a =>
    let i : ℕ := (q : ℕ)
    if h : i < 3 + bs.length ∧ 3 ≤ i then
      match bs[i - 3]? with
      | some b => (⟨3 + (i - 3) + 1, by omega⟩, some b, Dir.right)
      | none => (⟨1, by omega⟩, a, Dir.stay)
    else if 3 ≤ i then (⟨1, by omega⟩, a, Dir.stay)
    else (⟨2, by omega⟩, a, Dir.stay)

/-- 一步：状态 `3+j`（`j < |bs|`）写下 `bs[j]` 并右移。 -/
theorem writeBits_step (bs : List Bool) (j : ℕ) (hj : j < bs.length)
    (l : List (Option Bool)) (a : Option Bool) (c' : Option Bool) (r' : List (Option Bool)) :
    (writeBitsTM bs).step ⟨⟨3 + j, by omega⟩, l, a, c' :: r'⟩
      = ⟨⟨3 + (j + 1), by omega⟩, some (bs[j]) :: l, c', r'⟩ := by
  have hh : ¬ (writeBitsTM bs).halted ⟨⟨3 + j, by omega⟩, l, a, c' :: r'⟩ := by
    simp only [TM.halted, writeBitsTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [if_neg hh]
  rw [show (writeBitsTM bs).δ ⟨3 + j, by omega⟩ a
        = (⟨3 + (j + 1), by omega⟩, some (bs[j]), Dir.right) from by
    simp only [writeBitsTM]
    rw [dite_eq_left (show 3 + j < 3 + bs.length ∧ 3 ≤ 3 + j from ⟨by omega, by omega⟩)]
    simp only [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, Nat.add_assoc]]
  simp only [TM.move]

/-- 收尾一步：状态 `3+|bs|` 进接受态。 -/
theorem writeBits_accept (bs : List Bool) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) :
    (writeBitsTM bs).step ⟨⟨3 + bs.length, by omega⟩, l, a, r⟩ = ⟨⟨1, by omega⟩, l, a, r⟩ := by
  have hh : ¬ (writeBitsTM bs).halted ⟨⟨3 + bs.length, by omega⟩, l, a, r⟩ := by
    simp only [TM.halted, writeBitsTM, Fin.mk.injEq]
    omega
  have hδ : (writeBitsTM bs).δ ⟨3 + bs.length, by omega⟩ a = (⟨1, by omega⟩, a, Dir.stay) := by
    simp only [writeBitsTM]
    rw [dite_eq_right (show ¬ (3 + bs.length < 3 + bs.length ∧ 3 ≤ 3 + bs.length) from by omega)]
    rw [if_pos (show 3 ≤ 3 + bs.length by omega)]
  unfold TM.step
  rw [if_neg hh]
  rw [hδ]
  simp only [TM.move]

/-! ### §3.2 `refixTM`：写定宽码的机器（单步已证；多步 `run` 见 `NOTES_L22_S2.md` §4） -/

/-- **定宽重编码机器**：把定宽码写进空白区（`K = |定宽码| + 4`）。 -/
def refixTM (c : Code) (w : ℕ) : TM (Fin ((fixedEnc c w).length + 4)) (Option Bool) :=
  writeBitsTM (fixedEnc c w)

/-- **`refixTM` 的步数（一步）**：写 `bs[j]` 并右移。 -/
theorem refixTM_step (c : Code) (w : ℕ) (j : ℕ) (hj : j < (fixedEnc c w).length)
    (l : List (Option Bool)) (a c' : Option Bool) (r' : List (Option Bool)) :
    (refixTM c w).step ⟨⟨3 + j, by omega⟩, l, a, c' :: r'⟩
      = ⟨⟨3 + (j + 1), by omega⟩, some ((fixedEnc c w)[j]) :: l, c', r'⟩ :=
  writeBits_step (fixedEnc c w) j hj l a c' r'

/-- **`refixTM` 收尾（一步）**：写完进接受态。 -/
theorem refixTM_accept (c : Code) (w : ℕ) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) :
    (refixTM c w).step ⟨⟨3 + (fixedEnc c w).length, by omega⟩, l, a, r⟩
      = ⟨⟨1, by omega⟩, l, a, r⟩ :=
  writeBits_accept (fixedEnc c w) l a r

/-! ## §4 公理白名单核对 -/

#print axioms PvsNP.UnivFinS2.readUw_padU
#print axioms PvsNP.UnivFinS2.readEntW_padEnt
#print axioms PvsNP.UnivFinS2.readRowsW_flatten
#print axioms PvsNP.UnivFinS2.readNW_flatten
#print axioms PvsNP.UnivFinS2.decodeW_fixedEnc
#print axioms PvsNP.UnivFinS2.fixed_iff_orig
#print axioms PvsNP.UnivFinS2.fixedEnc_length
#print axioms PvsNP.UnivFinS2.walk_some_go
#print axioms PvsNP.UnivFinS2.skipOne_go
#print axioms PvsNP.UnivFinS2.skipItems_go
#print axioms PvsNP.UnivFinS2.fetchTM_run
#print axioms PvsNP.UnivFinS2.fetchTM_steps_eq
#print axioms PvsNP.UnivFinS2.fetchTM_space_le
#print axioms PvsNP.UnivFinS2.fetchTM_run_codeOf
#print axioms PvsNP.UnivFinS2.fetchTM_entry
#print axioms PvsNP.UnivFinS2.padFits_codeOf
#print axioms PvsNP.UnivFinS2.writeBits_step
#print axioms PvsNP.UnivFinS2.writeBits_accept
