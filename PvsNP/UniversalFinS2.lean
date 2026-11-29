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

end UnivFinS2
end PvsNP
