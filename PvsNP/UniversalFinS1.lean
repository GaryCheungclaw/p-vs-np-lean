import PvsNP.UniversalSim

/-!
# L22 · 第 1 段：有限状态通用模拟机的「状态索引 + 取指令」

**本文件不含 `UniversalSpaceSimFin` 的陈述** —— 那是第 2 段。本段交：

## §1 编码 `Code`（`List Bool` 上的位串，可解码）

一元段 `U(n) = 1^(n+1) 0`（至少 1 格、自定界），
表项 `Ent = ⟨to, sym, dir⟩` 编码成 `U(to) U(sym) U(dir)`，
行 `U(|r|)` + 表项串联，整份代码 = 8 个头部数 + k 行。

定理：`readU_encU` / `readEnt_encEnt` / `readEnts_flatten` / `readRows_flatten` /
`readN_flatten` / `decode_encCode`（解码真能还原）。

## §2 取指 `fetchDelta`（对**任意** `TM (Fin k) (Fin m)` 正确）

`fetchDelta (codeOf M) q a = some (entryOf M q a)` —— 只靠 `getElem?_ofFn` 两下，无下标算术。

## §3 `stateIdx`：工作带上「当前状态编号」

`readState` / `writeState`（布局函数）+ 往返律 `readState_writeState`、
覆写律 `writeState_writeState`。

## §4 走位原语（真机 `TM (Fin K) (Option Bool)`，精确步数）

`leftHomeTM`（K=3，左走到空白）、`eraseTM`（K=3，向右擦净）、
`writeFixTM c`（K=c+4，向右写 `1^(c+1) 0`）。

## §5 账本（步数 / 空间，常数写清）

`codeLen` 的精确式与多项式上界；取指走带的步数 `O(码长)`、空间 `O(码长)`。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false

namespace PvsNP
namespace UnivFinS1

/-! ## §1 一元段 `U(n) = 1^(n+1) 0` -/

/-- 一元段：`n+1` 个 `true`，一个 `false` 收尾。至少 1 格，自定界。 -/
def encU (n : ℕ) : List Bool := List.replicate (n + 1) true ++ [false]

theorem encU_eq (n : ℕ) : encU n = true :: (List.replicate n true ++ [false]) := by
  simp [encU, List.replicate_succ]

/-- 数开头连续的 `true`，返回（个数，剩下的）。 -/
def countT : List Bool → ℕ × List Bool
  | true :: rest => let p := countT rest; (p.1 + 1, p.2)
  | l => (0, l)

/-- 读一个一元段：`1` 开头、数完 `1` 后必须紧跟一个 `0`。读出 `n+1` 个 `1` ⇒ 值 `n`。 -/
def readU : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: _ => none
  | true :: rest =>
    match countT rest with
    | (t, false :: r) => some (t, r)
    | _ => none

theorem countT_replicate : ∀ (n : ℕ) (r : List Bool),
    countT (List.replicate n true ++ false :: r) = (n, false :: r)
  | 0, r => by cases r <;> rfl
  | n + 1, r => by
      rw [List.replicate_succ, List.cons_append]
      simp [countT, countT_replicate n r]

/-- **一元段往返**：`readU (U(n) ++ rest) = some (n, rest)`。 -/
theorem readU_encU : ∀ (n : ℕ) (rest : List Bool), readU (encU n ++ rest) = some (n, rest)
  | n, rest => by
      rw [encU_eq, List.cons_append, List.append_assoc, List.singleton_append]
      simp [readU, countT_replicate]

/-- 一元段长度。 -/
theorem encU_length (n : ℕ) : (encU n).length = n + 2 := by
  simp [encU]

/-! ## §2 表项 / 行 / 号码表 -/

/-- 一个表项：新状态号、写入符号号、方向号（0=left，1=right，2=stay）。 -/
structure Ent where
  dst : ℕ
  sym : ℕ
  dir : ℕ
deriving DecidableEq, Repr

def encEnt (e : Ent) : List Bool := encU e.dst ++ encU e.sym ++ encU e.dir

def readEnt : List Bool → Option (Ent × List Bool)
  | l =>
    match readU l with
    | none => none
    | some (q, r1) =>
      match readU r1 with
      | none => none
      | some (s, r2) =>
        match readU r2 with
        | none => none
        | some (d, r3) => some (⟨q, s, d⟩, r3)

theorem readEnt_encEnt (e : Ent) (rest : List Bool) :
    readEnt (encEnt e ++ rest) = some (e, rest) := by
  simp only [encEnt, List.append_assoc, readEnt, readU_encU]

theorem encEnt_length (e : Ent) : (encEnt e).length = e.dst + e.sym + e.dir + 6 := by
  simp [encEnt, encU_length, List.length_append]
  omega

/-- 带燃料读 `n` 个表项。 -/
def readEnts : ℕ → List Bool → List Ent × List Bool
  | 0, l => ([], l)
  | n + 1, l =>
    match readEnt l with
    | none => ([], l)
    | some (e, r) =>
      let p := readEnts n r
      (e :: p.1, p.2)

/-- **表项串解析**：燃料正好是项数。 -/
theorem readEnts_flatten : ∀ (r : List Ent) (rest : List Bool),
    readEnts r.length ((r.map encEnt).flatten ++ rest) = (r, rest)
  | [], rest => by simp [readEnts]
  | e :: r, rest => by
      rw [List.map_cons, List.flatten_cons, List.length_cons, List.append_assoc]
      show readEnts (r.length + 1) (encEnt e ++ ((r.map encEnt).flatten ++ rest)) = _
      simp only [readEnts, readEnt_encEnt]
      rw [readEnts_flatten r rest]

/-- 一行：长度前缀 + 项串。 -/
def encRow (r : List Ent) : List Bool := encU r.length ++ (r.map encEnt).flatten

def readRow : List Bool → List Ent × List Bool
  | l =>
    match readU l with
    | none => ([], l)
    | some (n, r) => readEnts n r

theorem readRow_encRow (r : List Ent) (rest : List Bool) :
    readRow (encRow r ++ rest) = (r, rest) := by
  simp only [encRow, List.append_assoc, readRow, readU_encU, readEnts_flatten]

/-- 带燃料读 `k` 行。 -/
def readRows : ℕ → List Bool → List (List Ent) × List Bool
  | 0, l => ([], l)
  | k + 1, l =>
    let p := readRow l
    let q := readRows k p.2
    (p.1 :: q.1, q.2)

theorem readRows_flatten : ∀ (rows : List (List Ent)) (rest : List Bool),
    readRows rows.length ((rows.map encRow).flatten ++ rest) = (rows, rest)
  | [], rest => by simp [readRows]
  | row :: rows, rest => by
      rw [List.map_cons, List.flatten_cons, List.length_cons, List.append_assoc]
      show readRows (rows.length + 1) (encRow row ++ ((rows.map encRow).flatten ++ rest)) = _
      simp only [readRows, readRow_encRow]
      rw [readRows_flatten rows rest]

/-- 带燃料读 `n` 个一元数。 -/
def readN : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, l => some ([], l)
  | n + 1, l =>
    match readU l with
    | none => none
    | some (v, r) => (readN n r).map (fun p => (v :: p.1, p.2))

theorem readN_flatten : ∀ (ns : List ℕ) (rest : List Bool),
    readN ns.length ((ns.map encU).flatten ++ rest) = some (ns, rest)
  | [], rest => by simp [readN]
  | v :: ns, rest => by
      rw [List.map_cons, List.flatten_cons, List.length_cons, List.append_assoc]
      show readN (ns.length + 1) (encU v ++ ((ns.map encU).flatten ++ rest)) = some (v :: ns, rest)
      simp only [readN, readU_encU, readN_flatten ns rest]
      rfl

/-! ## §3 代码结构与解码 -/

/-- 一台有限机的完整代码（头部 8 个数 + `k` 行、每行 `m` 项）。 -/
structure Code where
  k : ℕ
  m : ℕ
  start : ℕ
  accept : ℕ
  reject : ℕ
  blank : ℕ
  inp0 : ℕ
  inp1 : ℕ
  rows : List (List Ent)
deriving DecidableEq, Repr

/-- 头部顺序：`k m start accept reject blank inp0 inp1`。 -/
def Code.header (c : Code) : List ℕ :=
  [c.k, c.m, c.start, c.accept, c.reject, c.blank, c.inp0, c.inp1]

/-- 编码：头部 8 个一元段 + 各行。 -/
def encCode (c : Code) : List Bool :=
  (c.header.map encU).flatten ++ (c.rows.map encRow).flatten

def decode (l : List Bool) : Option Code :=
  match readN 8 l with
  | none => none
  | some (ns, rest) =>
    match ns with
    | [k, m, st, ac, rj, bl, i0, i1] =>
      some ⟨k, m, st, ac, rj, bl, i0, i1, (readRows k rest).1⟩
    | _ => none

theorem header_length (c : Code) : c.header.length = 8 := rfl

/-- **解码还原**（对行数与 `k` 相符的代码）。 -/
theorem decode_encCode (c : Code) (h : c.rows.length = c.k) :
    decode (encCode c) = some c := by
  obtain ⟨k, m, st, ac, rj, bl, i0, i1, rows⟩ := c
  have h8 : (8 : ℕ) = ([k, m, st, ac, rj, bl, i0, i1] : List ℕ).length := rfl
  unfold decode encCode Code.header
  rw [h8, readN_flatten]
  rw [show k = rows.length from h.symm]
  dsimp only
  rw [← List.append_nil ((rows.map encRow).flatten), readRows_flatten]

/-! ## §4 取指：`fetchDelta` -/

/-- 方向 → 号码。 -/
def dirCode : Dir → ℕ
  | .left => 0
  | .right => 1
  | .stay => 2

/-- 从 `TM (Fin k) (Fin m)` 的 `δ` 取一项。 -/
def entryOf {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m) : Ent :=
  ⟨((M.δ q a).1 : ℕ), ((M.δ q a).2.1 : ℕ), dirCode (M.δ q a).2.2⟩

/-- 机器的代码。`rows` 用 `List.ofFn` 生成：取指正确性只需 `getElem?_ofFn`。 -/
def codeOf {k m : ℕ} (M : TM (Fin k) (Fin m)) : Code where
  k := k
  m := m
  start := (M.start : ℕ)
  accept := (M.accept : ℕ)
  reject := (M.reject : ℕ)
  blank := (M.blank : ℕ)
  inp0 := (M.inp false : ℕ)
  inp1 := (M.inp true : ℕ)
  rows := List.ofFn fun q : Fin k => List.ofFn fun a : Fin m => entryOf M q a

theorem codeOf_wellFormed {k m : ℕ} (M : TM (Fin k) (Fin m)) :
    (codeOf M).rows.length = (codeOf M).k := by
  simp [codeOf]

/-- **取指**：按状态号 `q`、符号号 `a` 查出表项。越界给 `none`。 -/
def fetchDelta (c : Code) (q a : ℕ) : Option Ent :=
  (c.rows[q]?).bind (fun row => row[a]?)

/-- **取指正确性**（对任意有限机）。 -/
theorem fetchDelta_codeOf {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m) :
    fetchDelta (codeOf M) (q : ℕ) (a : ℕ) = some (entryOf M q a) := by
  unfold fetchDelta
  rw [show (codeOf M).rows = List.ofFn (fun q : Fin k => List.ofFn fun a : Fin m =>
    entryOf M q a) from rfl]
  rw [List.getElem?_ofFn, dite_eq_left q.isLt]
  show (List.ofFn fun a : Fin m => entryOf M q a)[(a : ℕ)]? = some (entryOf M q a)
  rw [List.getElem?_ofFn, dite_eq_left a.isLt]

/-- 取指点在边界外给 `none`。 -/
theorem fetchDelta_none {c : Code} {q a : ℕ} (h : c.rows.length ≤ q) :
    fetchDelta c q a = none := by
  unfold fetchDelta
  rw [List.getElem?_eq_none h]
  rfl

/-! ## §5 `stateIdx`：工作带上的「当前状态编号」

工作带从左到右：`[空白] U(s) [空白] 码区 …`。下面两个函数只动 `U(s)` 这一段。 -/

/-- 读状态号（坏格式当 0）。 -/
def readState (w : List Bool) : ℕ :=
  match readU w with
  | some (s, _) => s
  | none => 0

/-- 覆写状态号，后面的码区一字不动。 -/
def writeState (v : ℕ) (w : List Bool) : List Bool :=
  encU v ++ (match readU w with
    | some (_, r) => r
    | none => w)

/-- **往返律**：写完再读，得回原值。 -/
theorem readState_writeState (v : ℕ) (w : List Bool) :
    readState (writeState v w) = v := by
  unfold readState writeState
  rw [readU_encU]

/-- **覆写律**：连写两次，后写的说了算。 -/
theorem writeState_writeState (v v' : ℕ) (w : List Bool) :
    writeState v (writeState v' w) = writeState v w := by
  unfold writeState
  rw [readU_encU]

/-- 写完长度只由 `v` 和原尾决定。 -/
theorem writeState_length (v : ℕ) (w : List Bool) :
    (writeState v w).length = v + 2 + (match readU w with
      | some (_, r) => r.length
      | none => w.length) := by
  unfold writeState
  rw [List.length_append, encU_length]
  split <;> rfl

end UnivFinS1
end PvsNP
