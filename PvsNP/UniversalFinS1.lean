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


/-! ## §6 走位原语（真机 `TM (Fin K) (Option Bool)`）

全部 `none` = 空白。`NoBlank l` = 这段带子全是写过的非空白格。
三个机都是「一格一步」，所以步数就是格子数 —— 这正是第 2 段取指协议要的账。 -/

/-- 一段带子「全是非空白」。 -/
def NoBlank (l : List (Option Bool)) : Prop := ∀ x ∈ l, x ≠ none

theorem NoBlank.tail {b : Option Bool} {l : List (Option Bool)} (h : NoBlank (b :: l)) :
    NoBlank l := fun x hx => h x (by simp [hx])

theorem NoBlank.head {b : Option Bool} {l : List (Option Bool)} (h : NoBlank (b :: l)) :
    b ≠ none := h b (by simp)

/-- `n` 个 `x` 接上 `x :: l` = `n+1` 个 `x` 接上 `l`（一元段拼接的算术）。 -/
theorem replicate_cons_append (α : Type) (n : ℕ) (x : α) (l : List α) :
    List.replicate n x ++ x :: l = List.replicate (n + 1) x ++ l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append, ih, ← List.cons_append, ← List.replicate_succ]

/-! ### §6.1 `leftHomeTM`：K = 3，左走到空白 -/

def leftHomeTM : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun q a =>
    if (q : ℕ) = 0 then
      match a with
      | none => (1, none, Dir.stay)
      | some b => (0, some b, Dir.left)
    else (q, a, Dir.stay)

/-- 左走 `|l|+1` 步：头落在空白上，`l` 原样进右带（不写坏任何格）。 -/
theorem leftHome_go : ∀ (l : List (Option Bool)) (h : Option Bool) (r : List (Option Bool)),
    NoBlank l → h ≠ none →
    leftHomeTM.run (l.length + 1) ⟨(0 : Fin 3), l, h, r⟩
      = ⟨(0 : Fin 3), [], none, l.reverse ++ h :: r⟩
  | [], h, r, _, hne => by
      cases h with
      | none => exact absurd rfl hne
      | some b => simp [TM.run, TM.step, TM.halted, leftHomeTM, TM.move]
  | b :: l', h, r, hnb, hne => by
      have hb : b ≠ none := hnb.head
      rw [show (b :: l').length + 1 = (l'.length + 1) + 1 from rfl]
      rw [show leftHomeTM.run ((l'.length + 1) + 1) ⟨(0 : Fin 3), b :: l', h, r⟩
            = leftHomeTM.run (l'.length + 1)
                (leftHomeTM.step ⟨(0 : Fin 3), b :: l', h, r⟩) from rfl]
      rw [show leftHomeTM.step ⟨(0 : Fin 3), b :: l', h, r⟩
            = ⟨(0 : Fin 3), l', b, h :: r⟩ from by
            cases h with
            | none => exact absurd rfl hne
            | some c => simp [TM.step, TM.halted, leftHomeTM, TM.move]]
      rw [leftHome_go l' b (h :: r) hnb.tail hb]
      simp [List.reverse_cons, List.append_assoc]

/-- **精确步数 = `|l| + 2`**：`|l|+1` 步走到空白，再 1 步进 accept。 -/
theorem leftHome_run (l : List (Option Bool)) (h : Option Bool) (r : List (Option Bool))
    (hnb : NoBlank l) (hne : h ≠ none) :
    (leftHomeTM.run (l.length + 2) ⟨(0 : Fin 3), l, h, r⟩).state = 1 := by
  rw [show l.length + 2 = (l.length + 1) + 1 from rfl]
  rw [TM.run_add, leftHome_go l h r hnb hne]
  simp [TM.run, TM.step, TM.halted, leftHomeTM, TM.move]

/-- **空间**：跑完的「已记录宽度」= `|l| + 1 + |r|`（比出发时多 1 格：那格新空白）。 -/
theorem leftHome_width (l : List (Option Bool)) (h : Option Bool) (r : List (Option Bool))
    (hnb : NoBlank l) (hne : h ≠ none) :
    PvsNP.UniversalSim.Cfg.width (leftHomeTM.run (l.length + 2) ⟨(0 : Fin 3), l, h, r⟩)
      = l.length + 1 + r.length := by
  rw [show l.length + 2 = (l.length + 1) + 1 from rfl]
  rw [TM.run_add, leftHome_go l h r hnb hne]
  have h1 : leftHomeTM.step ⟨(0 : Fin 3), [], none, l.reverse ++ h :: r⟩
      = ⟨(1 : Fin 3), [], none, l.reverse ++ h :: r⟩ := by
    simp [TM.step, TM.halted, leftHomeTM, TM.move]
  rw [show leftHomeTM.run 1 ⟨(0 : Fin 3), [], none, l.reverse ++ h :: r⟩
        = leftHomeTM.step ⟨(0 : Fin 3), [], none, l.reverse ++ h :: r⟩ from rfl, h1]
  simp [PvsNP.UniversalSim.Cfg.width, List.length_reverse]
  omega

/-! ### §6.2 `eraseTM`：K = 3，向右擦净（擦成空白），撞空白停 -/

def eraseTM : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun q a =>
    if (q : ℕ) = 0 then
      match a with
      | none => (1, none, Dir.stay)
      | some _ => (0, none, Dir.right)
    else (q, a, Dir.stay)

/-- 擦 `|w|+1` 格（每格一步，写空白），再 1 步撞空白停 —— 共 `|w|+2` 步。 -/
theorem erase_go : ∀ (l0 : List (Option Bool)) (h : Option Bool) (w : List (Option Bool))
    (r : List (Option Bool)), h ≠ none → NoBlank w →
    eraseTM.run (w.length + 2) ⟨(0 : Fin 3), l0, h, w ++ none :: r⟩
      = ⟨(1 : Fin 3), List.replicate (w.length + 1) none ++ l0, none, r⟩
  | l0, h, [], r, hne, _ => by
      cases h with
      | none => exact absurd rfl hne
      | some c => simp [TM.run, TM.step, TM.halted, eraseTM, TM.move]
  | l0, h, b :: w', r, hne, hnb => by
      have hb : b ≠ none := hnb.head
      rw [show (b :: w').length + 2 = (w'.length + 2) + 1 from rfl]
      rw [show eraseTM.run ((w'.length + 2) + 1) ⟨(0 : Fin 3), l0, h, b :: w' ++ none :: r⟩
            = eraseTM.run (w'.length + 2)
                (eraseTM.step ⟨(0 : Fin 3), l0, h, b :: w' ++ none :: r⟩) from rfl]
      rw [show eraseTM.step ⟨(0 : Fin 3), l0, h, b :: w' ++ none :: r⟩
            = ⟨(0 : Fin 3), none :: l0, b, w' ++ none :: r⟩ from by
            cases h with
            | none => exact absurd rfl hne
            | some c => simp [TM.step, TM.halted, eraseTM, TM.move]]
      rw [erase_go (none :: l0) b w' r hb hnb.tail]
      rw [show (b :: w').length + 1 = w'.length + 1 + 1 from rfl]
      rw [replicate_cons_append]

/-- **空间**：擦净后「已记录宽度」= `|l0| + |w| + 2 + |r|`（一格都没多记）。 -/
theorem erase_width (l0 : List (Option Bool)) (h : Option Bool) (w : List (Option Bool))
    (r : List (Option Bool)) (hne : h ≠ none) (hnb : NoBlank w) :
    PvsNP.UniversalSim.Cfg.width (eraseTM.run (w.length + 2) ⟨(0 : Fin 3), l0, h, w ++ none :: r⟩)
      = w.length + 1 + l0.length + r.length := by
  rw [erase_go l0 h w r hne hnb]
  simp [PvsNP.UniversalSim.Cfg.width, List.length_replicate]

/-! ### §6.3 `rightHomeTM`：K = 3，右走到空白 -/

def rightHomeTM : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun q a =>
    if (q : ℕ) = 0 then
      match a with
      | none => (1, none, Dir.stay)
      | some b => (0, some b, Dir.right)
    else (q, a, Dir.stay)

/-- 右走 `|r|+1` 步：头落在空白上，`r` 原样进左带（不写坏任何格）。 -/
theorem rightHome_go : ∀ (r : List (Option Bool)) (h : Option Bool) (l : List (Option Bool)),
    h ≠ none → NoBlank r →
    rightHomeTM.run (r.length + 1) ⟨(0 : Fin 3), l, h, r⟩
      = ⟨(0 : Fin 3), r.reverse ++ h :: l, none, []⟩
  | [], h, l, hne, _ => by
      cases h with
      | none => exact absurd rfl hne
      | some c => simp [TM.run, TM.step, TM.halted, rightHomeTM, TM.move]
  | b :: r', h, l, hne, hnb => by
      have hb : b ≠ none := hnb.head
      rw [show (b :: r').length + 1 = (r'.length + 1) + 1 from rfl]
      rw [show rightHomeTM.run ((r'.length + 1) + 1) ⟨(0 : Fin 3), l, h, b :: r'⟩
            = rightHomeTM.run (r'.length + 1)
                (rightHomeTM.step ⟨(0 : Fin 3), l, h, b :: r'⟩) from rfl]
      rw [show rightHomeTM.step ⟨(0 : Fin 3), l, h, b :: r'⟩
            = ⟨(0 : Fin 3), h :: l, b, r'⟩ from by
            cases h with
            | none => exact absurd rfl hne
            | some c => simp [TM.step, TM.halted, rightHomeTM, TM.move]]
      rw [rightHome_go r' b (h :: l) hb hnb.tail]
      simp [List.reverse_cons, List.append_assoc]

/-- **精确步数 = `|r| + 2`**。 -/
theorem rightHome_run (r : List (Option Bool)) (h : Option Bool) (l : List (Option Bool))
    (hnb : NoBlank r) (hne : h ≠ none) :
    (rightHomeTM.run (r.length + 2) ⟨(0 : Fin 3), l, h, r⟩).state = 1 := by
  rw [show r.length + 2 = (r.length + 1) + 1 from rfl]
  rw [TM.run_add, rightHome_go r h l hne hnb]
  simp [TM.run, TM.step, TM.halted, rightHomeTM, TM.move]

/-! ### §6.4 `writeOneTM s`：K = 3，写一格 `s` 并右移（取指协议里「写符号」的最小动作） -/

def writeOneTM (s : Option Bool) : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun q a => if (q : ℕ) = 0 then (1, s, Dir.right) else (q, a, Dir.stay)

/-- 一格一步：写 `s` 进左带，进 accept。 -/
theorem writeOne_run (s : Option Bool) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) :
    ((writeOneTM s).run 1 ⟨(0 : Fin 3), l, a, r⟩).left = s :: l ∧
    ((writeOneTM s).run 1 ⟨(0 : Fin 3), l, a, r⟩).state = 1 := by
  constructor <;> (cases r <;> simp [TM.run, TM.step, TM.halted, writeOneTM, TM.move])

/-! ## §7 账本：码长 / 取指步数 / 空间（常数写清）

取指协议（第 2 段落地）的走带账：
* 每一格码 **2 步**（去一趟、回一趟；协议不标记，只来回数格）；
* 每一行开头多 **1 步**（跨过行前缀 `U(m)`）；
所以走到第 `q` 行第 `a` 项之前的那段码，代价 `≤ 3 × 码长`。 -/

/-- 本行前缀 + 本行前 `a` 项的格数（`rows` 的第一行）。 -/
def rowPrefix (a : ℕ) (rows : List (List Ent)) : ℕ :=
  match rows with
  | [] => 0
  | row :: _ => (encU row.length).length + (((row.take a).map encEnt).flatten).length

/-- 目标项之前的码格数（头部 + 前 `q` 行 + 本行前缀 + 本行前 `a` 项）。 -/
def prefixCells (c : Code) (q a : ℕ) : ℕ :=
  ((c.header.map encU).flatten).length
    + (((c.rows.take q).map encRow).flatten).length
    + rowPrefix a (c.rows.drop q)

/-- `take` 只减不增（对 `map`+`flatten` 的长度）。 -/
theorem length_flatten_take_le {α β : Type} (f : α → List β) :
    ∀ (l : List α) (k : ℕ), (((l.take k).map f).flatten).length ≤ ((l.map f).flatten).length
  | [], k => by simp
  | x :: xs, 0 => by simp
  | x :: xs, k + 1 => by
      rw [List.take_succ_cons, List.map_cons, List.flatten_cons, List.map_cons, List.flatten_cons,
        List.length_append, List.length_append]
      have h := length_flatten_take_le f xs k
      omega

/-- 行前缀 ≤ 该行占的格数。 -/
theorem rowPrefix_le (a : ℕ) (rows : List (List Ent)) :
    rowPrefix a rows ≤ ((rows.map encRow).flatten).length := by
  cases rows with
  | nil => simp [rowPrefix]
  | cons row rest =>
      show (encU row.length).length + (((row.take a).map encEnt).flatten).length
        ≤ (((encRow row) :: rest.map encRow).flatten).length
      rw [List.flatten_cons, List.length_append, encRow, List.length_append]
      have h2 := length_flatten_take_le encEnt row a
      omega

/-- **前缀格数 ≤ 码长**。 -/
theorem prefixCells_le (c : Code) (q a : ℕ) : prefixCells c q a ≤ (encCode c).length := by
  have hsplit : ((c.rows.map encRow).flatten)
      = (((c.rows.take q).map encRow).flatten) ++ (((c.rows.drop q).map encRow).flatten) := by
    conv_lhs => rw [← List.take_append_drop q c.rows]
    rw [List.map_append, List.flatten_append]
  unfold prefixCells encCode
  rw [hsplit, List.length_append, List.length_append]
  have h1 := length_flatten_take_le encRow c.rows q
  have h2 := rowPrefix_le a (c.rows.drop q)
  omega

/-- **取指步数账本**：每格 2 步 + 每行 1 步。 -/
def fetchSteps (c : Code) (q a : ℕ) : ℕ := 2 * prefixCells c q a + (q + 1)

/-- **线性**：取指步数 `≤ 2 × 码长 + k + 1`。 -/
theorem fetchSteps_le (c : Code) (q a : ℕ) (hq : q ≤ c.rows.length) :
    fetchSteps c q a ≤ 2 * (encCode c).length + c.rows.length + 1 := by
  unfold fetchSteps
  have := prefixCells_le c q a
  omega

/-- **空间**：状态块 `≤ k+1` 格 + 2 个空白界 + 码区 —— 峰值 `≤ 码长 + k + 4`。 -/
def spaceNeed (c : Code) : ℕ := (encCode c).length + c.k + 4

theorem spaceNeed_le (c : Code) (h : c.k ≤ (encCode c).length) :
    spaceNeed c ≤ 2 * (encCode c).length + 4 := by
  unfold spaceNeed; omega

/-! ### §7.1 码长的多项式上界（常数写清） -/

/-- 一串等长上界的拼接。 -/
theorem length_flatten_map_le {α β : Type} (f : α → List β) (B : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, (f x).length ≤ B) → ((l.map f).flatten).length ≤ l.length * B
  | [], _ => by simp
  | x :: xs, h => by
      rw [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      have h1 : (f x).length ≤ B := h x (by simp)
      have h2 : ((xs.map f).flatten).length ≤ xs.length * B :=
        length_flatten_map_le f B xs (fun y hy => h y (by simp [hy]))
      have h3 : (xs.length + 1) * B = B + xs.length * B := by rw [Nat.succ_mul]; omega
      omega

theorem dirCode_le_two (d : Dir) : dirCode d ≤ 2 := by cases d <;> simp [dirCode]

/-- `δ` 取出的表项各字段都在界内。 -/
theorem entryOf_bounds {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m) :
    (entryOf M q a).dst < k ∧ (entryOf M q a).sym < m ∧ (entryOf M q a).dir ≤ 2 :=
  ⟨(M.δ q a).1.isLt, (M.δ q a).2.1.isLt, dirCode_le_two _⟩

/-- 表项码长 ≤ `k + m + 6`。 -/
theorem encEnt_length_le {e : Ent} {k m : ℕ} (h1 : e.dst < k) (h2 : e.sym < m) (h3 : e.dir ≤ 2) :
    (encEnt e).length ≤ k + m + 6 := by
  rw [encEnt_length]; omega

/-- 行码长 ≤ `m + 1 + m(k+m+6)`。 -/
theorem encRow_length_le {k m : ℕ} (row : List Ent) (hlen : row.length = m)
    (hb : ∀ e ∈ row, e.dst < k ∧ e.sym < m ∧ e.dir ≤ 2) :
    (encRow row).length ≤ m + 2 + m * (k + m + 6) := by
  rw [encRow, List.length_append]
  have h1 : (encU row.length).length ≤ m + 2 := by rw [encU_length]; omega
  have h2 : ((row.map encEnt).flatten).length ≤ m * (k + m + 6) := by
    have h := length_flatten_map_le encEnt (k + m + 6) row
      (fun e he => encEnt_length_le (hb e he).1 (hb e he).2.1 (hb e he).2.2)
    rw [hlen] at h
    exact h
  omega

/-- **码长多项式上界**：`|encCode (codeOf M)| ≤ 8(k+m+2) + k(m+2) + km(k+m+6)`。 -/
theorem codeLen_le {k m : ℕ} (M : TM (Fin k) (Fin m)) :
    (encCode (codeOf M)).length ≤ 8 * (k + m + 2) + k * (m + 2 + m * (k + m + 6)) := by
  have hst : (M.start : ℕ) < k := M.start.isLt
  have hac : (M.accept : ℕ) < k := M.accept.isLt
  have hrj : (M.reject : ℕ) < k := M.reject.isLt
  have hbl : (M.blank : ℕ) < m := M.blank.isLt
  have hi0 : (M.inp false : ℕ) < m := (M.inp false).isLt
  have hi1 : (M.inp true : ℕ) < m := (M.inp true).isLt
  have hhdr : ((Code.header (codeOf M)).map encU).flatten.length ≤ 8 * (k + m + 2) := by
    have hlen : (Code.header (codeOf M)).length = 8 := rfl
    have h := length_flatten_map_le encU (k + m + 2) (Code.header (codeOf M)) ?_
    · rw [hlen] at h; exact h
    · intro x hx
      simp only [Code.header, List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [encU_length]
      rcases hx with h | h | h | h | h | h | h | h <;> rw [h] <;> simp [codeOf] <;> omega
  have hrows : ((List.map encRow (codeOf M).rows).flatten).length
      ≤ k * (m + 2 + m * (k + m + 6)) := by
    have h := length_flatten_map_le encRow (m + 2 + m * (k + m + 6)) (codeOf M).rows ?_
    · have hlen : (codeOf M).rows.length = k := List.length_ofFn
      rwa [hlen] at h
    · intro row hrow
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hrow
      refine encRow_length_le _ List.length_ofFn ?_
      intro e he
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp he
      exact entryOf_bounds M q a
  rw [encCode, List.length_append]
  omega


end UnivFinS1
end PvsNP

/-! ## §8 公理白名单核对 -/

#print axioms PvsNP.UnivFinS1.readU_encU
#print axioms PvsNP.UnivFinS1.readEnts_flatten
#print axioms PvsNP.UnivFinS1.readRows_flatten
#print axioms PvsNP.UnivFinS1.readN_flatten
#print axioms PvsNP.UnivFinS1.decode_encCode
#print axioms PvsNP.UnivFinS1.fetchDelta_codeOf
#print axioms PvsNP.UnivFinS1.readState_writeState
#print axioms PvsNP.UnivFinS1.writeState_writeState
#print axioms PvsNP.UnivFinS1.leftHome_go
#print axioms PvsNP.UnivFinS1.leftHome_run
#print axioms PvsNP.UnivFinS1.leftHome_width
#print axioms PvsNP.UnivFinS1.erase_go
#print axioms PvsNP.UnivFinS1.erase_width
#print axioms PvsNP.UnivFinS1.rightHome_go
#print axioms PvsNP.UnivFinS1.rightHome_run
#print axioms PvsNP.UnivFinS1.writeOne_run
#print axioms PvsNP.UnivFinS1.prefixCells_le
#print axioms PvsNP.UnivFinS1.fetchSteps_le
#print axioms PvsNP.UnivFinS1.codeLen_le
