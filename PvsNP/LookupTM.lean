import PvsNP.CodeCodec

/-!
# T2 · 查表机（线性扫表，零算术）

带子格式（`ΓL = Fin 6`）：`z = 0` 空白／段终止符、`o = 1` 一元记号、`s = 2` 区域分隔符、
`x = 3`（`o` 的已处理记号）、`w = 4`（`z` 的已处理记号）。

带子从左到右：

```
o^(i+1)  s  <表：每项三段 o^(a+1) z o^(b+1) z o^(c+1) z>  s  rest
```

（`i` 是要查的下标，一元段一律 `o^(n+1) z`，与 `CodeBits.unary` 同规约，所以每段非空、
每段都以 `o` 开头。）

机器纯计数（无除法、无乘法）：

1. `pos`：读头在最右一个未消耗的 `o` 上，涂成 `x`，右行
2. `goSep`：右行跨过已消耗串，撞 `s` 跨过去
3. `readGo_*`（右行跨过整段已标记前缀 `x`/`w`）
4. `sk3 → sk2 → sk1`：把接下来一整项（三段）涂记（`o→x`、`z→w`）
5. `back`：左行回到 `s`；`home`：左行跨过已消耗的 `x` 串
6. 消耗完 `i` 个之后：`readGo` 右行跨过全部标记，停在**第 i 项第一格**

主定理见文件末：`lookup_scan`（读头停在第 i 项首格）。
（解出的三元组正是 `d.δ q g`）。判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace Lookup

/-! ## 1. 字母表与一元段 -/

abbrev ΓL := Fin 7

def z : ΓL := 0
def o : ΓL := 1
def s : ΓL := 2
def x : ΓL := 3
def w : ΓL := 4
/-- 第二个标记（20:3x 加）：写格时源与目的各要一个指针。 -/
def y : ΓL := 5
/-- 第三个标记（21:1x 加）：比较两段一元时，两个游标要同时在带上。 -/
def t : ΓL := 6

/-- 一元段 `1^(n+1) 0`（本文件符号：`o^(n+1) z`）。 -/
def encU (n : ℕ) : List ΓL := List.replicate (n + 1) o ++ [z]

theorem encU_eq (n : ℕ) : encU n = o :: (List.replicate n o ++ [z]) := by
  simp [encU, List.replicate_succ]

theorem encU_ne_nil (n : ℕ) : encU n ≠ [] := by
  simp [encU]

/-- 数一元段里 `o` 的个数。 -/
def decUC : List ΓL → Option (ℕ × List ΓL)
  | [] => none
  | c :: r =>
    if c = o then (decUC r).map (fun p => (p.1 + 1, p.2))
    else if c = z then some (0, r) else none

/-- 读一段一元（`o^(n+1) z` → `n`）。 -/
def decU (l : List ΓL) : Option (ℕ × List ΓL) :=
  (decUC l).map (fun p => (p.1 - 1, p.2))

theorem decUC_encU : ∀ (n : ℕ) (r : List ΓL), decUC (encU n ++ r) = some (n + 1, r)
  | 0, r => by simp [encU, decUC, z, o]
  | n + 1, r => by
    have h : encU (n + 1) ++ r = o :: (encU n ++ r) := by
      rw [encU_eq]
      simp [encU_eq, List.replicate_succ]
    rw [h]
    simp [decUC, o, z, decUC_encU n r]

/-- **往返**：读 `encU n` 得 `(n, 剩下的)`。 -/
theorem decU_encU (n : ℕ) (r : List ΓL) : decU (encU n ++ r) = some (n, r) := by
  simp [decU, decUC_encU]

/-- **一元段注入**。 -/
theorem encU_inj {a b : ℕ} {r r' : List ΓL} (h : encU a ++ r = encU b ++ r') :
    a = b ∧ r = r' := by
  have hh : decU (encU a ++ r) = decU (encU b ++ r') := congrArg decU h
  rw [decU_encU, decU_encU] at hh
  exact Prod.mk.injEq a r b r' ▸ Option.some.inj hh

/-! ## 2. 涂记（`o→x`、`z→w`） -/

def markOne : ΓL → ΓL := fun c => if c = o then x else if c = z then w else c

def markL (l : List ΓL) : List ΓL := l.map markOne

theorem markL_append (l l' : List ΓL) : markL (l ++ l') = markL l ++ markL l' :=
  List.map_append

theorem markL_encU (n : ℕ) : markL (encU n) = List.replicate (n + 1) x ++ [w] := by
  simp [markL, encU, markOne, List.map_append, List.map_replicate, x, w, o, z]

theorem markOne_eq {c : ΓL} (h : c = o ∨ c = z) : markOne c = x ∨ markOne c = w := by
  rcases h with rfl | rfl
  · exact Or.inl (by simp [markOne, x, o, z])
  · exact Or.inr (by simp [markOne, w, o, z])

theorem mem_markL {l : List ΓL} (h : ∀ c ∈ l, c = o ∨ c = z) :
    ∀ c ∈ markL l, c = x ∨ c = w := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact markOne_eq (h c₀ hc₀)

/-! ## 3. 表段 -/

/-- 表项。 -/
abbrev Ent := ℕ × ℕ × ℕ

/-- 一项 = 三段一元。 -/
def entU (p : Ent) : List ΓL := encU p.1 ++ (encU p.2.1 ++ encU p.2.2)

/-- 一项去掉首格（首格恒为 `o`）。 -/
def entBody (p : Ent) : List ΓL :=
  List.replicate p.1 o ++ [z] ++ encU p.2.1 ++ encU p.2.2

theorem entU_eq (p : Ent) : entU p = o :: entBody p := by
  obtain ⟨a, b, c⟩ := p
  simp [entU, entBody, encU, List.append_assoc, List.replicate_succ]

/-- 整张表。 -/
def tabU (l : List Ent) : List ΓL := (l.map entU).flatten

theorem tabU_nil : tabU [] = [] := rfl

theorem tabU_cons (p : Ent) (ps : List Ent) : tabU (p :: ps) = entU p ++ tabU ps := by
  simp [tabU]

theorem tabU_append (l l' : List Ent) : tabU (l ++ l') = tabU l ++ tabU l' := by
  simp [tabU, List.map_append, List.flatten_append]

/-- 「每个格子都是 `o` 或 `z`」。 -/
def Oz (l : List ΓL) : Prop := ∀ c ∈ l, c = o ∨ c = z

theorem oz_cons {a : ΓL} {l : List ΓL} (ha : a = o ∨ a = z) (hl : Oz l) :
    Oz (a :: l) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ha
  · exact hl c hc

theorem oz_append {l l' : List ΓL} (h : Oz l) (h' : Oz l') : Oz (l ++ l') := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c hc
  · exact h' c hc

theorem oz_replicate_o (n : ℕ) : Oz (List.replicate n o) := by
  intro c hc
  obtain ⟨-, rfl⟩ := List.mem_replicate.mp hc
  exact Or.inl rfl

theorem oz_z : Oz ([z] : List ΓL) := by
  intro c hc
  simp only [List.mem_singleton] at hc
  exact Or.inr hc

theorem oz_encU (n : ℕ) : Oz (encU n) := by
  rw [encU]
  exact oz_append (oz_replicate_o (n + 1)) oz_z

theorem oz_entU (p : Ent) : Oz (entU p) := by
  rw [entU]
  exact oz_append (oz_encU p.1) (oz_append (oz_encU p.2.1) (oz_encU p.2.2))

theorem oz_tabU (t : List Ent) : Oz (tabU t) := by
  intro c hc
  have hc' : c ∈ (t.map entU).flatten := hc
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc'
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hl
  exact oz_entU p c hcl

theorem mem_markL' (t : List Ent) : ∀ c ∈ markL (tabU t), c = x ∨ c = w :=
  mem_markL (oz_tabU t)

/-- 跳过一个一元段（到第一个 `z` 之后）。 -/
def segRest : List ΓL → List ΓL
  | [] => []
  | c :: r => if c = z then r else segRest r

theorem segRest_encU (n : ℕ) (r : List ΓL) : segRest (encU n ++ r) = r := by
  induction n with
  | zero => simp [encU, segRest, z, o]
  | succ n ih =>
    have h : encU (n + 1) ++ r = o :: (encU n ++ r) := by
      rw [encU_eq]
      simp [encU_eq, List.replicate_succ]
    rw [h]
    simp [segRest, o, z, ih]

/-- 跳过 `n` 段。 -/
def skipSegs : ℕ → List ΓL → List ΓL
  | 0, l => l
  | n + 1, l => skipSegs n (segRest l)

theorem skipSegs_add (a b : ℕ) (l : List ΓL) :
    skipSegs (a + b) l = skipSegs a (skipSegs b l) := by
  induction b generalizing l with
  | zero => simp [skipSegs]
  | succ b ih => rw [Nat.add_succ, skipSegs, ih]; rfl

theorem skipSegs_nil (n : ℕ) : skipSegs n ([] : List ΓL) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [skipSegs, segRest, ih]

theorem skipSegs_entU (p : Ent) (r : List ΓL) : skipSegs 3 (entU p ++ r) = r := by
  obtain ⟨a, b, c⟩ := p
  show skipSegs 3 (encU a ++ (encU b ++ encU c) ++ r) = r
  rw [show encU a ++ (encU b ++ encU c) ++ r = encU a ++ (encU b ++ (encU c ++ r)) from by
    simp [List.append_assoc]]
  simp only [skipSegs, segRest_encU]

theorem skipSegs_tabU (n : ℕ) (t : List Ent) :
    skipSegs (3 * n) (tabU t) = tabU (List.drop n t) := by
  induction n generalizing t with
  | zero => simp [skipSegs]
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 3 from by ring, skipSegs_add]
    cases t with
    | nil => simp [tabU, skipSegs_nil]
    | cons p ps =>
      rw [tabU_cons, skipSegs_entU, ih]
      simp

/-- 从表串里解出第 `n` 项。 -/
def entAt (n : ℕ) (t : List Ent) : Option Ent :=
  match decU (skipSegs (3 * n) (tabU t)) with
  | none => none
  | some (a, r₁) =>
    match decU r₁ with
    | none => none
    | some (b, r₂) =>
      match decU r₂ with
      | none => none
      | some (c, _) => some (a, b, c)

theorem entAt_tabU (n : ℕ) (t : List Ent) : entAt n t = t[n]? := by
  rw [entAt, skipSegs_tabU]
  by_cases hlt : n < t.length
  · rw [List.getElem?_eq_getElem hlt, List.drop_eq_getElem_cons hlt, tabU_cons]
    obtain ⟨a, b, c⟩ := t[n]
    show (match decU (encU a ++ (encU b ++ encU c) ++ tabU (List.drop (n + 1) t)) with
      | none => none
      | some (a', r₁) =>
        match decU r₁ with
        | none => none
        | some (b', r₂) =>
          match decU r₂ with
          | none => none
          | some (c', _) => some (a', b', c')) = some (a, b, c)
    rw [show encU a ++ (encU b ++ encU c) ++ tabU (List.drop (n + 1) t)
        = encU a ++ (encU b ++ (encU c ++ tabU (List.drop (n + 1) t))) from by
      simp [List.append_assoc]]
    simp only [decU_encU]
  · have hle : t.length ≤ n := Nat.le_of_not_lt hlt
    rw [List.getElem?_eq_none hle, List.drop_eq_nil_of_le hle]
    simp [tabU, decU, decUC]

/-- 三项解成 `(a, b, c)`。 -/
def decEnt (l : List ΓL) : Option Ent :=
  match decU l with
  | none => none
  | some (a, r₁) =>
    match decU r₁ with
    | none => none
    | some (b, r₂) =>
      match decU r₂ with
      | none => none
      | some (c, _) => some (a, b, c)

theorem decEnt_entU (p : Ent) (r : List ΓL) : decEnt (entU p ++ r) = some p := by
  obtain ⟨a, b, c⟩ := p
  show decEnt (encU a ++ (encU b ++ encU c) ++ r) = some (a, b, c)
  rw [show encU a ++ (encU b ++ encU c) ++ r = encU a ++ (encU b ++ (encU c ++ r)) from by
    simp [List.append_assoc]]
  simp [decEnt, decU_encU]



/-! ## 4. 查表机 -/

/-- 状态集。`pos` 定位计数器、`goSep` 右行到条目首格、`sk3/sk2/sk1` 涂记三段、
`back`/`home` 回程、`readGo` 越过全部标记、`found` 完成。 -/
inductive LQ
  | pos | goSep | sk3 | sk2 | sk1 | back | home | readGo | found | halt
  deriving DecidableEq

def lookupTM : TM LQ ΓL where
  start := .pos
  accept := .halt
  reject := .halt
  blank := z
  inp := fun b => if b then o else z
  δ := fun q g =>
    match q with
    | .pos => if g = o then (.goSep, x, .right) else (.readGo, g, .right)
    | .goSep => if g = o then (.sk3, o, .stay) else (.goSep, g, .right)
    | .sk3 => if g = o then (.sk3, x, .right) else if g = z then (.sk2, w, .right) else (.sk3, g, .right)
    | .sk2 => if g = o then (.sk2, x, .right) else if g = z then (.sk1, w, .right) else (.sk2, g, .right)
    | .sk1 => if g = o then (.sk1, x, .right) else if g = z then (.back, w, .right) else (.sk1, g, .right)
    | .back => if g = s then (.home, s, .left) else (.back, g, .left)
    | .home => if g = x then (.home, x, .left) else if g = s then (.home, s, .left)
               else if g = o then (.pos, o, .stay) else (.readGo, g, .right)
    | .readGo => if g = o then (.found, o, .stay) else (.readGo, g, .right)
    | .found => (.found, g, .stay)
    | .halt => (.halt, g, .stay)

/-- 单步（非停机状态）。 -/
theorem step_run (st : LQ) (hst : st ≠ .halt) (l : List ΓL) (a : ΓL) (r : List ΓL)
    (q' : LQ) (a' : ΓL) (dd : Dir) (h : lookupTM.δ st a = (q', a', dd)) :
    lookupTM.run 1 ⟨st, l, a, r⟩ = lookupTM.move q' l a' r dd := by
  have hh : ¬ lookupTM.halted ⟨st, l, a, r⟩ := by
    show ¬(st = LQ.halt ∨ st = LQ.halt)
    simp [hst]
  have hstep : lookupTM.step ⟨st, l, a, r⟩ = lookupTM.move q' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show lookupTM.run 1 ⟨st, l, a, r⟩ = lookupTM.step ⟨st, l, a, r⟩ from rfl, hstep]

/-! ### 4.1 单步引理 -/

theorem st_pos_o (L : List ΓL) (b : ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.pos, L, o, b :: R⟩ = ⟨.goSep, x :: L, b, R⟩ := by
  rw [step_run .pos (by decide) L o (b :: R) .goSep x Dir.right (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_pos_ns (L : List ΓL) (a : ΓL) (b : ΓL) (R : List ΓL) (ha : a ≠ o) :
    lookupTM.run 1 ⟨.pos, L, a, b :: R⟩ = ⟨.readGo, a :: L, b, R⟩ := by
  rw [step_run .pos (by decide) L a (b :: R) .readGo a Dir.right (by simp [lookupTM, ha] <;> decide)]
  simp [TM.move]

theorem st_goSep_o (L : List ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.goSep, L, o, R⟩ = ⟨.sk3, L, o, R⟩ := by
  rw [step_run .goSep (by decide) L o R .sk3 o Dir.stay (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_goSep_ns (L : List ΓL) (a : ΓL) (b : ΓL) (R : List ΓL) (ha : a ≠ o) :
    lookupTM.run 1 ⟨.goSep, L, a, b :: R⟩ = ⟨.goSep, a :: L, b, R⟩ := by
  rw [step_run .goSep (by decide) L a (b :: R) .goSep a Dir.right (by simp [lookupTM, ha] <;> decide)]
  simp [TM.move]

theorem st_sk3_o (L : List ΓL) (b : ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.sk3, L, o, b :: R⟩ = ⟨.sk3, x :: L, b, R⟩ := by
  rw [step_run .sk3 (by decide) L o (b :: R) .sk3 x Dir.right (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_sk3_z (L : List ΓL) (b : ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.sk3, L, z, b :: R⟩ = ⟨.sk2, w :: L, b, R⟩ := by
  rw [step_run .sk3 (by decide) L z (b :: R) .sk2 w Dir.right (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_sk2_o (L : List ΓL) (b : ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.sk2, L, o, b :: R⟩ = ⟨.sk2, x :: L, b, R⟩ := by
  rw [step_run .sk2 (by decide) L o (b :: R) .sk2 x Dir.right (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_sk2_z (L : List ΓL) (b : ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.sk2, L, z, b :: R⟩ = ⟨.sk1, w :: L, b, R⟩ := by
  rw [step_run .sk2 (by decide) L z (b :: R) .sk1 w Dir.right (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_sk1_o (L : List ΓL) (b : ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.sk1, L, o, b :: R⟩ = ⟨.sk1, x :: L, b, R⟩ := by
  rw [step_run .sk1 (by decide) L o (b :: R) .sk1 x Dir.right (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_sk1_z (L : List ΓL) (b : ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.sk1, L, z, b :: R⟩ = ⟨.back, w :: L, b, R⟩ := by
  rw [step_run .sk1 (by decide) L z (b :: R) .back w Dir.right (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_back_ns (c : ΓL) (L : List ΓL) (a : ΓL) (R : List ΓL) (ha : a ≠ s) :
    lookupTM.run 1 ⟨.back, c :: L, a, R⟩ = ⟨.back, L, c, a :: R⟩ := by
  rw [step_run .back (by decide) (c :: L) a R .back a Dir.left (by simp [lookupTM, ha] <;> decide)]
  simp [TM.move]

theorem st_back_s (c : ΓL) (L : List ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.back, c :: L, s, R⟩ = ⟨.home, L, c, s :: R⟩ := by
  rw [step_run .back (by decide) (c :: L) s R .home s Dir.left (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_home_x (c : ΓL) (L : List ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.home, c :: L, x, R⟩ = ⟨.home, L, c, x :: R⟩ := by
  rw [step_run .home (by decide) (c :: L) x R .home x Dir.left (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_home_s (c : ΓL) (L : List ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.home, c :: L, s, R⟩ = ⟨.home, L, c, s :: R⟩ := by
  rw [step_run .home (by decide) (c :: L) s R .home s Dir.left (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_home_o (L : List ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.home, L, o, R⟩ = ⟨.pos, L, o, R⟩ := by
  rw [step_run .home (by decide) L o R .pos o Dir.stay (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_home_z (L : List ΓL) (b : ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.home, L, z, b :: R⟩ = ⟨.readGo, z :: L, b, R⟩ := by
  rw [step_run .home (by decide) L z (b :: R) .readGo z Dir.right (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_readGo_o (L : List ΓL) (R : List ΓL) :
    lookupTM.run 1 ⟨.readGo, L, o, R⟩ = ⟨.found, L, o, R⟩ := by
  rw [step_run .readGo (by decide) L o R .found o Dir.stay (by simp [lookupTM] <;> decide)]
  simp [TM.move]

theorem st_readGo_ns (L : List ΓL) (a : ΓL) (b : ΓL) (R : List ΓL) (ha : a ≠ o) :
    lookupTM.run 1 ⟨.readGo, L, a, b :: R⟩ = ⟨.readGo, a :: L, b, R⟩ := by
  rw [step_run .readGo (by decide) L a (b :: R) .readGo a Dir.right (by simp [lookupTM, ha] <;> decide)]
  simp [TM.move]


/-! ## 5. 走带 / 涂记 / 回程 -/

/-- 组合两段运行。 -/
theorem run_trans {c₁ c₂ c₃ : Cfg LQ ΓL} (h₁ : ∃ N, lookupTM.run N c₁ = c₂)
    (h₂ : ∃ N, lookupTM.run N c₂ = c₃) : ∃ N, lookupTM.run N c₁ = c₃ := by
  obtain ⟨n₁, h₁⟩ := h₁
  obtain ⟨n₂, h₂⟩ := h₂
  exact ⟨n₁ + n₂, by rw [TM.run_add, h₁, h₂]⟩

/-- 「格子是 `x` 或 `w`」。 -/
def Mark2 (l : List ΓL) : Prop := ∀ c ∈ l, c = x ∨ c = w

/-- 「格子是 `x`、`w` 或 `s`」。 -/
def Mark3 (l : List ΓL) : Prop := ∀ c ∈ l, c = x ∨ c = w ∨ c = s

theorem mark2_markL (pre : List Ent) : Mark2 (markL (tabU pre)) := mem_markL' pre

theorem mark2_ne_s {c : ΓL} (h : c = x ∨ c = w) : c ≠ s := by
  rintro rfl
  rcases h with h | h <;> exact absurd h (by decide)

theorem mark2_append {l l' : List ΓL} (h : Mark2 l) (h' : Mark2 l') : Mark2 (l ++ l') := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  exacts [h c hc, h' c hc]

theorem mark2_reverse {l : List ΓL} (h : Mark2 l) : Mark2 l.reverse := by
  intro c hc
  exact h c (List.mem_reverse.mp hc)

theorem mark3_of_mark2 {l : List ΓL} (h : Mark2 l) : Mark3 l := by
  intro c hc
  rcases h c hc with rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inl rfl)]

theorem mark3_append {l l' : List ΓL} (h : Mark3 l) (h' : Mark3 l') : Mark3 (l ++ l') := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  exacts [h c hc, h' c hc]

theorem mark3_replicate_x (n : ℕ) : Mark3 (List.replicate n x) := by
  intro c hc
  obtain ⟨-, rfl⟩ := List.mem_replicate.mp hc
  exact Or.inl rfl

theorem mark3_singleton_s : Mark3 ([s] : List ΓL) := by
  intro c hc
  simp only [List.mem_singleton] at hc
  exact Or.inr (Or.inr hc)

/-- 右行，停在第一个 `o` 上（不动）。 -/
theorem walk_right (st st' : LQ) (hst : st ≠ .halt)
    (hstep : ∀ c : ΓL, c ≠ o → lookupTM.δ st c = (st, c, Dir.right))
    (hstop : ∀ c : ΓL, ¬(c ≠ o) → lookupTM.δ st c = (st', c, Dir.stay)) :
    ∀ (l : List ΓL), (∀ c ∈ l, c ≠ o) → ∀ (L : List ΓL) (a : ΓL), a ≠ o →
      ∀ (b : ΓL) (R : List ΓL), ¬(b ≠ o) →
      ∃ N, lookupTM.run N ⟨st, L, a, l ++ b :: R⟩ = ⟨st', l.reverse ++ a :: L, b, R⟩ := by
  intro l
  induction l with
  | nil =>
    intro _ L a ha b R hb
    obtain rfl : b = o := by simpa using hb
    refine ⟨2, ?_⟩
    change lookupTM.run 1 (lookupTM.run 1 ⟨st, L, a, o :: R⟩) = ⟨st', a :: L, o, R⟩
    rw [step_run st hst L a (o :: R) st a Dir.right (hstep a ha)]
    change lookupTM.run 1 ⟨st, a :: L, o, R⟩ = ⟨st', a :: L, o, R⟩
    rw [step_run st hst (a :: L) o R st' o Dir.stay (hstop o (by simp))]
    rfl
  | cons c cs ih =>
    intro hcs L a ha b R hb
    obtain ⟨N, hN⟩ := ih (fun z hz => hcs z (List.mem_cons_of_mem c hz)) (a :: L) c
      (hcs c (List.mem_cons_self ..)) b R hb
    refine ⟨N + 1, ?_⟩
    change lookupTM.run N (lookupTM.run 1 ⟨st, L, a, c :: (cs ++ b :: R)⟩) =
      ⟨st', (c :: cs).reverse ++ a :: L, b, R⟩
    rw [step_run st hst L a (c :: (cs ++ b :: R)) st a Dir.right (hstep a ha)]
    change lookupTM.run N ⟨st, a :: L, c, cs ++ b :: R⟩ =
      ⟨st', (c :: cs).reverse ++ a :: L, b, R⟩
    rw [hN]
    simp [List.reverse_cons, List.append_assoc]

theorem mark3_ne_o {c : ΓL} (h : c = x ∨ c = w ∨ c = s) : c ≠ o := by
  rintro rfl
  rcases h with h | h | h <;> exact absurd h (by decide)

/-- `goSep`：越过整段 `x`/`w`/`s`，停在条目首格（`o`）。 -/
theorem goSep_walk (l : List ΓL) (hl : Mark3 l) (L : List ΓL) (a : ΓL)
    (ha : a = x ∨ a = w ∨ a = s) (b : ΓL) (R : List ΓL) (hb : b = o) :
    ∃ N, lookupTM.run N ⟨.goSep, L, a, l ++ b :: R⟩ = ⟨.sk3, l.reverse ++ a :: L, b, R⟩ := by
  subst hb
  refine walk_right .goSep .sk3 (by decide) ?_ ?_ l ?_ L a (mark3_ne_o ha) o R (by simp)
  · intro c hc
    simp [lookupTM, hc]
  · intro c hc
    simp only [ne_eq, not_not] at hc
    subst hc
    simp [lookupTM]
  · intro c hc
    exact mark3_ne_o (hl c hc)

/-- `readGo`：越过整段 `x`/`w`/`s`，停在条目首格（`o`）。 -/
theorem readGo_walk (l : List ΓL) (hl : Mark3 l) (L : List ΓL) (a : ΓL)
    (ha : a = x ∨ a = w ∨ a = s) (b : ΓL) (R : List ΓL) (hb : b = o) :
    ∃ N, lookupTM.run N ⟨.readGo, L, a, l ++ b :: R⟩ = ⟨.found, l.reverse ++ a :: L, b, R⟩ := by
  subst hb
  refine walk_right .readGo .found (by decide) ?_ ?_ l ?_ L a (mark3_ne_o ha) o R (by simp)
  · intro c hc
    simp [lookupTM, hc]
  · intro c hc
    simp only [ne_eq, not_not] at hc
    subst hc
    simp [lookupTM]
  · intro c hc
    exact mark3_ne_o (hl c hc)

/-- `back`：左行越过标记段，撞 `s` 再左移一格（`l` 按带子顺序）。 -/
theorem back_walk (c₀ : ΓL) (X : List ΓL) :
    ∀ (l : List ΓL), Mark2 l → ∀ (a : ΓL) (R : List ΓL), a ≠ s →
      ∃ N, lookupTM.run N ⟨.back, l ++ s :: c₀ :: X, a, R⟩
        = ⟨.home, X, c₀, s :: l.reverse ++ a :: R⟩ := by
  intro l
  induction l with
  | nil =>
    intro _ a R ha
    refine ⟨2, ?_⟩
    change lookupTM.run 1 (lookupTM.run 1 ⟨.back, s :: c₀ :: X, a, R⟩) = ⟨.home, X, c₀, s :: a :: R⟩
    rw [step_run .back (by decide) (s :: c₀ :: X) a R .back a Dir.left
      (by simp [lookupTM, ha])]
    change lookupTM.run 1 ⟨.back, c₀ :: X, s, a :: R⟩ = ⟨.home, X, c₀, s :: a :: R⟩
    rw [step_run .back (by decide) (c₀ :: X) s (a :: R) .home s Dir.left
      (by simp [lookupTM] <;> decide)]
    rfl
  | cons c cs ih =>
    intro hcs a R ha
    have hcs' : Mark2 cs := fun z hz => hcs z (List.mem_cons_of_mem c hz)
    have hc : c = x ∨ c = w := hcs c (List.mem_cons_self ..)
    obtain ⟨N, hN⟩ := ih hcs' c (a :: R) (mark2_ne_s hc)
    refine ⟨N + 1, ?_⟩
    change lookupTM.run N (lookupTM.run 1 ⟨.back, c :: (cs ++ s :: c₀ :: X), a, R⟩) =
      ⟨.home, X, c₀, s :: (c :: cs).reverse ++ a :: R⟩
    rw [step_run .back (by decide) (c :: (cs ++ s :: c₀ :: X)) a R .back a Dir.left
      (by simp [lookupTM, ha])]
    change lookupTM.run N ⟨.back, cs ++ s :: c₀ :: X, c, a :: R⟩ =
      ⟨.home, X, c₀, s :: (c :: cs).reverse ++ a :: R⟩
    rw [hN]
    simp [List.reverse_cons, List.append_assoc]

/-- `x` 串往右挪一格（`replicate j x ++ x :: T` 归一化用）。 -/
theorem replicate_x_cons (j : ℕ) (T : List ΓL) :
    List.replicate j x ++ x :: T = List.replicate (j + 1) x ++ T := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, ih]

/-- `home`：左行越过 `j` 个 `x`，停在最右一个未消耗的 `o` 上（回到 `pos`）。 -/
theorem home_pos (j m : ℕ) (T : List ΓL) :
    lookupTM.run (j + 2) ⟨.home, List.replicate j x ++ List.replicate (m + 1) o, x, T⟩
      = ⟨.pos, List.replicate m o, o, List.replicate (j + 1) x ++ T⟩ := by
  induction j generalizing T with
  | zero =>
    change lookupTM.run 2 ⟨.home, o :: List.replicate m o, x, T⟩
      = ⟨.pos, List.replicate m o, o, x :: T⟩
    change lookupTM.run 1 (lookupTM.run 1 ⟨.home, o :: List.replicate m o, x, T⟩) = _
    rw [step_run .home (by decide) (o :: List.replicate m o) x T .home x Dir.left
      (by simp [lookupTM] <;> decide)]
    change lookupTM.run 1 ⟨.home, List.replicate m o, o, x :: T⟩ = _
    rw [step_run .home (by decide) (List.replicate m o) o (x :: T) .pos o Dir.stay
      (by simp [lookupTM] <;> decide)]
    rfl
  | succ j ih =>
    change lookupTM.run (j + 2 + 1)
      ⟨.home, x :: (List.replicate j x ++ List.replicate (m + 1) o), x, T⟩ = _
    rw [show j + 2 + 1 = 1 + (j + 2) from by omega, TM.run_add,
      step_run .home (by decide) (x :: (List.replicate j x ++ List.replicate (m + 1) o)) x T
        .home x Dir.left (by simp [lookupTM] <;> decide)]
    change lookupTM.run (j + 2)
      ⟨.home, List.replicate j x ++ List.replicate (m + 1) o, x, x :: T⟩
      = ⟨.pos, List.replicate m o, o, List.replicate (j + 1 + 1) x ++ T⟩
    rw [ih (x :: T), replicate_x_cons]

/-- `home`：计数器耗尽，走到带子左端（空白）。 -/
theorem home_blank (j : ℕ) (T : List ΓL) :
    lookupTM.run (j + 2) ⟨.home, List.replicate j x, x, T⟩
      = ⟨.readGo, [z], x, List.replicate j x ++ T⟩ := by
  induction j generalizing T with
  | zero =>
    change lookupTM.run 2 ⟨.home, [], x, T⟩ = ⟨.readGo, [z], x, T⟩
    change lookupTM.run 1 (lookupTM.run 1 ⟨.home, [], x, T⟩) = _
    rw [step_run .home (by decide) [] x T .home x Dir.left (by simp [lookupTM] <;> decide)]
    change lookupTM.run 1 ⟨.home, [], z, x :: T⟩ = ⟨.readGo, [z], x, T⟩
    rw [step_run .home (by decide) [] z (x :: T) .readGo z Dir.right (by simp [lookupTM] <;> decide)]
    rfl
  | succ j ih =>
    change lookupTM.run (j + 2 + 1) ⟨.home, x :: List.replicate j x, x, T⟩ = _
    rw [show j + 2 + 1 = 1 + (j + 2) from by omega, TM.run_add,
      step_run .home (by decide) (x :: List.replicate j x) x T .home x Dir.left
        (by simp [lookupTM] <;> decide)]
    change lookupTM.run (j + 2) ⟨.home, List.replicate j x, x, x :: T⟩
      = ⟨.readGo, [z], x, List.replicate (j + 1) x ++ T⟩
    rw [ih (x :: T), replicate_x_cons]

/-- 涂记一段 `o^(j+1) z`。 -/
theorem markSeg (st st' : LQ) (hst : st ≠ .halt)
    (ho : lookupTM.δ st o = (st, x, Dir.right))
    (hz : lookupTM.δ st z = (st', w, Dir.right))
    (L : List ΓL) (j : ℕ) (b : ΓL) (R : List ΓL) :
    ∃ N, lookupTM.run N ⟨st, L, o, List.replicate j o ++ z :: b :: R⟩
      = ⟨st', (List.replicate (j + 1) x ++ [w]).reverse ++ L, b, R⟩ := by
  induction j generalizing L with
  | zero =>
    refine ⟨2, ?_⟩
    change lookupTM.run 1 (lookupTM.run 1 ⟨st, L, o, z :: b :: R⟩) = _
    rw [step_run st hst L o (z :: b :: R) st x Dir.right ho]
    change lookupTM.run 1 ⟨st, x :: L, z, b :: R⟩ = _
    rw [step_run st hst (x :: L) z (b :: R) st' w Dir.right hz]
    rfl
  | succ j ih =>
    obtain ⟨N, hN⟩ := ih (x :: L)
    refine ⟨N + 1, ?_⟩
    change lookupTM.run N (lookupTM.run 1 ⟨st, L, o, o :: (List.replicate j o ++ z :: b :: R)⟩) = _
    rw [step_run st hst L o (o :: (List.replicate j o ++ z :: b :: R)) st x Dir.right ho]
    change lookupTM.run N ⟨st, x :: L, o, List.replicate j o ++ z :: b :: R⟩ = _
    rw [hN]
    simp [List.replicate_succ, List.reverse_cons, List.append_assoc]

/-- 一段涂记串（逆序）后接任何串 = `w` 打头。 -/
theorem rev_seg (n : ℕ) (X : List ΓL) :
    (List.replicate (n + 1) x ++ [w]).reverse ++ X =
      w :: (List.replicate (n + 1) x ++ X) := by
  simp [List.reverse_append, List.reverse_replicate, List.append_assoc]

/-- 涂记一整项（三段 `o^a z o^c z o^d z`）。 -/
theorem mark3_run (a c d : ℕ) (L : List ΓL) (b : ΓL) (R : List ΓL) :
    ∃ N, lookupTM.run N ⟨.sk3, L, o, entBody (a, c, d) ++ b :: R⟩
      = ⟨.back, (markL (entU (a, c, d))).reverse ++ L, b, R⟩ := by
  have ho3 : lookupTM.δ .sk3 o = (.sk3, x, Dir.right) := by simp [lookupTM] <;> decide
  have hz3 : lookupTM.δ .sk3 z = (.sk2, w, Dir.right) := by simp [lookupTM] <;> decide
  have ho2 : lookupTM.δ .sk2 o = (.sk2, x, Dir.right) := by simp [lookupTM] <;> decide
  have hz2 : lookupTM.δ .sk2 z = (.sk1, w, Dir.right) := by simp [lookupTM] <;> decide
  have ho1 : lookupTM.δ .sk1 o = (.sk1, x, Dir.right) := by simp [lookupTM] <;> decide
  have hz1 : lookupTM.δ .sk1 z = (.back, w, Dir.right) := by simp [lookupTM] <;> decide
  obtain ⟨n1, h1⟩ := markSeg .sk3 .sk2 (by decide) ho3 hz3 L a o
    (List.replicate c o ++ z :: (o :: (List.replicate d o ++ z :: (b :: R))))
  obtain ⟨n2, h2⟩ := markSeg .sk2 .sk1 (by decide) ho2 hz2
    ((List.replicate (a + 1) x ++ [w]).reverse ++ L) c o
    (List.replicate d o ++ z :: (b :: R))
  obtain ⟨n3, h3⟩ := markSeg .sk1 .back (by decide) ho1 hz1
    ((List.replicate (c + 1) x ++ [w]).reverse ++
      ((List.replicate (a + 1) x ++ [w]).reverse ++ L)) d b R
  have hbody : entBody (a, c, d) ++ b :: R
      = List.replicate a o ++ z :: (o :: (List.replicate c o ++ z ::
          (o :: (List.replicate d o ++ z :: (b :: R))))) := by
    simp [entBody, encU_eq, List.append_assoc]
  refine ⟨n1 + n2 + n3, ?_⟩
  rw [hbody, Nat.add_assoc, TM.run_add, h1, TM.run_add, h2, h3]
  simp [entU, markL_append, markL_encU, rev_seg, List.reverse_append, List.append_assoc]

/-! ## 6. 循环 -/

/-- 不变式：计数器剩 `c` 格 `o`，已标记前缀 `pre`，当前项 `e`，其后 `post`。 -/
def invC (c : ℕ) (pre : List Ent) (e : Ent) (post : List Ent) (rest : List ΓL) : Cfg LQ ΓL :=
  ⟨.pos, List.replicate (c - 1) o, o,
    List.replicate pre.length x ++ s :: (markL (tabU pre) ++ entU e ++ tabU post ++ s :: rest)⟩

/-- 查表完成时的格局：读头停在答案条目首格。 -/
def foundCfg (pre : List Ent) (e : Ent) (post : List Ent) (rest : List ΓL) : Cfg LQ ΓL :=
  ⟨.found, (markL (tabU pre)).reverse ++ s :: List.replicate pre.length x ++ [z],
    o, entBody e ++ tabU post ++ s :: rest⟩

/-- 机器在 `i` 号表项上的初始格局（整段代码在带上，`i` 个记录未标记）。 -/
def initCfg (i : ℕ) (tab rest : List ΓL) : Cfg LQ ΓL :=
  match i with
  | 0 => ⟨.pos, [], s, tab ++ s :: rest⟩
  | k + 1 => ⟨.pos, List.replicate k o, o, s :: tab ++ s :: rest⟩

theorem tabU_singleton (e : Ent) : tabU [e] = entU e := by
  simp [tabU_cons, tabU_nil]

theorem markL_tabU_append (pre : List Ent) (e : Ent) :
    markL (tabU (pre ++ [e])) = markL (tabU pre) ++ markL (entU e) := by
  rw [tabU_append, tabU_singleton, markL_append]

theorem rep_add_two (m : ℕ) (L : List ΓL) :
    List.replicate (m + 1 + 1) x ++ L = List.replicate m x ++ x :: x :: L := by
  rw [show m + 1 + 1 = m + 2 from rfl, List.replicate_add m 2, List.append_assoc]
  rfl

theorem pre_shape_cons (A M : List ΓL) (m c : ℕ) :
    A ++ M.reverse ++ s :: (List.replicate (m + 1 + 1) x ++ List.replicate c o)
      = A ++ ((List.replicate m x ++ (s :: M)).reverse ++
          (x :: x :: List.replicate c o)) := by
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons,
    List.nil_append, List.append_assoc, List.cons_append,
    List.replicate_zero, rep_add_two]

/-- 前半轮：`pos → goSep → 涂记 → back`。 -/
theorem round_front (pre : List Ent) (e e₀ : Ent) (post : List Ent) (rest : List ΓL)
    (c : ℕ) :
    ∃ N, lookupTM.run N (invC (c + 1) pre e (e₀ :: post) rest) =
      ⟨.back,
        (markL (entU e)).reverse ++ (markL (tabU pre)).reverse ++
          s :: (List.replicate (pre.length + 1) x ++ List.replicate c o),
        o, entBody e₀ ++ tabU post ++ s :: rest⟩ := by
  obtain ⟨ea, ec, ed⟩ := e
  cases pre with
  | nil =>
    have hp : invC (c + 1) [] (ea, ec, ed) (e₀ :: post) rest
        = ⟨.pos, List.replicate c o, o,
            s :: (o :: (entBody (ea, ec, ed) ++
              (o :: (entBody e₀ ++ tabU post ++ s :: rest))))⟩ := by
      simp [invC, tabU_cons, tabU_nil, markL, entU_eq, List.append_assoc]
    rw [hp]
    refine run_trans ⟨1, st_pos_o _ s _⟩ (run_trans (goSep_walk []
      (by intro z hz; exact absurd hz (by simp))
      (x :: List.replicate c o) s (Or.inr (Or.inr rfl)) o
      (entBody (ea, ec, ed) ++ (o :: (entBody e₀ ++ tabU post ++ s :: rest))) rfl) ?_)
    obtain ⟨n3, h3⟩ := mark3_run ea ec ed (s :: (x :: List.replicate c o)) o
      (entBody e₀ ++ tabU post ++ s :: rest)
    have hfin : (⟨.back, (markL (entU (ea, ec, ed))).reverse ++
        (markL (tabU ([] : List Ent))).reverse ++
        s :: (List.replicate (([] : List Ent).length + 1) x ++ List.replicate c o), o,
        entBody e₀ ++ tabU post ++ s :: rest⟩ : Cfg LQ ΓL)
        = ⟨.back, (markL (entU (ea, ec, ed))).reverse ++ s :: (x :: List.replicate c o), o,
        entBody e₀ ++ tabU post ++ s :: rest⟩ := by
      simp [tabU_nil, markL, List.append_assoc]
    refine ⟨n3, ?_⟩
    simp only [List.reverse_nil, List.nil_append] at ⊢
    rw [hfin, h3]
  | cons e₁ pre' =>
    have hv : invC (c + 1) (e₁ :: pre') (ea, ec, ed) (e₀ :: post) rest
        = ⟨.pos, List.replicate c o, o,
            x :: ((List.replicate pre'.length x ++ (s :: markL (tabU (e₁ :: pre')))) ++
              (o :: (entBody (ea, ec, ed) ++
                (o :: (entBody e₀ ++ tabU post ++ s :: rest)))))⟩ := by
      simp [invC, tabU_cons, entU_eq, List.replicate_succ, List.append_assoc]
    rw [hv]
    refine run_trans ⟨1, st_pos_o _ x _⟩ (run_trans (goSep_walk
      (List.replicate pre'.length x ++ (s :: markL (tabU (e₁ :: pre'))))
      (mark3_append (mark3_replicate_x _) (mark3_append mark3_singleton_s
        (mark3_of_mark2 (mark2_markL _))))
      (x :: List.replicate c o) x (Or.inl rfl) o
      (entBody (ea, ec, ed) ++ (o :: (entBody e₀ ++ tabU post ++ s :: rest))) rfl) ?_)
    obtain ⟨n3, h3⟩ := mark3_run ea ec ed
      ((List.replicate pre'.length x ++ (s :: markL (tabU (e₁ :: pre')))).reverse ++
        (x :: (x :: List.replicate c o))) o (entBody e₀ ++ tabU post ++ s :: rest)
    refine ⟨n3, ?_⟩
    simp only [List.length_cons] at ⊢
    rw [pre_shape_cons, h3]

theorem markL_entU_tabU (e : Ent) : markL (entU e) = markL (tabU [e]) := by
  simpa [tabU_nil, markL] using (markL_tabU_append [] e).symm

theorem mark2_markL_entU (e : Ent) : Mark2 (markL (entU e)) := by
  rw [markL_entU_tabU]
  exact mark2_markL [e]

/-- 一轮（后面还有一轮）。 -/
theorem round_more (c : ℕ) (pre : List Ent) (e e₀ : Ent) (post : List Ent) (rest : List ΓL) :
    ∃ N, lookupTM.run N (invC (c + 1 + 1) pre e (e₀ :: post) rest)
      = invC (c + 1) (pre ++ [e]) e₀ post rest := by
  have h1 := round_front pre e e₀ post rest (c + 1)
  have hM2 : Mark2 ((markL (entU e)).reverse ++ (markL (tabU pre)).reverse) :=
    mark2_append (mark2_reverse (mark2_markL_entU e)) (mark2_reverse (mark2_markL pre))
  have h2 := back_walk x (List.replicate pre.length x ++ List.replicate (c + 1) o)
    ((markL (entU e)).reverse ++ (markL (tabU pre)).reverse) hM2 o
    (entBody e₀ ++ tabU post ++ s :: rest) (by decide)
  have h3 : ∃ N, lookupTM.run N
      ⟨.home, List.replicate pre.length x ++ List.replicate (c + 1) o, x,
        s :: (((markL (entU e)).reverse ++ (markL (tabU pre)).reverse).reverse ++
          (o :: (entBody e₀ ++ tabU post ++ s :: rest)))⟩
      = invC (c + 1) (pre ++ [e]) e₀ post rest := by
    refine ⟨pre.length + 2, ?_⟩
    rw [home_pos pre.length c _]
    simp [invC, markL_tabU_append, entU_eq, List.append_assoc, List.reverse_append,
      List.reverse_reverse, List.length_append, List.length_singleton]
  exact run_trans h1 (run_trans h2 h3)

/-- 最后一轮：计数器耗尽，读到答案。 -/
theorem round_fin (pre : List Ent) (e e₀ : Ent) (post : List Ent) (rest : List ΓL) :
    ∃ N, lookupTM.run N (invC 1 pre e (e₀ :: post) rest)
      = foundCfg (pre ++ [e]) e₀ post rest := by
  have h1 := round_front pre e e₀ post rest 0
  have hM2 : Mark2 ((markL (entU e)).reverse ++ (markL (tabU pre)).reverse) :=
    mark2_append (mark2_reverse (mark2_markL_entU e)) (mark2_reverse (mark2_markL pre))
  have h2 : ∃ N, lookupTM.run N
      ⟨.back,
        ((markL (entU e)).reverse ++ (markL (tabU pre)).reverse) ++
          s :: x :: (List.replicate pre.length x ++ List.replicate 0 o), o,
        entBody e₀ ++ tabU post ++ s :: rest⟩
      = ⟨.home, List.replicate pre.length x, x,
        s :: (((markL (entU e)).reverse ++ (markL (tabU pre)).reverse).reverse ++
          (o :: (entBody e₀ ++ tabU post ++ s :: rest)))⟩ := by
    simpa [List.replicate_zero, List.append_nil] using
      back_walk x (List.replicate pre.length x) ((markL (entU e)).reverse ++
        (markL (tabU pre)).reverse) hM2 o (entBody e₀ ++ tabU post ++ s :: rest) (by decide)
  have h3 : ∃ N, lookupTM.run N
      ⟨.home, List.replicate pre.length x, x,
        s :: (((markL (entU e)).reverse ++ (markL (tabU pre)).reverse).reverse ++
          (o :: (entBody e₀ ++ tabU post ++ s :: rest)))⟩
      = ⟨.readGo, [z], x,
          (List.replicate pre.length x ++
            (s :: ((markL (entU e)).reverse ++ (markL (tabU pre)).reverse).reverse)) ++
            (o :: (entBody e₀ ++ tabU post ++ s :: rest))⟩ := by
    refine ⟨pre.length + 2, ?_⟩
    rw [home_blank pre.length _]
    simp [List.append_assoc]
  have h4 : ∃ N, lookupTM.run N
      ⟨.readGo, [z], x,
        (List.replicate pre.length x ++
          (s :: ((markL (entU e)).reverse ++ (markL (tabU pre)).reverse).reverse)) ++
          (o :: (entBody e₀ ++ tabU post ++ s :: rest))⟩
      = foundCfg (pre ++ [e]) e₀ post rest := by
    obtain ⟨n4, h4⟩ := readGo_walk
      (List.replicate pre.length x ++
        (s :: ((markL (entU e)).reverse ++ (markL (tabU pre)).reverse).reverse))
      (mark3_append (mark3_replicate_x _) (mark3_append mark3_singleton_s
        (mark3_of_mark2 (mark2_reverse hM2))))
      [z] x (Or.inl rfl) o (entBody e₀ ++ tabU post ++ s :: rest) rfl
    refine ⟨n4, ?_⟩
    rw [h4]
    simp [foundCfg, markL_tabU_append, entU_eq, List.append_assoc, List.reverse_append,
      List.reverse_replicate, List.reverse_reverse, List.length_append, List.length_singleton,
      replicate_x_cons]
  exact run_trans h1 (run_trans h2 (run_trans h3 h4))

/-- 循环：从 `invC (c+1) pre e L` 出发，消耗 `c` 格计数器，停在 `L[c]` 上。 -/
theorem loop (c : ℕ) (pre : List Ent) (e : Ent) (L : List Ent) (rest : List ΓL)
    (hc : c < L.length) :
    ∃ N, lookupTM.run N (invC (c + 1) pre e L rest) =
      foundCfg (pre ++ [e] ++ L.take c) (L[c]'hc) (L.drop (c + 1)) rest := by
  induction c generalizing pre e L with
  | zero =>
    cases L with
    | nil => exact absurd hc (by simp)
    | cons e₀ L' =>
      simpa using round_fin pre e e₀ L' rest
  | succ c ih =>
    cases L with
    | nil => exact absurd hc (by simp)
    | cons e₀ L' =>
      have hc' : c < L'.length := by simpa using hc
      obtain ⟨n1, h1⟩ := round_more c pre e e₀ L' rest
      obtain ⟨n2, h2⟩ := ih (pre ++ [e]) e₀ L' hc'
      refine ⟨n1 + n2, ?_⟩
      rw [TM.run_add, h1, h2]
      simp [foundCfg, List.take_succ_cons, List.drop_succ_cons, List.append_assoc,
        List.getElem_cons_succ]

/-- **主定理**：`pre.length = i` 时，从 `i` 号表项的初始格局出发，
机器停在 `pre ++ e :: post` 的第 `i` 项（即 `e`）上，带子其余部分未动。 -/
theorem lookup_scan (i : ℕ) (pre : List Ent) (e : Ent) (post : List Ent) (rest : List ΓL)
    (hlen : pre.length = i) :
    ∃ N cf, lookupTM.run N (initCfg i (tabU (pre ++ e :: post)) rest) = cf ∧
      cf.state = .found ∧ cf.head :: cf.right = entU e ++ tabU post ++ s :: rest := by
  cases pre with
  | nil =>
    have hi : i = 0 := by simpa using hlen.symm
    subst hi
    refine ⟨2, ⟨.found, [s], o, entBody e ++ tabU post ++ s :: rest⟩, ?_, rfl, ?_⟩
    · have h0 : initCfg 0 (tabU ([] ++ e :: post)) rest
          = ⟨.pos, [], s, o :: (entBody e ++ tabU post ++ s :: rest)⟩ := by
        simp [initCfg, tabU_cons, entU_eq, List.append_assoc]
      rw [h0]
      change lookupTM.run 1 (lookupTM.run 1
        ⟨.pos, [], s, o :: (entBody e ++ tabU post ++ s :: rest)⟩) = _
      rw [step_run .pos (by decide) [] s (o :: _) .readGo s Dir.right
        (by simp [lookupTM] <;> decide)]
      change lookupTM.run 1 ⟨.readGo, [s], o, entBody e ++ tabU post ++ s :: rest⟩ = _
      rw [step_run .readGo (by decide) [s] o _ .found o Dir.stay
        (by simp [lookupTM] <;> decide)]
      rfl
    · simp [entU_eq, List.append_assoc]
  | cons e₁ pre' =>
    have hi : i = pre'.length + 1 := by simpa using hlen.symm
    subst hi
    obtain ⟨N, hN⟩ := loop pre'.length [] e₁ (pre' ++ e :: post) rest (by simp)
    refine ⟨N, foundCfg ([] ++ [e₁] ++ List.take pre'.length (pre' ++ e :: post))
      ((pre' ++ e :: post)[pre'.length]'(by simp))
      (List.drop (pre'.length + 1) (pre' ++ e :: post)) rest, ?_, rfl, ?_⟩
    · have h0 : initCfg (pre'.length + 1) (tabU ((e₁ :: pre') ++ e :: post)) rest
          = invC (pre'.length + 1) [] e₁ (pre' ++ e :: post) rest := by
        simp [initCfg, invC, tabU_cons, tabU_nil, entU_eq, markL, List.append_assoc]
      rw [h0]
      exact hN
    · simp [foundCfg, entU_eq, tabU_nil, markL, List.append_assoc]

end Lookup
end PvsNP
