import PvsNP.CodeCodec

/-!
# T2 · 查表机（线性扫表，零算术）

带子格式（`ΓL = Fin 5`）：`z = 0` 空白／段终止符、`o = 1` 一元记号、`s = 2` 区域分隔符、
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
3. `toRead`：右行跨过整段已标记前缀（`x`/`w`）
4. `sk3 → sk2 → sk1`：把接下来一整项（三段）涂记（`o→x`、`z→w`）
5. `back`：左行回到 `s`；`home`：左行跨过已消耗的 `x` 串
6. 消耗完 `i` 个之后：`readGo` 右行跨过全部标记，停在**第 i 项第一格**

主定理见文件末：`lookup_scan`（读头停在第 i 项首格）与 `lookup_delta`
（解出的三元组正是 `d.δ q g`）。判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace Lookup

/-! ## 1. 字母表与一元段 -/

abbrev ΓL := Fin 5

def z : ΓL := 0
def o : ΓL := 1
def s : ΓL := 2
def x : ΓL := 3
def w : ΓL := 4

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


end Lookup
end PvsNP
