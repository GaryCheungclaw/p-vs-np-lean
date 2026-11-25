import PvsNP.LookupTM

/-!
# T3 查表用的「拆开写」表：每项 5 段一元

`Lookup.entU` 把 `(q', g', dir)` **打包成一个数**再写成一元段——写格阶段要的是
「`g'` 那一段一元」本身，打包了就取不出来（拆包要一元除法，正是我们要躲的 `O(n²)`）。

所以给内层验证器单独编一张表，每项 **5 段一元**：

```
q | g | q' | g' | dir      -- 段之间用 z 收尾（就是 encU 的形）
```

`Lookup` 那一套（`entU` / `decEnt` / `lookup_scan`）原样不动，这里只是另起一套。

判据：零报错、零 sorry、无新 axiom（只用 `decU_encU` / `encU_inj`）。
-/

namespace PvsNP
namespace SplitTable

open PvsNP Lookup

/-- 拆开的表项：`(当前状态, 读到的符号, 新状态, 新符号, 方向)`。 -/
abbrev Ent5 := ℕ × ℕ × ℕ × ℕ × ℕ

/-- 一项的五段一元。 -/
def entU5 (e : Ent5) : List ΓL :=
  encU e.1 ++ (encU e.2.1 ++ (encU e.2.2.1 ++ (encU e.2.2.2.1 ++ encU e.2.2.2.2)))

/-- 整张表。 -/
def tabU5 (l : List Ent5) : List ΓL := (l.map entU5).flatten

theorem tabU5_nil : tabU5 ([] : List Ent5) = [] := rfl

theorem tabU5_cons (e : Ent5) (l : List Ent5) : tabU5 (e :: l) = entU5 e ++ tabU5 l := by
  simp [tabU5]

theorem tabU5_append (l l' : List Ent5) : tabU5 (l ++ l') = tabU5 l ++ tabU5 l' := by
  simp [tabU5, List.map_append, List.flatten_append]

/-! ## 0. 五段各自的定位（写格阶段要用） -/

theorem entU5_eq (e : Ent5) :
    entU5 e = encU e.1 ++ (encU e.2.1 ++ (encU e.2.2.1 ++ (encU e.2.2.2.1 ++ encU e.2.2.2.2))) :=
  rfl

/-- 第一段（当前状态）之后的那一串。 -/
theorem entU5_tail1 (e : Ent5) :
    entU5 e = encU e.1 ++ (encU e.2.1 ++ (encU e.2.2.1 ++ (encU e.2.2.2.1 ++ encU e.2.2.2.2))) :=
  rfl

/-- 「跳过头两段之后就是 `q'` 段」。 -/
theorem entU5_drop2 (e : Ent5) :
    entU5 e = encU e.1 ++ (encU e.2.1 ++ (encU e.2.2.1 ++ (encU e.2.2.2.1 ++ encU e.2.2.2.2))) :=
  rfl

/-! ## 1. 读回来（反解） -/

/-- 读一项（五段一元）。 -/
def decEnt5 : List ΓL → Option (Ent5 × List ΓL)
  | l =>
    match decU l with
    | none => none
    | some (q, l1) =>
      match decU l1 with
      | none => none
      | some (g, l2) =>
        match decU l2 with
        | none => none
        | some (q', l3) =>
          match decU l3 with
          | none => none
          | some (g', l4) =>
            match decU l4 with
            | none => none
            | some (d, l5) => some ((q, g, q', g', d), l5)

/-- **往返定理**。 -/
theorem decEnt5_entU5 (e : Ent5) (r : List ΓL) : decEnt5 (entU5 e ++ r) = some (e, r) := by
  obtain ⟨q, g, q', g', d⟩ := e
  show decEnt5 (encU q ++ (encU g ++ (encU q' ++ (encU g' ++ encU d))) ++ r) = some ((q, g, q', g', d), r)
  rw [show encU q ++ (encU g ++ (encU q' ++ (encU g' ++ encU d))) ++ r
        = encU q ++ (encU g ++ (encU q' ++ (encU g' ++ (encU d ++ r)))) from by
    simp [List.append_assoc]]
  simp only [decEnt5, decU_encU]

/-! ## 2. 单射 -/

/-- 一项的注入性：两项的五段串（后接任意尾巴）相等 ⇒ 项相等且尾巴相等。 -/
theorem entU5_inj {e e' : Ent5} {r r' : List ΓL} (h : entU5 e ++ r = entU5 e' ++ r') :
    e = e' ∧ r = r' := by
  have hd : decEnt5 (entU5 e ++ r) = decEnt5 (entU5 e' ++ r') := congrArg decEnt5 h
  rw [decEnt5_entU5, decEnt5_entU5] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  exact ⟨hd.1, hd.2⟩

/-- 整张表拆成「首项 + 余下」：给线性搜索用。 -/
theorem tabU5_eq_append (e : Ent5) (l : List Ent5) : tabU5 (e :: l) = entU5 e ++ tabU5 l :=
  tabU5_cons e l

#print axioms PvsNP.SplitTable.decEnt5_entU5
#print axioms PvsNP.SplitTable.entU5_inj

/-! ## 3. 具体验算 -/

/-- 一项的长度：每段 `v` 占 `v + 2` 格（`v+1` 个 `o` 加一个 `z`），五段共多 10。 -/
theorem entU5_length (e : Ent5) :
    (entU5 e).length = e.1 + e.2.1 + e.2.2.1 + e.2.2.2.1 + e.2.2.2.2 + 10 := by
  obtain ⟨q, g, q', g', d⟩ := e
  simp only [entU5, encU, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

/-- `(1,0,2,1,3)` 占 `3+2+4+3+5 = 17` 格。 -/
example : (entU5 (1, 0, 2, 1, 3)).length = 17 := by decide

/-- 读回来是原样。 -/
example : decEnt5 (entU5 (1, 0, 2, 1, 3) ++ [s, w]) = some ((1, 0, 2, 1, 3), [s, w]) := by
  rw [decEnt5_entU5]

end SplitTable
end PvsNP
