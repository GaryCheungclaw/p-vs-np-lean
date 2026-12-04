import PvsNP.LayRunClosed

/-!
# `PvsNP/LayRunMain.lean` — `layM` 的全称 `run` 等式（相位拼接收口）

`LayRunClosed.lean` 提供全部"跨步"工具，但没有拼成整机 `run`。本文件补上：

```
run (laySteps n) (init x)
  = 垫步                       -- (n-8)(n-9)+2
  → 装输入                     -- 4n+4
  → 插 sep                     -- 2n+5
  → 逐轮摊格 j = 0..n-1        -- 3n²+7n
  → 收尾                       -- 4n+5
  = ⟨done, [], st st0, layoutWord zero one d x⟩
```

四项相加逐字等于 `laySteps n`（`laySteps_split`）。零 sorry / 零 admit / 零新增 axiom。
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace PvsNP

variable {k m : ℕ}

/-! ## §0 小工具 -/

/-- `T[p]` 与 `T.getD p d` 一致（`getD` 无依赖型证明，便于代数化）。 -/
lemma layGetElem_eq_getD {α : Type} (T : List α) (p : ℕ) (h : p < T.length) (dflt : α) :
    T[p] = T.getD p dflt := by
  induction T generalizing p with
  | nil => simp at h
  | cons a as ih =>
    cases p with
    | zero => simp
    | succ n => simpa [List.getD_cons_succ] using ih n (by simpa using h)

lemma layGetD_append_self {α : Type} (S : List α) (x dflt : α) (t : List α) :
    (S ++ x :: t).getD S.length dflt = x := by
  induction S with
  | nil => simp
  | cons c cs ih => simpa [List.cons_append] using ih

lemma layGetD_cons_cons {α : Type} (a b : α) (L : List α) (n : ℕ) (x : α) :
    (a :: b :: L).getD (n + 2) x = L.getD n x := by
  rw [show n + 2 = n + 1 + 1 by omega]
  rw [List.getD_cons_succ, List.getD_cons_succ]

lemma layCell_of_getD {k m : ℕ} (T : List (Cell k m)) (p : ℕ) (hp : p < T.length)
    (c : Cell k m) (h : T.getD p Cell.blank = c) : T[p] = c := by
  rw [layGetElem_eq_getD T p hp Cell.blank, h]

lemma layRun_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

lemma layGetElem_map_eq {α β : Type} (g : α → β) (l : List α) (i : ℕ) (h : i < l.length) :
    (l.map g)[i]'(by simpa using h) = g (l[i]) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ n => simpa using ih n (by simpa using h)

lemma len_append_cons {α : Type} (P U : List α) (c : α) :
    (P ++ c :: U).length = P.length + U.length + 1 := by simp; omega

lemma len_append_single {α : Type} (P : List α) (c : α) :
    (P ++ [c]).length = P.length + 1 := by simp

/-! ## §1 标记、摊格区、整条带 -/

/-- 第 `j` 对摊格用的标记：第 0 轮 `one`，其余 `zero`。 -/
def layMark (zero one : Fin m) (j : ℕ) : Cell k m :=
  if j = 0 then Cell.sy one else Cell.sy zero

/-- 摊格区：从第 `i` 个输入格起逐对写 `(标记, 数据)`。 -/
def spreadFrom (zero one : Fin m) (d : Bool → Fin m) : ℕ → List Bool → List (Cell k m)
  | _, [] => []
  | i, b :: bs => layMark zero one i :: Cell.sy (d b) :: spreadFrom zero one d (i + 1) bs

/-- 相位间的整条带：`st q₀ :: sep :: 已摊区 ++ 未摊输入 ++ [sep]`。 -/
def belt (st0 : Fin k) (S : List (Cell k m)) (rest : List Bool) (d : Bool → Fin m) :
    List (Cell k m) :=
  Cell.st st0 :: Cell.sep :: (S ++ rest.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep])

@[simp] lemma belt_nil_eq (st0 : Fin k) (S : List (Cell k m)) (d : Bool → Fin m) :
    belt st0 S [] d = Cell.st st0 :: Cell.sep :: (S ++ [Cell.sep]) := by simp [belt]

lemma belt_cons_eq (st0 : Fin k) (S : List (Cell k m)) (b : Bool) (bs : List Bool)
    (d : Bool → Fin m) :
    belt st0 S (b :: bs) d =
      Cell.st st0 :: Cell.sep :: (S ++ Cell.sy (d b) ::
        (bs.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep])) := by
  simp [belt]

lemma belt_len (st0 : Fin k) (S : List (Cell k m)) (rest : List Bool)
    (d : Bool → Fin m) :
    (belt st0 S rest d).length = 3 + S.length + rest.length := by
  simp [belt]; omega

/-- `spreadFrom` 从非零下标起全部用 `zero`。 -/
lemma spreadFrom_succ (zero one : Fin m) (d : Bool → Fin m) (i : ℕ) (bs : List Bool) :
    spreadFrom (k := k) zero one d (i + 1) bs =
      bs.flatMap (fun b => [Cell.sy (k := k) zero, Cell.sy (k := k) (d b)]) := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    show layMark zero one (i + 1) :: Cell.sy (d b) :: spreadFrom zero one d (i + 1 + 1) bs = _
    rw [ih (i + 1)]
    simp [layMark, List.flatMap_cons]

lemma spreadFrom_zero_eq (zero one : Fin m) (d : Bool → Fin m) (b : Bool) (bs : List Bool) :
    spreadFrom (k := k) zero one d 0 (b :: bs) =
      Cell.sy one :: Cell.sy (d b) :: bs.flatMap (fun b' => [Cell.sy zero, Cell.sy (d b')]) := by
  show layMark zero one 0 :: Cell.sy (d b) :: spreadFrom zero one d 1 bs = _
  rw [spreadFrom_succ zero one d 0 bs]
  simp [layMark]

/-! ## §2 初始配置 -/

lemma layM_init_eq (n : ℕ) (st0 : Fin k) (zero one : Fin m) (d : Bool → Fin m)
    (b : Bool) (bs : List Bool) :
    (layM n st0 zero one d).init (b :: bs) =
      Tg Cell.blank ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) 0 (layM n st0 zero one d).start := by
  simp [TM.init, Tg, layM]

/-! ## §3 垫步：`(n-8)(n-9)+1+1` 步到 `insR (n-1) n` -/

lemma layM_pad (n : ℕ) (st0 : Fin k) (zero one : Fin m) (d : Bool → Fin m)
    (x : List Bool) (hx : 1 ≤ x.length) :
    (layM n st0 zero one d).run (((n - 8) * (n - 9) + 1) + 1)
        (Tg Cell.blank (x.map (fun b => (Cell.sy (d b) : Cell k m))) 0 (layM n st0 zero one d).start) =
      Tg Cell.blank (x.map (fun b => (Cell.sy (d b) : Cell k m))) 0 (LayQ.insR (n - 1) n) := by
  have hs : (layM n st0 zero one d).start =
      LayQ.pad ((n - 8) * (n - 9) + 1) (LayQ.insR (n - 1) n) := rfl
  rw [hs]
  exact LM_pad_run n st0 zero one d ((n - 8) * (n - 9) + 1) (LayQ.insR (n - 1) n)
    (x.map (fun b => (Cell.sy (d b) : Cell k m))) (by simp only [List.length_map]; omega)

/-! ## §4 装输入：`4n+4` 步，`map f ⇒ st :: map f ++ [sep]` -/

lemma layM_install (n : ℕ) (hn : 2 ≤ n) (st0 : Fin k) (zero one : Fin m)
    (d : Bool → Fin m) (b : Bool) (bs : List Bool) (hx : (b :: bs).length = n) :
    (layM n st0 zero one d).run (4 * n + 4)
        (Tg Cell.blank ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) 0 (LayQ.insR (n - 1) n)) =
      Tg Cell.blank (Cell.st st0 :: ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
        0 LayQ.insSep := by
  have hbs : bs.length + 1 = n := hx
  have hlen : ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))).length = n := by
    simp only [List.length_map, List.length_cons]; omega
  have hT1len : (((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep]).length = n + 1 := by
    simp; omega
  -- A: insR (n-1)
  have hA : (layM n st0 zero one d).run (n - 1)
      (Tg Cell.blank ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) 0 (LayQ.insR (n - 1) n)) =
      Tg Cell.blank ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) (n - 1) (LayQ.insR 0 n) := by
    simpa using LM_insR_run n st0 zero one d (n - 1) n
      ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) (p := 0) (by rw [hlen]; omega)
  -- B: insR 0（末格必为 sy）
  have hB : (layM n st0 zero one d).run 1
      (Tg Cell.blank ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) (n - 1) (LayQ.insR 0 n)) =
      Tg Cell.blank ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) (n - 1 + 1) (LayQ.insR2 n) := by
    have hltB : n - 1 < (b :: bs).length := by rw [hx]; omega
    have hltM : n - 1 < ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))).length := by rw [hlen]; omega
    have hcell : ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)))[n - 1]'(by rw [hlen]; omega)
        = (Cell.sy (d ((b :: bs)[n - 1]'hltB)) : Cell k m) := by
      exact layGetElem_map_eq (α := Bool) (β := Cell k m) (fun b => (Cell.sy (d b) : Cell k m)) (b :: bs) (n - 1) hltB
    rw [layRun_one]
    exact LM_step_insR0 n st0 zero one d (d ((b :: bs)[n - 1]'hltB)) n
      ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) hltM hcell
  -- C: insR2 在右端补 sep
  have hC : (layM n st0 zero one d).run 1
      (Tg Cell.blank ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) (n - 1 + 1) (LayQ.insR2 n)) =
      Tg Cell.blank (((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep])
        (n - 1 + 1) (LayQ.ret0 n) := by
    rw [layRun_one]
    have h := LM_step_insR2 n st0 zero one d n ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)))
    rw [show n - 1 + 1 = ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))).length from by
      rw [hlen]; omega]
    exact h
  -- D: ret0 n 回格 0
  have hD : (layM n st0 zero one d).run n
      (Tg Cell.blank (((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep])
        (n - 1 + 1) (LayQ.ret0 n)) =
      Tg Cell.blank (((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep]) 0 LayQ.insSt := by
    have h := LM_ret0_run n st0 zero one d n
      (((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep])
      (p := n - 1 + 1) (by omega) (by omega) (by rw [hT1len]; omega)
    simpa [show n - 1 + 1 = n by omega] using h
  -- E: insSt
  have hcell0 : (((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep])[0]'(by rw [hT1len]; omega)
      = Cell.sy (d b) :=
    layCell_of_getD (((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep]) 0
      (by rw [hT1len]; omega) (Cell.sy (d b)) (by simp)
  have hE : (layM n st0 zero one d).run 1
      (Tg Cell.blank (((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep]) 0 LayQ.insSt) =
      Tg Cell.blank ([Cell.st st0] ++ (bs.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep])) 1
        (LayQ.sh (Cell.sy (d b)) ((n - 2) + 2) LayQ.insSep) := by
    rw [layRun_one]
    have h := LM_step_insSt n st0 zero one d (d b) (((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep])
      (p := 0) (by rw [hT1len]; omega) hcell0
    rw [h]
    simp [wr]
  -- F: sh（P = [st]，U = bs.map f）
  have hF : (layM n st0 zero one d).run (bs.length + 1)
      (Tg Cell.blank ([Cell.st st0] ++ (bs.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep])) 1
        (LayQ.sh (Cell.sy (d b)) ((n - 2) + 2) LayQ.insSep)) =
      Tg Cell.blank ([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m))))
        (1 + bs.length + 1) (LayQ.push ((n - 2) + 2) LayQ.insSep) := by
    have hU : ∀ x ∈ bs.map (fun b => (Cell.sy (d b) : Cell k m)), ∃ a : Fin m, x = Cell.sy a := by
      intro x hx'
      simp only [List.mem_map] at hx'
      obtain ⟨b', _, rfl⟩ := hx'
      exact ⟨d b', rfl⟩
    have h := LM_sh_run_list n st0 zero one d [Cell.st st0] (Cell.sy (d b)) ((n - 2) + 2)
      LayQ.insSep (bs.map (fun b => (Cell.sy (d b) : Cell k m))) hU
    simp only [List.length_map] at h
    simpa using h
  -- G: push
  have hG : (layM n st0 zero one d).run 1
      (Tg Cell.blank ([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m))))
        (1 + bs.length + 1) (LayQ.push ((n - 2) + 2) LayQ.insSep)) =
      Tg Cell.blank (([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))) ++ [Cell.sep])
        (([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))).length - 1)
        (LayQ.back ((n - 2) + 2) LayQ.insSep) := by
    rw [layRun_one]
    have h := LM_step_push n st0 zero one d ((n - 2) + 2) LayQ.insSep
      ([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))) (by simp)
    rw [show 1 + bs.length + 1
        = ([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))).length from by
      rw [len_append_cons]; simp only [List.length_cons, List.length_nil, List.length_map]]
    exact h
  -- H: back 回格 0
  have hH : (layM n st0 zero one d).run (((n - 2) + 2) + 1)
      (Tg Cell.blank (([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))) ++ [Cell.sep])
        (([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))).length - 1)
        (LayQ.back ((n - 2) + 2) LayQ.insSep)) =
      Tg Cell.blank (([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))) ++ [Cell.sep])
        0 LayQ.insSep := by
    have hL : ([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))).length
        = bs.length + 2 := by
      rw [len_append_cons]; simp only [List.length_cons, List.length_nil, List.length_map]; omega
    have h := LM_back_run n st0 zero one d ((n - 2) + 2) LayQ.insSep
      (([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))) ++ [Cell.sep])
      (p := ([Cell.st st0] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))).length - 1)
      (by rw [hL]; omega) (by rw [len_append_single, hL]; omega)
    have hsub : bs.length - ((n - 2) + 1) = 0 := by omega
    simpa [hsub] using h
  -- 拼接
  rw [show 4 * n + 4 = (n - 1) + (1 + (1 + (n + (1 + ((bs.length + 1) + (1 + (((n - 2) + 2) + 1))))))) by omega]
  rw [TM.run_add, hA, TM.run_add, hB, TM.run_add, hC, TM.run_add, hD,
      TM.run_add, hE, TM.run_add, hF, TM.run_add, hG, hH]
  simp [List.cons_append, List.singleton_append]


/-! ## §5 插 `sep`：`2n+5` 步，`st :: map f ++ [sep] ⇒ belt` -/

lemma layM_sep (n : ℕ) (hn : 2 ≤ n) (st0 : Fin k) (zero one : Fin m)
    (d : Bool → Fin m) (b : Bool) (bs : List Bool) (hx : (b :: bs).length = n) :
    (layM n st0 zero one d).run (2 * n + 5)
        (Tg Cell.blank
          (Cell.st st0 :: ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
          0 LayQ.insSep) =
      Tg Cell.blank (belt st0 [] (b :: bs) d) 0 (LayQ.go 2 0 n) := by
  have hbs : bs.length + 1 = n := hx
  have hT1 : (Cell.st st0 :: ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
      = [Cell.st st0] ++ (Cell.sy (d b) :: (bs.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep])) := by
    simp
  have hT1len : (Cell.st st0 :: ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep])).length
      = n + 2 := by simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]; omega
  have hbl : belt st0 [] (b :: bs) d
      = ([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) ::
          bs.map (fun b => (Cell.sy (d b) : Cell k m)))) ++ [Cell.sep] := by
    simp [belt, List.cons_append]
  -- (a) insSep
  have hcell0 : (Cell.st st0 :: ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))[0]'(by rw [hT1len]; omega)
      = Cell.st st0 := by
    rw [layGetElem_eq_getD _ _ _ Cell.blank]; simp
  have ha : (layM n st0 zero one d).run 1
      (Tg Cell.blank
        (Cell.st st0 :: ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
        0 LayQ.insSep) =
      Tg Cell.blank
        (Cell.st st0 :: ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
        1 LayQ.sepGo := by
    rw [layRun_one]
    have h := LM_step_insSep n st0 zero one d st0
      (Cell.st st0 :: ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
      (p := 0) (by rw [hT1len]; omega) hcell0
    rw [h]
    simp [wr]
  -- (b) sepGo
  have hcell1 : (Cell.st st0 :: ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))[1]'(by rw [hT1len]; omega)
      = Cell.sy (d b) := by
    rw [layGetElem_eq_getD _ _ _ Cell.blank]; simp
  have hb : (layM n st0 zero one d).run 1
      (Tg Cell.blank
        (Cell.st st0 :: ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
        1 LayQ.sepGo) =
      Tg Cell.blank
        ([Cell.st st0, Cell.sep] ++ (bs.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
        2 (LayQ.sh (Cell.sy (d b)) ((n - 2) + 3) (LayQ.go 2 0 n)) := by
    rw [layRun_one]
    have h := LM_step_sepGo n st0 zero one d (d b)
      (Cell.st st0 :: ((b :: bs).map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
      (p := 1) (by rw [hT1len]; omega) hcell1
    rw [h, hT1]
    simp [wr, List.cons_append]
  -- (c) sh
  have hc : (layM n st0 zero one d).run (bs.length + 1)
      (Tg Cell.blank
        ([Cell.st st0, Cell.sep] ++ (bs.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
        2 (LayQ.sh (Cell.sy (d b)) ((n - 2) + 3) (LayQ.go 2 0 n))) =
      Tg Cell.blank
        ([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m))))
        (2 + bs.length + 1) (LayQ.push ((n - 2) + 3) (LayQ.go 2 0 n)) := by
    have hU : ∀ x ∈ bs.map (fun b => (Cell.sy (d b) : Cell k m)), ∃ a : Fin m, x = Cell.sy a := by
      intro x hx'
      simp only [List.mem_map] at hx'
      obtain ⟨b', _, rfl⟩ := hx'
      exact ⟨d b', rfl⟩
    have h := LM_sh_run_list n st0 zero one d [Cell.st st0, Cell.sep] (Cell.sy (d b)) ((n - 2) + 3)
      (LayQ.go 2 0 n) (bs.map (fun b => (Cell.sy (d b) : Cell k m))) hU
    simp only [List.length_map, List.length_cons, List.length_nil, List.nil_append] at h
    simpa using h
  -- (d) push
  have hd : (layM n st0 zero one d).run 1
      (Tg Cell.blank
        ([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m))))
        (2 + bs.length + 1) (LayQ.push ((n - 2) + 3) (LayQ.go 2 0 n))) =
      Tg Cell.blank
        (([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))) ++ [Cell.sep])
        (([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))).length - 1)
        (LayQ.back ((n - 2) + 3) (LayQ.go 2 0 n)) := by
    rw [layRun_one]
    have h := LM_step_push n st0 zero one d ((n - 2) + 3) (LayQ.go 2 0 n)
      ([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))) (by simp)
    rw [show 2 + bs.length + 1
        = ([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))).length from by
      rw [len_append_cons]; simp only [List.length_cons, List.length_nil, List.length_map]]
    exact h
  -- (e) back
  have he : (layM n st0 zero one d).run (((n - 2) + 3) + 1)
      (Tg Cell.blank
        (([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))) ++ [Cell.sep])
        (([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))).length - 1)
        (LayQ.back ((n - 2) + 3) (LayQ.go 2 0 n))) =
      Tg Cell.blank (belt st0 [] (b :: bs) d) 0 (LayQ.go 2 0 n) := by
    have hL : ([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))).length
        = bs.length + 3 := by
      rw [len_append_cons]; simp only [List.length_cons, List.length_nil, List.length_map]; omega
    have h := LM_back_run n st0 zero one d ((n - 2) + 3) (LayQ.go 2 0 n)
      (([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))) ++ [Cell.sep])
      (p := ([Cell.st st0, Cell.sep] ++ (Cell.sy (d b) :: bs.map (fun b => (Cell.sy (d b) : Cell k m)))).length - 1)
      (by rw [hL]; omega) (by rw [len_append_single, hL]; omega)
    have hsub : bs.length - ((n - 2) + 1) = 0 := by omega
    rw [belt_cons_eq]
    simp only [List.length_cons, List.length_append, List.length_map, List.length_cons] at hsub ⊢
    have hidx : 2 + bs.length = bs.length + 1 + 1 := by omega
    simpa [hsub, hidx, List.cons_append] using h
  rw [show 2 * n + 5 = 1 + (1 + ((bs.length + 1) + (1 + (((n - 2) + 3) + 1)))) by omega]
  rw [TM.run_add, ha, TM.run_add, hb, TM.run_add, hc, TM.run_add, hd, he]

/-- 摊格区长度 = 2 × 输入长度。 -/
lemma spreadFrom_length (zero one : Fin m) (d : Bool → Fin m) (i : ℕ) (bs : List Bool) :
    (spreadFrom (k := k) zero one d i bs).length = 2 * bs.length := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    show (layMark zero one i :: Cell.sy (d b) :: spreadFrom zero one d (i + 1) bs).length
      = 2 * (b :: bs).length
    simp only [List.length_cons]; rw [ih (i + 1)]; omega

/-! ## §6 单轮摊格：`2n+2j+8` 步 -/

lemma layM_round (n : ℕ) (st0 : Fin k) (zero one : Fin m) (d : Bool → Fin m)
    (S : List (Cell k m)) (j : ℕ) (b : Bool) (bs : List Bool)
    (hj : j + (b :: bs).length = n) (hS : S.length = 2 * j) :
    (layM n st0 zero one d).run (2 * n + 2 * j + 8)
        (Tg Cell.blank (belt st0 S (b :: bs) d) 0 (LayQ.go (2 * j + 2) j n)) =
      Tg Cell.blank (belt st0 (S ++ [layMark zero one j, Cell.sy (d b)]) bs d) 0
        (LayQ.go (2 * j + 4) (j + 1) n) := by
  have hbl : belt st0 S (b :: bs) d
      = Cell.st st0 :: Cell.sep :: (S ++ Cell.sy (d b) ::
          (bs.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep])) := belt_cons_eq ..
  have hlen : (belt st0 S (b :: bs) d).length = 4 + S.length + bs.length := by
    rw [hbl]; simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]; omega
  have hj' : j + bs.length + 1 = n := by omega
  -- (1) go 2j+2
  have h1 : (layM n st0 zero one d).run (2 * j + 2)
      (Tg Cell.blank (belt st0 S (b :: bs) d) 0 (LayQ.go (2 * j + 2) j n)) =
      Tg Cell.blank (belt st0 S (b :: bs) d) (2 * j + 2) (LayQ.go 0 j n) := by
    simpa using LM_go_run n st0 zero one d (2 * j + 2) j n (belt st0 S (b :: bs) d) (p := 0)
      (by rw [hlen]; omega)
  -- (2) 目标格必为 sy
  have hcell : (belt st0 S (b :: bs) d)[2 * j + 2]'(by rw [hlen]; omega) = Cell.sy (d b) := by
    refine layCell_of_getD (belt st0 S (b :: bs) d) (2 * j + 2) (by rw [hlen]; omega)
      (Cell.sy (d b)) ?_
    rw [hbl, show 2 * j + 2 = S.length + 2 by omega]
    rw [layGetD_cons_cons, layGetD_append_self]
  -- (3) go 0 → mk
  have h2 : (layM n st0 zero one d).run 1
      (Tg Cell.blank (belt st0 S (b :: bs) d) (2 * j + 2) (LayQ.go 0 j n)) =
      Tg Cell.blank (belt st0 S (b :: bs) d) (2 * j + 2) (LayQ.mk j n) := by
    rw [layRun_one]
    exact LM_step_go0_sy n st0 zero one d j n (d b) (belt st0 S (b :: bs) d)
      (by rw [hlen]; omega) hcell
  -- (4) mk 写标记
  have h3 : (layM n st0 zero one d).run 1
      (Tg Cell.blank (belt st0 S (b :: bs) d) (2 * j + 2) (LayQ.mk j n)) =
      Tg Cell.blank (wr (belt st0 S (b :: bs) d) (2 * j + 2) (layMark zero one j)) (2 * j + 2 + 1)
        (LayQ.sh (Cell.sy (d b)) (n + j + 2) (LayQ.go (2 * j + 4) (j + 1) n)) := by
    rw [layRun_one]
    exact LM_step_mk n st0 zero one d j n (d b) (belt st0 S (b :: bs) d)
      (by rw [hlen]; omega) hcell
  -- (5) wr 的形状
  have hwr : wr (belt st0 S (b :: bs) d) (2 * j + 2) (layMark zero one j)
      = ([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j]))
        ++ (bs.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]) := by
    rw [hbl]
    have hp3 : 2 * j + 2 = (Cell.st st0 :: Cell.sep :: S).length := by
      simp only [List.length_cons]; omega
    rw [hp3]
    rw [show Cell.st st0 :: Cell.sep :: (S ++ Cell.sy (d b) ::
          (bs.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
        = (Cell.st st0 :: Cell.sep :: S) ++ (Cell.sy (d b) ::
          (bs.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep])) from rfl]
    rw [wr_append_left]
    simp [List.cons_append, List.append_assoc]
  -- (6) sh 把被顶掉的符号搬到摊格区右端
  have h4 : (layM n st0 zero one d).run (bs.length + 1)
      (Tg Cell.blank
        (([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j])) ++
          (bs.map (fun b => (Cell.sy (d b) : Cell k m)) ++ [Cell.sep]))
        (2 * j + 2 + 1)
        (LayQ.sh (Cell.sy (d b)) (n + j + 2) (LayQ.go (2 * j + 4) (j + 1) n))) =
      Tg Cell.blank
        (([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j, Cell.sy (d b)])) ++
          bs.map (fun b => (Cell.sy (d b) : Cell k m)))
        (([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j])).length + bs.length + 1)
        (LayQ.push (n + j + 2) (LayQ.go (2 * j + 4) (j + 1) n)) := by
    have hU : ∀ x ∈ bs.map (fun b => (Cell.sy (d b) : Cell k m)), ∃ a : Fin m, x = Cell.sy a := by
      intro x hx'
      simp only [List.mem_map] at hx'
      obtain ⟨b', _, rfl⟩ := hx'
      exact ⟨d b', rfl⟩
    have h := LM_sh_run_list n st0 zero one d
      ([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j])) (Cell.sy (d b)) (n + j + 2)
      (LayQ.go (2 * j + 4) (j + 1) n) (bs.map (fun b => (Cell.sy (d b) : Cell k m))) hU
    simp only [List.length_map] at h
    have hp4 : 2 * j + 2 + 1
        = ([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j])).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hp4]
    simpa [List.append_assoc, List.cons_append] using h
  -- (7) push
  have h5 : (layM n st0 zero one d).run 1
      (Tg Cell.blank
        (([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j, Cell.sy (d b)])) ++
          bs.map (fun b => (Cell.sy (d b) : Cell k m)))
        (([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j])).length + bs.length + 1)
        (LayQ.push (n + j + 2) (LayQ.go (2 * j + 4) (j + 1) n))) =
      Tg Cell.blank
        ((([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j, Cell.sy (d b)])) ++
          bs.map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep])
        (((([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j, Cell.sy (d b)])) ++
          bs.map (fun b => (Cell.sy (d b) : Cell k m))).length) - 1)
        (LayQ.back (n + j + 2) (LayQ.go (2 * j + 4) (j + 1) n)) := by
    rw [layRun_one]
    have h := LM_step_push n st0 zero one d (n + j + 2) (LayQ.go (2 * j + 4) (j + 1) n)
      (([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j, Cell.sy (d b)])) ++
        bs.map (fun b => (Cell.sy (d b) : Cell k m))) (by simp)
    have hp5 : ([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j])).length + bs.length + 1
        = (([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j, Cell.sy (d b)])) ++
          bs.map (fun b => (Cell.sy (d b) : Cell k m))).length := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; omega
    rw [hp5]
    exact h
  -- (8) back 回格 0
  have h6 : (layM n st0 zero one d).run ((n + j + 2) + 1)
      (Tg Cell.blank
        ((([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j, Cell.sy (d b)])) ++
          bs.map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep])
        (((([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j, Cell.sy (d b)])) ++
          bs.map (fun b => (Cell.sy (d b) : Cell k m))).length) - 1)
        (LayQ.back (n + j + 2) (LayQ.go (2 * j + 4) (j + 1) n))) =
      Tg Cell.blank (belt st0 (S ++ [layMark zero one j, Cell.sy (d b)]) bs d) 0
        (LayQ.go (2 * j + 4) (j + 1) n) := by
    have hL : (([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j, Cell.sy (d b)])) ++
        bs.map (fun b => (Cell.sy (d b) : Cell k m))).length = 4 + S.length + bs.length := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; omega
    have h := LM_back_run n st0 zero one d (n + j + 2) (LayQ.go (2 * j + 4) (j + 1) n)
      ((([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j, Cell.sy (d b)])) ++
        bs.map (fun b => (Cell.sy (d b) : Cell k m))) ++ [Cell.sep])
      (p := ((([Cell.st st0, Cell.sep] ++ (S ++ [layMark zero one j, Cell.sy (d b)])) ++
        bs.map (fun b => (Cell.sy (d b) : Cell k m))).length) - 1)
      (by rw [hL]; omega) (by rw [len_append_single, hL]; omega)
    have hsub : S.length + (bs.length + 1 + 1) - (n + j + 1) = 0 := by omega
    simpa [hsub, belt, List.append_assoc, List.cons_append] using h
  -- 拼接
  rw [show 2 * n + 2 * j + 8
      = (2 * j + 2) + (1 + (1 + ((bs.length + 1) + (1 + ((n + j + 2) + 1))))) by omega]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, hwr, TM.run_add, h4, TM.run_add, h5, h6]
