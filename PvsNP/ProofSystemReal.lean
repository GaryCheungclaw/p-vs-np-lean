/-
# E9：把 `ProofSystem` 去空洞化

E2 的 `PvsNP/RouteProofComplexity.lean` 里

```
def Tautology (_ : Formula) : Prop := True
```

于是 `ProofSystem.sound` 变成空洞命题，整条分离链其实一次也没用到它。
本文件的目标是让「证明系统」不再是装饰：

1. 真正的命题公式语法 `Formula` 与赋值语义 `eval : (Nat → Bool) → Formula → Bool`，
   `Tautology f := ∀ v, eval v f = true`；并证明两条结构引理（合取/析取）。
2. 重新定义 `ProofSystem`：`check : Formula → Proof → Bool`，
   `sound : ∀ f p, check f p = true → Tautology f` 是**有内容**的前提；
   `PolyBounded` 定义为「每个重言式都有短的、被检查器**接受**的证明」
   （旧定义只要求「存在短的证明对象」，不要求被接受，因此是退化的）。
3. 两个具体系统：
   * `enumSystem`：真值表枚举系统，可靠且完备，`PolyBounded` **成立**；
     诚实注记：它的检查耗时是指数级的，所以它不是 Cook–Reckhow 意义上的
     「多项式时间可检查」系统 —— 这一点在诚实边界一节里明写。
   * `emSystem`：只证明排中律 / 不矛盾律实例的系统，可靠、不完备，
     `PolyBounded` **不成立**（并且这是可证的，不是假设）。
4. 承重定理 `taut_in_NP_of_sound_polyBounded`：证明中**必须**调用 `S.sound`
   —— 这就是 `sound` 从装饰变成承重件的地方。
5. 旧定义是退化情形：同一个「接受一切」检查器在 `Tautology := True` 下是可靠的，
   在真定义下不可靠（`acceptAllCheck_not_sound`）。

诚实边界（重要）：
* 本文件**没有**证明 `P ≠ NP`，也**没有**证明任何下界。EF / Frege 的超多项式下界
  仍是公开问题，在 `lower_bound_separation` 里以显式假设 `hlower : ¬ PolyBounded S` 出现。
* `NP`/`coNP` 不形式化图灵机：`NP` 是抽象类，两条 Cook–Reckhow 方向
  （`CRHardDirection` 与 `NPWitnessCriterion`）都是显式假设，逐条标注，未塞进定义。
* `Formula.size` 采用一元变元计数（`var n` 记 `n + 1`），比标准二进制编码宽松：
  这让 `enumSystem` 的 `PolyBounded` 断言更容易成立，故该断言是弱陈述。
  标准多项式界语义需要二进制编码 + 多项式时间检查器，本文件未形式化后者。
* 两个实例刻意互补：`enumSystem` 长度有界但检查耗时指数级；`emSystem`
  检查是语法判定（标准模型下多项式时间，本文件不形式化时间）但长度无界。
  若某个系统同时满足「多项式时间可检查 + 完备 + `PolyBounded`」，就等于给出
  `TAUT ∈ NP`，从而 `NP = coNP` —— 本文件没有、也不可能在不假设公开问题的
  情况下给出这样的系统。
* 零 sorry / 零 admit / 零新增 axiom。
-/

namespace PvsNP.ProofSystemReal

/-! ## 1. 公式、赋值语义、真重言式 -/

/-- 命题公式：变元、假（⊥）、否定、合取、析取。 -/
inductive Formula where
  | var : Nat → Formula
  | falsum : Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  deriving DecidableEq, Repr

namespace Formula

/-- 赋值语义。 -/
def eval (v : Nat → Bool) : Formula → Bool
  | var n => v n
  | falsum => false
  | neg f => !eval v f
  | conj f g => eval v f && eval v g
  | disj f g => eval v f || eval v g

@[simp] theorem eval_var (v : Nat → Bool) (n : Nat) : eval v (var n) = v n := rfl
@[simp] theorem eval_falsum (v : Nat → Bool) : eval v falsum = false := rfl
@[simp] theorem eval_neg (v : Nat → Bool) (f : Formula) : eval v (neg f) = !eval v f := rfl
@[simp] theorem eval_conj (v : Nat → Bool) (f g : Formula) :
    eval v (conj f g) = (eval v f && eval v g) := rfl
@[simp] theorem eval_disj (v : Nat → Bool) (f g : Formula) :
    eval v (disj f g) = (eval v f || eval v g) := rfl

/-- 语法规模：一元计数（`var n` 记 `n + 1`）。见诚实边界。 -/
def size : Formula → Nat
  | var n => n + 1
  | falsum => 1
  | neg f => size f + 1
  | conj f g => size f + size g + 2
  | disj f g => size f + size g + 2

/-- 变元上界：`f` 的所有变元下标都 `< bound f`。 -/
def bound : Formula → Nat
  | var n => n + 1
  | falsum => 1
  | neg f => bound f
  | conj f g => max (bound f) (bound g)
  | disj f g => max (bound f) (bound g)

/-- `f` 的所有变元都 `< m`（可计算判定）。 -/
def varsBelow : Formula → Nat → Bool
  | var n, m => decide (n < m)
  | falsum, _ => true
  | neg f, m => varsBelow f m
  | conj f g, m => varsBelow f m && varsBelow g m
  | disj f g, m => varsBelow f m && varsBelow g m

@[simp] theorem varsBelow_var (n m : Nat) : varsBelow (var n) m = decide (n < m) := rfl
@[simp] theorem varsBelow_falsum (m : Nat) : varsBelow falsum m = true := rfl
@[simp] theorem varsBelow_neg (f : Formula) (m : Nat) : varsBelow (neg f) m = varsBelow f m := rfl
@[simp] theorem varsBelow_conj (f g : Formula) (m : Nat) :
    varsBelow (conj f g) m = (varsBelow f m && varsBelow g m) := rfl
@[simp] theorem varsBelow_disj (f g : Formula) (m : Nat) :
    varsBelow (disj f g) m = (varsBelow f m && varsBelow g m) := rfl

/-- 上界单调。 -/
theorem varsBelow_mono : ∀ (f : Formula) (m m' : Nat), m ≤ m' →
    varsBelow f m = true → varsBelow f m' = true
  | var n, m, m', hle, h => by
      have hn : n < m := of_decide_eq_true (by simpa [varsBelow] using h)
      have hlt : n < m' := Nat.lt_of_lt_of_le hn hle
      simp [varsBelow, hlt]
  | falsum, _, _, _, _ => rfl
  | neg f, m, m', hle, h => varsBelow_mono f m m' hle h
  | conj f g, m, m', hle, h => by
      have h' : varsBelow f m = true ∧ varsBelow g m = true := by
        simpa [varsBelow, Bool.and_eq_true] using h
      simpa [varsBelow, Bool.and_eq_true] using
        (show varsBelow f m' = true ∧ varsBelow g m' = true from
          ⟨varsBelow_mono f m m' hle h'.1, varsBelow_mono g m m' hle h'.2⟩)
  | disj f g, m, m', hle, h => by
      have h' : varsBelow f m = true ∧ varsBelow g m = true := by
        simpa [varsBelow, Bool.and_eq_true] using h
      simpa [varsBelow, Bool.and_eq_true] using
        (show varsBelow f m' = true ∧ varsBelow g m' = true from
          ⟨varsBelow_mono f m m' hle h'.1, varsBelow_mono g m m' hle h'.2⟩)

/-- `bound f` 确实是一个足够大的上界。 -/
theorem varsBelow_bound : ∀ f : Formula, varsBelow f (bound f) = true
  | var n => by simp [varsBelow, bound]
  | falsum => rfl
  | neg f => varsBelow_bound f
  | conj f g => by
      show varsBelow f (max (bound f) (bound g)) && varsBelow g (max (bound f) (bound g)) = true
      rw [Bool.and_eq_true]
      exact ⟨varsBelow_mono f (bound f) (max (bound f) (bound g)) (Nat.le_max_left _ _)
               (varsBelow_bound f),
             varsBelow_mono g (bound g) (max (bound f) (bound g)) (Nat.le_max_right _ _)
               (varsBelow_bound g)⟩
  | disj f g => by
      show varsBelow f (max (bound f) (bound g)) && varsBelow g (max (bound f) (bound g)) = true
      rw [Bool.and_eq_true]
      exact ⟨varsBelow_mono f (bound f) (max (bound f) (bound g)) (Nat.le_max_left _ _)
               (varsBelow_bound f),
             varsBelow_mono g (bound g) (max (bound f) (bound g)) (Nat.le_max_right _ _)
               (varsBelow_bound g)⟩

/-- `bound` 不超过一元规模。 -/
theorem bound_le_size : ∀ f : Formula, bound f ≤ size f
  | var n => Nat.le_refl _
  | falsum => Nat.le_refl _
  | neg f => by
      show bound f ≤ size f + 1
      exact Nat.le_trans (bound_le_size f) (Nat.le_succ _)
  | conj f g => by
      show max (bound f) (bound g) ≤ size f + size g + 2
      have h1 := bound_le_size f
      have h2 := bound_le_size g
      omega
  | disj f g => by
      show max (bound f) (bound g) ≤ size f + size g + 2
      have h1 := bound_le_size f
      have h2 := bound_le_size g
      omega

end Formula

open Formula

/-- **真重言式**：所有赋值都为真。（E2 里这是 `True`，这里是真的语义。） -/
def Tautology (f : Formula) : Prop := ∀ v : Nat → Bool, eval v f = true

/-! ### 1.1 结构引理 -/

theorem eval_conj_eq_true (v : Nat → Bool) (f g : Formula) :
    eval v (conj f g) = true ↔ eval v f = true ∧ eval v g = true := by
  rw [eval_conj, Bool.and_eq_true]

theorem eval_disj_eq_true (v : Nat → Bool) (f g : Formula) :
    eval v (disj f g) = true ↔ eval v f = true ∨ eval v g = true := by
  rw [eval_disj, Bool.or_eq_true]

/-- 合取保持重言式（双向）。 -/
theorem tautology_conj (f g : Formula) :
    Tautology (conj f g) ↔ Tautology f ∧ Tautology g := by
  constructor
  · intro h
    exact ⟨fun v => ((eval_conj_eq_true v f g).mp (h v)).1,
           fun v => ((eval_conj_eq_true v f g).mp (h v)).2⟩
  · rintro ⟨hf, hg⟩ v
    exact (eval_conj_eq_true v f g).mpr ⟨hf v, hg v⟩

/-- 析取的对偶形式：只要一支恒真，析取就恒真。 -/
theorem tautology_disj_of_left {f g : Formula} (h : Tautology f) :
    Tautology (disj f g) := by
  intro v
  exact (eval_disj_eq_true v f g).mpr (Or.inl (h v))

theorem tautology_disj_of_right {f g : Formula} (h : Tautology g) :
    Tautology (disj f g) := by
  intro v
  exact (eval_disj_eq_true v f g).mpr (Or.inr (h v))

/-- 排中律实例恒真。 -/
theorem tautology_em' (f : Formula) : Tautology (disj (neg f) f) := by
  intro v
  rw [eval_disj, eval_neg]
  cases h : eval v f <;> simp

theorem tautology_em (f : Formula) : Tautology (disj f (neg f)) := by
  intro v
  rw [eval_disj, eval_neg]
  cases h : eval v f <;> simp

/-- 不矛盾律实例恒真。 -/
theorem tautology_lnc (f : Formula) : Tautology (neg (conj f (neg f))) := by
  intro v
  have h : (eval v f && !eval v f) = false := by
    cases hh : eval v f <;> simp
  rw [eval_neg, eval_conj, eval_neg, h]
  rfl

/-- `⊥` 不是重言式（真定义下才有内容；旧定义下这是假的）。 -/
theorem not_tautology_bot : ¬ Tautology (falsum : Formula) := by
  intro h
  have hfalse := h (fun _ => false)
  simp at hfalse

/-- 双重否定保持重言式（双向）。 -/
theorem tautology_neg_neg (f : Formula) :
    Tautology (neg (neg f)) ↔ Tautology f := by
  constructor
  · intro h v
    have hh : eval v (neg (neg f)) = true := h v
    simpa [eval_neg] using hh
  · intro h v
    have hh : eval v f = true := h v
    simpa [eval_neg] using hh

/-! ### 1.2 赋值只依赖有界多个变元 -/

theorem eval_congr_of_varsBelow {f : Formula} {m : Nat} {v w : Nat → Bool}
    (hv : varsBelow f m = true) (h : ∀ k, k < m → v k = w k) :
    eval v f = eval w f := by
  induction f generalizing m with
  | var n =>
      have hn : n < m := of_decide_eq_true (by simpa [varsBelow] using hv)
      simpa using h n hn
  | falsum => rfl
  | neg f ih => simp only [eval_neg]; rw [ih hv h]
  | conj f g ihf ihg =>
      have hv' : varsBelow f m = true ∧ varsBelow g m = true := by
        simpa [varsBelow, Bool.and_eq_true] using hv
      simp only [eval_conj]
      rw [ihf hv'.1 h, ihg hv'.2 h]
  | disj f g ihf ihg =>
      have hv' : varsBelow f m = true ∧ varsBelow g m = true := by
        simpa [varsBelow, Bool.and_eq_true] using hv
      simp only [eval_disj]
      rw [ihf hv'.1 h, ihg hv'.2 h]

/-! ### 1.3 前 `n` 个变元上的全部赋值枚举 -/

/-- 前 `n` 个变元上的全部 `2^n` 个赋值。 -/
def assigns : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | n + 1 =>
      (assigns n).map (fun v k => if k = n then false else v k) ++
      (assigns n).map (fun v k => if k = n then true else v k)

/-- 枚举是完备的：任一赋值都在前 `n` 位上与表中某个赋值一致。 -/
theorem exists_assigns_agree (n : Nat) (v : Nat → Bool) :
    ∃ w ∈ assigns n, ∀ k, k < n → v k = w k := by
  induction n generalizing v with
  | zero =>
      refine ⟨fun _ => false, ?_, ?_⟩
      · simp [assigns]
      · intro k hk
        omega
  | succ n ih =>
      obtain ⟨w, hw, hagree⟩ := ih v
      by_cases hn : v n = false
      · refine ⟨fun k => if k = n then false else w k, ?_, ?_⟩
        · show (fun k => if k = n then false else w k) ∈
            (assigns n).map (fun v k => if k = n then false else v k) ++
            (assigns n).map (fun v k => if k = n then true else v k)
          exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨w, hw, rfl⟩))
        · intro k hk
          by_cases hkn : k = n
          · subst k
            simp [hn]
          · have hk' : k < n := by omega
            simp [hkn, hagree k hk']
      · have hn' : v n = true := by
          cases h : v n <;> simp_all
        refine ⟨fun k => if k = n then true else w k, ?_, ?_⟩
        · show (fun k => if k = n then true else w k) ∈
            (assigns n).map (fun v k => if k = n then false else v k) ++
            (assigns n).map (fun v k => if k = n then true else v k)
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨w, hw, rfl⟩))
        · intro k hk
          by_cases hkn : k = n
          · subst k
            simp [hn']
          · have hk' : k < n := by omega
            simp [hkn, hagree k hk']

/-! ## 2. 语言与复杂度类（最小抽象） -/

/-- 语言 = 公式集合。标准定义里语言是 `{0,1}*` 的子集；
这里省略编码步骤（编码不改变本文件的论证结构），在诚实边界里标注。 -/
abbrev Language := Formula → Prop

/-- 复杂度类 = 语言的集合。 -/
abbrev Class := Language → Prop

/-- 补语言。 -/
def compl (L : Language) : Language := fun f => ¬ L f

/-- `coNP`：`NP` 中语言的补的全体（标准定义的逐字翻译）。 -/
def coNPOf (NP : Class) : Class := fun L => NP (compl L)

/-- 重言式语言。 -/
def TAUT : Language := fun f => Tautology f

/-! ## 3. 去空洞化后的证明系统 -/

/-- 命题证明系统。

与 E2 的差别：
* `Proof` 不再是依赖类型 `Formula → Type`（旧写法让 `PolyBounded` 的陈述很别扭）；
* `check : Formula → Proof → Bool`；
* `sound` 的结论是**真**重言式，因此它是一条有内容的前提。

`Proof` 是「证明对象」的类型，`length` 是它的长度度量。 -/
structure ProofSystem where
  Proof : Type
  check : Formula → Proof → Bool
  sound : ∀ (f : Formula) (p : Proof), check f p = true → Tautology f
  length : Formula → Proof → Nat

/-- `S` 完备：每个重言式都有被接受的证明。 -/
def Complete (S : ProofSystem) : Prop :=
  ∀ f : Formula, Tautology f → ∃ p : S.Proof, S.check f p = true

/-- `L` 有一族短接受证明：存在常数 `c`，`L` 中每个公式都有长度
`≤ (|f|+1)^c + c` 的、被 `S.check` 接受的证明。

注意这里**必须**有 `S.check f p = true`：旧 E2 的 `PolyBounded` 只要求
「存在短证明对象」，不要求被接受，于是「拒绝一切」的系统也会自动满足 —— 那是退化的。 -/
def ShortProofsFor (S : ProofSystem) (L : Language) : Prop :=
  ∃ c : Nat, ∀ f : Formula, L f →
    ∃ p : S.Proof, S.check f p = true ∧ S.length f p ≤ (Formula.size f + 1) ^ c + c

/-- `S` 多项式有界：每个重言式都有短的**被接受**证明。 -/
def PolyBounded (S : ProofSystem) : Prop := ShortProofsFor S TAUT

/-! ## 3. 具体系统之一：真值表枚举（可靠 + 完备 + 长度多项式有界） -/

/-- 枚举检查器：`p` 是要求枚举的变元个数。 -/
def enumCheck (f : Formula) (p : Nat) : Bool :=
  Formula.varsBelow f p && (assigns p).all (fun v => eval v f)

/-- 枚举检查器可靠。 -/
theorem enumCheck_sound {f : Formula} {p : Nat} (h : enumCheck f p = true) :
    Tautology f := by
  rw [enumCheck, Bool.and_eq_true] at h
  obtain ⟨hvars, hall⟩ := h
  intro v
  obtain ⟨w, hw, hagree⟩ := exists_assigns_agree p v
  have hw' : eval w f = true := (List.all_eq_true.mp hall) w hw
  rw [eval_congr_of_varsBelow hvars hagree]
  exact hw'

/-- 枚举检查器完备（取枚举上界 `= bound f` 即可）。 -/
theorem enumCheck_complete {f : Formula} (h : Tautology f) :
    enumCheck f (Formula.bound f) = true := by
  rw [enumCheck, Bool.and_eq_true]
  refine ⟨Formula.varsBelow_bound f, ?_⟩
  rw [List.all_eq_true]
  intro v _
  exact h v

/-- 真值表枚举系统。 -/
def enumSystem : ProofSystem where
  Proof := Nat
  check := enumCheck
  sound := fun _ _ h => enumCheck_sound h
  length := fun _ p => p

theorem enumSystem_complete : Complete enumSystem :=
  fun f hf => ⟨Formula.bound f, enumCheck_complete hf⟩

/-- 枚举系统长度多项式有界（常数 `c = 1`）。
诚实注记：`length` 只是枚举上界的数值，真正的**检查耗时**是 `2^p`，
所以这个系统不是多项式时间可检查的 —— 见文件头的诚实边界。 -/
theorem enumSystem_polyBounded : PolyBounded enumSystem := by
  refine ⟨1, ?_⟩
  intro f hf
  refine ⟨Formula.bound f, enumCheck_complete hf, ?_⟩
  show Formula.bound f ≤ (Formula.size f + 1) ^ 1 + 1
  have h := Formula.bound_le_size f
  rw [Nat.pow_one]
  omega

/-! ## 4. 具体系统之二：只证排中律 / 不矛盾律（可靠、不完备、无多项式界） -/

/-- 证明对象：排中律实例或不矛盾律实例，带一个见证公式。 -/
inductive EMProof where
  | em (f : Formula)
  | lnc (f : Formula)

/-- 检查器：只接受形状恰好匹配的公式。 -/
def emCheck : Formula → EMProof → Bool
  | g, EMProof.em f => decide (g = disj f (neg f))
  | g, EMProof.lnc f => decide (g = neg (conj f (neg f)))

/-- `emSystem` 可靠：检查通过意味着公式就是排中律/不矛盾律实例。 -/
theorem emCheck_sound {f : Formula} {p : EMProof} (h : emCheck f p = true) :
    Tautology f := by
  cases p with
  | em g =>
      have hg : f = disj g (neg g) := of_decide_eq_true (by simpa [emCheck] using h)
      rw [hg]
      exact tautology_em g
  | lnc g =>
      have hg : f = neg (conj g (neg g)) := of_decide_eq_true (by simpa [emCheck] using h)
      rw [hg]
      exact tautology_lnc g

/-- `emSystem` 非空：它确实接受一些证明（可靠性不是空真）。 -/
theorem emSystem_accepts :
    ∃ p : EMProof, emCheck (disj (var 0) (neg (var 0))) p = true :=
  ⟨EMProof.em (var 0), by decide⟩

/-- 反例公式：`¬x ∨ x` 是真重言式，但不是 `or f (¬f)` 的形状。 -/
def badFormula : Formula := disj (neg (var 0)) (var 0)

theorem badFormula_tautology : Tautology badFormula := by
  simpa [badFormula] using tautology_em' (var 0)

/-- 枚举型证明（`em` 构造子）都拒绝 `badFormula`。 -/
theorem emCheck_bad_em (g : Formula) :
    emCheck badFormula (EMProof.em g) = false := by
  show decide (disj (neg (var 0)) (var 0) = disj g (neg g)) = false
  rw [decide_eq_false_iff_not]
  intro h
  injection h with h1 h2
  rw [← h1] at h2
  exact absurd h2 (by decide)

/-- 不矛盾律型证明（`lnc` 构造子）都拒绝 `badFormula`。 -/
theorem emCheck_bad_lnc (g : Formula) :
    emCheck badFormula (EMProof.lnc g) = false := by
  show decide (disj (neg (var 0)) (var 0) = neg (conj g (neg g))) = false
  rw [decide_eq_false_iff_not]
  intro h
  cases h

/-- 所以 `badFormula` 没有任何被接受的证明。 -/
theorem emCheck_badFormula_false (p : EMProof) : emCheck badFormula p = false := by
  cases p with
  | em g => exact emCheck_bad_em g
  | lnc g => exact emCheck_bad_lnc g

/-- 排中律/不矛盾律系统。 -/
def emSystem : ProofSystem where
  Proof := EMProof
  check := emCheck
  sound := fun _ _ h => emCheck_sound h
  length := fun _ _ => 1

/-- **诚实结论**：`emSystem` **不是**多项式有界的 ——
它连 `¬x ∨ x` 都证不出来，尽管那是重言式。
（这不是下界定理：`emSystem` 本来就是个玩具系统；结论是**可证的** `¬ PolyBounded`。） -/
theorem emSystem_not_polyBounded : ¬ PolyBounded emSystem := by
  rintro ⟨c, hc⟩
  obtain ⟨p, hacc, _⟩ := hc badFormula badFormula_tautology
  have hfalse : emCheck badFormula p = false := emCheck_badFormula_false p
  change emCheck badFormula p = true at hacc
  rw [hfalse] at hacc
  exact Bool.noConfusion hacc

/-- **NP 验证者判据**（显式假设，单向）：
若 `S.check` 对 `L` 是可靠的（接受 ⇒ `L`），且 `L` 中每个公式都有短接受证明，
则 `L ∈ NP`。

这是 NP 定义里「验证者正确性 + 完备证书」这一步的抽象写法；本文件不形式化
图灵机与多项式时间，故列为显式假设。**关键**：使用它时必须提供
「接受 ⇒ `L`」这一项，而对 `L = TAUT` 这一项正是 `S.sound`。 -/
def NPWitnessCriterion (S : ProofSystem) (NP : Class) : Prop :=
  ∀ L : Language, (∀ f p, S.check f p = true → L f) → ShortProofsFor S L → NP L

/-- **Cook–Reckhow 的困难方向**（显式假设）：
`TAUT ∈ NP` ⇒ `S` 有短的接受证明。

文献里对 EF 这类系统通常这样表述（「EF 多项式有界 ⟺ NP = coNP」），
但其中用到「S 最优 / 能模拟其他系统」的论证，本文件不形式化、也不裁决；
这里把它整体列为显式假设。它不是公开问题（EF 下界才是），
但在本抽象层里属于未证的外部事实。 -/
def CRHardDirection (S : ProofSystem) (NP : Class) : Prop :=
  NP TAUT → PolyBounded S

/-! ## 6. `sound` 承重定理 -/

/-- **承重定理**：可靠 + 短接受证明 ⇒ `TAUT ∈ NP`。

证明里唯一需要动脑的一步，是把 `NPWitnessCriterion` 要求的
「接受 ⇒ `TAUT`」填出来：那正是 `S.sound`。
把 `Tautology` 换回旧定义 `True`，这一项变成 `fun _ _ _ => trivial`，
整条定理就成了废话 —— 这正是旧结构「装饰化」的根源。 -/
theorem taut_in_NP_of_sound_polyBounded (S : ProofSystem) (NP : Class)
    (hcrit : NPWitnessCriterion S NP) (hpb : PolyBounded S) :
    NP TAUT :=
  hcrit TAUT (fun f p hacc => S.sound f p hacc) hpb

/-- 同一件事的显式形式：可靠性是「验证者正确性」。 -/
theorem check_accepts_only_tautologies (S : ProofSystem) {f : Formula} {p : S.Proof}
    (h : S.check f p = true) : Tautology f :=
  S.sound f p h

/-! ## 7. 分离定理（带显式假设账） -/

/-- **主定理**：若
* `NP` 的成员资格由 `S` 的验证者判据刻画（`hcrit`，显式假设）；
* `TAUT ∈ NP ⇒ PolyBounded S`（`hhard`，显式假设，Cook–Reckhow 困难方向）；
* `TAUT ∈ coNP`（`hTAUT`，显式假设：`TAUT` 是 coNP 完全问题）；
* `S` 没有多项式界（`hlower`，**公开问题**：对 EF/Frege 未知），

则 `NP ≠ coNP`。同时给出双向等价 `NP TAUT ↔ PolyBounded S`；
其中 `⇐` 方向由 `sound` 承重（见上一节）。

诚实声明：本定理**没有**证明 `P ≠ NP`。`hlower` 是公开问题，原样保留为假设。
`hcrit`/`hhard`/`hTAUT` 也都是显式假设，未塞进任何定义。 -/
theorem lower_bound_separation
    (S : ProofSystem) (NP : Class)
    (hcrit : NPWitnessCriterion S NP)
    (hhard : CRHardDirection S NP)
    (hTAUT : coNPOf NP TAUT)
    (hlower : ¬ PolyBounded S) :
    (NP TAUT ↔ PolyBounded S) ∧ NP ≠ coNPOf NP := by
  have hnot : ¬ NP TAUT := fun h => hlower (hhard h)
  have hsep : NP ≠ coNPOf NP := by
    intro hEq
    apply hnot
    rw [hEq]
    exact hTAUT
  refine ⟨⟨hhard, ?_⟩, hsep⟩
  intro hpb
  exact taut_in_NP_of_sound_polyBounded S NP hcrit hpb

/-! ## 7.1 假设组的非空性见证（防空真）

主定理有四条显式假设。如果它们彼此矛盾，定理就是空真的 —— 那和 E2 的毛病同类。
本节给出一个具体模型：`emSystem` + 玩具类 `toyNP`，四条假设同时成立，
主定理的结论也因此真的落到一个（玩具）分离上。

**注意**：这不是 `NP ≠ coNP` 的真实证明。`toyNP` 是人为构造的玩具类，
唯一目的是证明假设组**可满足**（非空真）。真实分离仍需 `hlower` 这个公开问题。 -/

/-- `emSystem` 的接受集。 -/
def emAccepted : Language := fun f => ∃ p : EMProof, emCheck f p = true

/-- 玩具 NP：只含两个语言 —— `emSystem` 的接受集、以及 `TAUT` 的补。 -/
def toyNP : Class := fun L => L = emAccepted ∨ L = compl TAUT

/-- 玩具 NP 满足验证者判据：`VC ∧ SP` 强制 `L = emAccepted`。 -/
theorem toyNP_criterion : NPWitnessCriterion emSystem toyNP := by
  intro L hVC hSP
  obtain ⟨c, hc⟩ := hSP
  left
  funext f
  apply propext
  constructor
  · intro hL
    obtain ⟨p, hacc, _⟩ := hc f hL
    exact ⟨p, hacc⟩
  · rintro ⟨p, hacc⟩
    exact hVC f p hacc

/-- 玩具 NP 满足 Cook–Reckhow 困难方向（因为 `TAUT ∉ toyNP`，蕴含空真）。 -/
theorem toyNP_hard : CRHardDirection emSystem toyNP := by
  intro h
  rcases h with h | h
  · exfalso
    have hb : emAccepted badFormula := by
      rw [← h]
      exact badFormula_tautology
    obtain ⟨p, hp⟩ := hb
    have hfalse := emCheck_badFormula_false p
    rw [hfalse] at hp
    exact Bool.noConfusion hp
  · exfalso
    have h1 : TAUT (falsum : Formula) := by
      rw [h]
      exact not_tautology_bot
    exact not_tautology_bot h1

/-- 四条假设同时成立：主定理的假设组不是矛盾的。 -/
theorem toy_hypotheses_satisfiable :
    NPWitnessCriterion emSystem toyNP ∧ CRHardDirection emSystem toyNP ∧
      coNPOf toyNP TAUT ∧ ¬ PolyBounded emSystem :=
  ⟨toyNP_criterion, toyNP_hard, Or.inr rfl, emSystem_not_polyBounded⟩

/-- 主定理在具体模型上确实给出分离 —— 结论不是空转。 -/
theorem toy_separation : toyNP ≠ coNPOf toyNP :=
  (lower_bound_separation emSystem toyNP toyNP_criterion toyNP_hard (Or.inr rfl)
    emSystem_not_polyBounded).2

/-! ## 8. 旧定义是退化情形（`Tautology := True` 为什么必须换掉） -/

/-- 旧定义（E2）：所有公式都是「重言式」。 -/
def OldTautology (_ : Formula) : Prop := True

/-- 同一个「接受一切」检查器。 -/
def acceptAllCheck : Formula → Unit → Bool := fun _ _ => true

/-- 在旧定义下，它「可靠」—— 因为结论恒真。 -/
theorem acceptAll_sound_under_old : ∀ f p, acceptAllCheck f p = true → OldTautology f :=
  fun _ _ _ => trivial

/-- 在真定义下，它不可靠：`⊥` 不是重言式，却被接受。 -/
theorem acceptAllCheck_not_sound :
    ¬ ∀ (f : Formula) (p : Unit), acceptAllCheck f p = true → Tautology f := by
  intro h
  have hbot : Tautology (falsum : Formula) := h falsum () rfl
  have hfalse := hbot (fun _ => false)
  simp at hfalse

/-- 更一般地：**任何**证明系统的检查器都不能接受 `⊥`。
这就是「`sound` 非空洞化」的直接后果，也是旧定义下不可能有的约束。 -/
theorem no_system_accepts_falsum (S : ProofSystem) (p : S.Proof) :
    S.check falsum p ≠ true := by
  intro h
  have hT : Tautology (falsum : Formula) := S.sound falsum p h
  have hfalse := hT (fun _ => false)
  simp at hfalse

/-- 旧定义下「一切公式都是重言式」与真定义冲突的见证。 -/
theorem old_tautology_bot : OldTautology falsum := trivial

/-! ## 9. 公理足迹 -/

#print axioms tautology_conj
#print axioms taut_in_NP_of_sound_polyBounded
#print axioms enumSystem_polyBounded
#print axioms emSystem_not_polyBounded
#print axioms lower_bound_separation
#print axioms acceptAllCheck_not_sound
#print axioms toy_hypotheses_satisfiable
#print axioms toy_separation

end PvsNP.ProofSystemReal
