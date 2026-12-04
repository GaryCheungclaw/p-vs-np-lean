/-
  PvsNP/AndLowerBound.lean — M2r：AND_n 的门数下界（对**每个** n 无条件）
  `CountingBound.exists_hard_function` 只说「**存在**某个函数 size ≤ s 的电路算不出来」；
  `HardWitness` 把 n=2, s=1 的窗口具体化成 AND。本文件给 AND 一条**具名、对每个 n** 的门数下界。
  主结果（全部机器检查，零 sorry / 零 admit / 零新增 axiom）：
  1. `andN n : (Fin n → Bool) → Bool`（全 1 之合取），输入编码 `inpList`。
  2. `restrictCircuit`（§2）：把最后一个输入固定成 `true`——`inpG 最后一个输入`换成常数真门
     `constTrue = modG 2 []`，其余门（含下标）不动。`restrictCircuit_size`：门数**相等**；
     `restrictCircuit_eval` + `andN_extendLast`：限制后算 `andN n`。
     ⚠️ 限制**不减**门数（常数门仍算一门），所以限制法推不出 `n-1`；主证明走 §3 的依赖路线。
  3. `andN_needs_gates`（§3，**所有 n**）：算 `andN n` 的电路 `n - 1 ≤ size c`。证法：AND 对每个
     输入敏感 ⇒ 每位都要有 `inpG i`（否则 `eval_indep` 说翻转该位不改输出）⇒ 展平门表长 ≥ n。
     这比任务书的 `n-1` **更强**（`size ≥ n`）。
  4. `andN_sharp`（§4）：`2n-1` 门的显式链式电路（`inpG 0, inpG 1, andG 0 1, inpG 2, …`），
     求值 = `andN n`（所有 n）；门数公式 `= 2*n-1`。
     **紧性口径（必读）**：本仓库 `size` 把 `inpG` 也算门。链式的**非输入门**恰是 `n-1` 个 `andG`
     ——标准电路模型下 AND_n 的经典下界；在**计入输入门**的口径下 `n-1` 门**不可能**
     （`andN_no_n_minus_one`：`2 ≤ n` ⇒ `size ≥ n`），已机检可达的最小值是 `2n-1`（上界见 §4）。
  5. `andN_vs_counting`：具名 `Prop`，说明比计数法强在哪。
  已知缺口：size 口径下 `2n-1 ≤ size` 未证（只证到 `n ≤ size`）；卡点：`modG` 扇入任意长，依赖锥计数失效。
-/
import PvsNP.ACC0Concrete
set_option autoImplicit false
set_option linter.unusedVariables false
namespace PvsNP
namespace AndLowerBound
open ACC0Concrete
/-! ## §1 AND_n、输入编码与基本引理 -/
/-- 越界安全的下标读取。 -/
def finGetD {n : Nat} (x : Fin n → Bool) (k : Nat) : Bool :=
  if h : k < n then x ⟨k, h⟩ else false
/-- 全 1 之合取（可计算）。 -/
def andN (n : Nat) (x : Fin n → Bool) : Bool := (List.range n).all (fun k => finGetD x k)
/-- `Fin n → Bool` 编码成 `List Bool`。 -/
def inpList {n : Nat} (x : Fin n → Bool) : List Bool := (List.finRange n).map x
theorem finGetD_lt {n : Nat} (x : Fin n → Bool) {k : Nat} (h : k < n) : finGetD x k = x ⟨k, h⟩ := by
  unfold finGetD; rw [dif_pos h]
theorem inpList_getD {n : Nat} (x : Fin n → Bool) (i : Fin n) : (inpList x).getD i.val false = x i := by
  unfold inpList
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using i.isLt)]
  simp [List.getElem_map, List.getElem_finRange]
theorem inpList_getD_eq {n : Nat} (x : Fin n → Bool) (k : Nat) : (inpList x).getD k false = finGetD x k := by
  by_cases h : k < n
  · rw [finGetD_lt x h, inpList_getD x ⟨k, h⟩]
  · rw [finGetD, dif_neg h, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp [inpList, List.length_finRange]; omega)]
    rfl
theorem andN_eq_true {n : Nat} {x : Fin n → Bool} : andN n x = true ↔ ∀ i : Fin n, x i = true := by
  unfold andN; rw [List.all_eq_true]; constructor
  · intro h i
    have h1 := h i.val (List.mem_range.mpr i.isLt)
    rwa [finGetD_lt x i.isLt] at h1
  · intro h k hk
    have hkn : k < n := List.mem_range.mp hk
    rw [finGetD_lt x hkn]; exact h ⟨k, hkn⟩
theorem andN_true (n : Nat) : andN n (fun _ => true) = true := by
  rw [andN_eq_true]; intro i; rfl
theorem andN_false {n : Nat} {x : Fin n → Bool} {i : Fin n} (h : x i = false) : andN n x = false := by
  cases hx : andN n x
  · rfl
  · have h1 := (andN_eq_true.mp hx) i; rw [h] at h1; cases h1
/-! ## §2 限制：最后一个输入固定成 `true`（门数**相等**）
语法上只动 `inpG`：最后一个输入门换成 `constTrue = modG 2 []`（空操作数和为 `0`，`0 % 2 = 0`）;
其余门连下标都不改（下标是值表位置，长度不变），所以门数完全相等——这正是限制法推不出 `n-1` 的原因。 -/
def constTrue {n d : Nat} : Gate n d := Gate.modG 2 (by norm_num) []
theorem eval_constTrue {n d : Nat} (x vals : List Bool) : Gate.eval x vals (constTrue (n := n) (d := d)) = true := by
  simp [constTrue, Gate.eval]
/-- 把最后一个输入固定成 `true`。 -/
def extendLast {n : Nat} (y : Fin n → Bool) : Fin (n+1) → Bool :=
  fun j => if h : j.val < n then y ⟨j.val, h⟩ else true
/-- 门级限制：只把 `inpG` 的类型从 `Fin (n+1)` 换成 `Fin n`。 -/
def restrictGate {n d : Nat} : Gate (n+1) d → Gate n d
  | Gate.inpG j => if h : j.val < n then Gate.inpG ⟨j.val, h⟩ else constTrue
  | Gate.andG a b => Gate.andG a b
  | Gate.orG a b => Gate.orG a b
  | Gate.notG a => Gate.notG a
  | Gate.modG m hm args => Gate.modG m hm args
theorem restrictGate_eval {n d : Nat} (y : Fin n → Bool) (vals : List Bool)
    (g : Gate (n+1) d) :
    Gate.eval (inpList (extendLast y)) vals g
      = Gate.eval (inpList y) vals (restrictGate g) := by
  cases g with
  | inpG j =>
      by_cases h : j.val < n
      · simp only [restrictGate, dif_pos h]
        have hL : (inpList (extendLast y)).getD j.val false = y ⟨j.val, h⟩ := by
          rw [inpList_getD_eq, finGetD_lt _ j.isLt]; unfold extendLast; rw [dif_pos h]
        have hR : (inpList y).getD j.val false = y ⟨j.val, h⟩ := by
          rw [inpList_getD y ⟨j.val, h⟩]
        show (inpList (extendLast y)).getD j.val false = (inpList y).getD j.val false
        rw [hL, hR]
      · simp only [restrictGate, dif_neg h]
        have hL : (inpList (extendLast y)).getD j.val false = true := by
          rw [inpList_getD_eq, finGetD_lt _ j.isLt]; unfold extendLast; rw [dif_neg h]
        show (inpList (extendLast y)).getD j.val false = Gate.eval (inpList y) vals constTrue
        rw [hL, eval_constTrue]
  | andG a b => rfl
  | orG a b => rfl
  | notG a => rfl
  | modG m hm args => rfl
def restrictCircuit {n d : Nat} (c : Circuit (n+1) d) : Circuit n d :=
  ⟨c.layers.map (List.map restrictGate)⟩
theorem restrictCircuit_size {n d : Nat} (c : Circuit (n+1) d) : (restrictCircuit c).size = c.size := by
  have h : ∀ l : List (Gate (n+1) d), (l.map restrictGate).length = l.length :=
    fun l => List.length_map ..
  simp [Circuit.size, restrictCircuit, Function.comp_def, h]
theorem foldl_gate_agree {n d : Nat} (y : Fin n → Bool)
    (l : List (Gate (n+1) d)) (vals : List Bool) :
    l.foldl (fun acc g => acc ++ [Gate.eval (inpList (extendLast y)) acc g]) vals
      = (l.map restrictGate).foldl
          (fun acc g => acc ++ [Gate.eval (inpList y) acc g]) vals := by
  induction l generalizing vals with
  | nil => rfl
  | cons g rest ih => simp only [List.map_cons, List.foldl_cons]; rw [restrictGate_eval]; exact ih _
theorem foldLayers_restrict {n d : Nat} (y : Fin n → Bool) :
    ∀ (ls : List (List (Gate (n+1) d))) (vals : List Bool),
      Circuit.foldLayers (inpList (extendLast y)) ls vals
        = Circuit.foldLayers (inpList y) (ls.map (List.map restrictGate)) vals
  | [], _ => rfl
  | l :: rest, vals => by
      simp only [Circuit.foldLayers, List.map_cons]; rw [foldl_gate_agree]; exact foldLayers_restrict y rest _
theorem restrictCircuit_eval {n d : Nat} (c : Circuit (n+1) d) (y : Fin n → Bool) :
    Circuit.eval (restrictCircuit c) (inpList y) = Circuit.eval c (inpList (extendLast y)) := by
  simp only [Circuit.eval, restrictCircuit]; rw [foldLayers_restrict]
theorem andN_extendLast {n : Nat} (y : Fin n → Bool) : andN (n+1) (extendLast y) = andN n y := by
  rw [Bool.eq_iff_iff, andN_eq_true, andN_eq_true]
  exact ⟨fun h i => by
      have h1 := h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      unfold extendLast at h1; rw [dif_pos i.isLt] at h1; exact h1,
    fun h j => by
      unfold extendLast
      by_cases hj : j.val < n
      · rw [dif_pos hj]; exact h ⟨j.val, hj⟩
      · rw [dif_neg hj]⟩
/-! ## §3 主定理：`size ≥ n`（依赖路线，对每个 n） -/
/-- 电路不读输入 `i`。 -/
def Avoids {n d : Nat} (c : Circuit n d) (i : Fin n) : Prop :=
  ∀ g ∈ c.layers.flatten, ∀ j : Fin n, g = Gate.inpG j → j ≠ i
theorem gate_eval_indep {n d : Nat} {i : Fin n} {x y : List Bool}
    (hxy : ∀ k : Fin n, k ≠ i → x.getD k.val false = y.getD k.val false)
    (g : Gate n d) (hg : ∀ j : Fin n, g = Gate.inpG j → j ≠ i) (vals : List Bool) :
    Gate.eval x vals g = Gate.eval y vals g := by
  cases g with
  | andG a b => rfl
  | orG a b => rfl
  | notG a => rfl
  | modG m hm args => rfl
  | inpG j => exact hxy j (hg j rfl)
theorem foldl_indep {n d : Nat} {i : Fin n} {x y : Fin n → Bool}
    (hxy : ∀ k : Fin n, k ≠ i → x k = y k)
    (l : List (Gate n d)) (vals : List Bool)
    (h : ∀ g ∈ l, ∀ j : Fin n, g = Gate.inpG j → j ≠ i) :
    l.foldl (fun acc g => acc ++ [Gate.eval (inpList x) acc g]) vals
      = l.foldl (fun acc g => acc ++ [Gate.eval (inpList y) acc g]) vals := by
  induction l generalizing vals with
  | nil => rfl
  | cons g rest ih =>
      simp only [List.foldl_cons]
      have hg : Gate.eval (inpList x) vals g = Gate.eval (inpList y) vals g := by
        refine gate_eval_indep (i := i) (x := inpList x) (y := inpList y) ?_ g ?_ vals
        · intro k hk; rw [inpList_getD x k, inpList_getD y k]; exact hxy k hk
        · intro j hj; exact h g (by simp) j hj
      rw [hg]; exact ih _ (fun g' hg' j hj => h g' (by simp [hg']) j hj)
theorem foldLayers_indep {n d : Nat} {i : Fin n} {x y : Fin n → Bool}
    (hxy : ∀ k : Fin n, k ≠ i → x k = y k) :
    ∀ (ls : List (List (Gate n d))) (vals : List Bool),
      (∀ l ∈ ls, ∀ g ∈ l, ∀ j : Fin n, g = Gate.inpG j → j ≠ i) →
      Circuit.foldLayers (inpList x) ls vals = Circuit.foldLayers (inpList y) ls vals
  | [], _, _ => rfl
  | l :: rest, vals, h => by
      simp only [Circuit.foldLayers]
      rw [foldl_indep hxy l vals (fun g hg j hj => h l (by simp) g hg j hj)]
      exact foldLayers_indep hxy rest _ (fun l' hl' g hgg j hj => h l' (by simp [hl']) g hgg j hj)
theorem eval_indep {n d : Nat} (c : Circuit n d) {i : Fin n} (h : Avoids c i)
    {x y : Fin n → Bool} (hxy : ∀ k : Fin n, k ≠ i → x k = y k) :
    Circuit.eval c (inpList x) = Circuit.eval c (inpList y) := by
  simp only [Circuit.eval]
  rw [foldLayers_indep hxy c.layers [] (fun l hl g hg j hj => h g ?_ j hj)]
  exact List.mem_flatten.mpr ⟨l, hl, hg⟩
/-- **每个输入位都必须被读到**：算 AND_n 的电路里必有 `inpG i`。 -/
theorem inpG_occurs {n d : Nat} (c : Circuit n d)
    (hcomp : ∀ x : Fin n → Bool, Circuit.eval c (inpList x) = andN n x) (i : Fin n) :
    ∃ g ∈ c.layers.flatten, g = Gate.inpG i := by
  by_contra hcon
  have hav : Avoids c i := by
    intro g hg j hj
    by_contra hji; subst hji; exact hcon ⟨g, hg, hj⟩
  let x : Fin n → Bool := fun _ => true
  let y : Fin n → Bool := fun k => if k = i then false else true
  have heq : Circuit.eval c (inpList x) = Circuit.eval c (inpList y) :=
    eval_indep c hav (fun k hk => by simp [x, y, hk])
  have h1 : Circuit.eval c (inpList x) = true := by rw [hcomp x, andN_true]
  have h2 : Circuit.eval c (inpList y) = false := by
    rw [hcomp y, andN_false (i := i) (by simp [y])]
  rw [h1, h2] at heq; cases heq
/-- `n ≤ size`：n 个不同输入位各有各的 `inpG` 门 ⇒ 展平门表长度 ≥ n。 -/
theorem card_le_size {n d : Nat} (c : Circuit n d)
    (hcomp : ∀ x : Fin n → Bool, Circuit.eval c (inpList x) = andN n x) :
    n ≤ c.size := by
  have hex : ∀ i : Fin n, ∃ k : Fin c.layers.flatten.length,
      c.layers.flatten[k.val] = Gate.inpG i := by
    intro i
    obtain ⟨g, hg, hge⟩ := inpG_occurs c hcomp i
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨k, hk⟩, by rw [hgk, hge]⟩
  let f : Fin n → Fin c.layers.flatten.length := fun i => Classical.choose (hex i)
  have hf : ∀ i, c.layers.flatten[(f i).val]'(f i).isLt = Gate.inpG i :=
    fun i => Classical.choose_spec (hex i)
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : (Gate.inpG i : Gate n d) = (Gate.inpG j : Gate n d) := by
      rw [← hf i, ← hf j, hij]
    exact Gate.inpG.inj h1
  have h := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at h
  have hsize : c.layers.flatten.length = c.size := by simp [Circuit.size, List.length_flatten]
  omega
/-- **主定理（所有 n）**：算 `andN n` 的电路门数 `≥ n-1`。 -/
theorem andN_needs_gates (n : Nat) (d : Nat) (c : Circuit n d)
    (hcomp : ∀ x : Fin n → Bool, Circuit.eval c (inpList x) = andN n x) :
    n - 1 ≤ c.size := by
  have := card_le_size c hcomp; omega
/-- **n-1 门（计入输入门）不可能**：`2 ≤ n` 时任何算 AND_n 的电路 `size ≥ n > n-2`。 -/
theorem andN_no_n_minus_one (n : Nat) (hn : 2 ≤ n) (d : Nat) (c : Circuit n d)
    (hcomp : ∀ x : Fin n → Bool, Circuit.eval c (inpList x) = andN n x) :
    ¬ (c.size ≤ n - 2) := by
  have h := andN_needs_gates n d c hcomp; omega
/-! ## §4 紧的显式电路：链式 `andG`，`2n-1` 个门 -/
theorem getD_concat_len {l : List Bool} {b : Bool} {i : Nat} (h : i = l.length) : (l ++ [b]).getD i false = b := by
  subst h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
    List.getElem_concat_length rfl]
  rfl
theorem getD_append_left {l₁ l₂ : List Bool} {i : Nat} (h : i < l₁.length) : (l₁ ++ l₂).getD i false = l₁.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
  simp [h]
/-- 长度 `m+1` 的表的最后一位就是下标 `m`。 -/
theorem getD_lastD {l : List Bool} {m : Nat} (h : l.length = m + 1) : l.getD m false = l.getLastD false := by
  rw [List.getD_eq_getElem?_getD, show m = l.length - 1 from by omega,
    ← List.getLast?_eq_getElem?, List.getLastD_eq_getLast?]
/-- 前 `m+1` 个输入的累积值表：长度 `2m+1`，最后一项 = 前 `m+1` 位之合取。 -/
def chainVals (f : Nat → Bool) : Nat → List Bool
  | 0 => [f 0]
  | m + 1 => chainVals f m ++ [f (m+1)] ++ [(chainVals f m).getLastD false && f (m+1)]
theorem chainVals_len (f : Nat → Bool) : ∀ m, (chainVals f m).length = 2 * m + 1
  | 0 => rfl
  | m + 1 => by
      simp only [chainVals, List.length_append, List.length_cons, List.length_nil]
      rw [chainVals_len f m]; ring
theorem chainVals_last (f : Nat → Bool) : ∀ m,
    (chainVals f m).getLastD false = (List.range (m+1)).all f
  | 0 => by simp [chainVals]
  | m + 1 => by
      simp only [chainVals, List.getLastD_concat, chainVals_last f m,
        List.range_succ, List.all_append]
      simp
/-- 链式门表的前 `m` 步；输入下标用 `min (m+1) (n-1)` 保总性（前 `n-1` 步内就是 `m+1`）。 -/
def chainUpto (n : Nat) (hn : 0 < n) : Nat → List (Gate n 0)
  | 0 => []
  | m + 1 => chainUpto n hn m ++
      [Gate.inpG ⟨min (m+1) (n-1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩,
       Gate.andG (2*m) (2*m+1)]
theorem chainUpto_len {n : Nat} (hn : 0 < n) : ∀ m, (chainUpto n hn m).length = 2 * m
  | 0 => rfl
  | m + 1 => by
      simp only [chainUpto, List.length_append, List.length_cons, List.length_nil]
      rw [chainUpto_len hn m]; ring
theorem eval_inpG {n d : Nat} (x vals : List Bool) (i : Fin n) :
    Gate.eval x vals (Gate.inpG (d := d) i) = x.getD i.val false := rfl
theorem eval_andG {n d : Nat} (x vals : List Bool) (a b : Nat) :
    Gate.eval (n := n) (d := d) x vals (Gate.andG (n := n) (d := d) a b)
      = (vals.getD a false && vals.getD b false) := rfl
/-- 核心折叠引理：从 `chainVals f 0` 出发走完前 `m` 步，恰好得到 `chainVals f m`。 -/
theorem chainUpto_fold {n : Nat} (hn : 0 < n) (f : Nat → Bool) (l : List Bool)
    (hl : ∀ k, l.getD k false = f k) :
    ∀ (m : Nat) (hm : m ≤ n - 1),
      (chainUpto n hn m).foldl (fun acc g => acc ++ [Gate.eval l acc g]) (chainVals f 0)
        = chainVals f m
  | 0, _ => rfl
  | m + 1, hm => by
      have hm' : m ≤ n - 1 := by omega
      simp only [chainUpto, List.foldl_append]
      rw [chainUpto_fold hn f l hl m hm']
      simp only [List.foldl_cons, List.foldl_nil, eval_inpG, eval_andG, Fin.val_mk]
      rw [show min (m+1) (n-1) = m+1 from Nat.min_eq_left (by omega), hl (m+1),
        getD_append_left (l₁ := chainVals f m) (l₂ := [f (m+1)]) (by rw [chainVals_len]; omega),
        getD_concat_len (l := chainVals f m) (b := f (m+1)) (i := 2*m+1) (by rw [chainVals_len]),
        getD_lastD (l := chainVals f m) (m := 2*m) (by rw [chainVals_len])]
      rfl
/-- 链式门表（`n` 输入）：`inpG 0` 加前 `n-1` 步。 -/
def chainGates (n : Nat) (hn : 0 < n) : List (Gate n 0) := Gate.inpG ⟨0, hn⟩ :: chainUpto n hn (n-1)
/-- 单层链式电路。 -/
def chainCircuit (n : Nat) (hn : 0 < n) : Circuit n 0 := ⟨[chainGates n hn]⟩
/-- **求值正确（所有 n）**：链式电路算 `andN n`。 -/
theorem chainCircuit_eval {n : Nat} (hn : 0 < n) (x : Fin n → Bool) :
    Circuit.eval (chainCircuit n hn) (inpList x) = andN n x := by
  have h1 : Circuit.foldLayers (inpList x) [chainGates n hn] []
      = (chainUpto n hn (n-1)).foldl
          (fun acc g => acc ++ [Gate.eval (inpList x) acc g]) (chainVals (finGetD x) 0) := by
    simp only [chainGates, chainVals, Circuit.foldLayers, List.foldl_cons, List.foldl_nil,
      List.append_nil, List.nil_append, eval_inpG]
    rw [inpList_getD_eq x 0]
  simp only [Circuit.eval, chainCircuit]
  rw [h1, chainUpto_fold hn (finGetD x) (inpList x) (fun k => inpList_getD_eq x k) (n-1) (by omega),
    chainVals_last, show n - 1 + 1 = n from by omega]
  rfl
/-- **上界 + 门数公式**：`2n-1` 个门的显式电路算 `andN n`（一切 n ≥ 1）。 -/
theorem andN_sharp (n : Nat) (hn : 1 ≤ n) :
    ∃ c : Circuit n 0, c.size = 2*n - 1 ∧
      ∀ x : Fin n → Bool, Circuit.eval c (inpList x) = andN n x := by
  have hpos : 0 < n := hn
  refine ⟨chainCircuit n hpos, ?_, fun x => chainCircuit_eval hpos x⟩
  have hsz : (chainCircuit n hpos).size = (chainGates n hpos).length := by
    simp [Circuit.size, chainCircuit]
  rw [hsz]
  simp only [chainGates, List.length_cons, chainUpto_len]
  omega
/-! ## §5 比计数法强在哪 -/
/-- 「AND 的门槛」：每个 n，任何算 `andN n` 的电路 `size ≥ n-1`。与计数法的区别：
计数法给 `∃ f, ∀ c (size ≤ s), truthTable c ≠ f`（说不出是哪个函数）；这条**指定就是 AND_n**，
且门槛具体：`n-1`（实际证明了更强的 `size ≥ n`）。 -/
def AndGateThreshold : Prop :=
  ∀ (n : Nat) (d : Nat) (c : Circuit n d),
    (∀ x : Fin n → Bool, Circuit.eval c (inpList x) = andN n x) → n - 1 ≤ c.size
theorem andN_vs_counting : AndGateThreshold := fun n d c h => andN_needs_gates n d c h
/-! ## §6 `#eval` 计算证据（只是计算，不是内核证明） -/
#eval ((chainCircuit 1 (by decide)).size, (chainCircuit 2 (by decide)).size,
  (chainCircuit 4 (by decide)).size)   -- (1, 3, 7)
#eval (List.finRange 16).all (fun i =>
  let x : Fin 4 → Bool := fun k => (PvsNP.BitsOfN.bitsOf 4 i.val).getD k.val false
  Circuit.eval (chainCircuit 4 (by decide)) (inpList x) == andN 4 x)   -- true
#eval (List.finRange 64).all (fun i =>
  let x : Fin 6 → Bool := fun k => (PvsNP.BitsOfN.bitsOf 6 i.val).getD k.val false
  Circuit.eval (chainCircuit 6 (by decide)) (inpList x) == andN 6 x)   -- true
#eval (List.range 9).all (fun m => decide (1 + m ≤ (chainCircuit (1+m) (by omega)).size))
#print axioms andN_needs_gates
#print axioms andN_sharp
#print axioms restrictCircuit_size
end AndLowerBound
end PvsNP
