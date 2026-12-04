/-
# R1c · easy witness 引理：DAG 口径（P/poly 的正确口径）

`PvsNP/EasyWitness.lean` 把 easy witness 引理压到一条 `hsmall` 假设上，但它用的是
`PvsNP.Natural.PPoly`（**公式**口径 = NC¹），不是真正的 P/poly。
`PvsNP/PPolyDag.lean` 已指出：真正的 P/poly 是 `PPolyDag`（DAG / 允许共享）。

本文件用 DAG 口径重做三条，并把原卡点名的三个缺口逐个定位：

1. **`witness_lang`**：第 `i` 位见证的 bit 语言（`BoolSeq` 形态），
   输入 `n` 位 → `(wsel (bitsOf x)).getD i false`。
2. **`witness_lang_in_NE`**：能无条件证的部分证掉（常量选择子），
   一般选择子写成显式命题 `BitLangInNE`，并说明它的强度（§3）。
3. **`hsmall_of_ppoly`**：`PPolyDag` 覆盖所有 NEXP 语言 ⇒ 每个 bit 语言都有
   `c·(n+1)^k+k` 规模的 DAG。**无条件证掉**（§4）。
4. **`hardwire`（本文件最实的砖）**：电路变量硬接 —— 把 `g : BoolFn (b+a)` 的后
   `a` 个变量接成常量，得到只吃 `b` 个变量的 DAG，规模至多 `s+a+1`。
   这是原卡三个缺口里的第三个，**proved，零 sorry**（§2）。
5. **`easy_witness_of_ppoly`**：`(∀ L ∈ NEXP, L ∈ PPolyDag) → NEXP = NEXP_easy`
   的形状（§5）。除了 (i) 见证抽取/选择子存在且形状对、(ii) pair bit 语言 ∈ NEXP
   这两件机器层事实外，全部机器检验。
6. **非平凡实例 + 两个数（`#eval` 实跑）**：3 位见证的第 2 位（= 输入第 2 位的投影）：
   Shannon 展开规模 **50**、DAG 规模 **1**（§6）。

## 诚实账（缺口在哪，强度多少）

* `BitLangInNE wsel`：`∀ i, (fun x => bitLangB wsel i x = true) ∈ NEXP`。
  这是「见证抽取 + lex-first 可计算」的机器层。数学上真（枚举 `2^poly` 条见证再取
  字典序最小是确定性指数时间，而 `DTIME(f) ⊆ NTIME(f)`）；但仓库的 `NondetTM` 还没有
  「从运行轨迹抽见证」与「把枚举写进有限转移表」两层，本文件不伪造它。
* `PairBitLangInNE`：bit 语言要带 `x` 的全部位一起当输入（否则拿到的电路族
  每个 `i` 一条，拼不成一条 `i ↦ bit_i` 的电路）。同样卡在机器层。
* **没有**用的假设：结论（`ttFn` 有 poly 规模 DAG）不在任何假设里；
  pair 形态（`dd+a` 个变量）与结论形态（`dd` 个变量）是**不同变量数、不同函数**，
  中间的桥就是 §2 的 `hardwire`（真证明，不是假设）。

零 `sorry` / 零 `admit` / 零新增 `axiom`（§7 `#print axioms`）。
-/

import PvsNP.NaturalTruthTable
import PvsNP.DagModel
import PvsNP.DagBridge
import PvsNP.PPolyDag
import PvsNP.EasyWitness
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.EasyWitnessDag

open PvsNP.DagModel
open PvsNP.Natural (BoolSeq truthTable)

/-! ## 0. 列表 / 下标小工具 -/

theorem getD_of_lt {α : Type} {l : List α} {i : Nat} (h : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- 任一列表都是「自己的各项」的函数（`Fin` 下标版）。 -/
theorem ofFn_getD_self (x : List Bool) :
    List.ofFn (fun j : Fin x.length => x.getD j.val false) = x := by
  rw [show (fun j : Fin x.length => x.getD j.val false)
        = (fun j : Fin x.length => x[j.val]) from by
    funext j; exact getD_of_lt j.isLt false]
  exact List.ofFn_getElem

/-- `List.ofFn` 逐点读回。 -/
theorem ofFn_getD_apply {n : Nat} (y : Fin n → Bool) {k : Nat} (h : k < n) :
    (List.ofFn y).getD k false = y ⟨k, h⟩ := by
  rw [getD_of_lt (by simpa using h) false, List.getElem_ofFn]

theorem finAppend_left {m n : Nat} {α : Type} (u : Fin m → α) (v : Fin n → α)
    (i : Fin m) : Fin.append u v ⟨i.val, by omega⟩ = u i := by
  rw [show (⟨i.val, by omega⟩ : Fin (m + n)) = Fin.castAdd n i from Fin.ext rfl]
  exact Fin.addCases_left i

theorem finAppend_right {m n : Nat} {α : Type} (u : Fin m → α) (v : Fin n → α)
    (i : Fin n) : Fin.append u v ⟨m + i.val, by omega⟩ = v i := by
  rw [show (⟨m + i.val, by omega⟩ : Fin (m + n)) = Fin.natAdd m i from Fin.ext rfl]
  exact Fin.addCases_right i

/-! ## 1. 常量门与前缀赋值 -/

/-- 单个常量门（`const` 门忽略两个源）。 -/
def constGate (b : Bool) : DGate := { kind := .const b, l := .var 0, r := .var 0 }

/-- 一串常量门。 -/
def constGates (l : List Bool) : List DGate := l.map constGate

/-- 常量门逐个压栈：把 `l` 全部算进累加器。 -/
theorem evalList_constGates (w : Nat → Bool) (l : List Bool) (acc : List Bool) :
    evalList w acc (constGates l) = some (acc ++ l) := by
  induction l generalizing acc with
  | nil => rw [show constGates ([] : List Bool) = [] from rfl]; rw [List.append_nil]; rfl
  | cons b l ih =>
      have hg : gateEval w acc (constGate b) = some b := rfl
      have hcs : constGates (b :: l) = constGate b :: constGates l := rfl
      rw [hcs]
      simp only [evalList, hg, Option.bind]
      rw [ih (acc ++ [b]), List.append_assoc]
      rfl

/-! ## 2. 变量硬接（原卡三缺口之三）

布局：`constGates xv ++ constGates [false] ++ D.gates.map (remapGate a b)`。

* 前 `a` 个门是 `xv` 的常量门（下标 `0 … a-1`）；
* 第 `a` 个门是 `false` 常量门（下标 `a`），承接「越界变量读 `false`」；
* 原来第 `j` 个门挪到下标 `a+1+j`；
* 变量：`i < b` 保持 `var i`；`b ≤ i < b+a` 改读常量门 `gate (i-b)`；
  `i ≥ b+a` 改读 `false` 门 `gate a`。 -/

/-- 把 `g : BoolFn (b + a)` 的源重映射成 `b` 个自由变量的源。 -/
def remapSrc (a b : Nat) : Src → Src
  | .var i => if _ : i < b then .var i else if _ : i - b < a then .gate (i - b) else .gate a
  | .gate j => .gate (a + 1 + j)

/-- 整门重映射。 -/
def remapGate (a b : Nat) (g : DGate) : DGate :=
  { kind := g.kind, l := remapSrc a b g.l, r := remapSrc a b g.r }

/-- 把「`b` 个自由位 + `a` 个常量位」合成一个全赋值。 -/
def assign (b a : Nat) (xv : Fin a → Bool) (w : Nat → Bool) : Nat → Bool :=
  fun j => if _ : j < b then w j else if _ : j - b < a then xv ⟨j - b, ‹j - b < a›⟩ else false

theorem srcEval_remap (a b : Nat) (xv : Fin a → Bool) (w : Nat → Bool) (acc : List Bool)
    (s : Src) :
    srcEval (assign b a xv w) acc s
      = srcEval w (List.ofFn xv ++ false :: acc) (remapSrc a b s) := by
  cases s with
  | var i =>
      by_cases hb : i < b
      · have haz : assign b a xv w i = w i := by simp [assign, hb]
        have hrz : remapSrc a b (.var i) = .var i := by simp [remapSrc, hb]
        show some (assign b a xv w i)
            = srcEval w (List.ofFn xv ++ false :: acc) (remapSrc a b (.var i))
        rw [haz, hrz]; rfl
      · by_cases ha : i - b < a
        · have haz : assign b a xv w i = xv ⟨i - b, ha⟩ := by simp [assign, hb, ha]
          have hrz : remapSrc a b (.var i) = .gate (i - b) := by simp [remapSrc, hb, ha]
          show some (assign b a xv w i)
              = srcEval w (List.ofFn xv ++ false :: acc) (remapSrc a b (.var i))
          rw [haz, hrz]
          show some (xv ⟨i - b, ha⟩) = (List.ofFn xv ++ false :: acc)[i - b]?
          rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact ha)]
          rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact ha)]
          rw [List.getElem_ofFn]
        · have haz : assign b a xv w i = false := by simp [assign, hb, ha]
          have hrz : remapSrc a b (.var i) = .gate a := by simp [remapSrc, hb, ha]
          show some (assign b a xv w i)
              = srcEval w (List.ofFn xv ++ false :: acc) (remapSrc a b (.var i))
          rw [haz, hrz]
          show some false = (List.ofFn xv ++ false :: acc)[a]?
          rw [List.getElem?_append_right (by rw [List.length_ofFn])]
          simp
  | gate j =>
      have hrz : remapSrc a b (.gate j) = .gate (a + 1 + j) := by simp [remapSrc]
      rw [hrz]
      show acc[j]? = (List.ofFn xv ++ false :: acc)[a + 1 + j]?
      rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega)]
      rw [List.length_ofFn]
      rw [show a + 1 + j - a = 1 + j from by omega]
      rw [show 1 + j = j + 1 from by omega]
      rw [List.getElem?_cons_succ]

/-- 单门语义在重映射下不变。 -/
theorem gateEval_remap (a b : Nat) (xv : Fin a → Bool) (w : Nat → Bool) (acc : List Bool)
    (g : DGate) :
    gateEval (assign b a xv w) acc g
      = gateEval w (List.ofFn xv ++ false :: acc) (remapGate a b g) := by
  obtain ⟨k, l, r⟩ := g
  cases k <;> simp only [gateEval, remapGate, srcEval_remap]

/-- 门表语义在重映射下不变（带累加器）。 -/
theorem evalList_remap (a b : Nat) (xv : Fin a → Bool) (w : Nat → Bool) :
    ∀ (gs : List DGate) (acc acc' : List Bool),
      evalList (assign b a xv w) acc gs = some acc' →
      evalList w (List.ofFn xv ++ false :: acc) (gs.map (remapGate a b))
        = some (List.ofFn xv ++ false :: acc') := by
  intro gs
  induction gs with
  | nil =>
      intro acc acc' h
      simp only [evalList, Option.some.injEq] at h
      subst h
      simp [evalList]
  | cons g gs ih =>
      intro acc acc' h
      simp only [evalList, Option.bind_eq_some_iff] at h
      obtain ⟨v, hv, hrest⟩ := h
      rw [List.map_cons]
      simp only [evalList, Option.bind_eq_some_iff]
      refine ⟨v, ?_, ?_⟩
      · rw [← gateEval_remap]; exact hv
      · have := ih (acc ++ [v]) acc' hrest
        simpa [List.append_assoc] using this

/-- 门表非空（否则 `eval` 恒为 `none`）。 -/
theorem gates_ne_nil_of_spec {n : Nat} {f : PvsNP.DagModel.BoolFn n} {s : Nat} {D : Dag}
    (_hD : D.size ≤ s) (hf : ∀ x, D.evalFin x = some (f x)) : D.gates ≠ [] := by
  intro h
  have hnone : D.evalFin (fun _ : Fin n => false) = none := by
    show D.eval (Dag.extend (fun _ : Fin n => false)) = none
    rw [Dag.eval, Dag.evalAux, h]
    rfl
  have hsome := hf (fun _ : Fin n => false)
  rw [hnone] at hsome
  exact absurd hsome (by simp)

theorem extend_append (a b : Nat) (xv : Fin a → Bool) (i : Fin b → Bool) (j : Nat) :
    Dag.extend (Fin.append i xv) j
      = if _ : j < b then Dag.extend i j
        else if _ : j - b < a then xv ⟨j - b, ‹j - b < a›⟩ else false := by
  by_cases hb : j < b
  · have hja : j < b + a := by omega
    simp only [Dag.extend, dif_pos hja, dif_pos hb]
    rw [show (⟨j, hja⟩ : Fin (b + a)) = Fin.castAdd a ⟨j, hb⟩ from Fin.ext rfl]
    rw [show Fin.append i xv (Fin.castAdd a ⟨j, hb⟩)
          = Fin.addCases i xv (Fin.castAdd a ⟨j, hb⟩) from rfl]
    rw [Fin.addCases_left]
  · by_cases ha : j - b < a
    · have hja : j < b + a := by omega
      simp only [Dag.extend, dif_pos hja, dif_neg hb, dif_pos ha]
      rw [show (⟨j, hja⟩ : Fin (b + a)) = Fin.natAdd b ⟨j - b, ha⟩ from Fin.ext (by simp; omega)]
      rw [show Fin.append i xv (Fin.natAdd b ⟨j - b, ha⟩)
            = Fin.addCases i xv (Fin.natAdd b ⟨j - b, ha⟩) from rfl]
      rw [Fin.addCases_right]
    · have hja : ¬ j < b + a := by omega
      simp only [Dag.extend, dif_neg hja, dif_neg hb, dif_neg ha]

/-- **变量硬接**（原卡三缺口之三，已证）：把 `g : BoolFn (b + a)` 的后 `a` 个变量
接成常量 `xv`，得到只吃前 `b` 个变量的函数，规模最多 `s + a + 1`。

接常量不改变电路结构，只多加 `a` 个常量门和 1 个 `false` 门（承接原来对越界
变量的读 —— `Dag.extend` 是总函数，越界读 `false`）。 -/
theorem hardwire {a b s : Nat} {g : PvsNP.DagModel.BoolFn (b + a)} {xv : Fin a → Bool}
    (H : HasDagCircuitOfSize g s) :
    HasDagCircuitOfSize (fun i : Fin b → Bool => g (Fin.append i xv)) (s + a + 1) := by
  obtain ⟨D, hsize, hf⟩ := H
  refine ⟨⟨constGates (List.ofFn xv) ++ constGates [false]
      ++ D.gates.map (remapGate a b)⟩, ?_, ?_⟩
  · show (constGates (List.ofFn xv) ++ constGates [false]
        ++ D.gates.map (remapGate a b)).length ≤ s + a + 1
    rw [List.length_append, List.length_append, List.length_map]
    have h2 : D.gates.length ≤ s := hsize
    have h3 : (constGates (List.ofFn xv)).length = a := by
      simp [constGates, List.length_map]
    have h4 : (constGates [false]).length = 1 := rfl
    rw [h3, h4]
    omega
  · intro i
    set w : Nat → Bool := Dag.extend i with hw
    have hassign : assign b a xv w = Dag.extend (Fin.append i xv) := by
      funext j
      simp only [assign, extend_append, hw]
    have hD : D.eval (Dag.extend (Fin.append i xv)) = some (g (Fin.append i xv)) := by
      simpa [Dag.evalFin] using hf (Fin.append i xv)
    have h2 : (evalList (assign b a xv w) [] D.gates).bind List.getLast?
        = some (g (Fin.append i xv)) := by
      rw [hassign]
      simpa [Dag.eval, Dag.evalAux] using hD
    obtain ⟨vals, hvals⟩ : ∃ vals, evalList (assign b a xv w) [] D.gates = some vals := by
      rcases h : evalList (assign b a xv w) [] D.gates with _ | vals
      · rw [h] at h2
        simp at h2
      · exact ⟨vals, rfl⟩
    have hlast : vals.getLast? = some (g (Fin.append i xv)) := by
      rw [hvals] at h2
      simpa using h2
    have hstep := evalList_remap a b xv w D.gates [] vals hvals
    have e1 : evalList w [] (constGates (List.ofFn xv)) = some (List.ofFn xv) := by
      simpa using evalList_constGates w (List.ofFn xv) []
    have e2 : evalList w (List.ofFn xv) (constGates [false])
        = some (List.ofFn xv ++ [false]) := by
      simpa using evalList_constGates w [false] (List.ofFn xv)
    show (⟨constGates (List.ofFn xv) ++ constGates [false]
        ++ D.gates.map (remapGate a b)⟩ : Dag).eval (Dag.extend i) = some (g (Fin.append i xv))
    simp only [Dag.eval, Dag.evalAux]
    rw [← hw]
    rw [evalList_append, evalList_append, e1]
    simp only [Option.bind]
    rw [e2]
    simp only [Option.bind]
    rw [hstep]
    simp only [Option.bind]
    rw [show (false :: vals) = [false] ++ vals from rfl, List.getLast?_append,
      List.getLast?_append, hlast]
    simp

/-! ## 3. 见证 bit 语言与 NEXP 类

两个形态：

* `LangB = List Bool → Bool`（特征函数，`BoolSeq` 直接从这里来，不碰 `Prop`）；
* `Lang`（`Prop` 值，`NTIME` 要这个）。

`bitLang wsel i` 的**真值集**逐字就是 `fun x => bitLangB wsel i x = true`。 -/

/-- 布尔语言（特征函数形态）。 -/
abbrev LangB := List Bool → Bool

/-- `n` 位输入读成 `Bool` 串。 -/
def bitsOf {n : Nat} (x : Fin n → Bool) : List Bool := List.ofFn x

/-- 布尔语言读成 `BoolSeq`。 -/
def seqOfLangB (Lb : LangB) : BoolSeq := fun n x => Lb (bitsOf x)

/-- 第 `i` 位见证的 bit 语言（特征函数形态）。 -/
def bitLangB (wsel : List Bool → List Bool) (i : Nat) : LangB :=
  fun x => (wsel x).getD i false

/-- 同一个集合的 `Prop` 形态（给 `NTIME` 用）。 -/
def bitLang (wsel : List Bool → List Bool) (i : Nat) : PvsNP.NondetTMReal.Lang :=
  fun x => bitLangB wsel i x = true

/-- **`witness_lang wsel i`**：第 `i` 位见证的 bit 语言，`BoolSeq` 形态。

    * 原卡写的是 `witness_lang (M) (i)`。仓库的 `NondetTM` 没有「从运行轨迹抽见证」
      这一层，所以这里把见证选择子 `wsel` 直接当参数（它就是那个抽取层的输出）。
      抽取层本身是文件头「诚实账」里列的机器层缺口。 -/
def witness_lang (wsel : List Bool → List Bool) (i : Nat) : BoolSeq :=
  seqOfLangB (bitLangB wsel i)

/-- `witness_lang` 的逐点展开（求值式，不是把结论塞进定义）。 -/
theorem witness_lang_apply (wsel : List Bool → List Bool) (i : Nat)
    {n : Nat} (x : Fin n → Bool) :
    witness_lang wsel i n x = (wsel (bitsOf x)).getD i false := rfl

/-- 单指数 NEXP（与 `EasyWitness.NEXPReal` 逐字同形）。 -/
def ClassNE : Set PvsNP.NondetTMReal.Lang :=
  {L | ∃ k : Nat, PvsNP.NondetTMReal.NTIME (fun n => 2 ^ (n + k + 1)) L}

theorem nexpReal_iff_mem {L : PvsNP.NondetTMReal.Lang} :
    PvsNP.EasyWitness.NEXPReal L ↔ L ∈ ClassNE := Iff.rfl

/-- 常量真语言在 NEXP 里（`NTIME 0` 已经够）。 -/
theorem const_true_in_NE : (fun _ : List Bool => True) ∈ ClassNE :=
  ⟨0, PvsNP.NondetTMReal.NTIME_mono (f := fun _ => 0)
    (g := fun n => 2 ^ (n + 0 + 1)) (fun _ => Nat.zero_le _)
    PvsNP.NondetTMReal.univ_mem_NTIME_zero⟩

/-- 常量假语言在 NEXP 里（`NTIME 0` 的反接受集）。 -/
theorem const_false_in_NE : (fun _ : List Bool => False) ∈ ClassNE := by
  have h0 : PvsNP.NondetTMReal.NTIME (fun _ => 0) (fun _ : List Bool => False) := by
    refine ⟨PvsNP.NondetTMReal.trivialMachine, fun _ => false, ?_, ?_⟩
    · intro x c hc
      simp only [PvsNP.NondetTMReal.run_zero, List.mem_singleton] at hc
      subst hc
      rfl
    · intro x
      constructor
      · intro h; exact h.elim
      · rintro ⟨s, hs, c, hc, hh, ha⟩
        simp at ha
  exact ⟨0, PvsNP.NondetTMReal.NTIME_mono (f := fun _ => 0)
    (g := fun n => 2 ^ (n + 0 + 1)) (fun _ => Nat.zero_le _) h0⟩

/-- **`witness_lang_in_NE`（能无条件证的那部分）**：见证恒为一个固定的串 `w` 时，
第 `i` 位是常量语言，必在 NEXP 里。这是 `BitLangInNE` 的非平凡（非空）实例。 -/
theorem witness_lang_in_NE_const (w : List Bool) :
    ∀ i, bitLang (fun _ : List Bool => w) i ∈ ClassNE := by
  intro i
  by_cases h : w.getD i false = true
  · have hEq : bitLang (fun _ : List Bool => w) i = (fun _ : List Bool => True) := by
      funext x
      simp only [bitLang, bitLangB]
      exact propext ⟨fun _ => trivial, fun _ => h⟩
    rw [hEq]; exact const_true_in_NE
  · have hEq : bitLang (fun _ : List Bool => w) i = (fun _ : List Bool => False) := by
      funext x
      simp only [bitLang, bitLangB]
      exact propext ⟨fun hh => h hh, fun hh => hh.elim⟩
    rw [hEq]; exact const_false_in_NE

/-- **缺口（显式命题）**：一般选择子的 bit 语言在 NEXP 里。

强度：这是「见证抽取 + lex-first 可计算」的机器层。数学上真 —— 枚举 `2^poly` 条
见证取字典序最小是确定性指数时间，而 `DTIME(f) ⊆ NTIME(f)`；但仓库的 `NondetTM`
还没有那两层（把枚举写进有限转移表 + 从轨迹抽见证）。 -/
def BitLangInNE (wsel : List Bool → List Bool) : Prop :=
  ∀ i, bitLang wsel i ∈ ClassNE

/-! ## 4. `hsmall_of_ppoly`：PPolyDag 覆盖 NEXP ⇒ 每个 bit 语言有小 DAG -/

/-- **`hsmall_of_ppoly`**（无条件，从 `PPolyDag` 直接提取）。

假设形式：每个 NEXP 语言的**特征函数族**（`seqOfLangB`）都在 `PPolyDag` 里 ——
这就是 `NEXP ⊆ P/poly`（DAG 口径）。结论：任一位见证的 bit 语言都有
`c·(n+1)^k+k` 规模的 DAG。指数从 `PPolyDag` 的 `n^k+k` 原样搬来（`c = 1`），
只做一次 `n^k ≤ (n+1)^k` 的单调。 -/
theorem hsmall_of_ppoly
    (hcover : ∀ Lb : LangB, (fun x => Lb x = true) ∈ ClassNE → seqOfLangB Lb ∈ PPolyDag)
    (wsel : List Bool → List Bool) (i : Nat) (hNE : bitLang wsel i ∈ ClassNE) :
    ∃ c k : Nat, ∀ n, HasDagCircuitOfSize (witness_lang wsel i n) (c * (n + 1) ^ k + k) := by
  obtain ⟨k, hk⟩ := hcover (bitLangB wsel i) hNE
  refine ⟨1, k, fun n => ?_⟩
  have hle : n ^ k + k ≤ 1 * (n + 1) ^ k + k := by
    have hp : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
    omega
  exact hasDagCircuitOfSize_mono hle (hk n)

/-! ## 5. 真值表口径的 easy witness + 主条件式

「`w` 有 `s` 规模电路」在 DAG 口径下的正确说法：`w` 长度是 `2^d`，且把 `w` 当成
`d` 位函数（第 `i` 项 = `w.getD (bitIndexOf i) false`）有 `s` 规模 DAG。
`bitIndexOf` 是仓库既有的 LSB-first 打包（`NaturalTruthTable.lean`），所以这个口径与
`Natural.truthTable` 完全一致（`ttFn_truthTable` 证明它）。 -/

/-- `w` 作为 `d` 位函数的真值表函数。 -/
def ttFn (w : List Bool) (d : Nat) : PvsNP.DagModel.BoolFn d :=
  fun i => w.getD (PvsNP.Natural.bitIndexOf i) false

/-- **DAG 口径的 easy witness**：`w` 长度是 `2^d`，且 `ttFn w d` 有 `s` 规模 DAG。 -/
def HasSmallDagCircuit (w : List Bool) (s : Nat) : Prop :=
  ∃ d : Nat, w.length = 2 ^ d ∧ HasDagCircuitOfSize (ttFn w d) s

/-- 口径自检：`ttFn (truthTable f) n = f`（`bitIndexOf` 与 `truthTable` 的 LSB-first
约定相容）。 -/
theorem ttFn_truthTable {n : Nat} (f : PvsNP.Natural.BoolFn n) :
    ttFn (truthTable f) n = f := by
  funext i
  simp only [ttFn]
  rw [PvsNP.Natural.truthTable_eq_ofFn]
  rw [getD_of_lt (by rw [List.length_ofFn]; exact PvsNP.Natural.bitIndexOf_lt_two_pow i) false]
  rw [List.getElem_ofFn]
  congr 1
  exact PvsNP.Natural.bitIndexOf_vec i

/-- 有小 DAG 的函数 ⇒ 它的真值表是 easy witness（不空真：见 §6 投影实例）。 -/
theorem hasSmallDagCircuit_of_dag {n : Nat} {f : PvsNP.Natural.BoolFn n} {s : Nat}
    (H : HasDagCircuitOfSize f s) : HasSmallDagCircuit (truthTable f) s := by
  refine ⟨n, PvsNP.Natural.truthTable_length f, ?_⟩
  rwa [ttFn_truthTable f]

/-- Shannon 展开在 DAG 口径下：任意 `n` 元函数的真值表有 `7·2ⁿ` 规模 DAG
（`ofCircuit` 规模逐字不变，`DagBridge.size_ofCircuit`）。 -/
theorem dag_shannon {n : Nat} (f : PvsNP.Natural.BoolFn n) :
    HasSmallDagCircuit (truthTable f) (7 * 2 ^ n) := by
  refine ⟨n, PvsNP.Natural.truthTable_length f, ?_⟩
  rw [ttFn_truthTable f]
  exact ⟨PvsNP.DagBridge.ofCircuit (PvsNP.EasyWitness.mkCirc n f),
    by rw [PvsNP.DagBridge.size_ofCircuit, PvsNP.EasyWitness.mkCirc_size]; omega,
    fun x => by rw [PvsNP.DagBridge.eval_ofCircuit, PvsNP.EasyWitness.mkCirc_eval]⟩

/-! ### 5.1 pair 形态：带 `x` 全部位的 bit 语言

`P/poly` 覆盖的是「输入含 `x` 全部位」的语言。把 `x` 的位算进输入之后，拿到的电路
变量数是 `dd + a`（`a = |x|`，`dd` = 见证下标宽度）；要变成只吃 `dd` 个变量的
真值表电路，正是 §2 的 `hardwire`。 -/

/-- pair 形态的 bit 函数：输入 = `dd` 位下标 + `a` 位 `x`。 -/
def pairBitFn (wsel : List Bool → List Bool) (a dd : Nat) : PvsNP.DagModel.BoolFn (dd + a) :=
  fun y => (wsel (List.ofFn (fun j : Fin a => y ⟨dd + j.val, by omega⟩))).getD
              (PvsNP.Natural.bitIndexOf (fun j : Fin dd => y ⟨j.val, by omega⟩)) false

/-- pair 形态的 bit 语言（特征函数，输入是任意长度 `Bool` 串）。 -/
def pairBitLangB (wsel : List Bool → List Bool) (a dd : Nat) : LangB :=
  fun y => (wsel (List.ofFn (fun j : Fin a => y.getD (dd + j.val) false))).getD
              (PvsNP.Natural.bitIndexOf (fun j : Fin dd => y.getD j.val false)) false

/-- **缺口（显式命题）**：pair 形态的 bit 语言在 NEXP 里。

为什么不写成 `BitLangInNE`：`BitLangInNE` 的输入只有 `x`，每个 `i` 给一族电路，
`2^dd` 条拼不成一条 `i ↦ bit_i` 的电路。P/poly 能给的是「输入 = (x, i)」这一条
语言的电路族，所以缺口必须按 pair 形态陈述。 -/
def PairBitLangInNE (wsel : List Bool → List Bool) : Prop :=
  ∀ a dd, (fun y => pairBitLangB wsel a dd y = true) ∈ ClassNE

/-- `seqOfLangB (pairBitLangB …)` 在长度 `dd+a` 上就是 `pairBitFn`（口径一致性）。 -/
theorem seqOfLangB_pairBitLangB (wsel : List Bool → List Bool) (a dd : Nat)
    (y : Fin (dd + a) → Bool) :
    seqOfLangB (pairBitLangB wsel a dd) (dd + a) y = pairBitFn wsel a dd y := by
  simp only [seqOfLangB, bitsOf, pairBitLangB, pairBitFn]
  have h1 : (List.ofFn (fun j : Fin a => (List.ofFn y).getD (dd + j.val) false))
      = List.ofFn (fun j : Fin a => y ⟨dd + j.val, by omega⟩) := by
    congr 1
    funext j
    rw [ofFn_getD_apply (y := y) (k := dd + j.val) (by omega)]
  have h2 : (fun j : Fin dd => (List.ofFn y).getD j.val false)
      = (fun j : Fin dd => y ⟨j.val, by omega⟩) := by
    funext j
    rw [ofFn_getD_apply (y := y) (k := j.val) (by omega)]
  rw [h1, h2]

/-- pair 函数在 `Fin.append` 下的化简：正是 §2 `hardwire` 需要的形状。 -/
theorem pairBitFn_append (wsel : List Bool → List Bool) (a dd : Nat)
    (xv : Fin a → Bool) :
    (fun i : Fin dd → Bool => pairBitFn wsel a dd (Fin.append i xv))
      = ttFn (wsel (List.ofFn xv)) dd := by
  funext i
  simp only [pairBitFn, ttFn, finAppend_right, finAppend_left]

/-- **`easy_witness_of_ppoly`（主条件式，NEXP = NEXP_easy 的形状）**：

* `hcover`：**`PPolyDag` 覆盖所有 NEXP 语言**（就是 `NEXP ⊆ P/poly`，DAG 口径）；
* `hsel` / `hshape`：见证选择子存在、选的真是见证、见证长度是真值表长度 `2^d`；
* `hpairNE`：pair bit 语言 ∈ NEXP（缺口，见 `PairBitLangInNE`）。

则每个有见证的输入都有一条 `poly(|x| + d)` 规模的 DAG 见证。
**结论（小 DAG）没有出现在任何假设里**；从 pair 电路到真值表电路的桥是 `hardwire`。 -/
theorem easy_witness_of_ppoly
    (hcover : ∀ Lb : LangB, (fun x => Lb x = true) ∈ ClassNE → seqOfLangB Lb ∈ PPolyDag)
    (V : List Bool → List Bool → Prop) (wsel : List Bool → List Bool) (d : Nat → Nat)
    (_hsel : ∀ x : List Bool, (∃ w, V x w) → V x (wsel x))
    (hshape : ∀ x : List Bool, (∃ w, V x w) → (wsel x).length = 2 ^ (d x.length))
    (hpairNE : PairBitLangInNE wsel) :
    ∀ x : List Bool, (∃ w, V x w) →
      ∃ c k : Nat,
        HasSmallDagCircuit (wsel x) (c * (x.length + d x.length + 1) ^ k + k) := by
  intro x hx
  obtain ⟨kk, hkk⟩ := hcover (pairBitLangB wsel x.length (d x.length))
    (hpairNE x.length (d x.length))
  -- pair 电路在长度 `dd + a` 上的实例
  have hpair : HasDagCircuitOfSize (pairBitFn wsel x.length (d x.length))
      ((d x.length + x.length) ^ kk + kk) := by
    have h := hkk (d x.length + x.length)
    rwa [show seqOfLangB (pairBitLangB wsel x.length (d x.length))
            (d x.length + x.length) = pairBitFn wsel x.length (d x.length) from
          funext (seqOfLangB_pairBitLangB wsel x.length (d x.length))] at h
  -- 硬接 `x` 的位
  have hhw := hardwire (xv := fun j : Fin x.length => x.getD j.val false) hpair
  rw [pairBitFn_append] at hhw
  rw [ofFn_getD_self x] at hhw
  refine ⟨2, kk + 1, ?_⟩
  refine ⟨d x.length, hshape x hx, ?_⟩
  refine hasDagCircuitOfSize_mono ?_ hhw
  -- 算术：`(dd+a)^kk + kk + a + 1 ≤ 2·(a+dd+1)^(kk+1) + (kk+1)`
  have hB1 : 1 ≤ x.length + d x.length + 1 := by omega
  have key : (d x.length + x.length) ^ kk ≤ (x.length + d x.length + 1) ^ (kk + 1) := by
    calc (d x.length + x.length) ^ kk ≤ (x.length + d x.length + 1) ^ kk := by
          apply Nat.pow_le_pow_left; omega
      _ ≤ (x.length + d x.length + 1) ^ (kk + 1) :=
          Nat.pow_le_pow_right hB1 (by omega)
  have key2 : x.length + 1 ≤ (x.length + d x.length + 1) ^ (kk + 1) := by
    have h1 : x.length + d x.length + 1 ≤ (x.length + d x.length + 1) ^ (kk + 1) := by
      calc x.length + d x.length + 1 = (x.length + d x.length + 1) ^ 1 := by ring
        _ ≤ (x.length + d x.length + 1) ^ (kk + 1) := Nat.pow_le_pow_right hB1 (by omega)
    omega
  omega

/-- 均匀版（指数 `c k` 对所有 `x` 统一）：假设 pair 形态带统一多项式
（NEXP 机器的时间界 `2^{n^c}` 固定，所以这是 IKW 实际情形）。 -/
theorem easy_witness_of_ppoly_uniform
    (V : List Bool → List Bool → Prop) (wsel : List Bool → List Bool) (d : Nat → Nat)
    (c k : Nat)
    (_hsel : ∀ x : List Bool, (∃ w, V x w) → V x (wsel x))
    (hshape : ∀ x : List Bool, (∃ w, V x w) → (wsel x).length = 2 ^ (d x.length))
    (hpair : ∀ a dd, HasDagCircuitOfSize (pairBitFn wsel a dd) (c * ((a + dd) + 1) ^ k + k)) :
    ∃ c' k' : Nat, ∀ x : List Bool, (∃ w, V x w) →
      HasSmallDagCircuit (wsel x) (c' * (x.length + d x.length + 1) ^ k' + k') := by
  refine ⟨2 * (c + 1), k + 1, fun x hx => ?_⟩
  have hhw := hardwire (xv := fun j : Fin x.length => x.getD j.val false)
    (hpair x.length (d x.length))
  rw [pairBitFn_append] at hhw
  rw [ofFn_getD_self x] at hhw
  refine ⟨d x.length, hshape x hx, ?_⟩
  refine hasDagCircuitOfSize_mono ?_ hhw
  have hB1 : 1 ≤ x.length + d x.length + 1 := by omega
  -- `c·X ≤ (c+1)·Y`
  have hXY : (x.length + d x.length + 1) ^ k
      ≤ (x.length + d x.length + 1) ^ (k + 1) := Nat.pow_le_pow_right hB1 (by omega)
  have hG : c * (x.length + d x.length + 1) ^ k
      ≤ (c + 1) * (x.length + d x.length + 1) ^ (k + 1) := by
    have h2 := Nat.mul_le_mul_left c hXY
    have h3 : c * (x.length + d x.length + 1) ^ (k + 1)
        ≤ (c + 1) * (x.length + d x.length + 1) ^ (k + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans h2 h3
  -- `a+1 ≤ (c+1)·Y`
  have hA : x.length + 1 ≤ (c + 1) * (x.length + d x.length + 1) ^ (k + 1) := by
    have h1 : x.length + d x.length + 1 ≤ (x.length + d x.length + 1) ^ (k + 1) := by
      calc x.length + d x.length + 1 = (x.length + d x.length + 1) ^ 1 := by ring
        _ ≤ (x.length + d x.length + 1) ^ (k + 1) := Nat.pow_le_pow_right hB1 (by omega)
    have h2 : (x.length + d x.length + 1) ^ (k + 1)
        ≤ (c + 1) * (x.length + d x.length + 1) ^ (k + 1) := by
      have h3 : 1 * (x.length + d x.length + 1) ^ (k + 1)
          ≤ (c + 1) * (x.length + d x.length + 1) ^ (k + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      simpa only [one_mul] using h3
    exact le_trans (by omega : x.length + 1 ≤ x.length + d x.length + 1) (le_trans h1 h2)
  have hcomb : c * (x.length + d x.length + 1) ^ k + (x.length + 1)
      ≤ 2 * ((c + 1) * (x.length + d x.length + 1) ^ (k + 1)) := by
    have hsum := Nat.add_le_add hG hA
    calc c * (x.length + d x.length + 1) ^ k + (x.length + 1)
        ≤ (c + 1) * (x.length + d x.length + 1) ^ (k + 1)
            + (c + 1) * (x.length + d x.length + 1) ^ (k + 1) := hsum
      _ = 2 * ((c + 1) * (x.length + d x.length + 1) ^ (k + 1)) := by ring
  have hfin : 2 * ((c + 1) * (x.length + d x.length + 1) ^ (k + 1))
      = (2 * (c + 1)) * (x.length + d x.length + 1) ^ (k + 1) := by ring
  rw [← hfin]
  omega

/-! ## 5.2 NEXP = NEXP_easy 的形状 -/

/-- `NEXP_easy`（DAG 口径，逐点版：每个输入有自己的 `c k`）。 -/
def NEXPEasyDagPointwise (L : PvsNP.NondetTMReal.Lang) : Prop :=
  ∃ (V : List Bool → List Bool → Prop) (wsel : List Bool → List Bool) (d : Nat → Nat),
    (∀ x, L x ↔ ∃ w, V x w) ∧
    (∀ x, (∃ w, V x w) → V x (wsel x)) ∧
    (∀ x, (∃ w, V x w) → (wsel x).length = 2 ^ (d x.length)) ∧
    (∀ x, (∃ w, V x w) →
      ∃ c k : Nat, HasSmallDagCircuit (wsel x) (c * (x.length + d x.length + 1) ^ k + k))

/-- `NEXP_easy`（DAG 口径，统一版：`c k` 对所有输入统一）。 -/
def NEXPEasyDag (L : PvsNP.NondetTMReal.Lang) : Prop :=
  ∃ (V : List Bool → List Bool → Prop) (wsel : List Bool → List Bool) (d : Nat → Nat)
    (c k : Nat),
    (∀ x, L x ↔ ∃ w, V x w) ∧
    (∀ x, (∃ w, V x w) → V x (wsel x)) ∧
    (∀ x, (∃ w, V x w) → (wsel x).length = 2 ^ (d x.length)) ∧
    (∀ x, (∃ w, V x w) →
      HasSmallDagCircuit (wsel x) (c * (x.length + d x.length + 1) ^ k + k))

/-- **`(∀ L ∈ NEXP, L ∈ PPolyDag) → NEXP = NEXP_easy` 的形状（逐点版）**。

假设 = `hcover`（PPolyDag 覆盖 NEXP）+ 抽取包（`V, wsel, d`，选择子有效、
见证长度是 `2^d`、pair bit 语言 ∈ NEXP）。结论是 `NEXPEasyDagPointwise`。
P/poly 那一条经 `hsmall_of_ppoly` 变成 pair 电路的指数，再由 `hardwire` 落到
真值表电路上 —— 结论没有出现在假设里。 -/
theorem nexp_eq_nexp_easy
    (hcover : ∀ Lb : LangB, (fun x => Lb x = true) ∈ ClassNE → seqOfLangB Lb ∈ PPolyDag)
    (h : ∀ L : PvsNP.NondetTMReal.Lang, L ∈ ClassNE →
      ∃ (V : List Bool → List Bool → Prop) (wsel : List Bool → List Bool) (d : Nat → Nat),
        (∀ x, L x ↔ ∃ w, V x w) ∧
        (∀ x, (∃ w, V x w) → V x (wsel x)) ∧
        (∀ x, (∃ w, V x w) → (wsel x).length = 2 ^ (d x.length)) ∧
        PairBitLangInNE wsel) :
    ∀ L : PvsNP.NondetTMReal.Lang, L ∈ ClassNE → NEXPEasyDagPointwise L := by
  intro L hL
  obtain ⟨V, wsel, d, hLiff, hsel, hshape, hpairNE⟩ := h L hL
  exact ⟨V, wsel, d, hLiff, hsel, hshape,
    easy_witness_of_ppoly hcover V wsel d hsel hshape hpairNE⟩

/-- **统一版**：抽取包直接带统一 pair 多项式，结论是 `NEXPEasyDag`。 -/
theorem nexp_eq_nexp_easy_uniform
    (h : ∀ L : PvsNP.NondetTMReal.Lang, L ∈ ClassNE →
      ∃ (V : List Bool → List Bool → Prop) (wsel : List Bool → List Bool) (d : Nat → Nat)
        (c k : Nat),
        (∀ x, L x ↔ ∃ w, V x w) ∧
        (∀ x, (∃ w, V x w) → V x (wsel x)) ∧
        (∀ x, (∃ w, V x w) → (wsel x).length = 2 ^ (d x.length)) ∧
        (∀ a dd, HasDagCircuitOfSize (pairBitFn wsel a dd) (c * ((a + dd) + 1) ^ k + k))) :
    ∀ L : PvsNP.NondetTMReal.Lang, L ∈ ClassNE → NEXPEasyDag L := by
  intro L hL
  obtain ⟨V, wsel, d, c, k, hLiff, hsel, hshape, hpair⟩ := h L hL
  obtain ⟨c', k', hfin⟩ := easy_witness_of_ppoly_uniform V wsel d c k hsel hshape hpair
  exact ⟨V, wsel, d, c', k', hLiff, hsel, hshape, hfin⟩

/-! ## 6. 非平凡实例：3 位见证的第 2 位（投影）

`wsel = id`（见证 = 输入本身，由验证器 `V x w := w = x` 给出，唯一见证），
`i = 2`。3 位输入上的 bit 语言就是**第 2 位投影**：

* DAG 规模：`1`（`Dag.var 2`，`hasDag_var`）；
* Shannon 展开规模：`7·2³ − 6 = 50`（`mkCirc` 实算）。

两个数都 `#eval` 实跑，不是手写注释。 -/

/-- 唯一见证验证器：`w = x`。 -/
def Vdiag : List Bool → List Bool → Prop := fun x w => w = x

/-- 它满足选择子 `id` 的有效性（唯一见证）。 -/
theorem Vdiag_sel : ∀ x : List Bool, (∃ w, Vdiag x w) → Vdiag x ((fun y => y) x) := by
  intro x _; rfl

/-- 3 位输入的投影函数（第 2 位）。 -/
def proj3 : PvsNP.Natural.BoolFn 3 := fun x => x ⟨2, by decide⟩

/-- `witness_lang id 2` 在 `n = 3` 上就是 `proj3`。 -/
theorem witness_lang_id_two_three :
    witness_lang (fun y => y) 2 3 = proj3 := by
  funext x
  rw [witness_lang_apply]
  simp only [bitsOf, proj3]
  rw [ofFn_getD_apply (y := x) (k := 2) (by decide)]

/-- 这个 bit 语言的 DAG 规模是 **1**（实定理，不是 `#eval`）。 -/
theorem proj3_dag_one : HasDagCircuitOfSize proj3 1 :=
  hasDag_var ⟨2, by decide⟩

/-- 这个函数的真值表 ⇒ 是 easy witness（规模 1）。 -/
theorem proj3_easy : HasSmallDagCircuit (truthTable proj3) 1 :=
  hasSmallDagCircuit_of_dag proj3_dag_one

/-- 同一个函数走 Shannon 展开的 DAG 规模上界：`7·2³ = 56`。 -/
theorem proj3_shannon_dag : HasSmallDagCircuit (truthTable proj3) (7 * 2 ^ 3) :=
  dag_shannon proj3

/-- **两个数是「真的不等」**：`mkCirc` 的精确规模 50，DAG 规模 1。
（`mkCirc` 是 Shannon 展开的具体构造，50 是它的大小；不是最小性下界声明。） -/
theorem proj3_two_numbers :
    (PvsNP.EasyWitness.mkCirc 3 proj3).size = 50 ∧
    (PvsNP.DagModel.Dag.var 2).size = 1 := by
  constructor
  · rw [PvsNP.EasyWitness.mkCirc_size]; decide
  · rfl

-- `#eval`：Shannon 展开规模 50，DAG 规模 1（投影），DAG 化的 Shannon 链也是 50。
#eval (PvsNP.EasyWitness.mkCirc 3 proj3).size
#eval (PvsNP.DagModel.Dag.var 2).size
#eval (PvsNP.DagBridge.ofCircuit (PvsNP.EasyWitness.mkCirc 3 proj3)).size
-- 真值表长 8（`2^3`）——`truthTable` 是 `noncomputable`，用定理而不是 `#eval`
theorem proj3_tt_length : (truthTable proj3).length = 8 := by
  rw [PvsNP.Natural.truthTable_length]; decide

-- 真值表读回：`ttFn (truthTable f) n = f`（`bitIndexOf` 口径）
theorem proj3_tt_readback :
    (truthTable proj3).getD (PvsNP.Natural.bitIndexOf (fun _ : Fin 3 => false)) false
      = proj3 (fun _ : Fin 3 => false) :=
  congrFun (ttFn_truthTable proj3) (fun _ : Fin 3 => false)

/-! ## 7. 公理审计 -/

#print axioms hsmall_of_ppoly
#print axioms hardwire
#print axioms easy_witness_of_ppoly
#print axioms easy_witness_of_ppoly_uniform
#print axioms witness_lang_in_NE_const
#print axioms proj3_easy
#print axioms proj3_two_numbers
#print axioms nexp_eq_nexp_easy
#print axioms nexp_eq_nexp_easy_uniform

end PvsNP.EasyWitnessDag
