import PvsNP.UniversalFinS9
import PvsNP.Seq

/-!
# L53 · 第六符号（`mkA` / `mkB`）：把 `R` 段左界与 `L` 段右界拆成**两个不同符号**

L51（`UniversalFinS9.lean`）的诚实清单 §3.1：`layOf5` 的布局 `mk5 [T] mk5 [R] mk5 [L] mk5` 里
**`R` 与 `L` 共享同一个 `mk5` 锚**，于是 `dir = right` 的三件事（`R` 左移补 `sym0` / 锚左挪一格 /
锚让出的格写 `a` 使 `L' = a :: L`）全耦合在这一个格上，不能拆成独立段用 `TM.seq` 拼。

本文件（不改任何已存在 `.lean`）走**第六符号**路，把那个共享锚拆成**两个不同符号**：

* §1 `Sym6 = Fin 6` + `mkA = ⟨4⟩`（`R` 段左界）+ `mkB = ⟨5⟩`（`L` 段右界）+ `emb5 : Sym5 ↪ Sym6`
  （`mk5 ↦ mkA`）+ `f6 = emb5 ∘ f5`、`dec6 = dec5 ∘ dec65`（编解码往返）；
* §2 **按锚通用**的 `seekAt` / `upToAt`（锚是参数）——一套引理同时服务 `mkA` 与 `mkB`；
* §3 `layOf6 = [入口 5w][间隙] mkA [T] mkA [R] mkB [L] mkB`，**`R` 的左界是 `mkA`、`L` 的右界是 `mkB`
  ⇒ 是两个不同符号**（这就是 L51 §3.1 卡点的表示层解除）；
  偏移鲁棒解码 `decLay6` + `decLay6_cons`（左延伸不变）+ `decLay6_append_prefix`（前缀不变）
  + 三段剥离引理 + `decLay6_layOf6`（解码 = `⟨e.dst, L, decSym e.sym, R⟩`）；
* §4 `layStep6` 与 **全 `dir`** 的 `decLay6_layStep6`（解码 = `stepByEntry`），
  以及非停机版 `decLay6_layStep6_step`（解码 = `U.step`）——这是整步机**语义那一半**的六符号版；
* §5 `copySpan6`（`copySpan5` 沿 `emb5` 推进）+ `copySpan6_run`（**真机器**、五趟搬运逐字成立）；
* §6 `shiftTM6 := mapTM emb5 dec65 shiftTM5`（锚 = `mkA`）+ `shiftLeft6_gen`
  （`mkA` 锚、**任意左上下文**的变长左移）——移位段在六符号上的机器级支撑；
* §7 诚实分界：`step6TM` 的**机器级**整步仍未拼（缺的是 δ 查表 + 一元重编码引擎，
  见 `NOTES_L53_SYM6.md` §3）。**不是符号数不够**：新头符号的值存在 `T` 的一元字段里
  （§7 论证），读它不需要第七符号。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivFinS10

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS8
open PvsNP.UnivFinS9
open PvsNP.UniversalSim

/-! ## §1 六符号字母表：`mkA`（R 侧锚）、`mkB`（L 侧锚） -/

/-- 模拟机带字母表：6 个符号。`0/1/2` 承接 `␣/0/1`，`3` = `mk4`（`Sym4` 锚），
`4` = `mkA`（`R` 段左界），`5` = `mkB`（`L` 段右界）。 -/
abbrev Sym6 : Type := Fin 6

/-- 第六符号之一：`R` 段（与 `T` 段之间）的**左**边界锚。 -/
def mkA : Sym6 := ⟨4, by omega⟩

/-- 第六符号之二：`L` 段（`R` 段之后）的**右**边界锚。 -/
def mkB : Sym6 := ⟨5, by omega⟩

/-- `Sym5 → Sym6`：`0/1/2/3` 不动，`mk5 (=4) ↦ mkA (=4)`。单射。 -/
def emb5 (i : Sym5) : Sym6 :=
  if h : (i : ℕ) = 4 then mkA
  else ⟨(i : ℕ), by have hi : (i : ℕ) < 5 := i.isLt; omega⟩

/-- `Sym6 → Sym5`：`mkA ↦ mk5`，其余（含 `mkB`）按值压回 `Fin 5`。`emb5` 的左逆。 -/
def dec65 (s : Sym6) : Sym5 :=
  if h : (s : ℕ) = 4 then mk5
  else if h2 : (s : ℕ) = 5 then ⟨0, by omega⟩
  else ⟨(s : ℕ), by have := s.isLt; omega⟩

theorem dec65_emb5 (i : Sym5) : dec65 (emb5 i) = i := by
  fin_cases i <;> rfl

theorem emb5_injective : Function.Injective emb5 := by
  intro i j h
  have := congrArg dec65 h
  rwa [dec65_emb5, dec65_emb5] at this

/-- `emb5` 把 `mk5` 送到 `mkA`。 -/
theorem emb5_mk5 : emb5 mk5 = mkA := by
  unfold emb5 mk5
  rw [dif_pos rfl]

/-- `emb5` 在非 `mk5` 上不落在 `mkA`。 -/
theorem emb5_ne_mkA (i : Sym5) (h : i ≠ mk5) : emb5 i ≠ mkA := by
  intro hc
  have he : emb5 i = emb5 mk5 := by rw [hc, emb5_mk5]
  exact h (emb5_injective he)

/-- `emb5` 的像**永不**落在 `mkB`（值 ≤ 4 < 5）。 -/
theorem emb5_ne_mkB (i : Sym5) : emb5 i ≠ mkB := by
  fin_cases i <;> decide

/-! ### §1.1 编解码 `f6` / `dec6` -/

/-- 被模拟带子（`Option Bool`，3 符号）→ `Sym6`：`emb5 ∘ f5`。 -/
def f6 : Option Bool → Sym6 := fun o => emb5 (f5 o)

/-- `Sym6` → `Option Bool`：`dec5 ∘ dec65`（`mkA ↦ none`）。 -/
def dec6 : Sym6 → Option Bool := fun s => dec5 (dec65 s)

theorem dec6_f6 (o : Option Bool) : dec6 (f6 o) = o := by
  unfold dec6 f6
  rw [dec65_emb5, dec5_f5]

theorem f6_ne_mkA (o : Option Bool) : f6 o ≠ mkA :=
  emb5_ne_mkA _ (f5_ne_mk5 o)

theorem f6_ne_mkB (o : Option Bool) : f6 o ≠ mkB :=
  emb5_ne_mkB _

/-- 带子 → `Bool`（丢 `Option`）：`deOption ∘ map dec6`。 -/
def deOption6 (l : List Sym6) : List Bool := deOption (l.map dec6)

theorem deOption6_map_f6 (X : List (Option Bool)) :
    deOption6 (X.map f6) = deOption X := by
  unfold deOption6
  rw [List.map_map]
  rw [show (dec6 ∘ f6) = id from funext dec6_f6, List.map_id]

/-- `f6` 像的每一格都不是 `mkA`。 -/
theorem map_f6_no_mkA (X : List (Option Bool)) : ∀ x ∈ X.map f6, x ≠ mkA := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨o, _, rfl⟩ := hx
  exact f6_ne_mkA o

/-- `f6` 像的每一格都不是 `mkB`。 -/
theorem map_f6_no_mkB (X : List (Option Bool)) : ∀ x ∈ X.map f6, x ≠ mkB := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨o, _, rfl⟩ := hx
  exact f6_ne_mkB o

/-- 一列 `f6 none` 的每一格都不是 `mkA`。 -/
theorem replicate_f6none_no_mkA (k : ℕ) :
    ∀ x ∈ List.replicate k (f6 none), x ≠ mkA := by
  intro x hx
  have : x = f6 none := List.eq_of_mem_replicate hx
  rw [this]
  exact f6_ne_mkA none

/-- 一列 `f6 none` 的每一格都不是 `mkB`。 -/
theorem replicate_f6none_no_mkB (k : ℕ) :
    ∀ x ∈ List.replicate k (f6 none), x ≠ mkB := by
  intro x hx
  have : x = f6 none := List.eq_of_mem_replicate hx
  rw [this]
  exact f6_ne_mkB none

/-- 入口区 = `ent5` 的 `f6` 像（`5w` 格）。 -/
def ent6b (w : ℕ) (e : Ent) : List Sym6 := ((ent5 w e).map some).map f6

theorem ent6b_no_mkA (w : ℕ) (e : Ent) : ∀ x ∈ ent6b w e, x ≠ mkA :=
  map_f6_no_mkA _

theorem ent6b_no_mkB (w : ℕ) (e : Ent) : ∀ x ∈ ent6b w e, x ≠ mkB :=
  map_f6_no_mkB _

theorem deOption6_ent6b (w : ℕ) (e : Ent) :
    deOption6 (ent6b w e) = ent5 w e := by
  unfold ent6b
  rw [deOption6_map_f6]
  unfold deOption
  rw [List.map_map]
  rw [show ((fun o => o.getD false) ∘ some) = id from funext (fun b => rfl), List.map_id]

/-! ## §2 按锚通用的 `seekAt` / `upToAt`（锚是参数，一套引理服务 `mkA`/`mkB`） -/

/-- 跳到第一个 `m`（含锚本身）；之前的内容全部丢弃。 -/
def seekAt (m : Sym6) : List Sym6 → List Sym6
  | [] => []
  | x :: t => if x = m then x :: t else seekAt m t

theorem seekAt_cons {m x : Sym6} (t : List Sym6) (hx : x ≠ m) :
    seekAt m (x :: t) = seekAt m t := by
  simp only [seekAt, if_neg hx]

theorem seekAt_marker (m : Sym6) (t : List Sym6) : seekAt m (m :: t) = m :: t := by
  simp [seekAt]

theorem seekAt_append {m : Sym6} {A B : List Sym6} (hA : ∀ x ∈ A, x ≠ m) :
    seekAt m (A ++ B) = seekAt m B := by
  induction A with
  | nil => rfl
  | cons x t ih =>
    have hx : x ≠ m := hA x (by simp)
    have ht : ∀ y ∈ t, y ≠ m := fun y hy => hA y (List.mem_cons_of_mem x hy)
    rw [List.cons_append, seekAt_cons _ hx, ih ht]

/-- 取到下一个 `m` 之前的全部格（不含锚）。 -/
def upToAt (m : Sym6) : List Sym6 → List Sym6
  | [] => []
  | x :: t => if x = m then [] else x :: upToAt m t

theorem upToAt_append {m : Sym6} {A B : List Sym6} (hA : ∀ x ∈ A, x ≠ m) :
    upToAt m (A ++ B) = A ++ upToAt m B := by
  induction A with
  | nil => rfl
  | cons x t ih =>
    have hx : x ≠ m := hA x (by simp)
    have ht : ∀ y ∈ t, y ≠ m := fun y hy => hA y (List.mem_cons_of_mem x hy)
    rw [List.cons_append, upToAt, if_neg hx, ih ht]
    rfl

/-- 段后紧跟锚 `m`：`upToAt` 精确剥出该段。 -/
theorem upToAt_append_marker {m : Sym6} {A B : List Sym6} (hA : ∀ x ∈ A, x ≠ m) :
    upToAt m (A ++ (m :: B)) = A := by
  rw [upToAt_append hA]
  simp [upToAt]

/-! ## §3 布局 `layOf6`：`R` 左界 = `mkA`、`L` 右界 = `mkB`（**两个不同符号**）

L51 §3.1 的共享锚在这里被拆开：
`[入口 5w][间隙] mkA [T] mkA [R] mkB [L] mkB`。
`R` 段两侧是 `mkA`…`mkB`，`L` 段两侧是 `mkB`…`mkB`——**解码只按锚分段**，
所以「剥 `R`」与「剥 `L`」各用各的锚，互不看对方的段界。 -/

/-- 布局（`List Sym6`）：`[入口 5w][间隙 d-5w] mkA [目标 5w] mkA [R] mkB [L] mkB`。 -/
def layOf6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) : List Sym6 :=
  ent6b w e
    ++ (List.replicate (d - 5 * w) (f6 none)
      ++ (mkA :: (ent6b w e
        ++ (mkA :: ((R.map f6)
          ++ (mkB :: ((L.map f6) ++ [mkB])))))))

/-- 解码（**偏移鲁棒**）：找第一个 `mkA`，其后的目标段用 `upToAt mkA` 剥；
`R` 段从第二个 `mkA` 之后用 `upToAt mkB` 剥；`L` 段从 `R` 之后的 `mkB` 之后用 `upToAt mkB` 剥。
**不使用任何绝对下标**，且 `R`/`L` 用**不同的锚**分离。 -/
def decLay6 (k w d : ℕ) (t : List Sym6) : Option (Cfg (Fin k) (Option Bool)) :=
  match readEntW w (deOption6 (upToAt mkA ((seekAt mkA t).tail))) with
  | none => none
  | some ⟨ea, _⟩ =>
    if h : ea.dst < k then
      some { state := ⟨ea.dst, h⟩,
             left := (upToAt mkB
               ((seekAt mkB ((seekAt mkA ((seekAt mkA t).tail)).tail)).tail)).map dec6,
             head := decSym ea.sym,
             right := (upToAt mkB ((seekAt mkA ((seekAt mkA t).tail)).tail)).map dec6 }
    else none

/-- **解码对左延伸不变**：最左边添非 `mkA` 格不改解码（`seekAt mkA` 丢弃其之前全部格）。 -/
theorem decLay6_cons {k w d : ℕ} {x : Sym6} (hx : x ≠ mkA) (t : List Sym6) :
    decLay6 k w d (x :: t) = decLay6 k w d t := by
  unfold decLay6
  rw [seekAt_cons t hx]

/-- **解码对前缀不变**：`mkA` 之前的一整段（不含 `mkA`）可以任意改。 -/
theorem decLay6_append_prefix (k w d : ℕ) (pre X : List Sym6)
    (h : ∀ x ∈ pre, x ≠ mkA) :
    decLay6 k w d (pre ++ mkA :: X) = decLay6 k w d (mkA :: X) := by
  unfold decLay6
  rw [seekAt_append h, seekAt_marker]

/-- `layOf6` 的第一个锚之后的结构。 -/
theorem seekAt_layOf6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    seekAt mkA (layOf6 w d e L R)
      = mkA :: (ent6b w e
          ++ (mkA :: ((R.map f6) ++ (mkB :: ((L.map f6) ++ [mkB]))))) := by
  unfold layOf6
  rw [seekAt_append (A := ent6b w e) (ent6b_no_mkA w e)]
  rw [seekAt_append (A := List.replicate (d - 5 * w) (f6 none))
    (replicate_f6none_no_mkA _)]
  rw [seekAt_marker]

/-- 第一段（目标段）= `ent6b w e`。 -/
theorem upTo_target6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    upToAt mkA ((seekAt mkA (layOf6 w d e L R)).tail) = ent6b w e := by
  rw [seekAt_layOf6]
  simp only [List.tail_cons]
  exact upToAt_append_marker (ent6b_no_mkA w e)

/-- 第二段（右带）= `R.map f6`（左界 = 第二个 `mkA`，右界 = 第一个 `mkB`）。 -/
theorem upTo_right6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    upToAt mkB ((seekAt mkA ((seekAt mkA (layOf6 w d e L R)).tail)).tail) = R.map f6 := by
  rw [seekAt_layOf6]
  simp only [List.tail_cons]
  rw [seekAt_append (A := ent6b w e) (ent6b_no_mkA w e), seekAt_marker]
  simp only [List.tail_cons]
  exact upToAt_append_marker (map_f6_no_mkB R)

/-- 第三段（左带）= `L.map f6`（左界 = 第二个 `mkB`，右界 = 尾 `mkB`）。 -/
theorem upTo_left6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    upToAt mkB
      ((seekAt mkB ((seekAt mkA ((seekAt mkA (layOf6 w d e L R)).tail)).tail)).tail)
      = L.map f6 := by
  rw [seekAt_layOf6]
  simp only [List.tail_cons]
  rw [seekAt_append (A := ent6b w e) (ent6b_no_mkA w e), seekAt_marker]
  simp only [List.tail_cons]
  rw [seekAt_append (A := R.map f6) (map_f6_no_mkB R), seekAt_marker]
  simp only [List.tail_cons]
  exact upToAt_append_marker (map_f6_no_mkB L)

/-- **六符号核心：`layOf6` 的偏移鲁棒解码**。解码 = 入口 `dst`、头符号 `decSym e.sym`、
左带 = `L`、右带 = `R`。 -/
theorem decLay6_layOf6 {k : ℕ} (w d : ℕ) (e : Ent) (L R : List (Option Bool))
    (hif : EntFits w e) (hk : e.dst < k) :
    decLay6 k w d (layOf6 w d e L R)
      = some { state := ⟨e.dst, hk⟩, left := L, head := decSym e.sym, right := R } := by
  simp only [decLay6]
  rw [upTo_target6, deOption6_ent6b,
    (show ent5 w e = padEnt w e ++ (padU w 0 ++ padU w 0) from List.append_assoc _ _ _),
    PvsNP.UnivFinS2.readEntW_padEnt w e hif]
  simp only [dif_pos hk]
  rw [upTo_left6, upTo_right6]
  simp only [List.map_map, List.map_id]
  rw [show (dec6 ∘ f6) = id from funext dec6_f6]
  simp only [List.map_id]

/-- **★ 三段解耦**：解码是 `(T 段, R 段, L 段)` 的独立函数。
`R` 段由「第二个 `mkA` 之后、第一个 `mkB` 之前」剥出；`L` 段由「第一个 `mkB` 之后、
尾 `mkB` 之前」剥出——**两段用的是不同锚**，互不看对方段界。
（这正是 L51 §3.1 共享锚卡点的表示层解除：任何只改 `R` 段（保持无 `mkB`）的 Tape 手术
不动解码的 `left` 字段，只改 `right`；反之亦然。） -/
theorem decLay6_parts (k w d : ℕ) (T R L : List Sym6)
    (hT : ∀ x ∈ T, x ≠ mkA) (hR : ∀ x ∈ R, x ≠ mkB) (hL : ∀ x ∈ L, x ≠ mkB) :
    decLay6 k w d (mkA :: (T ++ (mkA :: (R ++ (mkB :: (L ++ [mkB]))))))
      = (match readEntW w (deOption6 T) with
         | none => none
         | some ⟨ea, _⟩ =>
           if h : ea.dst < k then
             some { state := ⟨ea.dst, h⟩, left := L.map dec6, head := decSym ea.sym,
                    right := R.map dec6 }
           else none) := by
  unfold decLay6
  simp only [seekAt_marker, List.tail_cons, seekAt_append hT, seekAt_append hR,
    upToAt_append_marker hT, upToAt_append_marker hR, upToAt_append_marker hL]

/-! ## §4 布局级全 `dir` 一步：`layStep6` 的解码 = `stepByEntry`

与 S8 的 `decLay5_layStep5` 同构，但用的是 `R`/`L` **分锚**的 `decLay6`。
这是整步机**语义那一半**（`step6TM` 若建成，`step6TM_decode` 就靠它落地）。 -/

/-- 被模拟机一步之后的布局（全 `dir`）：目标块取新入口，`R` = 新右带、`L` = 新左带。 -/
def layStep6 {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) : List Sym6 :=
  layOf6 w d
    ⟨((stepByEntry U q a l r).state : ℕ), ((stepByEntry U q a l r).head : ℕ),
      (entryOf U q a).dir⟩
    ((stepByEntry U q a l r).left.map e3) ((stepByEntry U q a l r).right.map e3)

/-- **布局级全 `dir` 一步（六符号版）**：`decLay6` 解码 `layStep6` 出来的布局 = `stepByEntry`。 -/
theorem decLay6_layStep6 {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a))
    (hstate : (stepByEntry U q a l r).state.val < k)
    (hdirw : (entryOf U q a).dir + 1 < w) (hhw : (stepByEntry U q a l r).head.val + 1 < w)
    (hsw : (stepByEntry U q a l r).state.val + 1 < w) :
    decLay6 k w d (layStep6 U q a l r w d)
      = some (cfgSym (fun s => e3 s) (stepByEntry U q a l r)) := by
  unfold layStep6
  have hdec := decLay6_layOf6 (k := k) (w := w) (d := d)
    (e := ⟨(stepByEntry U q a l r).state.val, (stepByEntry U q a l r).head.val,
      (entryOf U q a).dir⟩)
    (L := (stepByEntry U q a l r).left.map e3) (R := (stepByEntry U q a l r).right.map e3)
    ⟨hsw, hhw, hdirw⟩ hstate
  rw [hdec]
  refine congrArg some ?_
  unfold PvsNP.UnivFinS5b.cfgSym
  rw [Cfg.mk.injEq]
  refine ⟨Fin.ext rfl, rfl, ?_, rfl⟩
  exact decSym_fin3 _

/-- **非停机时的布局级全 `dir` 一步**：解码 = `U.step`（S3 `stepByEntry_eq` 的直接读法）。
这就是「整步机若建成，跑一步的解码 = 被模拟机跑一步」的六符号版规格。 -/
theorem decLay6_layStep6_step {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a))
    (hstate : (stepByEntry U q a l r).state.val < k)
    (hdirw : (entryOf U q a).dir + 1 < w) (hhw : (stepByEntry U q a l r).head.val + 1 < w)
    (hsw : (stepByEntry U q a l r).state.val + 1 < w)
    (hnh : ¬ U.halted ⟨q, l, a, r⟩) :
    decLay6 k w d (layStep6 U q a l r w d)
      = some (cfgSym (fun s => e3 s) (U.step ⟨q, l, a, r⟩)) := by
  rw [decLay6_layStep6 U q a l r w d hif hstate hdirw hhw hsw,
    PvsNP.UnivFinS3.stepByEntry_eq U q a l r hnh]

/-! ## §5 `copySpan6`：整步机的第一段（五趟搬运抬到 `Sym6`） -/

/-- `Sym6` 上的五趟搬运机：`copySpan5` 沿 `emb5` 推进（`mk5 ↦ mkA`）。 -/
def copySpan6 (d : ℕ) : TM (Fin (3 * d + 5)) Sym6 :=
  PvsNP.UnivFinS6.mapTM emb5 dec65 (copySpan5 d)

/-- 状态数 = `3d + 5`（`mapTM` 不动状态数）。 -/
theorem copySpan6_states (d : ℕ) : Fintype.card (Fin (3 * d + 5)) = 3 * d + 5 :=
  Fintype.card_fin _

/-- `f6 = emb5 ∘ f5`，故 `cfgSym f6 c = cfgSym emb5 (cfgSym f5 c)`。 -/
theorem cfgSym_f6_eq {Q : Type} (c : Cfg Q (Option Bool)) :
    cfgSym f6 c = cfgSym emb5 (cfgSym f5 c) := by
  unfold f6
  exact (PvsNP.UnivFinS6.cfgSym_comp f5 emb5 c).symm

/-- **`copySpan6` 的 `p` 趟闭式**：`copySpan5_run` 沿 `emb5` 逐字搬过来。 -/
theorem copySpan6_run (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = p * w) (ha : 1 ≤ after.length) :
    (copySpan6 d).run (p * roundSteps w d)
        (cfgSym f6 ⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate d none ++ after)⟩)
      = cfgSym f6 ⟨⟨0, by omega⟩, (srcBlock b bs).reverse ++ l, none,
          List.replicate (d - bs.length - 2) none ++ srcBlock b bs ++ after⟩ := by
  have h := copySpan5_run d p w hd hp b bs l after hlen hpw ha
  unfold copySpan6
  rw [cfgSym_f6_eq]
  rw [← PvsNP.UnivFinS6.mapTM_run emb5 dec65 (copySpan5 d) dec65_emb5]
  rw [h]
  rw [cfgSym_f6_eq]

/-! ## §6 移位段在 `Sym6` 上的机器级支撑：`shiftTM6`（锚 = `mkA`）

`shiftTM5` 沿 `emb5` 再抬一层 ⇒ 锚 `mk5` 变 `mkA`。于是「`mkA` 夹住的块」可被变长左移，
且对**任意左上下文**成立（`shiftLeft5_gen` 的直接抬升）。
这是把移位段接进 `layOf6` 的机器级支撑（`R` 段左界正是 `mkA`）。 -/

/-- `shiftTM5` 沿 `emb5` 推进：变长左移机，带子字母表 `Sym6`，锚 = `mkA`。 -/
def shiftTM6 : TM (Fin 8) Sym6 := PvsNP.UnivFinS6.mapTM emb5 dec65 shiftTM5

theorem shiftTM6_states : Fintype.card (Fin 8) = 8 := Fintype.card_fin _

/-- **`mkA` 锚下、任意左上下文的变长左移**（`shiftLeft5_gen` 沿 `emb5` 抬升）。
起点：`mkA` 夹住的块首；`2|bs|+4` 步后块左移一格（丢首格、尾补 `sym0`），两处 `mkA` 一字不动。 -/
theorem shiftLeft6_gen (b : Sym4) (bs rest p0 : List Sym4)
    (hb : b ≠ PvsNP.UnivFinS6.mk4) (hbs : ∀ x ∈ bs, x ≠ PvsNP.UnivFinS6.mk4) :
    PvsNP.UnivFinS4.tapeOf
        ((shiftTM6).run (2 * (bs.length + 1) + 2)
          (cfgSym (fun s => emb5 (emb4 s))
            (⟨⟨0, by omega⟩, PvsNP.UnivFinS6.mk4 :: p0, b,
              bs ++ (PvsNP.UnivFinS6.mk4 :: rest)⟩ : Cfg (Fin 8) Sym4)))
      = (p0.reverse ++ PvsNP.UnivFinS6.mk4 ::
          ((bs ++ [PvsNP.UnivFinS6.sym0]) ++ (PvsNP.UnivFinS6.mk4 :: rest))).map
            (fun s => emb5 (emb4 s)) := by
  unfold shiftTM6 shiftTM5
  rw [← PvsNP.UnivFinS6.cfgSym_comp emb4 emb5
      (⟨⟨0, by omega⟩, PvsNP.UnivFinS6.mk4 :: p0, b,
        bs ++ (PvsNP.UnivFinS6.mk4 :: rest)⟩ : Cfg (Fin 8) Sym4)]
  rw [← PvsNP.UnivFinS6.mapTM_run emb5 dec65
      (PvsNP.UnivFinS6.mapTM emb4 dec54 PvsNP.UnivFinS6.shiftTM) dec65_emb5]
  rw [← PvsNP.UnivFinS6.mapTM_run emb4 dec54 PvsNP.UnivFinS6.shiftTM dec54_emb4]
  rw [tapeOf_cfgSym, tapeOf_cfgSym, List.map_map]
  rw [PvsNP.UnivFinS9.shiftLeft_gen b bs rest p0 hb hbs]
  rfl

/-! ## §7 诚实分界：机器级整步机 `step6TM` 仍未拼（缺的是 δ 引擎，不是符号数）

`step6TM_decode` 需要的全部**语义**已在本文件落地（§4：全 `dir`，
`decLay6 (layStep6 …) = stepByEntry`）。真正缺的只有一件事：
一台把带子从前一布局**搬到** `layStep6 …` 的机器（+ 它的 `run` 引理）——
而这台机器内部必须先求值 `U.δ`（新状态号/被写符号/方向都不在带子上，见 §1 与 NOTES §3）。
本文件把「落点」作为**显式接口**固定下来：任何机器只要落点逐字 = `layStep6 …`，
解码那一半就免费成立。 -/

/-- **接口**：机器落点逐字 = `layStep6 …` ⇒ 解码 = `stepByEntry`（全 `dir`）。
这是 `step6TM_decode` 的「解码那一半」的无条件版；缺的只剩「落点」那半边。 -/
theorem step6_decode_of_tape {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a))
    (hstate : (stepByEntry U q a l r).state.val < k)
    (hdirw : (entryOf U q a).dir + 1 < w) (hhw : (stepByEntry U q a l r).head.val + 1 < w)
    (hsw : (stepByEntry U q a l r).state.val + 1 < w)
    {Q : Type} [DecidableEq Q] (M : TM Q Sym6) (t : ℕ) (c0 : Cfg Q Sym6)
    (hrun : PvsNP.UnivFinS4.tapeOf (M.run t c0) = layStep6 U q a l r w d) :
    decLay6 k w d (PvsNP.UnivFinS4.tapeOf (M.run t c0))
      = some (cfgSym (fun s => e3 s) (stepByEntry U q a l r)) := by
  rw [hrun]
  exact decLay6_layStep6 U q a l r w d hif hstate hdirw hhw hsw

/-- **`K6` 状态账**（**这是目标账，不是定理**：段未全建，见 `NOTES_L53_SYM6.md` §4）：
搬运 `3d+5`（§5）+ 移位 `8`（§6）+ δ 引擎（查表 `3k` + 一元编解码 `2w+8`）+ 导航 `2`。
`w = 3k+21`、`k` 固定 ⇒ `K6 = O(d)`，仍多项式。 -/
def K6 (k w d : ℕ) : ℕ := (3 * d + 5) + 8 + (3 * k + (2 * w + 8)) + 2

end UnivFinS10
end PvsNP
