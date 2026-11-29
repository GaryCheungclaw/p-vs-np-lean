import PvsNP.UniversalFinS7

/-!
# L49 · 第五符号（`mk5`）：布局自带边界锚 + 偏移鲁棒解码

S7 的障碍（`NOTES_L46_SIMSPEC.md` §5）：4 符号布局 `layOf` 的 `f3` 像里**一个 `mk4` 都没有**，
于是变长移位机 `shiftTM` 的两处终止判据（`[mk4] block [mk4]`）在布局里**找不到锚**；
而若在布局里插入 `mk4` 作锚，`decLay` 读的所有**绝对下标**整体平移（`decLay` 已存在，禁改）。

本文件（不改任何已存在 `.lean`）走**第五符号**路：

* §1 `Sym5 = Fin 5` + `mk5`（第五符号，`⟨4⟩`）+ `emb4 : Sym4 ↪ Sym5`（`mk4 ↦ mk5`，其余不动）
  + `f5 = emb4 ∘ f3`、`dec5 = dec4 ∘ dec54`（编解码往返）；
* §2 `layOf5`：把布局里的**每一段**用 `mk5` 夹住（`mk5 T mk5 R mk5 L mk5`），不带任何长度块；
* §3 **`decLay5`：偏移鲁棒解码**（先 `seek5` 找第一个锚，再**按锚分段**——`upTo` 取到下一个锚前的格），
  并证 `decLay5_layOf5`：解码 = `⟨e.dst, L, decSym e.sym, R⟩`。锚点处**不再依赖绝对下标**，
  所以移位（变长段的长度变化）不破坏解码——这正是 S7 卡住的那一步的表示层解法；
* §4 **机器级**：`shiftTM5 := mapTM emb4 dec54 shiftTM`（把 `shiftTM` 的锚从 `mk4` 换成 `mk5`），
  沿 `mapTM_run` 把 S6 的 `shiftLeft_run` / `shiftRight_run` **整体搬到 `Sym5`**，
  于是变长左移/右移在 `mk5` 锚下**机器级成**（S7 证否的那件事，现在对 `layOf5` 的形态可直接用）；
* §5 `NOTES_L49_SYM5.md`：`K5` 的式子、锚点空间代价、`UniversalSpaceSimFin` 还差什么（诚实清单）。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivFinS8

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UniversalSim

/-! ## §1 五符号字母表：`mk5` 与 `Sym4 ↪ Sym5` -/

/-- 模拟机带字母表：5 个符号。`0/1/2` 承接被模拟机的 `␣/0/1`，`3` 是 `mk4`（`Sym4` 的锚），
`4` 是第五符号 `mk5`（布局内锚）。 -/
abbrev Sym5 : Type := Fin 5

/-- 第五符号 = 布局内边界锚。 -/
def mk5 : Sym5 := ⟨4, by omega⟩

/-- `Sym4 → Sym5`：`0/1/2` 不动，`mk4 (=3) ↦ mk5 (=4)`。单射、像不含 `mk5` 之外的第五符号。 -/
def emb4 (i : Sym4) : Sym5 :=
  if h : (i : ℕ) = 3 then ⟨4, by omega⟩
  else ⟨(i : ℕ), by have hi : (i : ℕ) < 4 := i.isLt; omega⟩

/-- `Sym5 → Sym4`：`mk5 (=4) ↦ 3`，其余不动。`emb4` 的左逆。 -/
def dec54 (s : Sym5) : Sym4 :=
  if h : (s : ℕ) = 4 then ⟨3, by omega⟩
  else ⟨(s : ℕ), by have hs : (s : ℕ) < 5 := s.isLt; omega⟩

theorem dec54_emb4 (i : Sym4) : dec54 (emb4 i) = i := by
  fin_cases i <;> rfl

theorem emb4_injective : Function.Injective emb4 := by
  intro i j h
  have := congrArg dec54 h
  rwa [dec54_emb4, dec54_emb4] at this

/-- `emb4` 把 `mk4` 送到 `mk5`。 -/
theorem emb4_mk4 : emb4 (PvsNP.UnivFinS6.mk4) = mk5 := by
  unfold emb4 mk5 PvsNP.UnivFinS6.mk4
  rw [dif_pos rfl]

/-- `emb4` 在非 `mk4` 上不落在 `mk5`。 -/
theorem emb4_ne_mk5 (i : Sym4) (h : i ≠ PvsNP.UnivFinS6.mk4) : emb4 i ≠ mk5 := by
  intro hc
  have he : emb4 i = emb4 PvsNP.UnivFinS6.mk4 := by rw [hc, emb4_mk4]
  exact h (emb4_injective he)

/-! ### §1.1 编解码 `f5` / `dec5` -/

/-- 被模拟带子（`Option Bool`，3 符号）→ `Sym5`：`emb4 ∘ f3`。 -/
def f5 : Option Bool → Sym5 := fun o => emb4 (PvsNP.UnivFinS6.f3 o)

/-- `Sym5` → `Option Bool`：`dec4 ∘ dec54`（`mk5 ↦ none`）。 -/
def dec5 : Sym5 → Option Bool := fun s => PvsNP.UnivFinS6.dec4 (dec54 s)

theorem dec5_f5 (o : Option Bool) : dec5 (f5 o) = o := by
  unfold dec5 f5
  rw [dec54_emb4, PvsNP.UnivFinS6.dec4_f3]

theorem f5_ne_mk5 (o : Option Bool) : f5 o ≠ mk5 :=
  emb4_ne_mk5 _ (PvsNP.UnivFinS6.f3_ne_mk4 o)

theorem dec5_mk5 : dec5 mk5 = none := by
  unfold dec5 mk5
  have h : dec54 (⟨4, by omega⟩ : Sym5) = PvsNP.UnivFinS6.mk4 := by
    unfold dec54 PvsNP.UnivFinS6.mk4
    rw [dif_pos rfl]
  rw [h]
  exact PvsNP.UnivFinS6.dec4_f3 none

/-- 带子 → `Bool`（丢 `Option`）：`deOption ∘ map dec5`。 -/
def deOption5 (l : List Sym5) : List Bool := PvsNP.UnivFinS2.deOption (l.map dec5)

theorem deOption5_map_f5 (X : List (Option Bool)) :
    deOption5 (X.map f5) = PvsNP.UnivFinS2.deOption X := by
  unfold deOption5
  rw [List.map_map]
  rw [show (dec5 ∘ f5) = id from funext dec5_f5, List.map_id]

/-! ## §2 布局 `layOf5`：每段两侧各一个 `mk5` 锚 -/

/-- `f5` 像的每一格都不是 `mk5`。 -/
theorem map_f5_no_mk5 (X : List (Option Bool)) : ∀ x ∈ X.map f5, x ≠ mk5 := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨o, _, rfl⟩ := hx
  exact f5_ne_mk5 o

/-- 一列 `f5 none` 的每一格都不是 `mk5`。 -/
theorem replicate_f5none_no_mk5 (k : ℕ) :
    ∀ x ∈ List.replicate k (f5 none), x ≠ mk5 := by
  intro x hx
  have : x = f5 none := List.eq_of_mem_replicate hx
  rw [this]
  exact f5_ne_mk5 none

/-- 入口区 = `ent5` 的 `f5` 像（`5w` 格）。 -/
def ent5b (w : ℕ) (e : Ent) : List Sym5 := ((ent5 w e).map some).map f5

theorem ent5b_no_mk5 (w : ℕ) (e : Ent) : ∀ x ∈ ent5b w e, x ≠ mk5 :=
  map_f5_no_mk5 _

theorem deOption5_ent5b (w : ℕ) (e : Ent) :
    deOption5 (ent5b w e) = ent5 w e := by
  unfold ent5b
  rw [deOption5_map_f5]
  unfold PvsNP.UnivFinS2.deOption
  rw [List.map_map]
  rw [show ((fun o => o.getD false) ∘ some) = id from funext (fun b => rfl), List.map_id]

/-- 布局（`List Sym5`）：`[入口 5w][间隙 d-5w] mk5 [目标 5w] mk5 [R] mk5 [L] mk5`。
每段之间一个 `mk5`（共享边界），于是 `R`/`L` 段被 `mk5` 夹住、可被 `shiftTM5` 移；
段长由锚定界（解码不用长度块，也不会因段长变化而错位）。 -/
def layOf5 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) : List Sym5 :=
  ent5b w e
    ++ (List.replicate (d - 5 * w) (f5 none)
      ++ (mk5 :: (ent5b w e
        ++ (mk5 :: ((R.map f5)
          ++ (mk5 :: ((L.map f5) ++ [mk5])))))))

/-! ## §3 偏移鲁棒解码 `decLay5` -/

/-- 跳到第一个 `mk5`（含锚本身）；之前的内容全部丢弃。 -/
def seek5 : List Sym5 → List Sym5
  | [] => []
  | x :: t => if x = mk5 then x :: t else seek5 t

theorem seek5_cons {x : Sym5} (t : List Sym5) (hx : x ≠ mk5) :
    seek5 (x :: t) = seek5 t := by
  simp only [seek5, if_neg hx]

theorem seek5_marker (t : List Sym5) : seek5 (mk5 :: t) = mk5 :: t := by
  simp [seek5]

theorem seek5_append {A B : List Sym5} (hA : ∀ x ∈ A, x ≠ mk5) :
    seek5 (A ++ B) = seek5 B := by
  induction A with
  | nil => rfl
  | cons x t ih =>
    have hx : x ≠ mk5 := hA x (by simp)
    have ht : ∀ y ∈ t, y ≠ mk5 := fun y hy => hA y (List.mem_cons_of_mem x hy)
    rw [List.cons_append, seek5_cons _ hx, ih ht]

/-- 取到下一个 `mk5` 之前的全部格（不含锚）。 -/
def upTo : List Sym5 → List Sym5
  | [] => []
  | x :: t => if x = mk5 then [] else x :: upTo t

theorem upTo_append {A B : List Sym5} (hA : ∀ x ∈ A, x ≠ mk5) :
    upTo (A ++ B) = A ++ upTo B := by
  induction A with
  | nil => rfl
  | cons x t ih =>
    have hx : x ≠ mk5 := hA x (by simp)
    have ht : ∀ y ∈ t, y ≠ mk5 := fun y hy => hA y (List.mem_cons_of_mem x hy)
    rw [List.cons_append, upTo, if_neg hx, ih ht]
    rfl

/-- 段后紧跟一个 `mk5`：`upTo` 精确剥出该段。 -/
theorem upTo_append_marker {A B : List Sym5} (hA : ∀ x ∈ A, x ≠ mk5) :
    upTo (A ++ (mk5 :: B)) = A := by
  rw [upTo_append hA]
  simp [upTo]
/-- 解码（**偏移鲁棒**）：找第一个 `mk5`，其后按锚分成三段 `[目标][R][L]`。
状态/符号从目标段（`readEntW`）读，左带 = 第三段、右带 = 第二段；**不使用任何绝对下标**
（段位置全由锚 + `upTo`/`seek5` 递推得出，段长变化不影响）。 -/
def decLay5 (k w d : ℕ) (t : List Sym5) : Option (Cfg (Fin k) (Option Bool)) :=
  match readEntW w (deOption5 (upTo ((seek5 t).tail))) with
  | none => none
  | some ⟨ea, _⟩ =>
    if h : ea.dst < k then
      some { state := ⟨ea.dst, h⟩,
             left := (upTo ((seek5 ((seek5 ((seek5 t).tail)).tail)).tail)).map dec5,
             head := decSym ea.sym,
             right := (upTo ((seek5 ((seek5 t).tail)).tail)).map dec5 }
    else none

/-- **解码对左延伸不变**：最左边添格（非 `mk5`）不改解码（`seek5` 丢弃其之前全部格）。 -/
theorem decLay5_cons {k w d : ℕ} {x : Sym5} (hx : x ≠ mk5) (t : List Sym5) :
    decLay5 k w d (x :: t) = decLay5 k w d t := by
  unfold decLay5
  rw [seek5_cons t hx]

/-- `layOf5` 的第一个锚之后的结构。 -/
theorem seek5_layOf5 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    seek5 (layOf5 w d e L R)
      = mk5 :: (ent5b w e
          ++ (mk5 :: ((R.map f5) ++ (mk5 :: ((L.map f5) ++ [mk5]))))) := by
  unfold layOf5
  rw [seek5_append (A := ent5b w e) (ent5b_no_mk5 w e)]
  rw [seek5_append (A := List.replicate (d - 5 * w) (f5 none))
    (replicate_f5none_no_mk5 _)]
  rw [seek5_marker]

/-- 第一段（目标段）= `ent5b w e`。 -/
theorem upTo_target (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    upTo ((seek5 (layOf5 w d e L R)).tail) = ent5b w e := by
  rw [seek5_layOf5]
  simp only [List.tail_cons]
  exact upTo_append_marker (ent5b_no_mk5 w e)

/-- 第二段（右带）= `R.map f5`。 -/
theorem upTo_right (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    upTo ((seek5 ((seek5 (layOf5 w d e L R)).tail)).tail) = R.map f5 := by
  rw [seek5_layOf5]
  simp only [List.tail_cons]
  rw [seek5_append (A := ent5b w e) (ent5b_no_mk5 w e), seek5_marker]
  simp only [List.tail_cons]
  exact upTo_append_marker (map_f5_no_mk5 R)

/-- 第三段（左带）= `L.map f5`。 -/
theorem upTo_left (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    upTo ((seek5 ((seek5 ((seek5 (layOf5 w d e L R)).tail)).tail)).tail) = L.map f5 := by
  rw [seek5_layOf5]
  simp only [List.tail_cons]
  rw [seek5_append (A := ent5b w e) (ent5b_no_mk5 w e), seek5_marker]
  simp only [List.tail_cons]
  rw [seek5_append (A := R.map f5) (map_f5_no_mk5 R), seek5_marker]
  simp only [List.tail_cons]
  exact upTo_append_marker (map_f5_no_mk5 L)

/-- **本段核心：`layOf5` 的偏移鲁棒解码**。解码出的状态 = 入口 `dst`，
头符号 = `decSym e.sym`，左带 = `L`，右带 = `R`。 -/
theorem decLay5_layOf5 {k : ℕ} (w d : ℕ) (e : Ent) (L R : List (Option Bool))
    (hif : EntFits w e) (hk : e.dst < k) :
    decLay5 k w d (layOf5 w d e L R)
      = some { state := ⟨e.dst, hk⟩, left := L, head := decSym e.sym, right := R } := by
  simp only [decLay5]
  rw [upTo_target, deOption5_ent5b,
    (show ent5 w e = padEnt w e ++ (padU w 0 ++ padU w 0) from List.append_assoc _ _ _),
    PvsNP.UnivFinS2.readEntW_padEnt w e hif]
  simp only [dif_pos hk]
  rw [upTo_left, upTo_right]
  simp only [List.map_map, List.map_id]
  rw [show (dec5 ∘ f5) = id from funext dec5_f5]
  simp only [List.map_id]

/-! ## §4 机器级：`mk5` 锚下把 S6 的变长移位整体搬到 `Sym5`

S7 §5 的障碍：`shiftTM` 的锚是 `mk4`，而 `layOf` 的 `f3` 像里一个 `mk4` 都没有 → 移位机找不到锚。
本段把 `shiftTM` 沿 `emb4` 推进成 `shiftTM5`（锚从 `mk4` **变成 `mk5`**），
于是 `layOf5` 里夹在 `mk5` 之间的 `R`/`L` 段**可直接被它搬**。
`mapTM_run` + `tapeOf_cfgSym` 把 S6 的 `shiftLeft_run`/`shiftRight_run` **逐字搬过来**。 -/

/-- `shiftTM` 沿 `emb4` 推进：同一台变长左移机，带子字母表 `Sym5`，锚 = `mk5`。 -/
def shiftTM5 : TM (Fin 8) Sym5 := PvsNP.UnivFinS6.mapTM emb4 dec54 PvsNP.UnivFinS6.shiftTM

/-- 变长右移机（`shiftLeft` 的镜像）沿 `emb4` 推进。 -/
def rshiftTM5 : TM (Fin 8) Sym5 := PvsNP.UnivFinS6.mapTM emb4 dec54 PvsNP.UnivFinS6.rshiftTM

theorem shiftTM5_states : Fintype.card (Fin 8) = 8 := Fintype.card_fin _

/-- **机器级变长左移（`mk5` 锚）**：从 `mk5` 夹住的块首出发，`2|bs|+4` 步后
块左移一格（丢首格、尾补 `sym0`），两处 `mk5` 一字不动。`emb4` 像的逐字陈述。 -/
theorem shiftLeft5_run (b : Sym4) (bs rest : List Sym4)
    (hb : b ≠ PvsNP.UnivFinS6.mk4) (hbs : ∀ x ∈ bs, x ≠ PvsNP.UnivFinS6.mk4) :
    PvsNP.UnivFinS4.tapeOf
        ((shiftTM5).run (2 * (bs.length + 1) + 2)
          (cfgSym emb4 (⟨⟨0, by omega⟩, [PvsNP.UnivFinS6.mk4], b,
            bs ++ (PvsNP.UnivFinS6.mk4 :: rest)⟩ : Cfg (Fin 8) Sym4)))
      = (PvsNP.UnivFinS6.mk4 ::
          ((bs ++ [PvsNP.UnivFinS6.sym0]) ++ (PvsNP.UnivFinS6.mk4 :: rest))).map emb4 := by
  unfold shiftTM5
  rw [← PvsNP.UnivFinS6.mapTM_run emb4 dec54 PvsNP.UnivFinS6.shiftTM dec54_emb4]
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym, PvsNP.UnivFinS6.shiftLeft_run b bs rest hb hbs]

/-- **机器级变长右移（`mk5` 锚）**：镜像版（`shiftRight_run` 沿 `emb4`）。 -/
theorem shiftRight5_run (b : Sym4) (bs rest : List Sym4)
    (hb : b ≠ PvsNP.UnivFinS6.mk4) (hbs : ∀ x ∈ bs, x ≠ PvsNP.UnivFinS6.mk4) :
    PvsNP.UnivFinS4.tapeOf
        ((rshiftTM5).run (2 * (bs.length + 1) + 2)
          (cfgSym emb4 (⟨⟨0, by omega⟩, bs ++ (PvsNP.UnivFinS6.mk4 :: rest), b,
            [PvsNP.UnivFinS6.mk4]⟩ : Cfg (Fin 8) Sym4)))
      = ((PvsNP.UnivFinS6.mk4 ::
          ((bs ++ [PvsNP.UnivFinS6.sym0]) ++ (PvsNP.UnivFinS6.mk4 :: rest))).reverse).map emb4 := by
  unfold rshiftTM5
  rw [← PvsNP.UnivFinS6.mapTM_run emb4 dec54 PvsNP.UnivFinS6.rshiftTM dec54_emb4]
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym, PvsNP.UnivFinS6.shiftRight_run b bs rest hb hbs]

/-! ## §5 布局级全 `dir` 一步：`layStep5` 的解码 = `stepByEntry`

纯函数 `layStep5`：用 `stepByEntry` 造「下一步」的 `layOf5`（左右带取新配置、`R`/`L` 段长度随��变）。
`decLay5_layStep5`：对任意 `dir`，解码该布局 = `stepByEntry`（与 S6 的 `decLay_layStep` 同构，
但用的是**偏移鲁棒**的 `decLay5`，所以 `R`/`L` 段长度变化不影响下标）。 -/

/-- 被模拟机一步之后的布局（全 `dir`）：目标块取新配置，`R`=`新右带`、`L`=`新左带` 的 `e3` 像。 -/
def layStep5 {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) : List Sym5 :=
  layOf5 w d
    ⟨((stepByEntry U q a l r).state : ℕ), ((stepByEntry U q a l r).head : ℕ),
      (entryOf U q a).dir⟩
    ((stepByEntry U q a l r).left.map e3) ((stepByEntry U q a l r).right.map e3)

/-- **布局级全 `dir` 一步（本段核心 ⑤）**：`decLay5` 解码 `layStep5` 出来的布局 = `stepByEntry`。 -/
theorem decLay5_layStep5 {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a))
    (hstate : (stepByEntry U q a l r).state.val < k)
    (hdirw : (entryOf U q a).dir + 1 < w) (hhw : (stepByEntry U q a l r).head.val + 1 < w)
    (hsw : (stepByEntry U q a l r).state.val + 1 < w) :
    decLay5 k w d (layStep5 U q a l r w d)
      = some (cfgSym (fun s => e3 s) (stepByEntry U q a l r)) := by
  unfold layStep5
  have hdec := decLay5_layOf5 (k := k) (w := w) (d := d)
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

end UnivFinS8
end PvsNP

