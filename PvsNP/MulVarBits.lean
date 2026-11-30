import PvsNP.MulU

/-!
# L129 · `mulVar` 的 `Option Bool` 分格编码（第一段：编码 + 单块读回）

`NOTES_L125_HTMGEN.md` §3 的判决：`MulU.mulU : TM ℕ ΓH` 的算法可以搬，**障碍只有字母表**
（`ΓH = Fin 10` 单射不进 `Option Bool`）。本文件按该判决做第一段：

1. **定长 4 格编码** `enc10 : ΓH → List (Option Bool)`（每格 `some _`，`none` 只留作空白）
   与解码 `dec10`；`dec10_enc10` 证回读，`enc10_injective` 由它推。
2. 整带编码 `encList : List ΓH → List (Option Bool)`，字数账 `4 * w.length`，
   单射 `encList_injective`（由 `take 4` / `drop 4` 逐块切开）。
3. **单块读回机** `readBlk`：块首格、相位 0 出发，**6 步**把整块 4 格读进状态（`2*v3+bit`），
   带子一格不动、读头回块首格；编码版 `readBlk_run_enc10` 同时给出 `val4 (enc10 g) = g.val`。
4. **单块写入机** `writeBlk`（读回的对偶）：块首格、状态带 `g`、**6 步**把 `enc10 g` 摊回带上，
   带子其余不动、读头回块首格；编码版 `writeBlk_run_enc10`。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulVarBits

open PvsNP.HeadTM3

set_option autoImplicit false

/-! ## 1. 定长 4 格编码 -/

/-- 单元格取值：`some true ↦ 1`、`some false ↦ 0`；空白 `none` 记 0
（**编码块内部不出现 `none`**，空白只在块与块之外出现，所以这不影响回读）。 -/
def bit : Option Bool → Nat
  | some true => 1
  | _ => 0

/-- 二值记号（`B0 = some false`、`B1 = some true`）。 -/
abbrev B0 : Option Bool := some false
abbrev B1 : Option Bool := some true

/-- `n` 的 4 格二值码（MSB 在前），只对 `n < 16` 是「真」二进制；`10 ≤ n` 的项不用。 -/
def e4 : Nat → List (Option Bool)
  | 1 => [B0, B0, B0, B1]
  | 2 => [B0, B0, B1, B0]
  | 3 => [B0, B0, B1, B1]
  | 4 => [B0, B1, B0, B0]
  | 5 => [B0, B1, B0, B1]
  | 6 => [B0, B1, B1, B0]
  | 7 => [B0, B1, B1, B1]
  | 8 => [B1, B0, B0, B0]
  | 9 => [B1, B0, B0, B1]
  | _ => [B0, B0, B0, B0]

/-- **定长 4 格编码** `ΓH → (Option Bool)^4`。 -/
def enc10 (g : ΓH) : List (Option Bool) := e4 g.val

/-- 4 格二值读出的数值（格数不足 4 时记 0，正规输入不触发）。 -/
def val4 : List (Option Bool) → Nat
  | [a, b, c, d] => 8 * bit a + 4 * bit b + 2 * bit c + bit d
  | _ => 0

/-- 解码：4 格值 `< 10` 时还原成 `ΓH`。 -/
def dec10 (l : List (Option Bool)) : Option ΓH :=
  if h : val4 l < 10 then some ⟨val4 l, h⟩ else none

/-- 编码块恰好 4 格。 -/
theorem enc10_length (g : ΓH) : (enc10 g).length = 4 := by
  revert g; decide

/-- **回读**：`dec10 ∘ enc10 = some`。 -/
theorem dec10_enc10 (g : ΓH) : dec10 (enc10 g) = some g := by
  revert g; decide

/-- 编码是单射（`ΓH = Fin 10` 有 10 个符号，4 格二值有 16 种图案，够）。 -/
theorem enc10_injective : Function.Injective enc10 := by
  intro g h hgh
  have := congrArg dec10 hgh
  rw [dec10_enc10, dec10_enc10] at this
  exact Option.some.inj this

/-! ## 2. 整带编码 -/

/-- 带子级编码：逐符号拼块。 -/
def encList : List ΓH → List (Option Bool)
  | [] => []
  | g :: gs => enc10 g ++ encList gs

/-- 字数账：编码后长度恰好是原来的 4 倍（**定长**是关键，块边界靠相位计数而非扫描）。 -/
theorem encList_length (w : List ΓH) : (encList w).length = 4 * w.length := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
      simp only [encList, List.length_append, enc10_length, List.length_cons, ih]
      omega

/-- 编码块的 4 格显式拆法（`enc10 g` 恰好 4 格）。 -/
theorem enc10_take4 (g : ΓH) (l : List (Option Bool)) :
    List.take 4 (enc10 g ++ l) = enc10 g := by
  rw [← enc10_length g]; exact List.take_left

theorem enc10_drop4 (g : ΓH) (l : List (Option Bool)) :
    List.drop 4 (enc10 g ++ l) = l := by
  rw [← enc10_length g]; exact List.drop_left

/-- 空块不可能：`enc10 g` 不空（长度 4）。 -/
theorem enc10_cons_ne_nil (g : ΓH) : enc10 g ≠ [] := by
  intro h
  have := enc10_length g
  rw [h] at this
  simp at this

/-- **整带编码单射**（`mulVar` 只需这条：编码带上符号序列可唯一还原）。 -/
theorem encList_injective : Function.Injective encList := by
  intro w
  induction w with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons g gs =>
        have h' : enc10 g ++ encList gs = [] := by simpa [encList] using h.symm
        exact absurd (List.append_eq_nil_iff.mp h').1 (enc10_cons_ne_nil g)
  | cons g gs ih =>
    intro v h
    cases v with
    | nil =>
        have h' : enc10 g ++ encList gs = [] := by simpa [encList] using h
        exact absurd (List.append_eq_nil_iff.mp h').1 (enc10_cons_ne_nil g)
    | cons g' gs' =>
        have hh : enc10 g ++ encList gs = enc10 g' ++ encList gs' := h
        have h1 : enc10 g = enc10 g' := by
          have htake := congrArg (List.take 4) hh
          rwa [enc10_take4, enc10_take4] at htake
        have h2 : encList gs = encList gs' := by
          have hdrop := congrArg (List.drop 4) hh
          rwa [enc10_drop4, enc10_drop4] at hdrop
        rw [enc10_injective h1, ih h2]

/-! ## 3. 单块读回机 `readBlk`（`mulVarBits` 的相位 0） -/

/-- 读回机的状态：`(相位, 累加值)`。
相位 `0..3` 依次读 4 格（同时右行 3 格），`3..5` 左行退回 3 格，`6` = 已回块首格。
`7` 是接受/拒绝的壳（`⟨7,0⟩` 接受、`⟨7,1⟩` 拒绝），只当 `TM` 的停机位。 -/
abbrev RbQ : Type := Fin 8 × Nat

/-- `Option Bool` 带上的配置：`cfB q L (a :: R)`（`R` 为空时补空白）。 -/
def cfB (q : RbQ) (L : List (Option Bool)) : List (Option Bool) → Cfg RbQ (Option Bool)
  | [] => ⟨q, L, none, []⟩
  | a :: R => ⟨q, L, a, R⟩

/-- 4→2 位读出的数值：`2 * (2 * (2a + b) + c) + d` 的写法（给中间态用）。 -/
def v2 (a b : Option Bool) : Nat := 2 * bit a + bit b
def v3 (a b c : Option Bool) : Nat := 2 * v2 a b + bit c

/-- **单块读回机**：块首格、相位 0 出发，**6 步**把 4 格二值读进状态（`2 * v3 a b c + bit d`），
读头退回块首格（相位 6）。带子一格不改（每步都写回原符号）。

算法：本轮只做「读」，不做「写」；相位表就是 4 次读 + 3 次左行。 -/
def readBlk : TM RbQ (Option Bool) where
  start := ⟨0, 0⟩
  accept := ⟨7, 0⟩
  reject := ⟨7, 1⟩
  blank := none
  inp := fun b => some b
  δ := fun q g =>
    match q.1.val with
    | 0 => (⟨1, bit g⟩, g, Dir.right)
    | 1 => (⟨2, 2 * q.2 + bit g⟩, g, Dir.right)
    | 2 => (⟨3, 2 * q.2 + bit g⟩, g, Dir.right)
    | 3 => (⟨4, 2 * q.2 + bit g⟩, g, Dir.left)
    | 4 => (⟨5, q.2⟩, g, Dir.left)
    | 5 => (⟨6, q.2⟩, g, Dir.left)
    | _ => (q, g, Dir.stay)

/-! ### 3.1 单步骨架 -/

theorem stepB {q : RbQ} (hq : q ≠ readBlk.accept) (hq' : q ≠ readBlk.reject)
    (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)) :
    readBlk.step (cfB q L (g :: R)) =
      (let r := readBlk.δ q g; readBlk.move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ readBlk.halted (cfB q L (g :: R)) := by
    simp only [TM.halted, cfB]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

theorem stepBR {q q' : RbQ} (hq : q ≠ readBlk.accept) (hq' : q ≠ readBlk.reject)
    (a : Option Bool) (hd : readBlk.δ q a = (q', a, Dir.right)) (b : Option Bool)
    (L R : List (Option Bool)) :
    readBlk.step (cfB q L (a :: b :: R)) = cfB q' (a :: L) (b :: R) := by
  rw [stepB hq hq' L a (b :: R), hd]
  rfl

theorem stepBL {q q' : RbQ} (hq : q ≠ readBlk.accept) (hq' : q ≠ readBlk.reject)
    (a : Option Bool) (hd : readBlk.δ q a = (q', a, Dir.left)) (b : Option Bool)
    (L R : List (Option Bool)) :
    readBlk.step (cfB q (b :: L) (a :: R)) = cfB q' L (b :: a :: R) := by
  rw [stepB hq hq' (b :: L) a R, hd]
  rfl

/-- 相位不是 `7` 的配置都没停机（`accept = ⟨7,0⟩`、`reject = ⟨7,1⟩`）。 -/
theorem neAcc_of {p : Fin 8} {n : Nat} (hp : p ≠ 7) : (⟨p, n⟩ : RbQ) ≠ readBlk.accept :=
  fun h => hp (congrArg Prod.fst h)

theorem neRej_of {p : Fin 8} {n : Nat} (hp : p ≠ 7) : (⟨p, n⟩ : RbQ) ≠ readBlk.reject :=
  fun h => hp (congrArg Prod.fst h)

/-! ### 3.2 六步读回 -/

/-- **主引理**：4 格 `a b c d`（块首格起）读成 `2 * v3 a b c + bit d`，读头回块首格。 -/
theorem readBlk_run (a b c d : Option Bool) (L R : List (Option Bool)) :
    readBlk.run 6 (cfB ⟨0, 0⟩ L (a :: b :: c :: d :: R))
      = cfB ⟨6, 2 * v3 a b c + bit d⟩ L (a :: b :: c :: d :: R) := by
  have e1 : readBlk.step (cfB ⟨0, 0⟩ L (a :: b :: c :: d :: R))
      = cfB ⟨1, bit a⟩ (a :: L) (b :: c :: d :: R) :=
    stepBR (neAcc_of (p := 0) (by decide)) (neRej_of (p := 0) (by decide)) a rfl b L (c :: d :: R)
  have e2 : readBlk.step (cfB ⟨1, bit a⟩ (a :: L) (b :: c :: d :: R))
      = cfB ⟨2, v2 a b⟩ (b :: a :: L) (c :: d :: R) :=
    stepBR (neAcc_of (p := 1) (by decide)) (neRej_of (p := 1) (by decide)) b rfl c (a :: L) (d :: R)
  have e3 : readBlk.step (cfB ⟨2, v2 a b⟩ (b :: a :: L) (c :: d :: R))
      = cfB ⟨3, v3 a b c⟩ (c :: b :: a :: L) (d :: R) :=
    stepBR (neAcc_of (p := 2) (by decide)) (neRej_of (p := 2) (by decide)) c rfl d (b :: a :: L) R
  have e4 : readBlk.step (cfB ⟨3, v3 a b c⟩ (c :: b :: a :: L) (d :: R))
      = cfB ⟨4, 2 * v3 a b c + bit d⟩ (b :: a :: L) (c :: d :: R) :=
    stepBL (neAcc_of (p := 3) (by decide)) (neRej_of (p := 3) (by decide)) d rfl c (b :: a :: L) R
  have e5 : readBlk.step (cfB ⟨4, 2 * v3 a b c + bit d⟩ (b :: a :: L) (c :: d :: R))
      = cfB ⟨5, 2 * v3 a b c + bit d⟩ (a :: L) (b :: c :: d :: R) :=
    stepBL (neAcc_of (p := 4) (by decide)) (neRej_of (p := 4) (by decide)) c rfl b (a :: L) (d :: R)
  have e6 : readBlk.step (cfB ⟨5, 2 * v3 a b c + bit d⟩ (a :: L) (b :: c :: d :: R))
      = cfB ⟨6, 2 * v3 a b c + bit d⟩ L (a :: b :: c :: d :: R) :=
    stepBL (neAcc_of (p := 5) (by decide)) (neRej_of (p := 5) (by decide)) b rfl a L (c :: d :: R)
  have hr : readBlk.run 6 (cfB ⟨0, 0⟩ L (a :: b :: c :: d :: R))
      = readBlk.step (readBlk.step (readBlk.step (readBlk.step (readBlk.step (readBlk.step
          (cfB ⟨0, 0⟩ L (a :: b :: c :: d :: R))))))) := rfl
  rw [hr, e1, e2, e3, e4, e5, e6]

/-! ### 3.3 接到编码上 -/

/-- `enc10 g` 恰好是 4 格（可拆成显式 4 元组）。 -/
theorem enc10_eq_four (g : ΓH) : ∃ a b c d, enc10 g = [a, b, c, d] := by
  revert g
  decide

/-- `val4` 就是符号的编号（编码的逆）。 -/
theorem val4_enc10 (g : ΓH) : val4 (enc10 g) = g.val := by
  revert g
  decide

/-- 4 格读出的数值 = `val4`。 -/
theorem val4_cons (a b c d : Option Bool) : val4 [a, b, c, d] = 2 * v3 a b c + bit d := by
  simp only [val4, v2, v3]
  ring

/-- **编码带上的读回**：读头在某符号块首格时，6 步把该符号读进状态，带子不动、读头回块首格。 -/
theorem readBlk_run_enc10 (g : ΓH) (L R : List (Option Bool)) :
    readBlk.run 6 (cfB ⟨0, 0⟩ L (enc10 g ++ R))
      = cfB ⟨6, g.val⟩ L (enc10 g ++ R) := by
  obtain ⟨a, b, c, d, hE⟩ := enc10_eq_four g
  rw [hE]
  simp only [List.cons_append, List.nil_append]
  rw [readBlk_run, ← val4_cons a b c d, ← hE, val4_enc10]

/-! ## 4. 单块写入机 `writeBlk`（读回的对偶：把状态里的符号摊回 4 格） -/

/-- `enc10 g` 的第 `j` 格（越界补空白，正规情形不触发）。 -/
def cellAt (g : ΓH) (j : Nat) : Option Bool := (enc10 g).getD j none

/-- 写入机的状态：`(相位, 要写的符号)`。相位 `0..3` 写 4 格并右行，`3..5` 左行退回。 -/
abbrev WbQ : Type := Fin 8 × ΓH

/-- `ΓH` 带上的配置构造器（与 `cfB` 同形，只是状态类型不同）。 -/
def cfBw (q : WbQ) (L : List (Option Bool)) : List (Option Bool) → Cfg WbQ (Option Bool)
  | [] => ⟨q, L, none, []⟩
  | a :: R => ⟨q, L, a, R⟩

/-- **单块写入机**：块首格、相位 0、状态里带符号 `g`，**6 步**把 `enc10 g` 的四格摊到带上，
读头退回块首格（相位 6）。带子上被覆盖的 4 格变成 `enc10 g`，右侧原样。 -/
def writeBlk : TM WbQ (Option Bool) where
  start := ⟨0, hz⟩
  accept := ⟨7, hz⟩
  reject := ⟨7, ho⟩
  blank := none
  inp := fun b => some b
  δ := fun q cell =>
    match q.1.val with
    | 0 => (⟨1, q.2⟩, cellAt q.2 0, Dir.right)
    | 1 => (⟨2, q.2⟩, cellAt q.2 1, Dir.right)
    | 2 => (⟨3, q.2⟩, cellAt q.2 2, Dir.right)
    | 3 => (⟨4, q.2⟩, cellAt q.2 3, Dir.left)
    | 4 => (⟨5, q.2⟩, cell, Dir.left)
    | 5 => (⟨6, q.2⟩, cell, Dir.left)
    | _ => (q, cell, Dir.stay)

theorem neAccW {p : Fin 8} {n : ΓH} (hp : p ≠ 7) : (⟨p, n⟩ : WbQ) ≠ writeBlk.accept :=
  fun h => hp (congrArg Prod.fst h)

theorem neRejW {p : Fin 8} {n : ΓH} (hp : p ≠ 7) : (⟨p, n⟩ : WbQ) ≠ writeBlk.reject :=
  fun h => hp (congrArg Prod.fst h)

theorem stepW {q : WbQ} (hq : q ≠ writeBlk.accept) (hq' : q ≠ writeBlk.reject)
    (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)) :
    writeBlk.step (cfBw q L (g :: R)) =
      (let r := writeBlk.δ q g; writeBlk.move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ writeBlk.halted (cfBw q L (g :: R)) := by
    simp only [TM.halted, cfBw]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

theorem stepWR {q q' : WbQ} (hq : q ≠ writeBlk.accept) (hq' : q ≠ writeBlk.reject)
    (a a' : Option Bool) (hd : writeBlk.δ q a = (q', a', Dir.right)) (b : Option Bool)
    (L R : List (Option Bool)) :
    writeBlk.step (cfBw q L (a :: b :: R)) = cfBw q' (a' :: L) (b :: R) := by
  rw [stepW hq hq' L a (b :: R), hd]
  rfl

theorem stepWL {q q' : WbQ} (hq : q ≠ writeBlk.accept) (hq' : q ≠ writeBlk.reject)
    (a a' : Option Bool) (hd : writeBlk.δ q a = (q', a', Dir.left)) (b : Option Bool)
    (L R : List (Option Bool)) :
    writeBlk.step (cfBw q (b :: L) (a :: R)) = cfBw q' L (b :: a' :: R) := by
  rw [stepW hq hq' (b :: L) a R, hd]
  rfl

/-- **主引理**：块首格、相位 0、状态带 `g`，6 步后 4 格变成 `enc10 g` 的四格、读头回块首格。 -/
theorem writeBlk_run (g : ΓH) (c0 c1 c2 c3 : Option Bool) (L R : List (Option Bool)) :
    writeBlk.run 6 (cfBw ⟨0, g⟩ L (c0 :: c1 :: c2 :: c3 :: R))
      = cfBw ⟨6, g⟩ L (cellAt g 0 :: cellAt g 1 :: cellAt g 2 :: cellAt g 3 :: R) := by
  have e1 : writeBlk.step (cfBw ⟨0, g⟩ L (c0 :: c1 :: c2 :: c3 :: R))
      = cfBw ⟨1, g⟩ (cellAt g 0 :: L) (c1 :: c2 :: c3 :: R) :=
    stepWR (neAccW (p := 0) (by decide)) (neRejW (p := 0) (by decide)) c0 (cellAt g 0) rfl
      c1 L (c2 :: c3 :: R)
  have e2 : writeBlk.step (cfBw ⟨1, g⟩ (cellAt g 0 :: L) (c1 :: c2 :: c3 :: R))
      = cfBw ⟨2, g⟩ (cellAt g 1 :: cellAt g 0 :: L) (c2 :: c3 :: R) :=
    stepWR (neAccW (p := 1) (by decide)) (neRejW (p := 1) (by decide)) c1 (cellAt g 1) rfl
      c2 (cellAt g 0 :: L) (c3 :: R)
  have e3 : writeBlk.step (cfBw ⟨2, g⟩ (cellAt g 1 :: cellAt g 0 :: L) (c2 :: c3 :: R))
      = cfBw ⟨3, g⟩ (cellAt g 2 :: cellAt g 1 :: cellAt g 0 :: L) (c3 :: R) :=
    stepWR (neAccW (p := 2) (by decide)) (neRejW (p := 2) (by decide)) c2 (cellAt g 2) rfl
      c3 (cellAt g 1 :: cellAt g 0 :: L) R
  have e4 : writeBlk.step (cfBw ⟨3, g⟩ (cellAt g 2 :: cellAt g 1 :: cellAt g 0 :: L) (c3 :: R))
      = cfBw ⟨4, g⟩ (cellAt g 1 :: cellAt g 0 :: L) (cellAt g 2 :: cellAt g 3 :: R) :=
    stepWL (neAccW (p := 3) (by decide)) (neRejW (p := 3) (by decide)) c3 (cellAt g 3) rfl
      (cellAt g 2) (cellAt g 1 :: cellAt g 0 :: L) R
  have e5 : writeBlk.step (cfBw ⟨4, g⟩ (cellAt g 1 :: cellAt g 0 :: L) (cellAt g 2 :: cellAt g 3 :: R))
      = cfBw ⟨5, g⟩ (cellAt g 0 :: L) (cellAt g 1 :: cellAt g 2 :: cellAt g 3 :: R) :=
    stepWL (neAccW (p := 4) (by decide)) (neRejW (p := 4) (by decide)) (cellAt g 2) (cellAt g 2)
      rfl (cellAt g 1) (cellAt g 0 :: L) (cellAt g 3 :: R)
  have e6 : writeBlk.step (cfBw ⟨5, g⟩ (cellAt g 0 :: L) (cellAt g 1 :: cellAt g 2 :: cellAt g 3 :: R))
      = cfBw ⟨6, g⟩ L (cellAt g 0 :: cellAt g 1 :: cellAt g 2 :: cellAt g 3 :: R) :=
    stepWL (neAccW (p := 5) (by decide)) (neRejW (p := 5) (by decide)) (cellAt g 1) (cellAt g 1)
      rfl (cellAt g 0) L (cellAt g 2 :: cellAt g 3 :: R)
  have hr : writeBlk.run 6 (cfBw ⟨0, g⟩ L (c0 :: c1 :: c2 :: c3 :: R))
      = writeBlk.step (writeBlk.step (writeBlk.step (writeBlk.step (writeBlk.step (writeBlk.step
          (cfBw ⟨0, g⟩ L (c0 :: c1 :: c2 :: c3 :: R))))))) := rfl
  rw [hr, e1, e2, e3, e4, e5, e6]

/-- `enc10 g` 就是四格 `cellAt`。 -/
theorem enc10_cells (g : ΓH) :
    enc10 g = [cellAt g 0, cellAt g 1, cellAt g 2, cellAt g 3] := by
  revert g
  decide

/-- **编码带上的写入**：把状态里的符号 `g` 摊回原位（4 格），带子其余不动。 -/
theorem writeBlk_run_enc10 (g : ΓH) (c0 c1 c2 c3 : Option Bool) (L R : List (Option Bool)) :
    writeBlk.run 6 (cfBw ⟨0, g⟩ L (c0 :: c1 :: c2 :: c3 :: R))
      = cfBw ⟨6, g⟩ L (enc10 g ++ R) := by
  rw [writeBlk_run, enc10_cells]
  simp only [List.cons_append, List.nil_append]

end MulVarBits
end PvsNP
