import PvsNP.EnumLoop

/-!
# T7 第三批 · 第 3 件：内层验证器 `Bpar` + 证出能证的接口（`CleanHaltsPT`）

`EnumLoop.CleanHaltsB B m b` 要的是**逐字回原位**：每个 `m` 位候选从「在家」出发，`b` 步内
停在 accept/reject，且终点格局**逐字**等于起点（连左文那格空白都一样）。

**先看结论（别被标题骗）**：字面 `CleanHaltsB` 对任何「需要知道候选到头了」的验证器都是
**假**的，`Bpar` 不例外 —— 这不是没证出来，是有反例定理 `Bpar_not_cleanHaltsB`。
本文件证的是修正接口 `CleanHaltsPT`（允许 `k` 格尾随空白）。**而这个修正接口不能直接喂
`loop_decides`**（`InnerOK` 与 `loop_decides` 都长在逐字 `homeAt` 上），账在 §7。

## 为什么不是 T3 那台

T3 的链（`LookupTM` 的 `pos`/`goSep` 扫表、`Link7`、`bridge3`、`stepB`）**会写格子**：
扫过的 `o` 被涂成 `x`/`w`，整条链没有「擦标记 + 把头送回第 0 格」的复位相位；`Link7`
本身还写着 `bridge3` 出口 → `stepB` 接不上（`NOTES_T3_link_plan.md` §4/§6）。所以
「T3 整机今晚当 `B` 并证出 `CleanHaltsB`」做不到，硬写只能 `admit`。账写在 §5。

## 这台 `Bpar` 干什么

真验证器（Fin 7 状态），算「候选里 `1` 的个数是奇还是偶」这个**真函数**：

```
0 偶 / 1 奇      ：右扫，读到 bit 就翻奇偶、右移
（撞到右端空白）  → 转回程态 2 偶 / 3 奇，左移
2 / 3            ：一路左扫（不写格子），撞到左边那格空白
（撞左边空白）    → 右移一格，停 accept（偶，5）/ reject（奇，6）
```

分段证明：`par_scan`（右扫 `m` 步到右端空白）、`par_prehalt`（转 + 左扫 `m+1` 步，
右文逐字拼回 `pack bs`）、`par_halt_step`（一步停机 = `homeAt`），合起来
`Bpar_cleanHaltsPT : CleanHaltsPT Bpar m`（走 `2*m+2` 步）。安全半句靠 `TM.not_halted_run_le`
从「每段终点状态 ∈ {0,1,2,3}」倒推，不逐格核对。

**这台机一次都没写过格子**（δ 里写回的符号恒是读到的 `g`），所以「回原位」是结构性的。
-/

namespace PvsNP
namespace EnumLoop

open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. 状态与奇偶 -/

/-- 扫描态：`false` 偶 / 真 奇 → 状态 `0` / `1`。 -/
def sc (p : Bool) : Fin 7 := if p then 1 else 0

/-- 回程态：`false` 偶 / 真 奇 → 状态 `2` / `3`。 -/
def rw (p : Bool) : Fin 7 := if p then 3 else 2

/-- 停机态：偶数 → accept（`5`）、奇数 → reject（`6`）。 -/
def haltOf (p : Bool) : Fin 7 := if p then 6 else 5

@[simp] theorem sc_false : sc false = 0 := rfl
@[simp] theorem sc_true : sc true = 1 := rfl
@[simp] theorem rw_false : rw false = 2 := rfl
@[simp] theorem rw_true : rw true = 3 := rfl
@[simp] theorem haltOf_false : haltOf false = 5 := rfl
@[simp] theorem haltOf_true : haltOf true = 6 := rfl

/-- 从奇偶 `p` 起读 `bs` 之后的奇偶。 -/
def parFrom (p : Bool) : List Bool → Bool
  | [] => p
  | b :: rest => parFrom (xor p b) rest

@[simp] theorem parFrom_nil (p : Bool) : parFrom p [] = p := rfl

theorem parFrom_cons (p b : Bool) (rest : List Bool) :
    parFrom p (b :: rest) = parFrom (xor p b) rest := rfl

theorem xor_false_left (b : Bool) : xor false b = b := by cases b <;> rfl

/-! ## 2. 机器 -/

/-- 内层验证器：右扫带奇偶 → 回程左扫 → 停在 accept（偶）/ reject（奇）。
**从不写格子**（写回的符号恒是读到的 `g`）。 -/
def Bpar : TM (Fin 7) (Option Bool) where
  start := 0
  accept := 5
  reject := 6
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then
      (match g with
       | some true => (1, some true, Dir.right)
       | some false => (0, some false, Dir.right)
       | none => (2, none, Dir.left))
    else if q = 1 then
      (match g with
       | some true => (0, some true, Dir.right)
       | some false => (1, some false, Dir.right)
       | none => (3, none, Dir.left))
    else if q = 2 then
      (match g with
       | some _ => (2, g, Dir.left)
       | none => (5, none, Dir.right))
    else if q = 3 then
      (match g with
       | some _ => (3, g, Dir.left)
       | none => (6, none, Dir.right))
    else (q, g, Dir.stay)

theorem Bpar_start : Bpar.start = 0 := rfl
theorem Bpar_accept : Bpar.accept = 5 := rfl
theorem Bpar_reject : Bpar.reject = 6 := rfl
theorem Bpar_blank : Bpar.blank = none := rfl

/-- 扫描态不停机（`0`/`1` 都不是 `5`/`6`）。 -/
theorem Bpar_nonhalt_sc (p : Bool) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) : ¬Bpar.halted ⟨sc p, l, a, r⟩ := by
  rintro (h | h) <;> cases p <;> simp [sc, Bpar] at h

/-- 回程态不停机（`2`/`3` 都不是 `5`/`6`）。 -/
theorem Bpar_nonhalt_rw (p : Bool) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) : ¬Bpar.halted ⟨rw p, l, a, r⟩ := by
  rintro (h | h) <;> cases p <;> simp [rw, Bpar] at h

/-! ## 3. 八条单步（每种状态 × 左文空/非空） -/

theorem par_step_scan_nil (p b : Bool) (l : List (Option Bool)) :
    Bpar.run 1 ⟨sc p, l, some b, []⟩ = ⟨sc (xor p b), some b :: l, none, []⟩ := by
  cases p <;> cases b <;> simp [sc, Bpar, TM.run, TM.step, TM.halted, TM.move]

theorem par_step_scan_cons (p b : Bool) (l : List (Option Bool))
    (c : Option Bool) (r : List (Option Bool)) :
    Bpar.run 1 ⟨sc p, l, some b, c :: r⟩ = ⟨sc (xor p b), some b :: l, c, r⟩ := by
  cases p <;> cases b <;> simp [sc, Bpar, TM.run, TM.step, TM.halted, TM.move]

theorem par_step_turn_nil (p : Bool) (r : List (Option Bool)) :
    Bpar.run 1 ⟨sc p, [], none, r⟩ = ⟨rw p, [], none, none :: r⟩ := by
  cases p <;> simp [sc, rw, Bpar, TM.run, TM.step, TM.halted, TM.move]

theorem par_step_turn_cons (p : Bool) (c : Option Bool) (l : List (Option Bool))
    (r : List (Option Bool)) :
    Bpar.run 1 ⟨sc p, c :: l, none, r⟩ = ⟨rw p, l, c, none :: r⟩ := by
  cases p <;> simp [sc, rw, Bpar, TM.run, TM.step, TM.halted, TM.move]

theorem par_step_rewind_nil (p b : Bool) (r : List (Option Bool)) :
    Bpar.run 1 ⟨rw p, [], some b, r⟩ = ⟨rw p, [], none, some b :: r⟩ := by
  cases p <;> cases b <;> simp [rw, Bpar, TM.run, TM.step, TM.halted, TM.move]

theorem par_step_rewind_cons (p b : Bool) (c : Option Bool) (l : List (Option Bool))
    (r : List (Option Bool)) :
    Bpar.run 1 ⟨rw p, c :: l, some b, r⟩ = ⟨rw p, l, c, some b :: r⟩ := by
  cases p <;> cases b <;> simp [rw, Bpar, TM.run, TM.step, TM.halted, TM.move]

/-- 停机步（左文空、右文空）：右移会「新建」一格左文。 -/
theorem par_step_halt_nil (p : Bool) :
    Bpar.run 1 (⟨rw p, [], none, []⟩ : Cfg (Fin 7) (Option Bool)) =
      ⟨haltOf p, [none], none, []⟩ := by
  cases p <;> simp [rw, haltOf, Bpar, TM.run, TM.step, TM.halted, TM.move]

theorem par_step_halt_cons (p : Bool) (c : Option Bool) (r : List (Option Bool)) :
    Bpar.run 1 (⟨rw p, [], none, c :: r⟩ : Cfg (Fin 7) (Option Bool)) =
      ⟨haltOf p, [none], c, r⟩ := by
  cases p <;> simp [rw, haltOf, Bpar, TM.run, TM.step, TM.halted, TM.move]

/-! ## 4. 三段：扫描 / 回程 / 停机 -/

theorem pack_reverse (bs : List Bool) : (pack bs).reverse = pack bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [pack_cons, List.reverse_cons, ih, pack_append]

/-- **扫描段（一般左文）**：右扫 `m` 位 + 一步走进右端空白；
左文 = `(pack bs).reverse ++ L`，状态 = 累积奇偶。 -/
theorem par_scan_gen (p : Bool) :
    ∀ (bs : List Bool) (L : List (Option Bool)) (b : Bool),
      Bpar.run (bs.length + 1) ⟨sc p, L, some b, pack bs⟩ =
        ⟨sc (parFrom p (b :: bs)), (pack (b :: bs)).reverse ++ L, none, []⟩
  | [], L, b => by
    rw [parFrom_cons, parFrom_nil]
    simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append,
      List.reverse_cons, List.cons_append, List.length_cons]
    exact par_step_scan_nil p b L
  | c :: cs, L, b => by
    rw [parFrom_cons]
    have hstep : Bpar.run 1 (⟨sc p, L, some b, pack (c :: cs)⟩ : Cfg (Fin 7) (Option Bool)) =
        ⟨sc (xor p b), some b :: L, some c, pack cs⟩ :=
      par_step_scan_cons p b L (some c) (pack cs)
    have hlen : (c :: cs).length + 1 = 1 + (cs.length + 1) := by
      simp only [List.length_cons]; omega
    rw [hlen, TM.run_add, hstep, par_scan_gen (xor p b) cs (some b :: L) c]
    simp [pack_cons, List.reverse_cons, List.append_assoc]

/-- **扫描段（「在家」起点版）**：`m` 步扫完，头落在右端空白。 -/
theorem par_scan (p : Bool) (bs : List Bool) :
    Bpar.run bs.length (homeAt (sc p) bs) =
      ⟨sc (parFrom p bs), (pack bs).reverse ++ [none], none, []⟩ := by
  cases bs with
  | nil => rfl
  | cons b rest => exact par_scan_gen p rest [none] b

/-- **回程段（左扫）**：头在某个 bit 上、左边是 `pack W ++ [none]` 出发，
`|W|+1` 步之后头落在左边那格空白；右文 = `pack W.reverse` 接上「已经走过的格子」
（最右边那一格是转的时候带过来的空白，`R` 原样接在后面）。 -/
theorem par_rewind (p : Bool) :
    ∀ (W : List Bool) (z : Bool) (R : List (Option Bool)),
      Bpar.run (W.length + 1) ⟨rw p, pack W ++ [none], some z, R⟩ =
        ⟨rw p, [], none, pack W.reverse ++ (some z :: R)⟩
  | [], z, R => by
    simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append,
      List.length_cons]
    exact par_step_rewind_cons p z none [] R
  | c :: cs, z, R => by
    have hstep : Bpar.run 1 (⟨rw p, pack (c :: cs) ++ [none], some z, R⟩ :
        Cfg (Fin 7) (Option Bool)) = ⟨rw p, pack cs ++ [none], some c, some z :: R⟩ := by
      simpa [pack_cons] using par_step_rewind_cons p z (some c) (pack cs ++ [none]) R
    have hlen : (c :: cs).length + 1 = 1 + (cs.length + 1) := by
      simp only [List.length_cons]; omega
    rw [hlen, TM.run_add, hstep, par_rewind p cs c (some z :: R)]
    simp [List.reverse_cons, List.append_assoc, pack_append]

/-- **回程段（转 + 左扫）**：从扫描终点（头在右端空白）起，`|W|+2` 步之后头落在
左边那格空白。终点右文 = `pack (W ++ [z]) ++ [none]` —— 比「在家」**多一格尾随空白**，
就是扫到右端那一格时带上来的（见文末 §5 的修正性事实）。 -/
theorem par_prehalt (p : Bool) (W : List Bool) (z : Bool) :
    Bpar.run (W.length + 2) ⟨sc p, (pack (W ++ [z])).reverse ++ [none], none, []⟩ =
      ⟨rw p, [], none, pack (W ++ [z]) ++ [none]⟩ := by
  have hleft : (pack (W ++ [z])).reverse ++ [none] =
      some z :: (pack W.reverse ++ [none]) := by
    simp [pack_append, List.reverse_append, List.singleton_append, pack_reverse]
  have hlen : W.length + 2 = 1 + (W.reverse.length + 1) := by
    rw [List.length_reverse]; omega
  have hstep : Bpar.run 1 (⟨sc p, some z :: (pack W.reverse ++ [none]), none, []⟩ :
      Cfg (Fin 7) (Option Bool)) = ⟨rw p, pack W.reverse ++ [none], some z, [none]⟩ :=
    par_step_turn_cons p z (pack W.reverse ++ [none]) []
  rw [hleft, hlen, TM.run_add, hstep, par_rewind p W.reverse z [none]]
  simp [List.reverse_reverse, pack_append]

/-- **回程段（非空候选版）**：`m+1` 步之后头落在左边那格空白，
右文 = `pack bs ++ [none]`（多一格尾随空白）。 -/
theorem par_prehalt' (p : Bool) (bs : List Bool) (h : bs ≠ []) :
    Bpar.run (bs.length + 1) ⟨sc p, (pack bs).reverse ++ [none], none, []⟩ =
      ⟨rw p, [], none, pack bs ++ [none]⟩ := by
  have hsplit : bs.dropLast ++ [bs.getLast h] = bs := List.dropLast_append_getLast h
  conv_lhs => rw [← hsplit]
  conv_rhs => rw [← hsplit]
  rw [show (bs.dropLast ++ [bs.getLast h]).length + 1 = bs.dropLast.length + 2 by simp]
  exact par_prehalt p bs.dropLast (bs.getLast h)

/-- 「在家」形状 + 右边多 `k` 格空白（逐字把多出来的空白记下来）。 -/
def homeBlanks {Q : Type} (q : Q) (bs : List Bool) (k : ℕ) : Cfg Q (Option Bool) :=
  ⟨q, (homeAt q bs).left, (homeAt q bs).head, (homeAt q bs).right ++ List.replicate k none⟩

@[simp] theorem homeBlanks_zero {Q : Type} (q : Q) (bs : List Bool) :
    homeBlanks q bs 0 = homeAt q bs := by
  cases bs <;> simp [homeBlanks]

/-- 「在家里 + 一格尾随空白」与「在家」逐字不等（`bs` 非空时；状态随便换）。 -/
theorem homeAt_ne_homeBlanks_one {Q : Type} (q q' : Q) (bs : List Bool) (h : bs ≠ []) :
    homeAt q bs ≠ homeBlanks q' bs 1 := by
  intro he
  have hr := congrArg (fun c : Cfg Q (Option Bool) => c.right) he
  cases bs with
  | nil => exact absurd rfl h
  | cons v vs => simp [homeBlanks] at hr

/-- 停机态只会是 accept 或 reject。 -/
theorem haltOf_parFrom (bs : List Bool) :
    haltOf (parFrom false bs) = Bpar.accept ∨ haltOf (parFrom false bs) = Bpar.reject := by
  cases h : parFrom false bs <;> simp [haltOf, Bpar]

/-- 「在家 + 一格空白」这一对里，停机态只会落到 accept 或 reject 那一支。 -/
theorem homeBlanks_haltOf (bs : List Bool) :
    homeBlanks (haltOf (parFrom false bs)) bs 1 = homeBlanks Bpar.accept bs 1 ∨
      homeBlanks (haltOf (parFrom false bs)) bs 1 = homeBlanks Bpar.reject bs 1 := by
  rcases haltOf_parFrom bs with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

/-- 多一格空白就**不是**「在家」形状（同状态形，取 `q = q'`）。 -/
theorem homeBlanks_one_ne_homeAt {Q : Type} (q : Q) (bs : List Bool) (h : bs ≠ []) :
    homeBlanks q bs 1 ≠ homeAt q bs :=
  fun he => homeAt_ne_homeBlanks_one q q bs h he.symm

/-- 停机步：从「左边空白、右文 = `pack bs ++ [none]`」走一步，落在「在家伙 + 一格空白」。 -/
theorem par_halt_step (p : Bool) (bs : List Bool) (h : bs ≠ []) :
    Bpar.run 1 ⟨rw p, [], none, pack bs ++ [none]⟩ = homeBlanks (haltOf p) bs 1 := by
  cases bs with
  | nil => exact absurd rfl h
  | cons v vs =>
    show Bpar.run 1 ⟨rw p, [], none, pack (v :: vs) ++ [none]⟩ =
      (⟨haltOf p, [none], some v, pack vs ++ [none]⟩ : Cfg (Fin 7) (Option Bool))
    exact par_step_halt_cons p (some v) (pack vs ++ [none])

/-- **整段回程**：转 + 左扫 + 停，`m+2` 步，落在「在家伙 + 一格空白」（`bs` 非空）。 -/
theorem par_return (p : Bool) (bs : List Bool) (h : bs ≠ []) :
    Bpar.run (bs.length + 2) ⟨sc p, (pack bs).reverse ++ [none], none, []⟩
      = homeBlanks (haltOf p) bs 1 := by
  have hsplit : bs.dropLast ++ [bs.getLast h] = bs := List.dropLast_append_getLast h
  conv_lhs => rw [← hsplit]
  conv_rhs => rw [← hsplit]
  have hlen : (bs.dropLast ++ [bs.getLast h]).length + 2 = (bs.dropLast.length + 2) + 1 := by
    simp
  rw [hlen, TM.run_add, par_prehalt p bs.dropLast (bs.getLast h)]
  exact par_halt_step p (bs.dropLast ++ [bs.getLast h]) (by simp)

/-! ## 5. 「尾随空白」接口：`CleanHaltsPT`（对 `CleanHaltsB` 的修正）

**修正性事实**：`CleanHaltsB`（第二批定的接口）要求终点格局**逐字**等于 `homeAt q bs`。
但任何「读到候选末尾」的验证器都必然踩上候选右边那一格空白 —— 那格一旦被踩，
就永久留在 `right` 列表里（`Cfg.right` 就是「右边的格子」，踩过就记着）。
本文件的 `Bpar` 实际终点是 `homeBlanks (haltOf p) bs 1`（`bs` 非空时），比 `homeAt`
**多一格尾随空白**；`homeAt_ne_homeBlanks_one` 证死两者不等，所以 `Bpar_not_cleanHaltsB`
给出反例：`Bpar` 过不了字面接口。

于是：字面 `CleanHaltsB` 只容得下**只读有界前缀**的验证器（§6 的 `B1` 是真实例）；
读满 `m` 位的验证器一律过不了。正确的接口得允许**尾随空白**：`CleanHaltsPT`。

对 T9 的含义：内层机接口必须按「在家伙 + 若干格尾随空白」写，或者把 `homeAt` 改成
「右边永远留一格空白」。**不许默认 `homeBlanks q bs 1 = homeAt q bs`。**
-/

/-- 内层机接口（修正版）：`CleanHaltsB` + 允许 `k` 格尾随空白，步数不管。 -/
def CleanHaltsPT (B : TM Qb (Option Bool)) (m : ℕ) : Prop :=
  ∀ bs, bs.length = m →
    ∃ (t k : ℕ), (B.run t (homeAt B.start bs) = homeBlanks B.accept bs k ∨
        B.run t (homeAt B.start bs) = homeBlanks B.reject bs k) ∧
      ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
        (B.run i (homeAt B.start bs)).state ≠ B.reject

/-- 字面接口 ⇒ 修正接口（`k = 0`）。 -/
theorem CleanHaltsPT_of_CleanHaltsB {B : TM Qb (Option Bool)} {m b : ℕ}
    (h : CleanHaltsB B m b) : CleanHaltsPT B m := by
  intro bs hlen
  obtain ⟨t, _, hend, hsafe⟩ := h bs hlen
  refine ⟨t, 0, ?_, hsafe⟩
  rcases hend with h' | h'
  · exact Or.inl (by rw [h', homeBlanks_zero])
  · exact Or.inr (by rw [h', homeBlanks_zero])

/-- `Bpar` 的安全半句：`2·|bs|+2` 步之前从不停机（用 `bs.length` 记账，省掉 `m` 的换名）。 -/
theorem Bpar_safe : ∀ (bs : List Bool), ∀ i < 2 * bs.length + 2,
    (Bpar.run i (homeAt Bpar.start bs)).state ≠ Bpar.accept ∧
      (Bpar.run i (homeAt Bpar.start bs)).state ≠ Bpar.reject := by
  intro bs
  cases bs with
  | nil =>
    intro i hi
    have hi2 : i < 2 := by simpa using hi
    interval_cases i
    · have hh : ¬Bpar.halted (Bpar.run 0 (homeAt Bpar.start ([] : List Bool))) := by
        rw [show Bpar.run 0 (homeAt Bpar.start ([] : List Bool)) = homeAt Bpar.start [] from rfl]
        simpa [homeAt_nil, Bpar_start, sc_false] using Bpar_nonhalt_sc false [none] none []
      exact ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
    · have hh : ¬Bpar.halted (Bpar.run 1 (homeAt Bpar.start ([] : List Bool))) := by
        rw [show 1 = 0 + 1 by omega, TM.run_add]
        exact Bpar_nonhalt_rw false [] none [none]
      exact ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
  | cons c cs =>
    have hsc : Bpar.run (c :: cs).length (homeAt Bpar.start (c :: cs)) =
        ⟨sc (parFrom false (c :: cs)), (pack (c :: cs)).reverse ++ [none], none, []⟩ :=
      par_scan false (c :: cs)
    have hsc_nh : ¬Bpar.halted (Bpar.run (c :: cs).length
        (homeAt Bpar.start (c :: cs))) := by
      rw [hsc]; exact Bpar_nonhalt_sc _ _ _ _
    have hpre := par_prehalt' (parFrom false (c :: cs)) (c :: cs) (by simp)
    have hpre_nh : ¬Bpar.halted (Bpar.run ((c :: cs).length + 1)
        ⟨sc (parFrom false (c :: cs)), (pack (c :: cs)).reverse ++ [none], none, []⟩) := by
      rw [hpre]; exact Bpar_nonhalt_rw _ _ _ _
    have hA : ∀ j < (c :: cs).length,
        ¬Bpar.halted (Bpar.run j (homeAt Bpar.start (c :: cs))) :=
      fun j hj => TM.not_halted_run_le Bpar (by omega) hsc_nh
    have hB : ∀ j < (c :: cs).length + 1, ¬Bpar.halted (Bpar.run j
        (Bpar.run (c :: cs).length (homeAt Bpar.start (c :: cs)))) := by
      intro j hj
      rw [hsc]
      exact TM.not_halted_run_le Bpar (by omega) hpre_nh
    have hjoin := not_halted_run_add Bpar hA hB
    intro i hi
    by_cases hlt : i < (c :: cs).length + ((c :: cs).length + 1)
    · have hh := hjoin i hlt
      exact ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
    · -- 只剩 `i = 2L+1`：那一步正好停在回程态（不停机）
      have hi' : i = 2 * (c :: cs).length + 1 := by omega
      subst hi'
      have hL2 : 2 * (c :: cs).length + 1 = (c :: cs).length + ((c :: cs).length + 1) := by
        omega
      rw [hL2, TM.run_add, hsc]
      exact ⟨fun h => hpre_nh (Or.inl h), fun h => hpre_nh (Or.inr h)⟩

/-- **`Bpar` 满足修正接口**：读满 `m` 位、按奇偶停在 accept / reject，
带子逐字回到「在家伙 + 一格尾随空白」（空候选时 `k = 0`，严格回原位）。 -/
theorem Bpar_cleanHaltsPT (m : ℕ) : CleanHaltsPT Bpar m := by
  intro bs hlen
  have hsafe := Bpar_safe bs
  cases bs with
  | nil =>
    refine ⟨2, 0, Or.inl ?_, hsafe⟩
    have hturn : Bpar.run 1 (homeAt Bpar.start ([] : List Bool)) =
        (⟨rw false, [], none, [none]⟩ : Cfg (Fin 7) (Option Bool)) :=
      par_step_turn_cons false none [] []
    have hhalt : Bpar.run 1 (⟨rw false, [], none, [none]⟩ : Cfg (Fin 7) (Option Bool)) =
        (⟨haltOf false, [none], none, []⟩ : Cfg (Fin 7) (Option Bool)) :=
      par_step_halt_cons false none []
    rw [show 2 = 1 + 1 by omega, TM.run_add, hturn, hhalt]
    rfl
  | cons c cs =>
    refine ⟨2 * (c :: cs).length + 2, 1, ?_, hsafe⟩
    have hne : (c :: cs) ≠ [] := by simp
    have hlen2 : 2 * (c :: cs).length + 2 = (c :: cs).length + ((c :: cs).length + 2) := by
      omega
    have hscan' : Bpar.run (c :: cs).length (homeAt Bpar.start (c :: cs)) =
        ⟨sc (parFrom false (c :: cs)), (pack (c :: cs)).reverse ++ [none], none, []⟩ :=
      par_scan false (c :: cs)
    have hret' : Bpar.run ((c :: cs).length + 2)
        ⟨sc (parFrom false (c :: cs)), (pack (c :: cs)).reverse ++ [none], none, []⟩
        = homeBlanks (haltOf (parFrom false (c :: cs))) (c :: cs) 1 :=
      par_return (parFrom false (c :: cs)) (c :: cs) hne
    rw [hlen2, TM.run_add, hscan', hret']
    exact homeBlanks_haltOf (c :: cs)

/-- **`Bpar` 不满足字面接口**（`m ≥ 1`）：第一次停机（`2m+2` 步）的终点比 `homeAt`
多一格尾随空白，逐字不等。这就是「读满 `m` 位的验证器过不了字面接口」的实例。 -/
theorem Bpar_not_cleanHaltsB (m : ℕ) (hm : 1 ≤ m) : ¬CleanHaltsB Bpar m (2 * m + 2) := by
  intro hcl
  obtain ⟨bs, hlen⟩ : ∃ bs, bs.length = m := ⟨List.replicate m false, by simp⟩
  have hne : bs ≠ [] := by
    intro hnil; subst hnil; simp at hlen; omega
  obtain ⟨t, ht, hend, _⟩ := hcl bs hlen
  -- `Bpar` 在 `2m+2` 步的真跑
  have htarget : Bpar.run (2 * m + 2) (homeAt Bpar.start bs)
      = homeBlanks (haltOf (parFrom false bs)) bs 1 := by
    have h2 : 2 * m + 2 = 2 * bs.length + 2 := by rw [hlen]
    rw [h2]
    cases bs with
    | nil => exact absurd rfl hne
    | cons c cs =>
      have hlen2 : 2 * (c :: cs).length + 2 = (c :: cs).length + ((c :: cs).length + 2) := by
        omega
      have hscan' : Bpar.run (c :: cs).length (homeAt Bpar.start (c :: cs)) =
          ⟨sc (parFrom false (c :: cs)), (pack (c :: cs)).reverse ++ [none], none, []⟩ :=
        par_scan false (c :: cs)
      have hret' : Bpar.run ((c :: cs).length + 2)
          ⟨sc (parFrom false (c :: cs)), (pack (c :: cs)).reverse ++ [none], none, []⟩
          = homeBlanks (haltOf (parFrom false (c :: cs))) (c :: cs) 1 :=
        par_return (parFrom false (c :: cs)) (c :: cs) hne
      rw [hlen2, TM.run_add, hscan', hret']
  -- 停机是永驻点：`t ≤ 2m+2` 的那一步一直保持到 `2m+2`
  have hhalt : Bpar.halted (Bpar.run t (homeAt Bpar.start bs)) := by
    rcases hend with h' | h'
    · rw [h']; exact Or.inl (homeAt_state_self _ _)
    · rw [h']; exact Or.inr (homeAt_state_self _ _)
  have hstab : Bpar.run t (homeAt Bpar.start bs) = Bpar.run (2 * m + 2) (homeAt Bpar.start bs) := by
    obtain ⟨k, hk⟩ : ∃ k, 2 * m + 2 = t + k := ⟨2 * m + 2 - t, by omega⟩
    rw [hk, TM.run_add, TM.run_of_halted Bpar hhalt]
  rw [htarget] at hstab
  rcases hend with h' | h'
  · rw [h'] at hstab
    exact homeAt_ne_homeBlanks_one Bpar.accept (haltOf (parFrom false bs)) bs hne hstab
  · rw [h'] at hstab
    exact homeAt_ne_homeBlanks_one Bpar.reject (haltOf (parFrom false bs)) bs hne hstab

/-! ## 6. 字面接口的真实例：只读有界前缀的验证器 `B1`

字面 `CleanHaltsB` 只容得下「不踩候选右边空白」的机器，也就是只读**有界前缀**的机器。
`B1` 只看第一个 bit（`1` 开头 → 拒绝；`0` 开头或空 → 接受），一次也不动头，
于是逐字回原位。
-/

/-- 只看第一个 bit 的验证器：`1` 开头 → 拒绝；`0` 开头或空候选 → 接受。全部 `stay`。 -/
def B1 : TM (Fin 4) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then
      (match g with
       | some true => (2, g, Dir.stay)
       | _ => (1, g, Dir.stay))
    else (q, g, Dir.stay)

theorem B1_start : B1.start = 0 := rfl
theorem B1_accept : B1.accept = 1 := rfl
theorem B1_reject : B1.reject = 2 := rfl

/-- `B1` 一步：空候选 → 接受。 -/
theorem B1_step_nil : B1.run 1 (homeAt B1.start ([] : List Bool)) = homeAt B1.accept [] := by
  simp [B1, homeAt, homeT, TM.run, TM.step, TM.halted, TM.move]

/-- `B1` 一步：`0` 开头 → 接受。 -/
theorem B1_step_cons_false (rest : List Bool) :
    B1.run 1 (homeAt B1.start (false :: rest)) = homeAt B1.accept (false :: rest) := by
  simp [B1, homeAt, homeT, TM.run, TM.step, TM.halted, TM.move]

/-- `B1` 一步：`1` 开头 → 拒绝。 -/
theorem B1_step_cons_true (rest : List Bool) :
    B1.run 1 (homeAt B1.start (true :: rest)) = homeAt B1.reject (true :: rest) := by
  simp [B1, homeAt, homeT, TM.run, TM.step, TM.halted, TM.move]

/-- **字面 `CleanHaltsB` 的真实例**：`B1` 一步停机、逐字回原位（一步都不动头）。 -/
theorem B1_cleanHaltsB (m : ℕ) : CleanHaltsB B1 m 1 := by
  intro bs hlen
  refine ⟨1, by omega, ?_, ?_⟩
  · cases bs with
    | nil => exact Or.inl (by simpa [B1_start] using B1_step_nil)
    | cons b rest =>
      cases b
      · exact Or.inl (by simpa [B1_start] using B1_step_cons_false rest)
      · exact Or.inr (by simpa [B1_start] using B1_step_cons_true rest)
  · intro i hi
    interval_cases i
    have hst : (B1.run 0 (homeAt B1.start bs)).state = (0 : Fin 4) := by
      rw [show B1.run 0 (homeAt B1.start bs) = homeAt B1.start bs from rfl]
      exact homeAt_state_self _ _
    exact ⟨by rw [hst]; decide, by rw [hst]; decide⟩

/-! ## 7. 这个修正接口对 `loop_decides` 够不够（诚实账：**不够**）

结论一句话：`CleanHaltsPT` 是真的、`Bpar` 真满足它，但**它套不进 `loop_decides`**，
而且不是「多写几条引理」那种差距。三条硬理由：

1. **陈述层就错位**。`InnerOK.clean : CleanHaltsB B m b`，而 `loop_decides` 的两边都是逐字
   `homeAt`：右边 `B.run t (homeAt B.start s) = homeAt B.reject s`，左边
   `(loopTM B).run K (...) = homeAt (Sum.inr 4) s`。手里只有 `homeBlanks ... 1` 的等式，合不上。
2. **一格空白就足以证伪**。`homeAt_ne_homeBlanks_one` 证死 `homeAt q bs ≠ homeBlanks q' bs 1`
   （`bs` 非空）。于是 `loop_handoff`、`loop_round_full`、`loop_walk` 这一串的假设
   （`hbody : B.run t (homeAt B.start bs) = homeAt B.accept bs`）**一条都满足不了**，
   整条归纳起不来。
3. **这不是设计偷懒，是原理性的**。验证器要判断「候选到头了」，就只能把头踩到候选右边那格
   空白上；而 `Cfg.right` 记得每一次踩过的格子，回程左移时那格就永久留在 `right` 的**最远端**，
   只有再往右踩上去才能消掉它 —— 那又回不了家。所以「逐字回原位」与「能判断候选结束」
   不可兼得。`B1`（§6）能过字面接口，代价是它只读**第一个 bit**、永远不知道候选在哪结束：
   字面 `CleanHaltsB` 只容得下有界前缀判定器，装不下 NP 验证器。

### 要接上，三条路（按代价排）

- **(甲) 把 loop 那半边改写成 `homeBlanks · 1`**：§4 起约 1000 行的 `homeAt` 等式全部换成
  「在家伙 + 一格尾随空白」。语义上看是通的（多出的那格在 `right` 最远端，计数器只在
  「全 1 溢出」那一步会读到它，读到的仍是 `none`，行为不变），但定理陈述要机械重述一遍。
- **(乙) 引入「尾随空白等价」再改陈述**：先证一条通用引理 —— `TM` 的单步保持「`right` 尾部
  多补若干格 `none`」这个等价 —— 然后 `loop_decides` 的结论改成模掉该等价。骨架不用动，
  但要改全部陈述的**形状**，量级与（甲）相当；好处是以后任何内层机都不必被这一格空白卡住。
- **(丙) 坚持字面 `CleanHaltsB`**：那内层机只能是有界前缀判定器（`B1` 这类），
  枚举循环拿它就只是在枚举一个不读输入的谓词 —— 对 NP 这条路是死的。

**这件没做（甲）（乙）**：本文件只把「真内层机 + 它能满足的真接口」这一段钉死，
并把「字面接口对它是假的」也钉死（`Bpar_not_cleanHaltsB`）。`loop_decides` 的接口改造
留给下一件，决策点就是上面三条。

### 附：这一版修掉的一处假证明

`Bpar_cleanHaltsPT` 的 cons 分支原来硬写 `Or.inl`（预选「落 accept」），而奇偶决定落
accept 还是 reject，于是那一步类型不对、Lean 静默塞进 `sorryAx`。现在不预选，析取交给
`homeBlanks_haltOf` 自己分：`#print axioms Bpar_cleanHaltsPT` 只剩
`propext / Classical.choice / Quot.sound`。
-/

/-! ## 8. 修正接口也接得上字面实例 + 公理审计 -/

theorem B1_cleanHaltsPT (m : ℕ) : CleanHaltsPT B1 m :=
  CleanHaltsPT_of_CleanHaltsB (B1_cleanHaltsB m)

#print axioms par_scan
#print axioms par_rewind
#print axioms par_prehalt
#print axioms par_prehalt'
#print axioms par_return
#print axioms homeAt_ne_homeBlanks_one
#print axioms CleanHaltsPT_of_CleanHaltsB
#print axioms Bpar_cleanHaltsPT
#print axioms Bpar_not_cleanHaltsB
#print axioms B1_cleanHaltsB

/-! ## 9. 两套接口的实例化：`InnerOK`（字面）与 `InnerOKPT`（放宽） -/

/-- 放宽版接口束：只要求「在家伙 + 若干格尾随空白」，其余与 `InnerOK` 逐字相同。
存在的理由：`CleanHaltsB` 对「读满 `m` 位」的验证器不可满足（见 §5 的
`Bpar_not_cleanHaltsB`），而 `InnerOK` 里嵌的是它。 -/
structure InnerOKPT (B : TM Qb (Option Bool)) (m : ℕ) : Prop where
  /-- 空白符号必须是 `none`。 -/
  blank : B.blank = none
  /-- 接受态与拒绝态不同。 -/
  ne : B.accept ≠ B.reject
  /-- 起点不是接受态。 -/
  start_acc : B.start ≠ B.accept
  /-- 起点不是拒绝态。 -/
  start_rej : B.start ≠ B.reject
  /-- 每个候选都能「带尾随空白地」干净停机。**步数不管**（`CleanHaltsPT` 不带界，
  要步数就得另加假设或回到 `CleanHaltsB`）。 -/
  clean : CleanHaltsPT B m

/-- 字面接口束 ⇒ 放宽接口束（`k = 0`，尾随空白为零格）。 -/
theorem InnerOK.toPT {B : TM Qb (Option Bool)} {m b : ℕ} (h : InnerOK B m b) :
    InnerOKPT B m where
  blank := h.blank
  ne := h.ne
  start_acc := h.start_acc
  start_rej := h.start_rej
  clean := CleanHaltsPT_of_CleanHaltsB h.clean

/-- **字面接口束的真实例**：`B1`（只读有界前缀）一步干净停机。 -/
theorem B1_innerOK (m : ℕ) : InnerOK B1 m 1 where
  blank := rfl
  ne := by decide
  start_acc := by decide
  start_rej := by decide
  clean := B1_cleanHaltsB m

/-- **放宽接口束的真实例**：`Bpar`（读满 `m` 位、真复位）。 -/
theorem Bpar_innerOKPT (m : ℕ) : InnerOKPT Bpar m where
  blank := rfl
  ne := by decide
  start_acc := by decide
  start_rej := by decide
  clean := Bpar_cleanHaltsPT m

/-- 由字面接口束得到的放宽接口束实例（同一个 `B1`）。 -/
theorem B1_innerOKPT (m : ℕ) : InnerOKPT B1 m := (B1_innerOK m).toPT

/-- **`loop_decides` 在库内验证器上的落地**：把 `B1` 代进去。 -/
theorem loop_decides_B1 (m : ℕ) :
    (∃ (K : ℕ) (s : List Bool), (loopTM B1).run K
        (homeAt (Sum.inl B1.start) (List.replicate m false)) = homeAt (Sum.inr 4) s)
    ↔ (∃ (k t : ℕ) (s : List Bool), k < 2 ^ m ∧
        incN k (List.replicate m false) = some s ∧
        B1.run t (homeAt B1.start s) = homeAt B1.reject s) :=
  loop_decides B1 (B1_innerOK m)

/-! ## 10. 公理审计（续） -/

#print axioms B1_innerOK
#print axioms InnerOK.toPT
#print axioms Bpar_innerOKPT
#print axioms loop_decides_B1

end EnumLoop
end PvsNP

