import PvsNP.UniversalDelta

/-!
# L68 · 通用机总装：把 δ 引擎抬到六符号字母表 —— 以及为什么整机仍拼不起来（不成立的假设被证否）

L55（`UniversalDelta.lean`）造出了 δ 引擎 `deltaEngineTM`（字母表 `Option Bool`），
L53（`UniversalFinS10.lean`）造出了六符号布局 `layOf6` / `decLay6` / `copySpan6` / `shiftTM6`，
并把 `step6TM_run` 的**解码那一半**固定成接口 `step6_decode_of_tape`。
`NOTES_L53_SYM6.md` §3 把缺的东西说成「一台 δ 引擎」，L68 的任务是把引擎和段机**焊成整机**。

本文件（新增，不改任何已存在 `.lean`）做两件事：

* **正面（§1）**：把 δ 引擎沿 `f6` 抬到 `Sym6` 字母表（`deltaEngine6`），
  并**逐字**给出它的落点：`tapeOf` 层面 `pre.reverse ++ 被写好的表项位 ++ [空白] ++ post`。
  同时给出 `tapeOf` 版、步数版、空间版三条引理。
* **反面（§2）**：**证否**「用现有段机直接焊」这条路。`copySpan6`（以及任何 `mapTM f6 _` 抬升的机器）
  的**整条带子必须是 `f6` 的像**，而 `f6` 的像不含 `mkA` / `mkB`（`f6_ne_mkA` / `f6_ne_mkB`），
  所以 `PvsNP.UnivFinS4.tapeOf (PvsNP.UnivFinS5b.cfgSym f6 c)` **一个锚都没有**；而 `layOf6` 必然含 `mkA`。
  ⇒ **定理 `no_cfgSym_f6_eq_layOf6`**：任何 `PvsNP.UnivFinS5b.cfgSym f6` 的带子都不可能等于布局。
  推论 `copySpan6_not_layOf6`：搬运段的落点**永远**不是布局。
  **这不是符号数问题，是段机的基底字母表问题**：要焊进布局，段机的基底字母表必须**自带锚**
  （`shiftTM6` 就是这条路的样板：基底 `Sym4 ⊇ mk4 ↦ mkA`）——见 §3 的接口与 §4 的账。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivStep6

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta

/-! ## §1 δ 引擎抬到六符号：`deltaEngine6`

`deltaEngine6 = mapTM f6 dec6 deltaEngineTM`。工具面：`mapTM_run`（`cfgSym` 与 `run` 交换）
+ `deltaEngine_run`（引擎在 `Option Bool` 上的逐字结论）。 -/

/-- δ 引擎的六符号版：同状态集 `DSt k`，字母表抬到 `Sym6`（沿 `f6`/`dec6`）。 -/
def deltaEngine6 {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) : TM (UnivDelta.DSt k) Sym6 :=
  PvsNP.UnivFinS6.mapTM f6 dec6 (UnivDelta.deltaEngineTM U w)

/-- **δ 引擎（六符号）逐字落点**：跑 `7w+3` 步，入口区段从 `padEnt w ⟨q,a,d₀⟩` 改成
`padEnt w (entryOf U q a)`。整条带子仍是 `f6` 的像（这是 `mapTM` 抬升的固有形状，见 §2）。 -/
theorem deltaEngine6_run {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    (deltaEngine6 U w).run (7 * w + 3)
        (PvsNP.UnivFinS5b.cfgSym f6 (⟨UnivDelta.DSt.go1 0, pre, some true,
          (UnivDelta.bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail
            ++ (none : Option Bool) :: post⟩ : Cfg (UnivDelta.DSt k) (Option Bool)))
      = PvsNP.UnivFinS5b.cfgSym f6 (⟨UnivDelta.DSt.haltAccept,
          (UnivDelta.bitsList w (entryOf U q a)).reverse ++ pre, none, post⟩
            : Cfg (UnivDelta.DSt k) (Option Bool)) := by
  unfold deltaEngine6
  rw [← PvsNP.UnivFinS6.mapTM_run f6 dec6 (UnivDelta.deltaEngineTM U w) dec6_f6]
  rw [UnivDelta.deltaEngine_run U q a d0 he he' hq ha]

/-- **落点的摊平形状**（`tapeOf` 层）：入口位**正序**落在头部左边，
头部停在紧随其后的空白上，`post` 一字不动：

`PvsNP.UnivFinS4.tapeOf (落点) = (pre.reverse ++ bitsList w (entryOf U q a) ++ [空白] ++ post).map f6`。

注意方向：`left` 里攒的是 `bits.reverse`，摊平后是**正序**——所以「引擎写对了」，
但**头停在表项之后**（`head = 空白`），这正是整机还得补一段「把头摆回去」的原因（§5 (O2)）。 -/
theorem deltaEngine6_tape {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    PvsNP.UnivFinS4.tapeOf ((deltaEngine6 U w).run (7 * w + 3)
        (PvsNP.UnivFinS5b.cfgSym f6 (⟨UnivDelta.DSt.go1 0, pre, some true,
          (UnivDelta.bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail
            ++ (none : Option Bool) :: post⟩ : Cfg (UnivDelta.DSt k) (Option Bool))))
      = ((pre.reverse ++ UnivDelta.bitsList w (entryOf U q a))
          ++ (none : Option Bool) :: post).map f6 := by
  rw [deltaEngine6_run U q a d0 he he' hq ha]
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym]
  simp only [PvsNP.UnivFinS4.tapeOf, List.reverse_append, List.reverse_reverse, List.singleton_append,
    List.append_assoc]

/-- **步数**：`7w+3` 步后（六符号版）进入接受态。 -/
theorem deltaEngine6_steps {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w) (pre post : List (Option Bool)) :
    (deltaEngine6 U w).halted
      ((deltaEngine6 U w).run (7 * w + 3)
        (PvsNP.UnivFinS5b.cfgSym f6 (⟨UnivDelta.DSt.go1 0, pre, some true,
          (UnivDelta.bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail
            ++ (none : Option Bool) :: post⟩ : Cfg (UnivDelta.DSt k) (Option Bool)))) := by
  rw [deltaEngine6_run U q a d0 he he' hq ha]
  unfold TM.halted
  exact Or.inl rfl

/-- **空间**：`7w+3` 步后左右带长度之和 = `|pre| + 3w + 1 + |post|`（只在前 `3w` 格里改写）。 -/
theorem deltaEngine6_space {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w) (pre post : List (Option Bool)) :
    ((deltaEngine6 U w).run (7 * w + 3)
        (PvsNP.UnivFinS5b.cfgSym f6 (⟨UnivDelta.DSt.go1 0, pre, some true,
          (UnivDelta.bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail
            ++ (none : Option Bool) :: post⟩ : Cfg (UnivDelta.DSt k) (Option Bool)))).left.length
      + 1
      + ((deltaEngine6 U w).run (7 * w + 3)
        (PvsNP.UnivFinS5b.cfgSym f6 (⟨UnivDelta.DSt.go1 0, pre, some true,
          (UnivDelta.bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail
            ++ (none : Option Bool) :: post⟩ : Cfg (UnivDelta.DSt k) (Option Bool)))).right.length
      = pre.length + 3 * w + 1 + post.length := by
  have hrun : (deltaEngine6 U w).run (7 * w + 3)
        (PvsNP.UnivFinS5b.cfgSym f6 (⟨UnivDelta.DSt.go1 0, pre, some true,
          (UnivDelta.bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail
            ++ (none : Option Bool) :: post⟩ : Cfg (UnivDelta.DSt k) (Option Bool)))
      = PvsNP.UnivFinS5b.cfgSym f6 (⟨UnivDelta.DSt.haltAccept,
          (UnivDelta.bitsList w (entryOf U q a)).reverse ++ pre, none, post⟩
            : Cfg (UnivDelta.DSt k) (Option Bool)) :=
    deltaEngine6_run U q a d0 he he' hq ha pre post
  have hlen : (UnivDelta.bitsList w (entryOf U q a)).length = 3 * w := by
    rw [UnivDelta.bitsList, List.length_map, padEnt_length w _ he']
  rw [hrun]
  simp only [PvsNP.UnivFinS5b.cfgSym, List.length_map, List.length_reverse, List.length_append, hlen]
  omega

/-! ## §2 反面：`f6` 抬升的带子**一个锚都没有**，所以焊不进布局

这是本文件最重要的一条。`mapTM f6 dec6 M` 的 `run` 引理（`mapTM_run`）只在
`PvsNP.UnivFinS5b.cfgSym f6 c` 上成立——即**整条带子每个符号都是 `f6` 的像**。
而 `f6 = emb5 ∘ f5`，像落在外 3 个符号里（`f6_ne_mkA` / `f6_ne_mkB` 证明两个锚都不在像里）。
于是这种带子上**不存在 `mkA`**；而 `layOf6` 的布局式里 `mkA` 是语法的一部分。
⇒ 用这条路的段机（`copySpan6`、以及任何 `mapTM f6 _` 抬升的机器）**不可能**落到布局上。 -/

/-- `PvsNP.UnivFinS5b.cfgSym f6 c` 的摊平带子不含 `mkA`。（`tapeOf` 逐格都是 `f6` 的像。） -/
theorem tapeOf_cfgSym_f6_no_mkA {Q : Type} (c : Cfg Q (Option Bool)) :
    ∀ x ∈ PvsNP.UnivFinS4.tapeOf (PvsNP.UnivFinS5b.cfgSym f6 c), x ≠ mkA := by
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym]
  exact map_f6_no_mkA (PvsNP.UnivFinS4.tapeOf c)

/-- `PvsNP.UnivFinS5b.cfgSym f6 c` 的摊平带子不含 `mkB`。 -/
theorem tapeOf_cfgSym_f6_no_mkB {Q : Type} (c : Cfg Q (Option Bool)) :
    ∀ x ∈ PvsNP.UnivFinS4.tapeOf (PvsNP.UnivFinS5b.cfgSym f6 c), x ≠ mkB := by
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym]
  exact map_f6_no_mkB (PvsNP.UnivFinS4.tapeOf c)

/-- 布局里一定有 `mkA`（`layOf6` 的语法锚）。 -/
theorem mkA_mem_layOf6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    mkA ∈ layOf6 w d e L R := by
  unfold layOf6
  simp [List.mem_append]

/-- 布局里一定有 `mkB`。 -/
theorem mkB_mem_layOf6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    mkB ∈ layOf6 w d e L R := by
  unfold layOf6
  simp [List.mem_append]

/-- **★ 证否：`f6` 抬升的带子不可能等于布局。**
（带子上没有锚 vs 布局含锚——不是下标/长度问题，是字母表问题。） -/
theorem no_cfgSym_f6_eq_layOf6 {Q : Type} (c : Cfg Q (Option Bool))
    (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    PvsNP.UnivFinS4.tapeOf (PvsNP.UnivFinS5b.cfgSym f6 c) ≠ layOf6 w d e L R := by
  intro h
  have hmem : mkA ∈ PvsNP.UnivFinS4.tapeOf (PvsNP.UnivFinS5b.cfgSym f6 c) := by
    rw [h]
    exact mkA_mem_layOf6 w d e L R
  exact tapeOf_cfgSym_f6_no_mkA c mkA hmem rfl

/-- **★ 推论：搬运段的落点永远不是布局**（`copySpan6_run` 的落点是 `PvsNP.UnivFinS5b.cfgSym f6 …`）。
这条引理就是「L53 的三段 `seq` 拼接按原样行不通」的机器级证据：
`copySpan6` 一进布局就把锚全抹掉了（它的带子上根本没有锚的语法位置）。 -/
theorem copySpan6_not_layOf6 (d p w : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d)
    (hpw : bs.length + 1 = p * w) (ha : 1 ≤ after.length)
    (w' d' : ℕ) (e : Ent) (L R : List (Option Bool)) :
    PvsNP.UnivFinS4.tapeOf ((copySpan6 d).run (p * roundSteps w d)
        (PvsNP.UnivFinS5b.cfgSym f6 (⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate d none ++ after)⟩ : Cfg (Fin (3 * d + 5)) (Option Bool))))
      ≠ layOf6 w' d' e L R := by
  rw [copySpan6_run d p w hd hp b bs l after hlen hpw ha]
  exact no_cfgSym_f6_eq_layOf6 _ w' d' e L R

/-! ## §3 正面接口：只要落点**有锚骨架**，解码就是被算出来的配置

`decLay6` 只认锚（§L53 已证：`decLay6_cons` / `decLay6_append_prefix` / `decLay6_parts`）。
把这三条合成一个**装配用接口**：任何机器只要把带子落成
`pre ++ mkA :: (T ++ mkA :: (R ++ mkB :: (L ++ [mkB])))`（`pre` 无 `mkA`），
且 `T` 段前 `3w` 位解出一个装得下的表项，解码就逐字段是 `(T, R, L)` 的函数。
**这就是 `step6TM_run` 还差的那一半该长什么样**——它不要求整条带子等于 `layOf6`
（前缀可以随便，这正是 `decLay6_append_prefix` 买来的自由度）。 -/

/-- 前缀无关的骨架解码：`pre` 只要不含 `mkA`，解码 = 从第一个 `mkA` 起算。 -/
theorem decLay6_shape_pre (k w d : ℕ) (pre T R L : List Sym6)
    (hpre : ∀ x ∈ pre, x ≠ mkA) :
    decLay6 k w d (pre ++ mkA :: (T ++ mkA :: (R ++ mkB :: (L ++ [mkB]))))
      = decLay6 k w d (mkA :: (T ++ mkA :: (R ++ mkB :: (L ++ [mkB])))) :=
  decLay6_append_prefix k w d pre _ hpre

/-- **★ 装配接口**：锚骨架 + 无 `mkA` 前缀 ⇒ 解码逐字段 = `(T 段解出的表项, R 段, L 段)`。 -/
theorem decLay6_shape (k w d : ℕ) (pre T R L : List Sym6)
    (hpre : ∀ x ∈ pre, x ≠ mkA) (hT : ∀ x ∈ T, x ≠ mkA)
    (hR : ∀ x ∈ R, x ≠ mkB) (hL : ∀ x ∈ L, x ≠ mkB) :
    decLay6 k w d (pre ++ mkA :: (T ++ mkA :: (R ++ mkB :: (L ++ [mkB]))))
      = (match readEntW w (deOption6 T) with
         | none => none
         | some ⟨ea, _⟩ =>
           if h : ea.dst < k then
             some { state := ⟨ea.dst, h⟩, left := L.map dec6, head := decSym ea.sym,
                    right := R.map dec6 }
           else none) := by
  rw [decLay6_shape_pre k w d pre T R L hpre]
  exact decLay6_parts k w d T R L hT hR hL

/-- 布局本身就是这种骨架（用来把「落点 = 布局」换算成上面的接口）。 -/
theorem layOf6_eq_shape (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    layOf6 w d e L R
      = (ent6b w e ++ List.replicate (d - 5 * w) (f6 none))
        ++ mkA :: (ent6b w e
          ++ mkA :: ((R.map f6) ++ mkB :: ((L.map f6) ++ [mkB]))) := by
  unfold layOf6
  simp only [List.append_assoc]


/-! ## §5 导航段：右走机 `navTM`（`n+1` 个状态，走 `n` 步）

`step6TM` 里的 `navTo`：把头从 0 号格右移到目标槽。状态 = 已走步数（`Fin (n+1)`），
`⟨i⟩ ↦ ⟨i+1⟩` 并右移一格，`⟨n⟩` 接受。状态数 `n+1 = O(d)`。 -/

/-- 右走机：`n+1` 个状态，`⟨i⟩ ↦ ⟨i+1⟩`（`i < n`）并右移一格，停/接受在 `⟨n⟩`。 -/
def navTM (n : ℕ) : TM (Fin (n + 1)) Sym6 where
  start := ⟨0, Nat.succ_pos n⟩
  accept := ⟨n, Nat.lt_succ_self n⟩
  reject := ⟨n, Nat.lt_succ_self n⟩
  blank := f6 none
  inp := fun b => f6 (some b)
  δ := fun q g =>
    if q.val = n then (q, g, Dir.stay)
    else (⟨if q.val + 1 ≤ n then q.val + 1 else n, by have hq := q.isLt; split <;> omega⟩,
      g, Dir.right)

/-- 右走机的单步（`k < n` 时）：状态 `⟨k⟩ ↦ ⟨k+1⟩`，右移一格，不写符号。 -/
theorem navTM_step' {n : ℕ} (k : ℕ) (hk : k < n) (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (navTM n).step ⟨⟨k, by omega⟩, l, a, r⟩
      = ⟨⟨k + 1, by omega⟩, a :: l, r.headD (f6 none), r.tail⟩ := by
  have hnh : ¬ (navTM n).halted ⟨⟨k, by omega⟩, l, a, r⟩ := by
    intro h
    rcases h with h | h
    · have hv : k = n := by
        have h2 := congrArg Fin.val h
        simpa [navTM] using h2
      omega
    · have hv : k = n := by
        have h2 := congrArg Fin.val h
        simpa [navTM] using h2
      omega
  rw [TM.step, if_neg hnh]
  simp only [navTM, Fin.val_mk, if_neg (show ¬ (k = n) from by omega),
    if_pos (show k + 1 ≤ n from by omega)]
  cases r with
  | nil => rfl
  | cons x xs => rfl

/-- `x :: (l.take k).reverse = (l.take (k+1)).reverse`（`x` = `l.drop k` 的首格）。 -/
theorem take_reverse_cons : ∀ (l : List Sym6) (k : ℕ) (x : Sym6) (xs : List Sym6),
    l.drop k = x :: xs → x :: (l.take k).reverse = (l.take (k + 1)).reverse
  | [], 0, _, _, h => by simp at h
  | [], _ + 1, _, _, h => by simp at h
  | y :: ys, 0, x, xs, h => by
      simp only [List.drop_zero, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | y :: ys, k + 1, x, xs, h => by
      simp only [List.drop_succ_cons] at h
      have ih := take_reverse_cons ys k x xs h
      simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [← List.cons_append, ih]

/-- `headD` 版：`(l.drop k) 的首格 :: (l.take k)^rev = (l.take (k+1))^rev`（`k < |l|`）。 -/
theorem headD_take_reverse {l : List Sym6} (k : ℕ) (b : Sym6) (h : k < l.length) :
    (l.drop k).headD b :: (l.take k).reverse = (l.take (k + 1)).reverse := by
  obtain ⟨x, xs, hx⟩ : ∃ x xs, l.drop k = x :: xs := by
    cases hh : l.drop k with
    | nil =>
        have h0 : (l.drop k).length = 0 := by rw [hh]; rfl
        rw [List.length_drop] at h0
        have hle : l.length ≤ k := Nat.sub_eq_zero_iff_le.mp h0
        omega
    | cons x xs => exact ⟨x, xs, rfl⟩
  rw [hx]
  exact take_reverse_cons l k x xs hx

/-- **`navTM` 走 `k` 步的闭式**：带子摊平后**一格不动**，只是「拉链切开点」右移 `k` 格：
左带 = `(带首 k 格)^rev ++ l`、头 = 第 `k+1` 格、右带 = 其后。 -/
theorem navTM_run (n : ℕ) (k : ℕ) (l : List Sym6) (a : Sym6) (r : List Sym6)
    (hk : k ≤ n) (hlen : k + 1 ≤ (a :: r).length) :
    (navTM n).run k ⟨⟨0, Nat.succ_pos n⟩, l, a, r⟩
      = ⟨⟨k, by omega⟩, ((a :: r).take k).reverse ++ l,
          ((a :: r).drop k).headD (f6 none), (a :: r).drop (k + 1)⟩ := by
  induction k generalizing l a r with
  | zero => simp [TM.run]
  | succ k ih =>
      rw [TM.run_succ, ih l a r (by omega) (by omega)]
      have hlt : k < (a :: r).length := by
        have hd : (a :: r).length = r.length + 1 := by simp
        omega
      have hkn : k < n := by omega
      have hrr : (a :: r).drop (k + 1 + 1) = List.tail ((a :: r).drop (k + 1)) := by
        rw [← List.tail_drop]
      rw [navTM_step' k hkn, ← List.cons_append, headD_take_reverse k (f6 none) hlt, hrr]

/-! ## §6 状态账：加上 δ 引擎后的 `K6b`

L53 的 `K6` 已经把引擎项（`3k + 2w + 8`）记进去了。L68 的正面交付（`deltaEngine6`）
**没有新增状态**（`mapTM` 不动状态集，`deltaEngine6` 的状态集就是 `DSt k`）。
所以总账仍是 `K6`；这里只把它写成「搬运 + 移位 + 引擎 + 导航」四项和，并给出与 `K6` 的恒等式。 -/

/-- 总装状态账（目标账，段未全建）：搬运 `3d+5` + **导航 `d+1`**（`navTM` 已建，§5）
+ 移位 `8` + 引擎 `3k+(2w+8)`。 -/
def K6b (k w d : ℕ) : ℕ := (3 * d + 5) + (d + 1) + 8 + (3 * k + (2 * w + 8))

/-- `K6b` 与 L53 的 `K6` 同阶：`K6b ≤ K6 + (d+1)`（L53 的导航项记 `2`，本段把它换成真的 `d+1`）。 -/
theorem K6b_le_K6 (k w d : ℕ) : K6b k w d ≤ K6 k w d + (d + 1) := by
  unfold K6b K6
  omega

/-- `K6b` 是 `O(d)` 的显式形态：`w`、`k` 视为不超过 `d` 的常数倍时它是多项式（此处给出线性上界）。 -/
theorem K6b_le (k w d : ℕ) (hk : k ≤ d) (hw : w ≤ d) : K6b k w d ≤ 11 * d + 23 := by
  unfold K6b
  omega

end UnivStep6
end PvsNP
