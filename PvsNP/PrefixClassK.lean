import PvsNP.PrefixSuff

/-!
# T40 · 把「首格族」推广到「固定有限前缀类」`s.take k = p`

## 0. 一句话

T36（`PvsNP/PrefixSuff.lean`）证了第一类充分性：`¬OtmAccept` 只依赖**首格**时，
一台「读一格、带子不动」的机器（`headClassTM`）就满足 `FlipAccept`。
本文件把这台机器推广成「读前 `k = p.length` 个符号、全部匹配才接受、否则死在 reject」
的 `kPrefixTM p`，于是目标类从「首格族」扩大成**固定有限前缀类**

```
¬ OtmAccept j = {s | p 是 s 的前缀}
```

## 1. 与 T36 的差别（+ 为什么这个推广不出事）

T36 说：`homeAt` 出口 + 宽度守恒 ⇒ 机器不能踩进未记录格 ⇒ **读不到输入末尾**，
所以只能读**固定的有限前缀**。本文件正是把「固定的有限前缀」这一类做全：
`kPrefixTM p` 先右走 `k-1` 步核对前 `k` 个符号，再左走回来，
**带子逐字还原**（`homeAt` 出口要的就是这个）；不匹配时进 `reject` 态（驻点），
所以「拒绝」不需要靠宽度撞死——比 T36 的长度阈值族更省事。

三类形状：

| 命题 | 状态 |
|---|---|
| `kPrefixTM_reach_iff`：能回家 ⟺ `s.take k = p` | ✅ 定理（§3–§5）|
| `residualMachine_of_kPrefix` + 双向 `residual_iff_prefixClosed_of_kPrefix` | ✅ 定理（§6）|
| `headClass_is_kPrefix_one`：`k = 1` 时与 T36 的 `headClassTM` 判定同一条 | ✅ 定理（§7）|

判据：零 sorry/admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace PrefixClassK

open TM
open PvsNP.EnumLoop (homeAt)
open PvsNP.HFlipReal (FlipAccept)
open PvsNP.SelfRefSem (OtmAccept)
open PvsNP.FinalStatement (ResidualMachine)
open PvsNP.PrefixSuff (PrefixClosed prefixClosed_of_residual headSym headClassTM
  headClassTM_reach_iff)

/-! ## §1 拉链形配置 + 机器

`homeAt q s` 是 `⟨q, [none], s 的头, s 的尾巴⟩`。把「头 + 右边」合并成一个列表 `T`
（`T = 头 :: right`）会让「右走一步」在带子末尾也保持同一个形状（头变 `none`），
这正是 `kPrefixTM` 扫描阶段需要的（`zc`）。 -/

/-- 拉链形配置：`l` 为左边（最近格在前），`T` 为「头 + 右边」拼成的列表。 -/
def zc {Q : Type} (q : Q) (l T : List (Option Bool)) : Cfg Q (Option Bool) :=
  ⟨q, l, T.headD none, T.tail⟩

@[simp] theorem zc_state {Q : Type} (q : Q) (l T : List (Option Bool)) :
    (zc q l T : Cfg Q (Option Bool)).state = q := rfl

@[simp] theorem zc_left {Q : Type} (q : Q) (l T : List (Option Bool)) :
    (zc q l T : Cfg Q (Option Bool)).left = l := rfl

@[simp] theorem zc_head {Q : Type} (q : Q) (l T : List (Option Bool)) :
    (zc q l T : Cfg Q (Option Bool)).head = T.headD none := rfl

@[simp] theorem zc_right {Q : Type} (q : Q) (l T : List (Option Bool)) :
    (zc q l T : Cfg Q (Option Bool)).right = T.tail := rfl

/-- `homeAt` 就是 `zc`：左边一个空格，带子 `T = s.map some`。 -/
theorem zc_home {Q : Type} (q : Q) (s : List Bool) :
    zc q [none] (s.map some) = homeAt q s := by
  cases s with
  | nil => rfl
  | cons b r => rfl

/-- 机器状态：`inl 0` = 接受，`inl 1` = 拒绝，`inr (i, rest)` = 位置 `i`、剩余待核对 `rest`
（`rest = []` 时退化为「还要左走 `i` 步回家」）。 -/
abbrev KState : Type := Sum (Fin 2) (ℕ × List (Option Bool))

/-- **固定前缀机**：读前 `k = p.length` 个符号核对 `p`，全中则原路返回接受，
任一格不符则进 `inl 1` 驻点（拒绝）。 -/
def kPrefixTM (p : List Bool) : TM KState (Option Bool) where
  start := Sum.inr (0, p.map some)
  accept := Sum.inl 0
  reject := Sum.inl 1
  blank := none
  inp := some
  δ := fun q a =>
    match q with
    | Sum.inl _ => (q, a, Dir.stay)
    | Sum.inr (i, rest) =>
      match rest with
      | [] =>
        match i with
        | 0 => (Sum.inl 0, a, Dir.stay)
        | j + 1 => (Sum.inr (j, []), a, Dir.left)
      | b :: rest' =>
        if a = b then
          match rest' with
          | [] => (Sum.inr (i, []), a, Dir.stay)
          | _ :: _ => (Sum.inr (i + 1, rest'), a, Dir.right)
        else (Sum.inl 1, a, Dir.stay)

/-- 扫描/回程中的格局都不停机（状态是 `inr`）。 -/
theorem inr_not_halted (p : List Bool) (i : ℕ) (rest : List (Option Bool))
    (l T : List (Option Bool)) :
    ¬ (kPrefixTM p).halted (zc (Sum.inr (i, rest) : KState) l T) := by
  intro h
  rcases h with h | h
  · exact Sum.inr_ne_inl h
  · exact Sum.inr_ne_inl h

/-! ## §2 单步形状（四个方向 + 拒绝） -/

/-- **向右挪一步**（队首匹配、且后面还有符号要核对）。 -/
theorem step_right (p : List Bool) (i : ℕ) (b : Option Bool)
    (c : Option Bool) (rest' : List (Option Bool))
    (l T : List (Option Bool)) :
    (kPrefixTM p).step (zc (Sum.inr (i, b :: c :: rest') : KState) l (b :: T))
      = zc (Sum.inr (i + 1, c :: rest') : KState) (b :: l) T := by
  have hnh := inr_not_halted p i (b :: c :: rest') l (b :: T)
  simp only [TM.step, zc_state, zc_head, zc_left, zc_right,
    List.headD_cons, List.tail_cons]
  rw [if_neg hnh]
  cases T with
  | nil => simp [kPrefixTM, TM.move, zc]
  | cons d T' => simp [kPrefixTM, TM.move, zc]

/-- **匹配到最后一个符号**：原地转成「回程 `i` 步」。 -/
theorem step_last (p : List Bool) (i : ℕ) (b : Option Bool)
    (l T : List (Option Bool)) :
    (kPrefixTM p).step (zc (Sum.inr (i, [b]) : KState) l (b :: T))
      = zc (Sum.inr (i, []) : KState) l (b :: T) := by
  have hnh := inr_not_halted p i [b] l (b :: T)
  simp only [TM.step, zc_state, zc_head, zc_left, zc_right,
    List.headD_cons, List.tail_cons]
  rw [if_neg hnh]
  simp [kPrefixTM, TM.move, zc]

/-- **回程左走一步**（计数器 `j+1 → j`）。右侧带子非空（回程时总带着刚离开的格）。 -/
theorem step_left (p : List Bool) (j : ℕ) (c d : Option Bool)
    (T' : List (Option Bool)) (l : List (Option Bool)) :
    (kPrefixTM p).step (zc (Sum.inr (Nat.succ j, []) : KState) (c :: l) (d :: T'))
      = zc (Sum.inr (j, []) : KState) l (c :: d :: T') := by
  have hnh := inr_not_halted p (Nat.succ j) [] (c :: l) (d :: T')
  simp only [TM.step, zc_state, zc_head, zc_left, zc_right,
    List.headD_cons, List.tail_cons]
  rw [if_neg hnh]
  simp [kPrefixTM, TM.move, zc]

/-- **回到位置 0 就接受**。 -/
theorem step_acc (p : List Bool) (l T : List (Option Bool)) :
    (kPrefixTM p).step (zc (Sum.inr (0, []) : KState) l T)
      = zc (Sum.inl 0 : KState) l T := by
  have hnh := inr_not_halted p 0 [] l T
  simp only [TM.step, zc_state, zc_head, zc_left, zc_right, List.headD_cons,
    List.tail_cons]
  rw [if_neg hnh]
  simp [kPrefixTM, TM.move, zc]

/-- **不符就拒绝**（进 `inl 1` 驻点）。`h` 说的是「头格符号不是期望符号」。 -/
theorem step_rej (p : List Bool) (i : ℕ) (a b : Option Bool)
    (rest : List (Option Bool)) (l T : List (Option Bool)) (h : a ≠ b) :
    (kPrefixTM p).step (zc (Sum.inr (i, b :: rest) : KState) l (a :: T))
      = zc (Sum.inl 1 : KState) l (a :: T) := by
  have hnh := inr_not_halted p i (b :: rest) l (a :: T)
  simp only [TM.step, zc_state, zc_head, zc_left, zc_right,
    List.headD_cons, List.tail_cons]
  rw [if_neg hnh]
  cases rest with
  | nil => simp [kPrefixTM, TM.move, zc, h]
  | cons c rest' => simp [kPrefixTM, TM.move, zc, h]


/-- `getLastD` 在非空列表上不依赖默认值（`getLastD_cons` 把默认值换成队首）。 -/
theorem getLastD_eq_of_ne_nil {α : Type} : ∀ (l : List α), l ≠ [] →
    ∀ a d : α, l.getLastD a = l.getLastD d
  | [], h => absurd rfl h
  | _ :: _, _ => by intro a d; rw [List.getLastD_cons, List.getLastD_cons]

/-- `(a :: b :: l).getLastD` 只看尾巴。 -/
theorem getLastD_cons_cons {α : Type} (a b : α) (l : List α) (d : α) :
    (a :: b :: l).getLastD d = (b :: l).getLastD d := by
  simp [List.getLastD_cons]

/-! ## §3 扫描段：前 `k` 格全中 ⇒ 停在最后一格，左边攒下已核对格 -/

/-- **扫描段轨迹**：从「位置 `i`、待核对 `rest`（非空）、带子恰好以 `rest` 开头」出发，
`rest.length` 步之后停在最后一格（`rest` 的末元素），左边攒下 `rest` 去掉末元素后的逆序。 -/
theorem scan_run (p : List Bool) :
    ∀ (rest : List (Option Bool)) (i : ℕ) (l X : List (Option Bool)), rest ≠ [] →
      (kPrefixTM p).run rest.length (zc (Sum.inr (i, rest) : KState) l (rest ++ X))
        = zc (Sum.inr (i + rest.length - 1, []) : KState)
            ((rest.dropLast).reverse ++ l) (rest.getLastD none :: X) := by
  intro rest
  induction rest with
  | nil => intro i l X h; exact absurd rfl h
  | cons b rest' ih =>
    intro i l X _
    cases rest' with
    | nil =>
      show (kPrefixTM p).run 1 (zc (Sum.inr (i, [b])) l (b :: X))
        = zc (Sum.inr (i + [b].length - 1, []) : KState)
            (([b].dropLast).reverse ++ l) ([b].getLastD none :: X)
      rw [show (kPrefixTM p).run 1 (zc (Sum.inr (i, [b])) l (b :: X))
            = (kPrefixTM p).step (zc (Sum.inr (i, [b])) l (b :: X)) from rfl, step_last]
      simp
    | cons c rest'' =>
      have h1 : (kPrefixTM p).run 1
          (zc (Sum.inr (i, b :: c :: rest'') : KState) l ((b :: c :: rest'') ++ X))
          = zc (Sum.inr (i + 1, c :: rest'') : KState) (b :: l) ((c :: rest'') ++ X) := by
        show (kPrefixTM p).step
          (zc (Sum.inr (i, b :: c :: rest'') : KState) l (b :: ((c :: rest'') ++ X))) = _
        exact step_right p i b c rest'' l ((c :: rest'') ++ X)
      rw [show (b :: c :: rest'').length = 1 + (c :: rest'').length from by
            simp [List.length_cons, Nat.add_comm],
          TM.run_add, h1, ih (i + 1) (b :: l) X (by simp)]
      have hidx : (i + 1) + (c :: rest'').length - 1
          = i + (1 + (c :: rest'').length) - 1 := by omega
      rw [hidx]
      have hlist : (b :: c :: rest'').dropLast.reverse ++ l
          = (c :: rest'').dropLast.reverse ++ b :: l := by
        rw [List.dropLast_cons_of_ne_nil (by simp), List.reverse_cons, List.append_assoc]
        rfl
      have hlast : (b :: c :: rest'').getLastD none = (c :: rest'').getLastD none :=
        getLastD_cons_cons b c rest'' none
      rw [hlist, hlast]

/-! ## §4 回程段：左走 `j` 步回到位置 0，带子逐字还原 -/

/-- **回程轨迹**：从「位置 `j`、左侧 `mid ++ l`、带子非空」出发，`mid.length` 次左走
之后停在位置 `j - mid.length`，左边剩 `l`，带子变成 `mid` 的逆序接在原带子前面。 -/
theorem walk_run (p : List Bool) :
    ∀ (mid : List (Option Bool)) (j : ℕ) (l : List (Option Bool))
      (d : Option Bool) (T' : List (Option Bool)), mid.length ≤ j →
      (kPrefixTM p).run mid.length
          (zc (Sum.inr (j, []) : KState) (mid ++ l) (d :: T'))
        = zc (Sum.inr (j - mid.length, []) : KState) l (mid.reverse ++ d :: T') := by
  intro mid
  induction mid with
  | nil =>
    intro j l d T' _
    show zc (Sum.inr (j - 0, []) : KState) ([] ++ l) ([] ++ d :: T')
      = zc (Sum.inr (j - 0, []) : KState) l ([] ++ d :: T')
    simp
  | cons m ms ih =>
    intro j l d T' hle
    have hlen : (m :: ms).length = 1 + ms.length := by
      simp [List.length_cons, Nat.add_comm]
    rw [hlen] at hle
    obtain ⟨j', hj⟩ : ∃ j', j = Nat.succ j' := ⟨j - 1, by omega⟩
    subst hj
    have h1 : (kPrefixTM p).run 1
        (zc (Sum.inr (Nat.succ j', []) : KState) ((m :: ms) ++ l) (d :: T'))
        = zc (Sum.inr (j', []) : KState) (ms ++ l) (m :: d :: T') := by
      show (kPrefixTM p).step
        (zc (Sum.inr (Nat.succ j', []) : KState) (m :: (ms ++ l)) (d :: T')) = _
      exact step_left p j' m d T' (ms ++ l)
    rw [hlen, TM.run_add, h1, ih j' l m (d :: T') (by omega)]
    have hidx : j' - ms.length = Nat.succ j' - (m :: ms).length := by
      rw [List.length_cons]
      omega
    have hlist : (m :: ms).reverse ++ d :: T' = ms.reverse ++ m :: d :: T' := by
      simp [List.reverse_cons, List.append_assoc]
    have hfin : Nat.succ j' - (m :: ms).length = j' + 1 - (1 + ms.length) := by
      rw [List.length_cons]
      omega
    rw [hidx, hlist, hfin]

/-- **向右挪一步**（一般形：队首匹配、且后面还有符号要核对）。 -/
theorem step_right_ne (p : List Bool) (i : ℕ) (b : Option Bool)
    (tail : List (Option Bool)) (hne : tail ≠ [])
    (l T : List (Option Bool)) :
    (kPrefixTM p).step (zc (Sum.inr (i, b :: tail) : KState) l (b :: T))
      = zc (Sum.inr (i + 1, tail) : KState) (b :: l) T := by
  have hnh := inr_not_halted p i (b :: tail) l (b :: T)
  simp only [TM.step, zc_state, zc_head, zc_left, zc_right,
    List.headD_cons, List.tail_cons]
  rw [if_neg hnh]
  cases tail with
  | nil => exact absurd rfl hne
  | cons c rest' =>
    cases T with
    | nil => simp [kPrefixTM, TM.move, zc]
    | cons d T' => simp [kPrefixTM, TM.move, zc]

/-- 非空列表去尾补末元素：`l.dropLast ++ l.getLastD d :: X = l ++ X`。 -/
theorem dropLast_cons_getLastD {α : Type} (d : α) (X : List α) :
    ∀ (l : List α), l ≠ [] → l.dropLast ++ l.getLastD d :: X = l ++ X
  | [], h => absurd rfl h
  | _ :: [], _ => rfl
  | _ :: _ :: r, _ => by
    rw [List.dropLast_cons_of_ne_nil (show _ :: r ≠ [] from by simp),
      getLastD_cons_cons, List.cons_append, List.cons_append,
      dropLast_cons_getLastD d X (_ :: r) (by simp)]

/-! ## §5 命中 ⇒ 能回家（正向轨迹：扫描 + 回程 + 接受） -/

/-- 最后一步：位置 0 上的一步就是接受。 -/
theorem accept_step_run (p : List Bool) (l T : List (Option Bool)) :
    (kPrefixTM p).run 1 (zc (Sum.inr (0, []) : KState) l T)
      = zc (Sum.inl 0 : KState) l T := by
  show (kPrefixTM p).step (zc (Sum.inr (0, []) : KState) l T) = _
  rw [step_acc]

/-- **命中 ⇒ 能逐字回到出口**。总步数 `2 * k`（`k = p.length`）。 -/
theorem reach_of_take_eq (p : List Bool) (s : List Bool) (hs : s.take p.length = p) :
    ∃ t, (kPrefixTM p).run t (homeAt (kPrefixTM p).start s)
      = homeAt (kPrefixTM p).accept s := by
  have hsp : s.map some = p.map some ++ (s.drop p.length).map some := by
    conv_lhs => rw [← List.take_append_drop p.length s]
    rw [List.map_append, hs]
  cases p with
  | nil =>
    refine ⟨1, ?_⟩
    show (kPrefixTM []).step (homeAt (kPrefixTM []).start s) = homeAt (kPrefixTM []).accept s
    rw [show homeAt (kPrefixTM []).start s
        = zc (Sum.inr (0, []) : KState) [none] (s.map some) from by rw [zc_home]; rfl]
    rw [step_acc, zc_home]
    simp [kPrefixTM]
  | cons b p' =>
    have hX : s.map some = (b :: p').map some ++ (s.drop (b :: p').length).map some := hsp
    refine ⟨((b :: p').map some).length
      + ((((b :: p').map some).dropLast.reverse).length + 1), ?_⟩
    rw [TM.run_add, TM.run_add]
    rw [show homeAt (kPrefixTM (b :: p')).start s
        = zc (Sum.inr (0, (b :: p').map some) : KState) [none]
            ((b :: p').map some ++ (s.drop (b :: p').length).map some) from by
      rw [← hX, ← zc_home]; rfl]
    rw [scan_run (b :: p') ((b :: p').map some) 0 [none]
      ((s.drop (b :: p').length).map some) (by simp)]
    rw [walk_run (b :: p') (((b :: p').map some).dropLast.reverse)
      (0 + ((b :: p').map some).length - 1) [none] (((b :: p').map some).getLastD none)
      ((s.drop (b :: p').length).map some) (by
        rw [List.length_reverse, List.length_dropLast]
        omega)]
    rw [show (0 + ((b :: p').map some).length - 1)
        - ((((b :: p').map some).dropLast.reverse).length) = 0 from by
      rw [List.length_reverse, List.length_dropLast, Nat.zero_add, Nat.sub_self]]
    rw [accept_step_run]
    have htape : (((b :: p').map some).dropLast.reverse).reverse
        ++ ((b :: p').map some).getLastD none
          :: ((s.drop (b :: p').length).map some) = s.map some := by
      rw [List.reverse_reverse,
        dropLast_cons_getLastD none ((s.drop (b :: p').length).map some) ((b :: p').map some)
          (by simp),
        ← hX]
    rw [htape, ← zc_home]
    simp [kPrefixTM]

/-! ## §6 未命中 ⇒ 永远回不了家（扫描轨迹 + 拒绝驻点） -/

/-- **扫描轨迹**：还没出错时，每一刻都在 `inr` 态，位置与带子按 `take`/`drop` 推进。 -/
theorem scan_traj (p : List Bool) :
    ∀ (pre rest T'' : List (Option Bool)) (b : Option Bool) (i : ℕ)
      (l : List (Option Bool)) (j : ℕ), j ≤ pre.length →
      (kPrefixTM p).run j (zc (Sum.inr (i, pre ++ b :: rest) : KState) l (pre ++ T''))
        = zc (Sum.inr (i + j, pre.drop j ++ b :: rest) : KState)
            ((pre.take j).reverse ++ l) (pre.drop j ++ T'') := by
  intro pre
  induction pre with
  | nil =>
    intro rest T'' b i l j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    rfl
  | cons a pre' ih =>
    intro rest T'' b i l j hj
    cases j with
    | zero => rfl
    | succ j' =>
      have hlen : (a :: pre').length = pre'.length + 1 := rfl
      rw [hlen] at hj
      have hj' : j' ≤ pre'.length := by omega
      simp only [List.cons_append]
      have h1' : (kPrefixTM p).run (j' + 1)
          (zc (Sum.inr (i, a :: (pre' ++ b :: rest)) : KState) l (a :: (pre' ++ T'')))
          = (kPrefixTM p).run j'
              (zc (Sum.inr (i + 1, pre' ++ b :: rest) : KState) (a :: l) (pre' ++ T'')) := by
        show (kPrefixTM p).run j' ((kPrefixTM p).step
          (zc (Sum.inr (i, a :: (pre' ++ b :: rest)) : KState) l (a :: (pre' ++ T'')))) = _
        rw [step_right_ne p i a (pre' ++ b :: rest) (by simp) l (pre' ++ T'')]
      rw [h1', ih rest T'' b (i + 1) (a :: l) j' hj']
      have hdrop : (a :: pre').drop (j' + 1) = pre'.drop j' := rfl
      have htake : (a :: pre').take (j' + 1) = a :: pre'.take j' := rfl
      have hidx : i + (j' + 1) = i + 1 + j' := by omega
      rw [hdrop, htake, hidx]
      rw [List.reverse_cons, List.append_assoc]
      rfl

/-- **扫描段结束的那一步就是拒绝**（头格符号与期望不符）。 -/
theorem scan_reject (p : List Bool) (pre rest T'' : List (Option Bool)) (b : Option Bool)
    (i : ℕ) (l : List (Option Bool)) (h : T''.headD none ≠ b) :
    (kPrefixTM p).run (pre.length + 1)
        (zc (Sum.inr (i, pre ++ b :: rest) : KState) l (pre ++ T''))
      = zc (Sum.inl 1 : KState) (pre.reverse ++ l) T'' := by
  rw [show pre.length + 1 = pre.length + 1 from rfl, TM.run_add,
    scan_traj p pre rest T'' b i l pre.length (by omega)]
  simp only [List.drop_length, List.take_length, List.nil_append, List.append_nil]
  show (kPrefixTM p).step (zc (Sum.inr (i + pre.length, b :: rest)) (pre.reverse ++ l)
    (T''.headD none :: T''.tail)) = zc (Sum.inl 1) (pre.reverse ++ l) T''
  rw [step_rej p (i + pre.length) (T''.headD none) b rest (pre.reverse ++ l) T''.tail h]
  rfl

/-- **未命中 ⇒ 永不回家**：前 `pre.length` 步都在扫描态（状态是 `inr`），
之后在 `inl 1` 驻点；两者都不是 `inl 0`，而出口状态是 `inl 0`。 -/
theorem not_reach_of_mismatch (p s : List Bool) (pre rest T'' : List (Option Bool))
    (b : Option Bool) (hp : p.map some = pre ++ b :: rest)
    (hs : s.map some = pre ++ T'') (h : T''.headD none ≠ b) :
    ∀ t, (kPrefixTM p).run t (homeAt (kPrefixTM p).start s)
      ≠ homeAt (kPrefixTM p).accept s := by
  have hstart : homeAt (kPrefixTM p).start s
      = zc (Sum.inr (0, pre ++ b :: rest) : KState) [none] (pre ++ T'') := by
    rw [← hs, ← hp, ← zc_home]
    rfl
  intro t heq
  have hstate : ((kPrefixTM p).run t (homeAt (kPrefixTM p).start s)).state
      = (Sum.inl 0 : KState) := by
    rw [heq]
    exact PvsNP.EnumLoop.homeAt_state_self _ s
  by_cases hle : t ≤ pre.length
  · rw [hstart, scan_traj p pre rest T'' b 0 [none] t hle] at hstate
    simp only [zc_state] at hstate
    exact Sum.inr_ne_inl hstate
  · obtain ⟨m, hm⟩ : ∃ m, t = (pre.length + 1) + m := ⟨t - (pre.length + 1), by omega⟩
    subst hm
    rw [TM.run_add, hstart, scan_reject p pre rest T'' b 0 [none] h] at hstate
    have hhalt : (kPrefixTM p).halted (zc (Sum.inl 1 : KState) (pre.reverse ++ [none]) T'') :=
      Or.inr rfl
    rw [TM.run_of_halted _ hhalt m] at hstate
    simp only [zc_state] at hstate
    exact absurd hstate (by simp)

/-! ## §7 把 `s.take k ≠ p` 化成「扫描到某一格不符」 -/

/-- **不匹配的结构**：要么某一位上 `s` 与 `p` 不同（`pre` 是已匹配部分），
要么 `s` 在 `p` 之前就用完了。 -/
theorem mismatch_structure :
    ∀ (p s : List Bool), s.take p.length ≠ p →
      (∃ (pre : List Bool) (b c : Bool) (X rest : List Bool),
        p = pre ++ b :: rest ∧ s = pre ++ c :: X ∧ b ≠ c) ∨
      (∃ (pre : List Bool) (b : Bool) (rest : List Bool), p = pre ++ b :: rest ∧ s = pre) := by
  intro p s
  revert p
  induction s with
  | nil =>
    intro p h
    rcases p with _ | ⟨b, rest⟩
    · exact absurd rfl h
    · exact Or.inr ⟨[], b, rest, rfl, rfl⟩
  | cons a s' ih =>
    intro p h
    rcases p with _ | ⟨b, rest⟩
    · exact absurd rfl h
    · by_cases hab : a = b
      · have h' : s'.take rest.length ≠ rest := by
          intro hh
          apply h
          rw [← hab, List.length_cons, List.take_succ_cons, hh]
        rcases ih rest h' with ⟨pre, b₂, c, X, rest₂, hp, hs, hbc⟩ | ⟨pre, b₂, rest₂, hp, hs⟩
        · exact Or.inl ⟨a :: pre, b₂, c, X, rest₂, by simp [hp, hab], by simp [hs], hbc⟩
        · exact Or.inr ⟨a :: pre, b₂, rest₂, by simp [hp, hab], by simp [hs]⟩
      · exact Or.inl ⟨[], b, a, s', rest, rfl, rfl, fun hh => hab hh.symm⟩

/-- 上一行定理的 `Option Bool` 版（直接喂 `not_reach_of_mismatch`）。 -/
theorem mismatch_structure_some (p s : List Bool) (h : s.take p.length ≠ p) :
    ∃ (pre : List (Option Bool)) (b : Option Bool) (rest T'' : List (Option Bool)),
      p.map some = pre ++ b :: rest ∧ s.map some = pre ++ T'' ∧ T''.headD none ≠ b := by
  rcases mismatch_structure p s h with ⟨pre, b, c, X, rest, hp, hs, hbc⟩ | ⟨pre, b, rest, hp, hs⟩
  · refine ⟨pre.map some, some b, rest.map some, some c :: X.map some, ?_, ?_, ?_⟩
    · rw [hp, List.map_append]; rfl
    · rw [hs, List.map_append]; rfl
    · simp only [List.headD_cons]
      intro hh
      exact hbc (Option.some.inj hh).symm
  · refine ⟨pre.map some, some b, rest.map some, [], ?_, ?_, ?_⟩
    · rw [hp, List.map_append]; rfl
    · rw [hs]; simp
    · simp

/-! ## §8 主定理：`kPrefixTM` 能回家 ⟺ `p` 是 `s` 的前缀 -/

/-- **逐字落点定理**：`kPrefixTM p` 在 `s` 上能回到 `homeAt accept s` ⟺ `s.take k = p`。 -/
theorem kPrefixTM_reach_iff (p : List Bool) (s : List Bool) :
    (∃ t, (kPrefixTM p).run t (homeAt (kPrefixTM p).start s)
        = homeAt (kPrefixTM p).accept s) ↔ s.take p.length = p := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra hne
    obtain ⟨pre, b, rest, T'', hp, hs, hbad⟩ := mismatch_structure_some p s hne
    exact not_reach_of_mismatch p s pre rest T'' b hp hs hbad t ht
  · exact reach_of_take_eq p s

/-- 「`p` 是 `s` 的前缀」（显式存在形，避免依赖 Mathlib 的 `<+:` 记法）。 -/
def PrefixOf (p s : List Bool) : Prop := ∃ y : List Bool, s = p ++ y

/-- 前缀类就是 `take` 落点。 -/
theorem prefixOf_iff_take (p s : List Bool) : PrefixOf p s ↔ s.take p.length = p := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [List.take_left]
  · intro h
    refine ⟨s.drop p.length, ?_⟩
    calc s = s.take p.length ++ s.drop p.length := (List.take_append_drop p.length s).symm
      _ = p ++ s.drop p.length := by rw [h]

/-- 前缀对追加封闭。 -/
theorem prefixOf_append {p s : List Bool} (h : PrefixOf p s) (extra : List Bool) :
    PrefixOf p (s ++ extra) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨y ++ extra, by rw [List.append_assoc]⟩

/-! ## §9 剩余义务：充分性 + 双向（`¬OtmAccept = {p 的前缀}` 类） -/

/-- **`FlipAccept` 的可满足族（固定前缀类）**。 -/
theorem flipAccept_kPrefixTM {j : ℕ} (p : List Bool)
    (h : ∀ s : List Bool, ¬ OtmAccept j s ↔ PrefixOf p s) :
    FlipAccept (kPrefixTM p) j := by
  intro m s _
  rw [kPrefixTM_reach_iff, ← prefixOf_iff_take]
  exact (h s).symm

/-- **充分方向（固定前缀类，主定理）**：`¬OtmAccept` 判「`p` 是不是前缀」⇒ `ResidualMachine j`。 -/
theorem residualMachine_of_kPrefix {j : ℕ} (p : List Bool)
    (h : ∀ s : List Bool, ¬ OtmAccept j s ↔ PrefixOf p s) : ResidualMachine j :=
  ⟨KState, inferInstance, kPrefixTM p, flipAccept_kPrefixTM p h⟩

/-- 同一目标上前缀封闭成立（这类目标本身是前缀封闭的，不是空假设）。 -/
theorem prefixClosed_of_prefixOf {j : ℕ} (p : List Bool)
    (h : ∀ s : List Bool, OtmAccept j s ↔ ¬ PrefixOf p s) : PrefixClosed j := by
  intro s extra _ hacc
  rw [h] at hacc ⊢
  intro hpre
  exact hacc (prefixOf_append hpre extra)

/-- **双向（固定前缀类）**：T30 那一格在这一类上闭合：`ResidualMachine j ↔ PrefixClosed j`。 -/
theorem residual_iff_prefixClosed_of_kPrefix {j : ℕ} (p : List Bool)
    (h : ∀ s : List Bool, ¬ OtmAccept j s ↔ PrefixOf p s) :
    ResidualMachine j ↔ PrefixClosed j :=
  ⟨fun hr => prefixClosed_of_residual hr, fun _ => residualMachine_of_kPrefix p h⟩

/-! ## §10 `k = 1` 与 T36 的「首格族」一致（说明是真推广） -/

/-- **`k = 1` 就是首格族**：`kPrefixTM [b]` 与 T36 的
`headClassTM (fun a => decide (a = some b))` 在每条输入上的「能否回家」完全相同。 -/
theorem headClass_is_kPrefix_one (b : Bool) (s : List Bool) :
    (∃ t, (kPrefixTM [b]).run t (homeAt (kPrefixTM [b]).start s)
        = homeAt (kPrefixTM [b]).accept s) ↔
      (∃ t, (headClassTM (fun a => decide (a = some b))).run t
          (homeAt (headClassTM (fun a => decide (a = some b))).start s)
        = homeAt (headClassTM (fun a => decide (a = some b))).accept s) := by
  rw [kPrefixTM_reach_iff, headClassTM_reach_iff]
  cases s with
  | nil => simp [headSym]
  | cons a r =>
    show ([a] = [b]) ↔ decide (headSym (a :: r) = some b) = true
    simp [headSym]

/-- 于是 `k = 1` 时两台机器满足的是**同一条** `FlipAccept` 判据（不是换题）。 -/
theorem flipAccept_kPrefix_one {j : ℕ} (b : Bool) :
    FlipAccept (kPrefixTM [b]) j ↔
      FlipAccept (headClassTM (fun a => decide (a = some b))) j := by
  constructor
  · intro h m s hm
    rw [← headClass_is_kPrefix_one b s]
    exact h m s hm
  · intro h m s hm
    rw [headClass_is_kPrefix_one b s]
    exact h m s hm

end PrefixClassK
end PvsNP

/-! ## 11. 公理审计 -/

#print axioms PvsNP.PrefixClassK.zc_home
#print axioms PvsNP.PrefixClassK.inr_not_halted
#print axioms PvsNP.PrefixClassK.step_right
#print axioms PvsNP.PrefixClassK.step_right_ne
#print axioms PvsNP.PrefixClassK.step_last
#print axioms PvsNP.PrefixClassK.step_left
#print axioms PvsNP.PrefixClassK.step_acc
#print axioms PvsNP.PrefixClassK.step_rej
#print axioms PvsNP.PrefixClassK.getLastD_eq_of_ne_nil
#print axioms PvsNP.PrefixClassK.getLastD_cons_cons
#print axioms PvsNP.PrefixClassK.dropLast_cons_getLastD
#print axioms PvsNP.PrefixClassK.scan_run
#print axioms PvsNP.PrefixClassK.walk_run
#print axioms PvsNP.PrefixClassK.accept_step_run
#print axioms PvsNP.PrefixClassK.reach_of_take_eq
#print axioms PvsNP.PrefixClassK.scan_traj
#print axioms PvsNP.PrefixClassK.scan_reject
#print axioms PvsNP.PrefixClassK.not_reach_of_mismatch
#print axioms PvsNP.PrefixClassK.mismatch_structure
#print axioms PvsNP.PrefixClassK.mismatch_structure_some
#print axioms PvsNP.PrefixClassK.kPrefixTM_reach_iff
#print axioms PvsNP.PrefixClassK.prefixOf_iff_take
#print axioms PvsNP.PrefixClassK.prefixOf_append
#print axioms PvsNP.PrefixClassK.flipAccept_kPrefixTM
#print axioms PvsNP.PrefixClassK.residualMachine_of_kPrefix
#print axioms PvsNP.PrefixClassK.prefixClosed_of_prefixOf
#print axioms PvsNP.PrefixClassK.residual_iff_prefixClosed_of_kPrefix
#print axioms PvsNP.PrefixClassK.headClass_is_kPrefix_one
#print axioms PvsNP.PrefixClassK.flipAccept_kPrefix_one
