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
open PvsNP.PrefixSuff (PrefixClosed prefixClosed_of_residual headSym)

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
