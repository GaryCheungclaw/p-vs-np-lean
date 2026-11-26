import PvsNP.EnumStrip
import PvsNP.EnumLoopBlanks
import PvsNP.SpaceBoundTM

/-!
# 缺口 #1：外层候选枚举整链 —— 输入解析 + 终点空间账

`EnumStrip` §9 已经把**一台机**串好了（`stripCloseTM B T = stripTM T ▸ closeTM B`，
`closeTM B = padBlankTM ▸ loopTM B`），并且把「从 `TM.init (encInput …)` 真跑」的
**步数账**写到了逐字格局（`stripClose_run`）。

本文件补的是那张表里剩下的两个空：

1. **输入解析**（§1）：`TM.init x` 落进第一段入口的形状，是**算出来的**不是假设的
   （`chainTM_init_eq`；它由 `TM.seq_init` 与 `EnumStrip.strip_init_eq` 拼出来）；
2. **终点空间账**（§2–§5）：把 `SpaceBoundTM` 那条「候选长的常数」的界
   换成**输入长度**的多项式 `≤ Cs·(|x|+1)^Ds` —— 本批验收标准。
   `Cs`、`Ds` 不再抽象：它们的显式值就在 `chainTM_space_le`（及两个落地推论
   `chainTM_space_le_Bacc` / `chainTM_space_le_accept`）的结论项里。

## 空间账的三段（各自指回定理）

| 段 | 起 | 终 | 格数 |
|---|---|---|---|
| 剥段 `stripTM T` | `TM.init x` | 剥段出口 | `|x|`（`strip_exit_space`）|
| 交接 `seq` | 剥段出口 | 抬进右半边 | 不变（`seqWrap_space`）|
| 补空白 + 枚举 | 远端空白形入口 | 接受 / 拒绝 | `≤ m + 3`（`closeTM_loop_phase_space_le` / `closeTM_reject_space_le`）|

第三段的账靠一条**一般**引理（§2）：`Padded` 两块带子只差远端空白时，
**多出来的空白格数沿 run 不增**（`padded_space_run`，单步版 `padded_step_space`，
格数算术在 `move_space_le`）。于是「补空白机在带剥离段的带子上跑」的空间
= 「在理想入口上跑」的空间 + 剥段交出去的远端空白格数 `K₁`；
而理想入口那趟的终点账由 `SpaceBoundTM` 的 `loopTM_*_halt_space` 供给，
`homeBlanks` 入口那半格由 `homeAt_padded_homeBlanks` + `homeBlanks_rep_slack` 搬过去。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace EnumChain

open PvsNP.EnumLoop
open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 0. 这台机的名字

整条链就是 `EnumStrip` §9 的 `stripCloseTM`；这里只给它一个短名字，并把两个停机态
写成能被 `closeTM` 层定理直接认出的形状（全部 `rfl`）。 -/

/-- 外层候选枚举整链：`剥段 ▸ (补空白 ▸ 枚举循环)`。 -/
abbrev chainTM (B : TM Qb (Option Bool)) (T : ℕ) :
    TM (Fin (T + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool) :=
  stripCloseTM B T

theorem chainTM_eq (B : TM Qb (Option Bool)) (T : ℕ) :
    chainTM B T = (stripTM T).seq (closeTM B) := rfl

theorem chainTM_blank (B : TM Qb (Option Bool)) (T : ℕ) : (chainTM B T).blank = none := rfl

theorem chainTM_accept (B : TM Qb (Option Bool)) (T : ℕ) :
    (chainTM B T).accept = (Sum.inr (Sum.inr (Sum.inr (4 : Fin 6))) :
      Fin (T + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) := rfl

theorem chainTM_reject (B : TM Qb (Option Bool)) (T : ℕ) :
    (chainTM B T).reject = (Sum.inr (Sum.inr (Sum.inr (2 : Fin 6))) :
      Fin (T + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) := rfl

/-! ## 1. 输入解析：`TM.init x` → 第一段入口（算出来的，不是假设的）

`stripClose_run` 的前提里写着 `(chainTM B T).init (encInput …)`。
这里把它**展开成第一段真正的入口形状**：`seq_init` 把 `init` 劈给前段，
`EnumStrip.strip_init_eq` 再把前段的 `init` 算成逐字格局。于是整链的入口
**没有任何假设形状**。 -/

/-- **整链入口的逐字形状**：从 `TM.init (encInput m tab (c :: cs))` 出发，
`init` 之后立刻就是剥段机的入口（左文空、头在一元段第一格 `true`、
右边是「`m-1` 个 `true` + 终止符 `false` + 表段 + 候选区」）。 -/
theorem chainTM_init_eq (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) (l : List ℕ)
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    (chainTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)) =
      (⟨Sum.inl (fidx l.length 2), [], some true,
        List.replicate (m - 1) (some true) ++ some false ::
          some a :: (pack as ++ some c :: pack cs)⟩ :
        Cfg (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool)) := by
  have hseq := TM.seq_init (stripTM l.length) (closeTM B)
    (encInput m (l.flatMap CodeBits.unary) (c :: cs))
  have hstr := strip_init_eq m hm l a as c cs htab
  simp only [chainTM, stripCloseTM]
  rw [hseq]
  rw [hstr]
  rfl

/-- 同上，但入口给成 `homeBlanks` 之外最常用的那个形状：`Sequence` 意义上的第一步
（状态 = 剥段机起点、左文空）。这条是 `chainTM_init_eq` 的 `state` 投影。 -/
theorem chainTM_init_state (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) (l : List ℕ)
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ((chainTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs))).state =
      Sum.inl (fidx l.length 2) := by
  rw [chainTM_init_eq B m hm l a as c cs htab]

/-! ## 2. 空间账（第一段）：`Padded` 多出来的空白沿 run 不增

剥段机把前缀写成空白但**不缩短带子**，于是它交出去的带子比理想入口多一截远端空白。
§2 说明这段多出来的格数**全程不涨**：后面无论跑多少步，`Padded` 两块带子的格数差
不超过起步时的差。这是「那 `K₁` 格空白在整条枚举里白拿着、不再长」的机器层内容。 -/

/-- **`move` 的格数差**：远端各多 `p`、`qq` 格空白时，走一步之后格数差不超过 `p + qq`。
（`stay`/`left`/`right` × 左边是否空、右边是否空，共六种；每种都只是长度算术。） -/
theorem move_space_le {Q : Type} (M : TM Q (Option Bool)) (s : Q)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) (d : Dir) (p qq : ℕ) :
    (M.move s (l ++ List.replicate p none) a (r ++ List.replicate qq none) d).space
      ≤ (M.move s l a r d).space + (p + qq) := by
  cases d with
  | stay => simp [TM.move, Cfg.space, List.length_append]; omega
  | left =>
    cases l with
    | nil =>
      cases p with
      | zero => simp [TM.move, Cfg.space, List.length_append]; omega
      | succ p => simp [TM.move, Cfg.space, List.length_append, List.replicate_succ]; omega
    | cons b l' => simp [TM.move, Cfg.space, List.length_append]; omega
  | right =>
    cases r with
    | nil =>
      cases qq with
      | zero => simp [TM.move, Cfg.space, List.length_append]; omega
      | succ qq => simp [TM.move, Cfg.space, List.length_append, List.replicate_succ]; omega
    | cons b r' => simp [TM.move, Cfg.space, List.length_append]; omega

/-- **单步格数差**：两块带子只差远端空白时，一步之后的格数差不超过一步之前的格数差。 -/
theorem padded_step_space {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {c c' : Cfg Q (Option Bool)} (h : Padded c c') :
    (M.step c').space ≤ (M.step c).space + (c'.space - c.space) := by
  obtain ⟨q, l, a, r⟩ := c
  obtain ⟨q', l', a', r'⟩ := c'
  obtain ⟨hst, hhd, p, qq, hl, hr⟩ := h
  dsimp only at hst hhd hl hr
  rw [hst, hhd, hl, hr]
  have hsp : (⟨q, l ++ List.replicate p none, a, r ++ List.replicate qq none⟩ :
      Cfg Q (Option Bool)).space = (⟨q, l, a, r⟩ : Cfg Q (Option Bool)).space + (p + qq) := by
    simp [Cfg.space, List.length_append]
    omega
  have hdiff : (⟨q, l ++ List.replicate p none, a, r ++ List.replicate qq none⟩ :
      Cfg Q (Option Bool)).space - (⟨q, l, a, r⟩ : Cfg Q (Option Bool)).space = p + qq := by
    omega
  rw [hdiff]
  by_cases hh : M.halted (⟨q, l, a, r⟩ : Cfg Q (Option Bool))
  · have hh' : M.halted (⟨q, l ++ List.replicate p none, a, r ++ List.replicate qq none⟩ :
        Cfg Q (Option Bool)) := by simpa [TM.halted] using hh
    have hs1 : M.step (⟨q, l ++ List.replicate p none, a,
        r ++ List.replicate qq none⟩ : Cfg Q (Option Bool)) =
        ⟨q, l ++ List.replicate p none, a, r ++ List.replicate qq none⟩ :=
      TM.step_of_halted M hh'
    have hs2 : M.step (⟨q, l, a, r⟩ : Cfg Q (Option Bool)) = ⟨q, l, a, r⟩ :=
      TM.step_of_halted M hh
    rw [hs1, hs2]
    simp only [Cfg.space, List.length_append, List.length_replicate]
    omega
  · have hh' : ¬M.halted (⟨q, l ++ List.replicate p none, a, r ++ List.replicate qq none⟩ :
        Cfg Q (Option Bool)) := by simpa [TM.halted] using hh
    rw [TM.step, if_neg hh']
    rw [TM.step, if_neg hh]
    exact move_space_le M _ l _ r _ p qq

/-- **跑 `k` 步**：`Padded` 两块带子的格数差沿 run 不增。 -/
theorem padded_space_run {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) {c c' : Cfg Q (Option Bool)} (h : Padded c c') :
    ∀ k, (M.run k c').space ≤ (M.run k c).space + (c'.space - c.space) := by
  intro k
  induction k with
  | zero => simp only [TM.run]; omega
  | succ k ih =>
    have hpad : Padded (M.run k c) (M.run k c') := padded_run M hbl h k
    have h1 := padded_step_space M hpad
    have h2 : (M.run k c').space ≤ (M.run k c).space + (c'.space - c.space) := ih
    rw [TM.run_succ, TM.run_succ]
    omega

/-! ## 3. 空间账（第二段）：三段各自的格数

「在家 + `k` 格尾随空白」的格数、理想入口的格数、剥段出口的格数 —— 三个数一加
就是终点账；每段都指回已有定理（`strip_init_run` / `homeBlanks` 的形状）。 -/

/-- 「在家 + `k` 格尾随空白」的格数（候选非空）：候选长 `+ k + 1`。 -/
theorem homeBlanks_space_cons {Q : Type} (q : Q) (b : Bool) (rest : List Bool) (k : ℕ) :
    (homeBlanks q (b :: rest) k).space = (b :: rest).length + k + 1 := by
  rw [homeBlanks_cons]
  simp only [Cfg.space, List.length_cons, List.length_append, List.length_replicate,
    List.length_nil]
  rw [pack_length rest]
  omega

/-- 剥段出口的格数：从左文那 `K₁` 格空白、头一格、右文候选尾一算，正好是 `|x|`。 -/
theorem strip_exit_space (m : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ [])
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) (hlen : (c :: cs).length = m) :
    (((stripTM l.length).run ((m + 1) + (l.sum + l.length))
      ((stripTM l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)))).space)
      = (encInput m (l.flatMap CodeBits.unary) (c :: cs)).length := by
  rw [strip_init_run m hm l hl a as c cs htab]
  have hcs : cs.length = m - 1 := by
    simp only [List.length_cons] at hlen
    omega
  have hpc : (pack cs).length = cs.length := by rw [pack_length]
  have htab' : (l.flatMap CodeBits.unary).length = l.sum + l.length := by
    rw [← encNats_eq_flatMap]
    exact encNats_length l
  rw [encInput_length, htab']
  simp only [Cfg.space, List.length_cons, List.length_replicate, hpc, hcs]
  omega

/-- `closeTM` 在理想入口上的格数 = 候选长。 -/
theorem close_init_space (B : TM Qb (Option Bool)) (c : Bool) (cs : List Bool) :
    ((closeTM B).init (c :: cs)).space = (c :: cs).length := by
  simp [closeTM, Cfg.space, TM.init]
  omega

/-! ## 4. 主定理（本批验收标准）：整链终点空间 ≤ `Cs·(|x|+1)^Ds`

`Cs`、`Ds` 在这里是**显式常数**（见定理名下的注释；按仓库文档规矩，数字只出现在
证明里，文档只写形状）。三段账相加：

```
终点空间 = space(剥段出口那条带子) + 1(交接) + 尾随空白段 + 枚举段
        ≤ |x| + K₁ + (m + 2)        -- K₁ 是剥段机交出去的远端空白格数
        = |x| + |x| + 2             -- 因为 K₁ + m = |x|
        = 2|x| + 2 ≤ Cs·(|x|+1)^Ds
```

最后一步只用到 `|x| + 1 ≤ (|x|+1)^1` 与 `|x| ≤ |x|+1`；`Cs`、`Ds` 的具体值写在
定理的结论项里（`2 * (x.length + 1) ^ 1`），不另外造名字。 -/

/-- **整链终点空间账（带输入解析）**：从 `TM.init (encInput …)` 出发的任何时刻，
带上格数不超过 `2·(|x|+1)^1`。

`hspace` 是**枚举段那半台机**（`closeTM B` = 补空白 ▸ 枚举循环）在理想入口上的终点账
（`SpaceBoundTM` 已经对真机算过：终点 = 某一轮的候选区 + 一格尾随空白）；
`hsafe` 是它在那之前不停机（跟 `hspace` 一起由「找得到 / 试完」那两条落地定理供给，
见 §5 的两个推论）。

注意这条定理的**左边是 `TM.init` 出来的真格局**，不是假设的入口形状 ——
第一段入口由 `chainTM_init_eq` 算出，剥段段的出口格数由 `strip_exit_space` 算出。 -/
theorem chainTM_space_le (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) (l : List ℕ)
    (hl : l ≠ []) (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) (hlen : (c :: cs).length = m)
    {N : ℕ}
    (hspace : ∀ i ≤ N, ((closeTM B).run i ((closeTM B).init (c :: cs))).space ≤ m + 3) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + N,
      ((chainTM B l.length).run i
          ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (c :: cs)))).space
        ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (c :: cs)).length + 1) ^ 1 := by
  -- ### 机器层：`chainTM` 就是 `剥段 ▸ closeTM`，空白是 `none`
  have hbl : (closeTM B).blank = none := by
    simp [closeTM, TM.seq, padBlankTM]
  -- ### `Padded`：剥段交出去的带子 = closeTM 的理想入口 + 远端 `K₁` 格空白
  have hpad := strip_handoff_padded B m l c cs
  have hslack := padded_space_run (closeTM B) hbl hpad N
  -- ### 两侧起步格数（`space` 只看左文/头/右文的长度）
  have hpe : ((⟨(closeTM B).start, List.replicate ((m + 1) + (l.sum + l.length)) none,
      some c, pack cs⟩ : Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool))).space
      = ((m + 1) + (l.sum + l.length)) + 1 + cs.length := by
    simp [Cfg.space, pack_length]
  have hie : ((closeTM B).init (c :: cs)).space = (c :: cs).length := close_init_space B c cs
  have hcs : cs.length = m - 1 := by
    simp only [List.length_cons] at hlen
    omega
  have htab' : (l.flatMap CodeBits.unary).length = l.sum + l.length := by
    rw [← encNats_eq_flatMap]
    exact encNats_length l
  -- ### 终点账：`stripClose_run` 给的逐字格局 + `Padded` 松弛 + 枚举段的终点账
  have hT0 : ((chainTM B l.length).run ((m + 1) + (l.sum + l.length) + 1 + N)
      ((chainTM B l.length).init
        (encInput m (l.flatMap CodeBits.unary) (c :: cs)))).space
      = ((closeTM B).run N (⟨(closeTM B).start,
        List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩ :
          Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool))).space := by
    rw [stripClose_run B m hm l hl a as c cs htab N]
    rfl
  have hT : ((chainTM B l.length).run ((m + 1) + (l.sum + l.length) + 1 + N)
      ((chainTM B l.length).init
        (encInput m (l.flatMap CodeBits.unary) (c :: cs)))).space
      ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (c :: cs)).length + 1) ^ 1 := by
    rw [pow_one]
    rw [hT0]
    have h1 := hslack
    rw [hpe, hie] at h1
    have h2 := hspace N le_rfl
    have h3 : (encInput m (l.flatMap CodeBits.unary) (c :: cs)).length
        = ((m + 1) + (l.sum + l.length)) + m := by
      rw [encInput_length, htab', hlen]
    omega
  intro i hi
  -- ### 单调性（`SpaceBoundTM.run_space_le_of_final`）：终点装得下 ⇒ 全程装得下
  exact run_space_le_of_final (chainTM B l.length) ((chainTM B l.length).init _) hT i hi

/-! ## 5. 落地：把 §4 的 `hspace` 填掉（真机 `Bacc` 的「试完 ⇒ 拒绝」侧）

`closeTM Bacc` 的终点格局是 `EnumClose.closeTM_run_reject_Bacc` 给的**逐字**形状；
它的格数是已知的（`SpaceBoundTM.loopRejectCfg_space`）。把这条终点账往 §4 一塞，
就得到**没有任何空间假设**的整链空间界。 -/

/-- `seqWrap` 不改格数（只把状态抬进右半边）。 -/
theorem seqWrap_space {Q₁ Q₂ Γ : Type} (c : Cfg Q₂ Γ) :
    (seqWrap (Q₁ := Q₁) c).space = c.space := rfl

/-- **拒绝侧的终点账**：`closeTM Bacc` 从「`m` 位全零候选」跑到溢出，全程 ≤ `m + 2` 格。

（终点是 `⟨inr 2, 1^m ++ [none], none, []⟩`，格数由 `loopRejectCfg_space` 钉死；
之后冻结，所以预算时刻也吃得下。） -/
theorem closeTM_reject_space_le (m : ℕ) (hm : 1 ≤ m) :
    ∀ i ≤ (2 * m + 2) + 1 + ((2 ^ m - 1) * (1 + 2 * m + 7) + 1 + 1 + (m + 1)),
      ((closeTM Bacc).run i ((closeTM Bacc).init (List.replicate m false))).space ≤ m + 2 := by
  obtain ⟨K, hK, hrun, -⟩ := closeTM_run_reject_Bacc m hm
  have hh : (closeTM Bacc).halted ((closeTM Bacc).run K ((closeTM Bacc).init
      (List.replicate m false))) := by
    rw [hrun]
    exact Or.inr rfl
  have hfin : ((closeTM Bacc).run ((2 * m + 2) + 1 +
      ((2 ^ m - 1) * (1 + 2 * m + 7) + 1 + 1 + (m + 1)))
        ((closeTM Bacc).init (List.replicate m false))).space ≤ m + 2 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hK
    rw [hd, TM.run_add, TM.run_of_halted (closeTM Bacc) hh d, hrun, seqWrap_space]
    exact le_of_eq (loopRejectCfg_space m)
  exact run_space_le_of_final (closeTM Bacc) _ hfin

/-- **整链空间界（试完 ⇒ 拒绝侧，零空间假设）**：输入
`encInput m tab (replicate m false)`（真机 `Bacc` 的「全接受」编码），整条
`剥段 ▸ 补空白 ▸ 枚举` 全程 `≤ 2·(|x|+1)^1` 格。 -/
theorem chainTM_space_le_Bacc (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) (m : ℕ) (hm : 1 ≤ m) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 +
        ((2 * m + 2) + 1 + ((2 ^ m - 1) * (1 + 2 * m + 7) + 1 + 1 + (m + 1))),
      ((chainTM Bacc l.length).run i ((chainTM Bacc l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  have hrc := replicate_false_cons hm
  have hmain := chainTM_space_le (B := Bacc) m hm l hl a as false
    (List.replicate (m - 1) false) htab (by simp; omega)
    (N := (2 * m + 2) + 1 + ((2 ^ m - 1) * (1 + 2 * m + 7) + 1 + 1 + (m + 1)))
    (hspace := fun i hi => by
      have h := closeTM_reject_space_le m hm i hi
      have h' : ((closeTM Bacc).run i ((closeTM Bacc).init
          (List.replicate m false))).space ≤ m + 3 := by omega
      simpa [hrc] using h')
  intro i hi
  have h := hmain i hi
  simpa [hrc] using h

/-! ## 5b. 接受侧：把 `loopTM` 的 `homeAt` 终点账搬到 `homeBlanks` 与 `closeTM`

`closeTM` 真的喂给 `loopTM` 的入口是 `homeBlanks … 1`（多一格尾随空白），而
`SpaceBoundTM` 已经对 `homeAt` 入口证过 `≤ m + 2`。两者只差一格远端空白，
于是 §2 的松弛引理直接给出 `homeBlanks` 入口上的 `≤ m + 3`。 -/

/-- 候选非空时，`homeAt` 与 `homeBlanks … 1` 只差**一格**远端空白。 -/
theorem homeAt_padded_homeBlanks {Q : Type} (q : Q) (b : Bool) (rest : List Bool) :
    Padded (homeAt q (b :: rest)) (homeBlanks q (b :: rest) 1) := by
  refine ⟨rfl, rfl, 0, 1, ?_, ?_⟩
  · rfl
  · rfl

/-- 全零候选那一位上同理（`m = 0` 那格也没有差别：`[] ++ 一格空白` 还是 `Padded`）。 -/
theorem homeAt_padded_homeBlanks_rep {Q : Type} (q : Q) (m : ℕ) :
    Padded (homeAt q (List.replicate m false)) (homeBlanks q (List.replicate m false) 1) := by
  cases m with
  | zero => exact ⟨rfl, rfl, 0, 1, rfl, rfl⟩
  | succ k =>
    rw [List.replicate_succ]
    exact homeAt_padded_homeBlanks q false (List.replicate k false)

/-- `homeBlanks … 1` 比 `homeAt` 多的格数：恰好一格。 -/
theorem homeBlanks_rep_slack {Q : Type} (q : Q) (m : ℕ) :
    (homeBlanks q (List.replicate m false) 1).space
      - (homeAt q (List.replicate m false)).space ≤ 1 := by
  cases m with
  | zero => simp [homeBlanks, homeAt, homeT, Cfg.space]
  | succ k =>
    rw [List.replicate_succ, homeBlanks_cons, homeAt_cons]
    simp [Cfg.space, pack_length]
    omega

/-- **接受侧终点账（`homeBlanks` 入口版）**：`loopTM` 找到被拒候选时，
全程（不只终点）`≤ m + 3` 格。 -/
theorem loop_homeBlanks_found_space {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (b m C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : Count.incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      (loopTM B).halted ((loopTM B).run K
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)) ∧
      ∀ i ≤ K, ((loopTM B).run i
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 3 := by
  obtain ⟨K, hK, hhalt, hsp⟩ :=
    loopTM_found_halt_space B hblank hne b m C D hb hacc hk₀ hs₀ ht hbody hsafe
  refine ⟨K, hK, (padded_halted_iff (loopTM B) (loopTM_blank B)
    (homeAt_padded_homeBlanks_rep (Sum.inl B.start) m) K).2 hhalt, ?_⟩
  intro i hi
  have hslack := padded_space_run (loopTM B) (loopTM_blank B)
    (homeAt_padded_homeBlanks_rep (Sum.inl B.start) m) i
  have hsl := homeBlanks_rep_slack (Q := Qb ⊕ Fin 6) (Sum.inl B.start) m
  have h1 := hsp i hi
  omega

/-- **`closeTM` 接受侧的全程格数**：补空白段 ≤ `m + 2`、交接不动、枚举段 ≤ `m + 3`。 -/
theorem closeTM_loop_phase_space_le (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) {K : ℕ}
    (hloop : ∀ i ≤ K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 3)
    (hnoHalt : ∀ i < K, ¬(loopTM B).halted
      ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) 1))) :
    ∀ i ≤ (2 * m + 2) + 1 + K,
      ((closeTM B).run i ((closeTM B).init (List.replicate m false))).space ≤ m + 3 := by
  intro i hi
  have hbl : padBlankTM.blank = (loopTM B).blank := by rw [pad_blank]; rfl
  by_cases hle : i ≤ 2 * m + 2
  · have hsi := TM.seq_space_run_inl (M := padBlankTM) (N := loopTM B)
      (x := List.replicate m false) i (fun j hj => pad_nonhalt m hm j (by omega))
    have hfin : (padBlankTM.run (2 * m + 2)
        (padBlankTM.init (List.replicate m false))).space ≤ m + 2 := by
      rw [pad_run_rep hm]
      simp [Cfg.space, pack_length]
      omega
    simp only [closeTM]
    rw [hsi]
    have := run_space_le_of_final padBlankTM _ hfin i hle
    omega
  · obtain ⟨j, hj⟩ : ∃ j, i = (2 * m + 2) + 1 + j := ⟨i - (2 * m + 2) - 1, by omega⟩
    have hjK : j ≤ K := by omega
    subst hj
    have hstep := closeTM_step_handoff B m hm
    simp only [closeTM] at hstep ⊢
    rw [show (2 * m + 2) + 1 + j = ((2 * m + 2) + 1) + j by omega, TM.run_add, hstep]
    rw [TM.seq_space_run_inr padBlankTM (loopTM B) hbl [none] (some false)
      (pack (List.replicate (m - 1) false) ++ [none]) j ?_]
    · rw [loop_entry_home B m hm]
      exact hloop j hjK
    · intro j2 hj2
      rw [loop_entry_home B m hm]
      exact ⟨fun h => hnoHalt j2 (by omega) (Or.inl h),
        fun h => hnoHalt j2 (by omega) (Or.inr h)⟩

/-- **整链空间界（接受侧）**：把 `closeTM` 接受侧的终点账塞进 §4，
整链（`剥段 ▸ 补空白 ▸ 枚举`）全程 `≤ 2·(|x|+1)^1` 格。 -/
theorem chainTM_space_le_accept (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) {K : ℕ}
    (hloop : ∀ i ≤ K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 3)
    (hnoHalt : ∀ i < K, ¬(loopTM B).halted
      ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) 1))) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + K),
      ((chainTM B l.length).run i ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  have hrc := replicate_false_cons hm
  have hmain := chainTM_space_le (B := B) m hm l hl a as false
    (List.replicate (m - 1) false) htab (by simp; omega)
    (N := (2 * m + 2) + 1 + K)
    (hspace := fun i hi => by
      have h := closeTM_loop_phase_space_le B m hm hloop hnoHalt i hi
      simpa [hrc] using h)
  intro i hi
  have h := hmain i hi
  simpa [hrc] using h

/-! ## 6. 公理审计 -/

#print axioms PvsNP.EnumChain.move_space_le
#print axioms PvsNP.EnumChain.padded_step_space
#print axioms PvsNP.EnumChain.padded_space_run
#print axioms PvsNP.EnumChain.chainTM
#print axioms PvsNP.EnumChain.chainTM_init_eq
#print axioms PvsNP.EnumChain.homeBlanks_space_cons
#print axioms PvsNP.EnumChain.strip_exit_space
#print axioms PvsNP.EnumChain.chainTM_space_le
#print axioms PvsNP.EnumChain.closeTM_reject_space_le
#print axioms PvsNP.EnumChain.chainTM_space_le_Bacc
#print axioms PvsNP.EnumChain.homeAt_padded_homeBlanks
#print axioms PvsNP.EnumChain.loop_homeBlanks_found_space
#print axioms PvsNP.EnumChain.closeTM_loop_phase_space_le
#print axioms PvsNP.EnumChain.chainTM_space_le_accept

end EnumChain
end PvsNP
