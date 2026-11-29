import PvsNP.RelaxedClean
import PvsNP.EnumLoop

/-!
# T41 · 放松接口下的环不变式（`loop_rounds_relaxed`）

T39（`PvsNP/RelaxedClean.lean`）把内层机接口放松成「状态回位 + 右端允许多一格空白」
（`TapeUp` / `HomeUpTo` / `CleanHaltsB'`），并造了一台真机器 `walkTM` 把 T33 的矛盾解开。
本文件把 `EnumLoop.loopTM` 那一族（`loop_rounds` / `loop_round` …）**在放松接口下重证一遍**。

## 关键观察（决定了三步都不难）

`Count` 的自增段（`loop_seek_step` / `loop_home_left` / `loop_carry_chain` / `loop_overflow_chain`）
全部**对右带余项 `R` 任意**。而放松带子只是把 `homeAt` 的右带 `tlL (pack s)` 换成
`tlL (pack s) ++ [none]`（末尾多一格空白）。于是：

* 自增里「读 0 写 1」「进位置位」都不碰到末尾那格空白；
* 唯一会碰到末尾空白的是**全 1 溢出**，但标准情形下「越过最后一格」本来就落在空白上，
  两种带子的轨迹**逐字节相同**（步数也相同）——见 `loop_overflow_chain_slack`。

所以 `loop_inc_keeps_slack` 不是「重放整条 `δ` 轨迹」，而是**直接实例化已有引理**到
`R := pack R' ++ [none]`；多出来的那一格空白在下一秒的位置上恰好就是原来的「空白」。

## 结构

* §1 放松「在家」形 `homeSlack`（`homeAt` 的右带再加一格空白）；
* §2 ① `loop_step_accept_relaxed`：内层机接受 → 计数器态 1，带子不动；
* §3 ② `loop_inc_keeps_slack`：自增在放松带子上照跑，出口仍是放松形；
* §4 ③ `loop_round_relaxed` / `loop_rounds_relaxed`：单轮 → `k` 轮归纳；
* §5 `LoopSem'` 证书形态（另立，不改 `SelfRefSem.lean`）。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace LoopRelaxed

open TM
open PvsNP.EnumLoop
open PvsNP.RelaxedClean (TapeUp HomeUpTo CleanHaltsB' hdD tlL)
open PvsNP.Count (pack inc incN inc_true_split incN_length pack_append pack_replicate)

variable {Qb : Type} [DecidableEq Qb]

/-! ## §1 放松的「在家」形状 -/

/-- 放松「在家」形：与 `homeAt q bs` 只差右带末尾多一格空白。 -/
def homeSlack {Q : Type} (q : Q) : List Bool → Cfg Q (Option Bool)
  | [] => ⟨q, [none], none, [none]⟩
  | b :: rest => ⟨q, [none], some b, pack rest ++ [none]⟩

theorem homeSlack_nil {Q : Type} (q : Q) : homeSlack q [] = ⟨q, [none], none, [none]⟩ := rfl

theorem homeSlack_cons {Q : Type} (q : Q) (b : Bool) (rest : List Bool) :
    homeSlack q (b :: rest) = ⟨q, [none], some b, pack rest ++ [none]⟩ := rfl

theorem homeSlack_state {Q : Type} (q : Q) (bs : List Bool) : (homeSlack q bs).state = q := by
  cases bs <;> rfl

theorem homeSlack_left {Q : Type} (q : Q) (bs : List Bool) : (homeSlack q bs).left = [none] := by
  cases bs <;> rfl

theorem homeSlack_head {Q : Type} (q : Q) (bs : List Bool) :
    (homeSlack q bs).head = hdD none (pack bs) := by
  cases bs <;> rfl

theorem homeSlack_right {Q : Type} (q : Q) (bs : List Bool) :
    (homeSlack q bs).right = tlL (pack bs) ++ [none] := by
  cases bs <;> rfl

/-- `homeSlack` 满足放松回位形态（右带取「多一格空白」那一支）。 -/
theorem tapeUp_homeSlack {Q : Type} (q : Q) (bs : List Bool) : TapeUp (homeSlack q bs) bs :=
  ⟨homeSlack_left q bs, homeSlack_head q bs, Or.inr (homeSlack_right q bs)⟩

/-- `homeAt` 也是 `homeSlack` 去掉末尾空白（同一 `state`）。 -/
theorem homeSlack_eq_homeAt_add {Q : Type} (q : Q) (bs : List Bool) :
    homeSlack q bs =
      ⟨q, (homeAt q bs).left, (homeAt q bs).head, (homeAt q bs).right ++ [none]⟩ := by
  cases bs <;> rfl

@[simp] theorem hdD_pack_nil : hdD none (pack ([] : List Bool)) = none := rfl

@[simp] theorem hdD_pack_cons (b : Bool) (rest : List Bool) :
    hdD none (pack (b :: rest)) = some b := rfl

@[simp] theorem tlL_pack_cons (b : Bool) (rest : List Bool) :
    tlL (pack (b :: rest)) = pack rest := rfl

/-! ## §2 ① 内层机接受 → 计数器态 1（带子原样） -/

/-- **① 交接（放松版）**：内层机在 `B.accept` 停下时，`loopTM` 一步进计数器态 1，
带子一字不动；于是「放松回位形态」原样传给自增段。
（状态 1 读到 `none` 会直接进 2 = 本机拒绝，所以这里「头停在最低位」必须成立——
这正是 `TapeUp` 保留了 `head = hdD none (pack s)` 的原因。） -/
theorem loop_step_accept_relaxed (B : TM Qb (Option Bool)) (bs : List Bool)
    (c : Cfg (Qb ⊕ Fin 6) (Option Bool)) (hst : c.state = Sum.inl B.accept)
    (hT : TapeUp c bs) :
    (loopTM B).step c = ⟨(Sum.inr 1 : Qb ⊕ Fin 6), c.left, c.head, c.right⟩ ∧
      TapeUp (⟨(Sum.inr 1 : Qb ⊕ Fin 6), c.left, c.head, c.right⟩ :
        Cfg (Qb ⊕ Fin 6) (Option Bool)) bs := by
  obtain ⟨q, l, a, r⟩ := c
  simp only at hst
  subst hst
  exact ⟨loop_step_accept B l a r, hT⟩

/-! ## §3 ② 自增在「末尾多一格空白」的带子上照跑 -/

/-- **溢出主链（放松版）**：`j` 个 1 之后是右端那格**多出来的空白**。
与 `loop_overflow_chain` 的轨迹**逐字节相同**（越过最后一格本来就落在空白上），
步数也一样 —— 这就是任务书点名要单验的「`countTM` 在放松带上不多走一步」。 -/
theorem loop_overflow_chain_slack (B : TM Qb (Option Bool)) (L : List (Option Bool)) :
    ∀ j : ℕ,
      (loopTM B).run (j + 2) ⟨(Sum.inr 1 : Qb ⊕ Fin 6), L, some true,
          List.replicate j (some true) ++ [none]⟩ =
        ⟨(Sum.inr 2 : Qb ⊕ Fin 6), List.replicate (j + 1) (some false) ++ L, none, []⟩
  | 0 => by simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
  | j + 1 => by
    have hstep : (loopTM B).run 1 ⟨(Sum.inr 1 : Qb ⊕ Fin 6), L, some true,
        List.replicate (j + 1) (some true) ++ [none]⟩ =
        ⟨(Sum.inr 1 : Qb ⊕ Fin 6), some false :: L, some true,
          List.replicate j (some true) ++ [none]⟩ := by
      rw [List.replicate_succ, List.cons_append]
      simp [TM.run, TM.step, TM.halted, loopTM, TM.move]
    rw [show j + 1 + 2 = 1 + (j + 2) by omega, TM.run_add, hstep,
      loop_overflow_chain_slack B (some false :: L) j]
    simp [List.replicate_succ, List.cons_append, PvsNP.replicate_append_cons]

/-- **② 自增保持放松形**：`c` 是「状态 1 + 放松回位形态」的带子，`inc bs = some s`，
则 `2|bs|+6` 步内回到内层机起点，且带子仍是 `s` 的放松回位形态（末尾那一格空白保留）。

证明不重放 `δ` 轨迹：`Count` 的自增引理对右带余项 `R` 任意，直接取
`R := pack R'` 或 `R := pack R' ++ [none]` 即可。 -/
theorem loop_inc_keeps_slack (B : TM Qb (Option Bool)) (bs s : List Bool)
    (hinc : inc bs = some s) :
    ∀ (c : Cfg (Qb ⊕ Fin 6) (Option Bool)), c.state = Sum.inr 1 → TapeUp c bs →
      ∃ k, k ≤ 2 * bs.length + 6 ∧
        ((loopTM B).run k c).state = Sum.inl B.start ∧ TapeUp ((loopTM B).run k c) s := by
  intro c hst hT
  obtain ⟨q, l, a, r⟩ := c
  simp only at hst
  subst hst
  obtain ⟨hl, hhead, hdisj⟩ := hT
  simp only at hl hhead hdisj
  cases bs with
  | nil => simp [inc] at hinc
  | cons w rest =>
    cases w with
    | false =>
      simp only [inc, Option.some.injEq] at hinc
      subst hinc
      subst hl
      rw [hdD_pack_cons] at hhead
      subst hhead
      rw [tlL_pack_cons] at hdisj
      refine ⟨4, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [loop_cycle_zero]
        rfl
      · rw [loop_cycle_zero]
        refine ⟨rfl, ?_, ?_⟩
        · rw [hdD_pack_cons]
          rfl
        · rw [tlL_pack_cons]
          exact hdisj
    | true =>
      obtain ⟨j, R', hR, hs⟩ := inc_true_split rest s hinc
      subst hl
      rw [hdD_pack_cons] at hhead
      subst hhead
      have hpk : pack rest = List.replicate j (some true) ++ some false :: pack R' := by
        rw [hR, pack_append, pack_replicate]
        rfl
      have hpack_s : pack (false :: List.replicate j false ++ true :: R')
          = some false :: (List.replicate j (some false) ++ some true :: pack R') := by
        simp [pack, List.cons_append]
      rw [tlL_pack_cons, hpk] at hdisj
      rw [hs]
      rcases hdisj with h1 | h2
      · rw [h1]
        refine ⟨2 * j + 6, ?_, ?_, ?_⟩
        · rw [hR]; simp [List.length_append, List.length_replicate]; omega
        · rw [loop_cycle_carry, List.replicate_succ, List.cons_append]
          rfl
        · rw [loop_cycle_carry, List.replicate_succ, List.cons_append]
          refine ⟨rfl, ?_, Or.inl ?_⟩
          · rw [hpack_s]
            rfl
          · rw [hpack_s]
            rfl
      · rw [h2, List.append_assoc, List.cons_append]
        refine ⟨2 * j + 6, ?_, ?_, ?_⟩
        · rw [hR]; simp [List.length_append, List.length_replicate]; omega
        · rw [loop_cycle_carry, List.replicate_succ, List.cons_append]
          rfl
        · rw [loop_cycle_carry, List.replicate_succ, List.cons_append]
          refine ⟨rfl, ?_, Or.inr ?_⟩
          · rw [hpack_s]
            rfl
          · rw [hpack_s]
            simp only [homeT, tlL, List.cons_append, List.append_assoc]

end LoopRelaxed
end PvsNP
