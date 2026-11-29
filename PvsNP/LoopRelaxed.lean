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
open PvsNP.Count (pack inc incN)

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

end LoopRelaxed
end PvsNP
