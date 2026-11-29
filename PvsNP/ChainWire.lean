import PvsNP.ZoneControl2
import PvsNP.ShiftOne

/-!
# T14 · 从裸输入到枚举起跑：三段接线 + 空输入严格 `noHalt`

三件已有成品（各自活在自己的状态空间里）：

| 段 | 成品 | 入口 | 出口 | 步数 |
|---|---|---|---|---|
| A `ShiftOne.shiftOneTM` | `shiftOne_run` | 裸 `init x`（`p1`、左文 `[]`） | `homeAt (Sum.inl q) x` | `2|x|+2` |
| B `ZoneCtl2.zoneTM2` | `zone_run_from_home`（本文件） | `⟨g (t+1), [none], some true, pack (1^(n-1))⟩` | `homeAt (Sum.inl q) (0^m)` | `2n+2tn+2t²+6t+4` |
| C `EnumLoop.loopTM` | `EnumLoop.loop_*`（已有） | `homeAt (Sum.inl B.start) bs` | — | — |

**三件的入口/出口形**：A 的出口带子逐字是 `([none], some true, pack (1^(n-1)))`（`n ≥ 1`），
B 的入口带子也是这三项 —— 只差**状态那一格**（`Sum.inl q₀` vs `Sum.inr (g (t+1))`）。
B 的出口 `homeAt (Sum.inl q) (0^m)` 与 C 的入口 `homeAt (Sum.inl B.start) (0^m)` 也**只差状态那格**
（`Q⊕WS` vs `(Q⊕WS)⊕Fin6` 的包装），这正是 `EnumLoop.homeAt_inl` 那条引理的形状。

所以接线不需要搬带子：每个接缝 **0 步**，只做一次状态重贴。本文件把两个接缝各证一条
（`seam_shift_zone` / `seam_zone_enum`），A、B 两段各一条 `run` 方程，再打成 `chain_run`。

另：`zone_empty_nh` —— `zoneTM2` 空输入路径前 4 步沿途不停机（含 `t = 0`：第 4 步才落 accept，
前 4 个入口态是 `g / w / b / b`，全非停机态）。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace ChainWire

open TM
open PvsNP.CandZone

variable {Q : Type} [DecidableEq Q]

/-! ## 1. `zoneTM2` 的非停机态（`NH` 小件要用） -/

omit [DecidableEq Q] in
/-- `Sum.inr x`（`x ≠ rej`）永不是 `zoneTM2` 的停机态。 -/
theorem zone2_not_halted_inr (t : ℕ) (q : Q) (x : WS) (hx : x ≠ .rej)
    (P R : List (Option Bool)) (h : Option Bool) :
    ¬ (ZoneCtl2.zoneTM2 t q).halted ⟨Sum.inr x, P, h, R⟩ := by
  intro hc
  rcases hc with hc | hc
  · exact absurd hc (by simp [ZoneCtl2.zoneTM2])
  · exact absurd (Sum.inr.inj hc) hx

/-! ## 2. 空输入路径的严格 `noHalt`（4 步） -/

/-- **`zone_empty_nh`**：`zoneTM2` 从 `init []` 起跑，前 4 步沿途一步不停机。
`t = 0` 时第 4 步才落 `accept`，前 4 个入口态 `g (t+1) / w (t+1) / b (t+1) / b (t+1)`
全在 `inr` 半边、非 `rej`，故 `NH 4` 对所有 `t` 成立。 -/
theorem zone_empty_nh (t : ℕ) (q : Q) :
    ZoneCtl.NH (ZoneCtl2.zoneTM2 t q) ((ZoneCtl2.zoneTM2 t q).init []) 4 := by
  have e0 : (ZoneCtl2.zoneTM2 t q).init [] = ⟨Sum.inr (.g (t + 1)), [], none, []⟩ :=
    ZoneCtl2.init_nil2 t q
  -- 第 1 步：`g (t+1)` 遇空白 → 写 false、进 `w`
  have e1 : (ZoneCtl2.zoneTM2 t q).run 1 ((ZoneCtl2.zoneTM2 t q).init [])
      = ⟨Sum.inr (.w (t + 1)), [some false], none, []⟩ := by
    rw [e0, ZoneCtl2.run_one]
    exact ZoneCtl2.g_blank_start t q t []
  have h1 : ZoneCtl.NH (ZoneCtl2.zoneTM2 t q) ((ZoneCtl2.zoneTM2 t q).init []) 1 :=
    ZoneCtl.NH.of_eq_not_halted e1
      (zone2_not_halted_inr t q (.w (t + 1)) (by simp) _ _ none)
  -- 第 2 步：`w` 再补一格、左行进 `b`
  have e2 : (ZoneCtl2.zoneTM2 t q).run 1 ⟨Sum.inr (.w (t + 1)), [some false], none, []⟩
      = ⟨Sum.inr (.b (t + 1)), [], some false, [some false]⟩ := by
    rw [ZoneCtl2.run_one]
    exact ZoneCtl2.w_step t q t (some false) []
  have h2 : ZoneCtl.NH (ZoneCtl2.zoneTM2 t q)
      ⟨Sum.inr (.w (t + 1)), [some false], none, []⟩ 1 :=
    ZoneCtl.NH.of_eq_not_halted e2
      (zone2_not_halted_inr t q (.b (t + 1)) (by simp) _ _ (some false))
  -- 第 3 步：`b` 左文空 → 左移一格（造空白）
  have e3 : (ZoneCtl2.zoneTM2 t q).run 1 ⟨Sum.inr (.b (t + 1)), [], some false, [some false]⟩
      = ⟨Sum.inr (.b (t + 1)), [], none, [some false, some false]⟩ := by
    rw [ZoneCtl2.run_one]
    exact ZoneCtl2.b_step_empty t q t false [some false]
  have h3 : ZoneCtl.NH (ZoneCtl2.zoneTM2 t q)
      ⟨Sum.inr (.b (t + 1)), [], some false, [some false]⟩ 1 :=
    ZoneCtl.NH.of_eq_not_halted e3
      (zone2_not_halted_inr t q (.b (t + 1)) (by simp) _ _ none)
  -- 第 4 步：碰到位置 `-1` 那格空白 → 落 `nx`（`t = 0` 时就是 accept）
  have h4 : ZoneCtl.NH (ZoneCtl2.zoneTM2 t q)
      ⟨Sum.inr (.b (t + 1)), [], none, [some false, some false]⟩ 1 :=
    ZoneCtl.NH.one (zone2_not_halted_inr t q (.b (t + 1)) (by simp) _ _ none)
  have hcat := ZoneCtl.NH.cat (ZoneCtl.NH.cat (ZoneCtl.NH.cat h1 e1 h2) e2 h3) e3 h4
  simpa using hcat

/-- 空输入 4 步的落点（与 `zone_empty_start` 同一事实，此处留一份便于阅读）。 -/
theorem zone_empty_lands (t : ℕ) (q : Q) :
    (ZoneCtl2.zoneTM2 t q).run 4 ((ZoneCtl2.zoneTM2 t q).init [])
      = EnumLoop.homeAt (nx q t) [false, false] :=
  ZoneCtl2.zone_empty_start t q

/-! ## 3. B 段：从 A 的落点形状（左文 `[none]`）起跑

`zone_empty_start` / `all_run` 都允许左底是 `[]` **或** `[none]`（`P₀` 参数），
而落点 `homeAt` 与 `P₀` 无关 —— 所以 A 段出口那种「位置 0 已有一格空白」的带子可以直接喂。 -/

/-- **`zone_run_from_home`**：`zoneTM2` 从 `⟨g (t+1), [none], some true, pack (1^(n-1))⟩`
（正是 `shiftOne` 的落点带子 + 状态重贴）跑 `2n+2tn+2t²+6t+4` 步，落 `homeAt (Sum.inl q) (0^m)`。 -/
theorem zone_run_from_home (t n : ℕ) (q : Q) (hn : 1 ≤ n) :
    (ZoneCtl2.zoneTM2 t q).run (2 * n + 2 * t * n + 2 * t * t + 6 * t + 4)
        ⟨Sum.inr (.g (t + 1)), [none], some true, PvsNP.Count.pack (List.replicate (n - 1) true)⟩
      = EnumLoop.homeAt (Sum.inl q) (List.replicate (n + 2 * (t + 1)) false) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := ZoneCtl2.all_run t (t + 1) (by omega) q true (List.replicate k true)
    [none] (Or.inr rfl)
  rw [List.length_replicate] at h
  have hc : 2 * (k + 1) + 2 * t * (k + 1) + 2 * t * t + 6 * t + 4
      = 2 * (t + 1) * (k + 1) + 2 * (t + 1) * (t + 1) + 2 * (t + 1) := by
    nlinarith
  rw [hc]
  simpa [Nat.succ_sub_one] using h

/-! ## 4. 两个接缝（0 步，只重贴状态那格） -/

omit [DecidableEq Q] in
/-- **A→B 接缝**：`shiftOne` 在 `1^n`（`n ≥ 1`）上的落点带子逐字是 `([none], some true, pack (1^(n-1)))`，
把状态换成 `Sum.inr (g (t+1))` 就是 B 段的起跑形 —— 带子不动，0 步。 -/
theorem seam_shift_zone (n : ℕ) (hn : 1 ≤ n) (q0 : Q) (t : ℕ) :
    (⟨Sum.inr (.g (t + 1)), [none], some true,
        PvsNP.Count.pack (List.replicate (n - 1) true)⟩ : Cfg (Q ⊕ WS) (Option Bool))
      = (⟨Sum.inr (.g (t + 1)),
          (EnumLoop.homeAt (Sum.inl q0) (List.replicate n true) :
            Cfg (Q ⊕ ShiftOne.WS) (Option Bool)).left,
          (EnumLoop.homeAt (Sum.inl q0) (List.replicate n true) :
            Cfg (Q ⊕ ShiftOne.WS) (Option Bool)).head,
          (EnumLoop.homeAt (Sum.inl q0) (List.replicate n true) :
            Cfg (Q ⊕ ShiftOne.WS) (Option Bool)).right⟩ : Cfg (Q ⊕ WS) (Option Bool)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [EnumLoop.homeAt, EnumLoop.homeT, PvsNP.Count.pack, List.replicate_succ]

omit [DecidableEq Q] in
/-- **B→C 接缝**：B 段落的 `homeAt (Sum.inl q) (0^m)`，把状态包成 `Sum.inl (Sum.inl q)`
（进枚举循环机的状态空间 `(Q⊕WS) ⊕ Fin 6`）就**等于** C 段的起跑形
`homeAt (Sum.inl (Sum.inl q)) (0^m)` —— 带子不动，0 步。 -/
theorem seam_zone_enum (m : ℕ) (q : Q) :
    (⟨Sum.inl (Sum.inl q),
        (EnumLoop.homeAt (Sum.inl q) (List.replicate m false) :
          Cfg (Q ⊕ WS) (Option Bool)).left,
        (EnumLoop.homeAt (Sum.inl q) (List.replicate m false) :
          Cfg (Q ⊕ WS) (Option Bool)).head,
        (EnumLoop.homeAt (Sum.inl q) (List.replicate m false) :
          Cfg (Q ⊕ WS) (Option Bool)).right⟩ : Cfg ((Q ⊕ WS) ⊕ Fin 6) (Option Bool))
      = EnumLoop.homeAt (Sum.inl (Sum.inl q)) (List.replicate m false) := by
  simpa [EnumLoop.homeAt_state_self] using
    (EnumLoop.homeAt_inl (Q := Q ⊕ WS) (Sum.inl q) (List.replicate m false)).symm

/-! ## 5. 全链 `chain_run` -/

/-- 全链总步数（A 段 + B 段；两个接缝各 0 步）。 -/
def chainSteps (n t : ℕ) : ℕ := (2 * n + 2) + (2 * n + 2 * t * n + 2 * t * t + 6 * t + 4)

/-- 总步数闭式：`4n + 2tn + 2t² + 6t + 6`。 -/
theorem chainSteps_eq (n t : ℕ) : chainSteps n t = 4 * n + 2 * t * n + 2 * t * t + 6 * t + 6 := by
  unfold chainSteps; ring

/-- **`chain_run`**：裸输入 `init (1^n)` 一路到枚举起跑的落点，逐字端点 + 总步数。

1. A 段（`shiftOneTM`）：`2n+2` 步，`init (1^n)` → `homeAt (Sum.inl q0) (1^n)`；
2. B 段（`zoneTM2`）：`2n+2tn+2t²+6t+4` 步，从 A 的落点带子（状态重贴，`seam_shift_zone`）
   → `homeAt (Sum.inl q) (0^m)`；
3. C 段入口：B 的落点带子 + 状态重贴（`seam_zone_enum`，0 步）**就是**枚举循环机的
   `homeAt (Sum.inl (Sum.inl q)) (0^m)`，即 `EnumLoop.loop_round` / `loop_*` 的起跑形。

总步数 `chainSteps n t = 4n + 2tn + 2t² + 6t + 6`（两接缝免费）。 -/
theorem chain_run (t n m : ℕ) (hn : 1 ≤ n) (hm : m = n + 2 * (t + 1)) (q0 q : Q) :
    ((ShiftOne.shiftOneTM q0).run (2 * n + 2)
        ((ShiftOne.shiftOneTM q0).init (List.replicate n true))
        = EnumLoop.homeAt (Sum.inl q0) (List.replicate n true))
    ∧ ((ZoneCtl2.zoneTM2 t q).run (2 * n + 2 * t * n + 2 * t * t + 6 * t + 4)
          ⟨Sum.inr (.g (t + 1)), [none], some true,
            PvsNP.Count.pack (List.replicate (n - 1) true)⟩
        = EnumLoop.homeAt (Sum.inl q) (List.replicate m false))
    ∧ ((⟨Sum.inl (Sum.inl q),
          (EnumLoop.homeAt (Sum.inl q) (List.replicate m false) :
            Cfg (Q ⊕ WS) (Option Bool)).left,
          (EnumLoop.homeAt (Sum.inl q) (List.replicate m false) :
            Cfg (Q ⊕ WS) (Option Bool)).head,
          (EnumLoop.homeAt (Sum.inl q) (List.replicate m false) :
            Cfg (Q ⊕ WS) (Option Bool)).right⟩ : Cfg ((Q ⊕ WS) ⊕ Fin 6) (Option Bool))
        = EnumLoop.homeAt (Sum.inl (Sum.inl q)) (List.replicate m false)) := by
  refine ⟨?_, ?_, seam_zone_enum m q⟩
  · have h := ShiftOne.shiftOne_run q0 (List.replicate n true)
    rwa [List.length_replicate] at h
  · rw [hm]
    exact zone_run_from_home t n q hn

/-- `chain_run` 的步数账（显式形式，供下游引用）。 -/
theorem chain_run_steps (t n m : ℕ) (hn : 1 ≤ n) (hm : m = n + 2 * (t + 1)) (q0 q : Q) :
    (∀ (_ : True),
      (ShiftOne.shiftOneTM q0).run (2 * n + 2)
          ((ShiftOne.shiftOneTM q0).init (List.replicate n true)
            : Cfg (Q ⊕ ShiftOne.WS) (Option Bool))
        = EnumLoop.homeAt (Sum.inl q0) (List.replicate n true))
    ∧ ((ZoneCtl2.zoneTM2 t q).run (2 * n + 2 * t * n + 2 * t * t + 6 * t + 4)
          ⟨Sum.inr (.g (t + 1)), [none], some true,
            PvsNP.Count.pack (List.replicate (n - 1) true)⟩
        = EnumLoop.homeAt (Sum.inl q) (List.replicate m false)) := by
  refine ⟨fun _ => ?_, ?_⟩
  · have h := ShiftOne.shiftOne_run q0 (List.replicate n true)
    rwa [List.length_replicate] at h
  · rw [hm]
    exact zone_run_from_home t n q hn

/-! ## 6. `decide` 小例 -/

/-- `n = 1`、`t = 0`、`q = ()`：A 段落点带子（`1^0` 右边为空）→ B 段 6 步 → `0^3`。 -/
example : ((ZoneCtl2.zoneTM2 0 (Q := Unit) ()).run 6
      ⟨Sum.inr (.g 1), [none], some true, []⟩
    : Cfg (Unit ⊕ WS) (Option Bool)) = EnumLoop.homeAt (Sum.inl ()) [false, false, false] := by
  decide

/-- `n = 1`、`t = 1`：B 段 `2+2+2+6+4 = 16` 步，落 `0^(1+4) = 0^5`。 -/
example : ((ZoneCtl2.zoneTM2 1 (Q := Unit) ()).run 16
      ⟨Sum.inr (.g 2), [none], some true, []⟩
    : Cfg (Unit ⊕ WS) (Option Bool)) = EnumLoop.homeAt (Sum.inl ()) [false, false, false, false, false] := by
  decide

end ChainWire
end PvsNP

#print axioms PvsNP.ChainWire.zone2_not_halted_inr
#print axioms PvsNP.ChainWire.zone_empty_nh
#print axioms PvsNP.ChainWire.zone_empty_lands
#print axioms PvsNP.ChainWire.zone_run_from_home
#print axioms PvsNP.ChainWire.seam_shift_zone
#print axioms PvsNP.ChainWire.seam_zone_enum
#print axioms PvsNP.ChainWire.chainSteps_eq
#print axioms PvsNP.ChainWire.chain_run
#print axioms PvsNP.ChainWire.chain_run_steps
