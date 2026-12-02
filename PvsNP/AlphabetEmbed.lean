/-
# L6z · 字母表统一：embed / lift 机

三套带子字母表并存：

* `Option V2Sym`（`TapeV2`：`d / hd / st` 带 `ℕ` 载荷，一格 = 一个数）
* `Option V3Sym`（`TapeV3`：`b x / sep / hd / start / endCfg / endSt`，一格 = k 位 + 定界）
* `Option LSym`（`TapeL5g`：`data / st` 带 `ℕ` 载荷 + 4 枚记号，一格 = 一个数）

本文件的结论分两层：

1. **字母表层**：`V3Sym` 能容纳 `LSym`（`b` 带 `ℕ` 载荷 + 5 枚零元构造子，
   用奇偶打包把 `data` / `st` 分开），存在单射 `embLSym`。所以「机器重标记」
   （`relabel`）在 `Γ` 层面永远可行：状态、步数、带面结构逐字不变。
2. **编码表层**：但 `encodeV2` / `encode`（LSym）的「一格 = 一个符号」与
   `encodeV3` 的「一格 = k+1 个符号」**长度就对不上**，故任何**逐符号**映射
   `f : V2Sym → V3Sym`（或 `LSym → V3Sym`）都不可能让两条编码串相等（k ≥ 1）。
   换言之：`δ` 重标记 ≠ 布局转换；后者要靠「格子展开」的转换器（本文件不做）。

判据：零 sorry / admit / 新 axiom / native_decide；
公理 ⊆ {propext, Classical.choice, Quot.sound}。
-/

import PvsNP.TuringMachine
import PvsNP.TapeL5g
import PvsNP.TapeV2
import PvsNP.TapeV3

namespace PvsNP
namespace AlphabetEmbed

open PvsNP.SimStepExact (XCfg)
open PvsNP.TapeL5g (LSym)
open PvsNP.TapeV2 (V2Sym)
open PvsNP.TapeV3 (V3Sym)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-! ## 1. `LSym` 嵌入 `V3Sym`（单射，奇偶打包） -/

/-- 符号嵌入。`V3Sym.b` 带 `ℕ` 载荷，故可用奇偶把两类载荷塞进同一构造子：

* `data n ↦ b (2n)`（偶）
* `st n   ↦ b (2n+1)`（奇）
* 四枚记号 ↦ 四枚不同的零元构造子（`endSt` 留空，不与结构桩冲突）。

注意：这只是**字母表**层面的单射，不承诺与 `encodeV3` 的位块布局逐字一致。 -/
def embLSym : LSym → V3Sym
  | .data n => .b (2 * n)
  | .st n => .b (2 * n + 1)
  | .markL => .sep
  | .markH => .hd
  | .markR => .start
  | .markS => .endCfg

theorem embLSym_injective : Function.Injective embLSym := by
  intro a b h
  cases a <;> cases b <;> simp_all [embLSym] <;> omega

/-- 嵌入不吞任何符号：不同输入给出不同 `V3Sym`（复述成可 `simp` 用的形式）。 -/
@[simp] theorem embLSym_eq_iff (a b : LSym) : embLSym a = embLSym b ↔ a = b :=
  ⟨fun h => embLSym_injective h, fun h => by rw [h]⟩

/-! ## 2. `V2Sym` → `V3Sym`：单射存在，但与布局不兼容 -/

/-- 逐符号映射（`Option` 形态，便于拼接 `Option.map`）：三类 `ℕ` 载荷用模 3 打包。

**但它不是布局转换**：见 §2.2 的长度障碍。 -/
def embV2Sym : V2Sym → Option V3Sym
  | .d n => some (.b (3 * n))
  | .hd n => some (.b (3 * n + 1))
  | .st n => some (.b (3 * n + 2))
  | .start => some .sep
  | .endCfg => some .hd
  | .endSt => some .start

theorem embV2Sym_injective : Function.Injective embV2Sym := by
  intro a b h
  cases a <;> cases b <;> simp_all [embV2Sym] <;> omega

/-! ## 2.1 `LSym` 与 `V3Sym` 的布局也接不上（同一长度障碍） -/

/-- **长度障碍（V2 vs V3）**：`encodeV2` 每格一个符号，`encodeV3` 每格 `k+1` 个；
对任意逐符号 `f`，两条串长度恒不等 ⇒ 不可能逐字相等（`k ≥ 1`）。 -/
theorem no_percell_v2_encoding (k : ℕ) (hk : 1 ≤ k) (f : V2Sym → V3Sym) (c : XCfg) :
    (PvsNP.TapeV2.encodeV2 c).map f ≠ PvsNP.TapeV3.encodeV3 k c := by
  intro h
  obtain ⟨L, h0, R, s⟩ := c
  have hlen : L.length + R.length + 5
      = 4 + (L.length + R.length + 2) * (k + 1) := by
    have hh := congrArg List.length h
    rw [List.length_map, TapeV2.encodeV2_length, TapeV3.encodeV3_length] at hh
    exact hh
  have hk2 : 2 ≤ k + 1 := by omega
  have hge : 2 * (L.length + R.length + 2) ≤ (L.length + R.length + 2) * (k + 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hk2
  omega

/-- **长度障碍（LSym vs V3）**：`LSym` 布局 6 枚固定记号、每格 1 符号；
`encodeV3` 每格 `k+1`，`k ≥ 1` 时长度恒更大 ⇒ 逐符号映射不可能对齐。 -/
theorem no_percell_lsym_encoding (k : ℕ) (hk : 1 ≤ k) (f : LSym → V3Sym) (c : XCfg) :
    (PvsNP.TapeL5g.encode c).map f ≠ PvsNP.TapeV3.encodeV3 k c := by
  intro h
  obtain ⟨L, h0, R, s⟩ := c
  have hlen : L.length + R.length + 6
      = 4 + (L.length + R.length + 2) * (k + 1) := by
    have hh := congrArg List.length h
    rw [List.length_map, TapeL5g.encode_length, TapeV3.encodeV3_length] at hh
    exact hh
  have hk2 : 2 ≤ k + 1 := by omega
  have hge : 2 * (L.length + R.length + 2) ≤ (L.length + R.length + 2) * (k + 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hk2
  omega

/-! ## 3. 提升机：`δ` 重标记（带子不动、状态不动、步数不变）

真正的重标记需要一对「嵌入 + 回缩」：`f : Γ → Γ'` 单射、`g : Γ' → Γ` 且
`g ∘ f = id`。`δ' q γ' = M.δ q (g γ')` 再套 `f`；因为带面上出现的符号恒在
`f` 的像里，`g` 只在这部分被查询，信息不丢。 -/

namespace TM

variable {Q Γ Γ' : Type} [DecidableEq Q]

/-- 符号重标记：`δ` 的输入经回缩 `g` 拉回原字母表，输出套 `f`；状态与方向原样。
**不改带子、不改状态、不改步数。** -/
def relabel (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) : TM Q Γ' where
  start := M.start
  accept := M.accept
  reject := M.reject
  blank := f M.blank
  inp := fun b => f (M.inp b)
  δ := fun q γ' =>
    let (q', γ'', d) := M.δ q (g γ')
    (q', f γ'', d)

/-- 配置逐格套 `f`（状态不动）。 -/
def mapCfg (f : Γ → Γ') (c : Cfg Q Γ) : Cfg Q Γ' :=
  ⟨c.state, c.left.map f, f c.head, c.right.map f⟩

theorem halted_mapCfg (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) (c : Cfg Q Γ) :
    (relabel f g M).halted (mapCfg f c) ↔ M.halted c := by
  simp [TM.halted, mapCfg, relabel]

theorem move_mapCfg (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) :
    TM.move (M := relabel f g M) s (l.map f) (f a) (r.map f) d
      = mapCfg f (TM.move (M := M) s l a r d) := by
  cases d with
  | stay => rfl
  | left =>
      cases l with
      | nil => rfl
      | cons b l' => rfl
  | right =>
      cases r with
      | nil => rfl
      | cons b r' => rfl

/-- 一步交换图：重标记机走一步 = 原机走一步再套 `mapCfg f`（需回缩律）。 -/
theorem step_relabel (f : Γ → Γ') (g : Γ' → Γ)
    (hgf : ∀ γ, g (f γ) = γ) (M : TM Q Γ) (c : Cfg Q Γ) :
    (relabel f g M).step (mapCfg f c) = mapCfg f (M.step c) := by
  by_cases h : M.halted c
  · rw [TM.step_of_halted (M := relabel f g M) ((halted_mapCfg f g M c).mpr h),
        TM.step_of_halted (M := M) h]
  · obtain ⟨q, L, a0, R⟩ := c
    have h' : ¬ (relabel f g M).halted (mapCfg f ⟨q, L, a0, R⟩) :=
      fun hc => h ((halted_mapCfg f g M ⟨q, L, a0, R⟩).mp hc)
    simp only [TM.step]
    rw [ite_eq_right h', ite_eq_right h]
    simp only [mapCfg, relabel, hgf]
    exact move_mapCfg f g M (M.δ q a0).1 L (M.δ q a0).2.1 R (M.δ q a0).2.2

/-- **主定理**：同输入、同步数，配置只差逐格 `f`。 -/
theorem relabel_run (f : Γ → Γ') (g : Γ' → Γ)
    (hgf : ∀ γ, g (f γ) = γ) (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    (relabel f g M).run n (mapCfg f c) = mapCfg f (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      show (relabel f g M).run n ((relabel f g M).step (mapCfg f c)) = _
      rw [step_relabel f g hgf]
      exact ih (M.step c)

theorem relabel_init (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) (x : List Bool) :
    (relabel f g M).init x = mapCfg f (M.init x) := by
  cases x with
  | nil => rfl
  | cons b bs => simp [TM.init, mapCfg, relabel, List.map_map]

/-- 接受性只依赖状态 ⇒ 重标记不改变语言。 -/
theorem relabel_acceptsAt (f : Γ → Γ') (g : Γ' → Γ)
    (hgf : ∀ γ, g (f γ) = γ) (M : TM Q Γ) (x : List Bool) (t : ℕ) :
    (relabel f g M).acceptsAt x t ↔ M.acceptsAt x t := by
  unfold TM.acceptsAt
  rw [relabel_init, relabel_run f g hgf]
  simp [mapCfg, relabel]

/-- 结构保持：起止状态逐字不变（重标记只动字母表）。 -/
theorem relabel_wf (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) :
    (relabel f g M).start = M.start ∧ (relabel f g M).accept = M.accept ∧
      (relabel f g M).reject = M.reject := ⟨rfl, rfl, rfl⟩

/-- **边界前提**：`f` 单射 ⇒ 配置映射单射（回缩律 `g ∘ f = id` 已保证可逆）；
若 `f` 不单射，带面信息在 `mapCfg` 里就合并了。 -/
theorem relabel_inj (f : Γ → Γ') (hf : Function.Injective f) :
    Function.Injective (mapCfg (Q := Q) (Γ := Γ) (Γ' := Γ') f) := by
  intro c1 c2 h
  obtain ⟨s1, l1, a1, r1⟩ := c1
  obtain ⟨s2, l2, a2, r2⟩ := c2
  simp only [mapCfg, Cfg.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain rfl : s1 = s2 := h1
  obtain rfl : l1 = l2 := List.map_injective_iff.mpr hf h2
  obtain rfl : r1 = r2 := List.map_injective_iff.mpr hf h4
  obtain rfl : a1 = a2 := hf h3
  rfl

end TM

/-! ## 4. 落到真字母表：`Option LSym → Option V3Sym` -/

/-- `Option.map embLSym`：`none ↦ none`（空白保持），`some` 走单射。 -/
def liftSym : Option LSym → Option V3Sym := Option.map embLSym

theorem liftSym_none : liftSym none = none := rfl

theorem liftSym_injective : Function.Injective liftSym := by
  intro a b h
  cases a with
  | none => cases b with
    | none => rfl
    | some y => simp [liftSym] at h
  | some x => cases b with
    | none => simp [liftSym] at h
    | some y => simp only [liftSym, Option.map_some, Option.some.injEq] at h; rw [embLSym_injective h]

/-- 回缩：把 V3 符号拉回 `LSym`（只保证在 `embLSym` 的像上正确）。 -/
def embLSym_symm : V3Sym → Option LSym
  | .b m => if m % 2 = 0 then some (.data (m / 2)) else some (.st (m / 2))
  | .sep => some .markL
  | .hd => some .markH
  | .start => some .markR
  | .endCfg => some .markS
  | .endSt => none

theorem embLSym_symm_left (s : LSym) : embLSym_symm (embLSym s) = some s := by
  cases s <;> simp [embLSym, embLSym_symm, Nat.mul_mod, Nat.add_mod] <;> omega

/-- `Option` 层回缩（`none` 只对应 `none`）。 -/
def liftSymRetr : Option V3Sym → Option LSym
  | none => none
  | some s => embLSym_symm s

theorem liftSymRetr_left (x : Option LSym) : liftSymRetr (liftSym x) = x := by
  cases x with
  | none => rfl
  | some s => simp [liftSym, liftSymRetr, embLSym_symm_left]

/-- 把任意 `TM Q (Option LSym)` 提升成 `TM Q (Option V3Sym)`：
`δ` 重标记、状态/步数/带面结构逐字不变。 -/
def liftTM {Q : Type} [DecidableEq Q] (M : TM Q (Option LSym)) : TM Q (Option V3Sym) :=
  TM.relabel liftSym liftSymRetr M

/-- 提升机同步数模拟：`run` 只差逐格 `liftSym`。 -/
theorem liftTM_run {Q : Type} [DecidableEq Q] (M : TM Q (Option LSym))
    (n : ℕ) (c : Cfg Q (Option LSym)) :
    (liftTM M).run n (TM.mapCfg liftSym c) = TM.mapCfg liftSym (M.run n c) :=
  TM.relabel_run liftSym liftSymRetr liftSymRetr_left M n c

end AlphabetEmbed
end PvsNP
