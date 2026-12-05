/-
  PvsNP/HakenBipolar.lean — 双极限制（真/假都删文字）下的**精确**宽度恒等式

  背景：`HakenOneShotJoint` 的死路是「只许赋真」（`PinOnlyTrueOn`）——赋真会占洞，
  `hs`（可用洞表）跟着掉，和 `hs ≥ n/4` 撞。双极限制允许给洞赋 `false`（「这只鸽子
  不在这个洞」），`false` 不占洞，`hs` 不变，但同样把鸽子子句里的文字删掉。

  本文件只做**逐句宽度**这一件（不碰联合存在性、不碰反驳树、不碰证明宽度）：
    §1  `restrictClause ρ (pigeonClause n p)` 的宽度 = `n - #已赋值洞`
        （`#已赋值洞` 数的是 `ρ (phpVar p h) ≠ none` 的 `h < n`，真/假一律算）。
    §2  洞子句版：宽 = `2 - #已赋值文字`（`p ≠ q`，否则两个文字同变元、宽本来就 1）。
    §3  `assignedPigeon` / `NoPigeonOver`：每只鸽子被赋值的洞数上界 ⇒ 未钉鸽子的
        残余子句还有多宽：`NoPigeonOver ρ n (n-k) ⇒ k ≤ 宽度`。
    §4  `n = 8` 具体读数：钉 1 只真（两版共有）+ 另 1 只 3 个洞赋 `false`
        ⇒ `hs` 长度不变（7 → 7），该鸽子子句宽度 8 → 5。

  口径：`clauseWidth` 来自 `ResolutionWidth`（不同变元个数），`restrictClause` 来自
  `ResolutionRestriction`（`ρ l.1 = none` 才保留）。两者都是既有定义，本文件不改。
  零 `sorry` / `admit` / 新 `axiom`；只写本文件，只读 import `PHPRestriction` /
  `RestrictRefutation`。
-/
import PvsNP.PHPRestriction
import PvsNP.RestrictRefutation

namespace PvsNP.HakenBipolar

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionRestriction (restrictClause)
open PvsNP.ResolutionWidth (clauseWidth clauseVars)

abbrev Assignment := ℕ → Option Bool

/-! ## §1 鸽子子句的精确宽度 -/

/-- 鸽子 `p` 在 `h < n` 这 `n` 个洞里**被赋值**（真或假）的个数。 -/
def assignedPigeon (ρ : Assignment) (n p : ℕ) : ℕ :=
  ((List.range n).filter (fun h => !(ρ (phpVar p h)).isNone)).length

/-- 「鸽子 `p` 在洞 `h` 上被赋值」这一原子命题（给 §3 的文档用）。 -/
def assignedHole (ρ : Assignment) (p h : ℕ) : Prop := ρ (phpVar p h) ≠ none

/-- 辅助：对任意洞表 `l`，收缩 `l.map (phpVar p ·, true)` 等于先滤掉已赋值洞再映射。 -/
lemma restrict_map_pigeonAux (ρ : Assignment) (p : ℕ) (l : List ℕ) :
    restrictClause ρ (l.map (fun h => (phpVar p h, true)))
      = (l.filter (fun h => (ρ (phpVar p h)).isNone)).map
          (fun h => (phpVar p h, true)) := by
  induction l with
  | nil => rfl
  | cons h t ih =>
      have ih' : List.filter (fun l => (ρ l.1).isNone)
            (List.map (fun h => (phpVar p h, true)) t)
          = List.map (fun h => (phpVar p h, true))
              (List.filter (fun h => (ρ (phpVar p h)).isNone) t) := by
        simpa only [restrictClause] using ih
      simp only [List.map_cons, List.filter_cons, restrictClause, List.filter_cons]
      by_cases hh : (ρ (phpVar p h)).isNone
      · simp [hh, ih']
      · simp [hh, ih']

/-- 收缩后的鸽子子句 = `h` 未被赋值的那些文字，按 `h` 顺序排列。 -/
lemma restrictClause_pigeonClause (ρ : Assignment) (n p : ℕ) :
    restrictClause ρ (pigeonClause n p)
      = ((List.range n).filter (fun h => (ρ (phpVar p h)).isNone)).map
          (fun h => (phpVar p h, true)) := by
  unfold pigeonClause
  exact restrict_map_pigeonAux ρ p (List.range n)

/-- 该列表的所有变元两两不同，故宽度 = 长度。 -/
lemma clauseWidth_pigeonRestrict (ρ : Assignment) (n p : ℕ) :
    clauseWidth
        (((List.range n).filter (fun h => (ρ (phpVar p h)).isNone)).map
          (fun h => (phpVar p h, true)))
      = ((List.range n).filter (fun h => (ρ (phpVar p h)).isNone)).length := by
  have hinj : Function.Injective (fun h : ℕ => phpVar p h) :=
    fun a b hab => (phpVar_inj hab).2
  have hnd : ((List.range n).filter (fun h => (ρ (phpVar p h)).isNone)).Nodup :=
    List.Nodup.filter _ (List.nodup_range)
  have hmap : List.map (fun l : Lit => l.1)
        (List.map (fun h => (phpVar p h, true))
          ((List.range n).filter (fun h => (ρ (phpVar p h)).isNone)))
      = List.map (fun h => phpVar p h)
          ((List.range n).filter (fun h => (ρ (phpVar p h)).isNone)) := by
    induction (List.range n).filter (fun h => (ρ (phpVar p h)).isNone) with
    | nil => rfl
    | cons a t ih => simp [ih]
  unfold clauseWidth clauseVars
  rw [hmap]
  simpa [List.length_map] using
    List.toFinset_card_of_nodup (List.Nodup.map hinj hnd)

/-- **主恒等式（鸽子子句）**：
    `width (ρ ↾ 鸽子 p) = n - #{h < n | ρ(phpVar p h) ≠ none}`。
    `true` / `false` 都是赋值，都把文字删掉；没有对 `p` 的范围要求。 -/
theorem pigeonClause_width_eq (ρ : Assignment) (n p : ℕ) :
    clauseWidth (restrictClause ρ (pigeonClause n p)) = n - assignedPigeon ρ n p := by
  rw [restrictClause_pigeonClause, clauseWidth_pigeonRestrict]
  unfold assignedPigeon
  have hsplit := List.length_eq_length_filter_add (l := List.range n)
    (f := fun h => (ρ (phpVar p h)).isNone)
  simp only [List.length_range] at hsplit
  omega

/-- 直接推论：收缩后的鸽子子句不会比原句宽。 -/
theorem pigeonClause_width_le (ρ : Assignment) (n p : ℕ) :
    clauseWidth (restrictClause ρ (pigeonClause n p)) ≤ n := by
  rw [pigeonClause_width_eq]
  omega

/-- 全部洞都被赋值的鸽子，其「至少一个洞」子句收缩成空句（宽 0）。 -/
theorem pigeonClause_width_zero_of_fullyAssigned (ρ : Assignment) (n p : ℕ)
    (h : assignedPigeon ρ n p = n) :
    clauseWidth (restrictClause ρ (pigeonClause n p)) = 0 := by
  rw [pigeonClause_width_eq, h, Nat.sub_self]

/-! ## §2 洞子句的精确宽度 -/

/-- 洞子句两个文字里被赋值的个数。 -/
def holeAssigned (ρ : Assignment) (p q h : ℕ) : ℕ :=
  List.countP (fun l => !(ρ l.1).isNone) (holeClause p q h)

/-- **主恒等式（洞子句）**：`p ≠ q` 时两个文字变元不同，
    `width = 2 - #已赋值文字`（两文字都删 ⇒ 空句宽 0）。 -/
theorem holeClause_width_eq (ρ : Assignment) {p q h : ℕ} (hpq : p ≠ q) :
    clauseWidth (restrictClause ρ (holeClause p q h)) = 2 - holeAssigned ρ p q h := by
  have hne : phpVar p h ≠ phpVar q h := fun he => hpq (phpVar_inj he).1
  unfold holeAssigned holeClause
  cases h1 : ρ (phpVar p h) with
  | none =>
      cases h2 : ρ (phpVar q h) with
      | none =>
          simp [restrictClause, clauseWidth, clauseVars, h1, h2, hne]
      | some b =>
          simp [restrictClause, clauseWidth, clauseVars, h1, h2]
  | some b =>
      cases h2 : ρ (phpVar q h) with
      | none =>
          simp [restrictClause, clauseWidth, clauseVars, h1, h2]
      | some c =>
          simp [restrictClause, clauseWidth, clauseVars, h1, h2]

/-- 洞子句的宽度只会是 0、1、2 之一。 -/
theorem holeClause_width_le_two (ρ : Assignment) {p q h : ℕ} (hpq : p ≠ q) :
    clauseWidth (restrictClause ρ (holeClause p q h)) ≤ 2 := by
  rw [holeClause_width_eq ρ hpq]
  omega

/-! ## §3 `NoPigeonOver`：每只鸽子被赋值洞数的上界 ⇒ 残余宽度下界 -/

/-- **没有鸽子被赋值超过 `m` 个洞**（对所有 `p < n+1`）。双极语境下 `m = n-k`
    就是「每只鸽子至少还有 `k` 个洞没被碰过」。 -/
def NoPigeonOver (ρ : Assignment) (n m : ℕ) : Prop :=
  ∀ p, p < n + 1 → assignedPigeon ρ n p ≤ m

/-- 若每只鸽子最多被赋值 `n-k` 个洞，则任意鸽子（`p < n+1`）的残余子句宽 ≥ `k`。 -/
theorem NoPigeonOver_width_ge {ρ : Assignment} {n m p k : ℕ}
    (hm : m = n - k) (hk : k ≤ n) (hp : p < n + 1) (h : NoPigeonOver ρ n m) :
    k ≤ clauseWidth (restrictClause ρ (pigeonClause n p)) := by
  rw [pigeonClause_width_eq]
  unfold NoPigeonOver at h
  have hb := h p hp
  rw [hm] at hb
  omega

/-- 特例：「未钉的鸽子」——一个洞都没被赋值 ⇒ 宽度仍是满的 `n`。 -/
theorem unpinned_width_eq (ρ : Assignment) (n p : ℕ)
    (h : assignedPigeon ρ n p = 0) :
    clauseWidth (restrictClause ρ (pigeonClause n p)) = n := by
  rw [pigeonClause_width_eq, h, Nat.sub_zero]

/-! ## §4 `n = 8` 具体读数：`hs` 不变，宽度 8 → 5 -/

/-- 洞 `h < n` 被某只 `p < n+1` 的鸽子**赋真**占住（本地镜像 `PHPRestrictBridge.hs`
    的口径：只有 `some true` 算占洞，`some false` 不占）。 -/
def occupiedHole (ρ : Assignment) (n h : ℕ) : Bool :=
  (List.range (n + 1)).any (fun p => decide (ρ (phpVar p h) = some true))

/-- 可用洞表 `hs`：`h < n` 且没被任何鸽子赋真占住。 -/
def liveHoles (ρ : Assignment) (n : ℕ) : List ℕ :=
  (List.range n).filter (fun h => !occupiedHole ρ n h)

/-- 基线：只钉 1 只真（鸽子 0 → 洞 0）。 -/
def ρ8base : Assignment := fun v =>
  if v = phpVar 0 0 then some true else none

/-- 双极：再给鸽子 1 的洞 0、1、2 各赋 `false`（不占洞）。 -/
def ρ8 : Assignment := fun v =>
  if v = phpVar 0 0 then some true
  else if v = phpVar 1 0 then some false
  else if v = phpVar 1 1 then some false
  else if v = phpVar 1 2 then some false
  else none

-- 鸽子 1 的原始子句：8 个文字、宽 8。
#eval clauseWidth (pigeonClause 8 1)
-- 基线（未碰鸽子 1）：宽仍是 8。
#eval clauseWidth (restrictClause ρ8base (pigeonClause 8 1))
-- 双极后：3 个洞赋 false ⇒ 宽 8 - 3 = 5（原始句长不变，仍是 8）。
#eval (clauseWidth (restrictClause ρ8 (pigeonClause 8 1)),
       (restrictClause ρ8 (pigeonClause 8 1)).length,
       assignedPigeon ρ8 8 1)
-- `hs` 长度：基线 7（洞 0 被真钉占），双极后仍 7（false 不占洞）。
#eval ((liveHoles ρ8base 8).length, (liveHoles ρ8 8).length)

/-- 机检：`hs` 长度确实不变。 -/
example : (liveHoles ρ8base 8).length = (liveHoles ρ8 8).length := by decide

/-- 机检：宽度确实从 8 降到 5。 -/
example : clauseWidth (restrictClause ρ8base (pigeonClause 8 1)) = 8 ∧
    clauseWidth (restrictClause ρ8 (pigeonClause 8 1)) = 5 := by decide

/-- 机检：恒等式在 `n = 8` 的两个具体行上成立（不是空真）。 -/
example : clauseWidth (restrictClause ρ8 (pigeonClause 8 1)) = 8 - assignedPigeon ρ8 8 1 :=
  pigeonClause_width_eq ρ8 8 1

/-- 机检：`NoPigeonOver` 接口在 `n = 8, k = 5` 上给出真实的宽度下界。 -/
example : 5 ≤ clauseWidth (restrictClause ρ8 (pigeonClause 8 1)) := by
  have h : NoPigeonOver ρ8 8 (8 - 5) := by
    intro p hp
    interval_cases p <;> decide
  exact NoPigeonOver_width_ge (ρ := ρ8) (n := 8) (m := 3) (p := 1) (k := 5)
    rfl (by norm_num) (by norm_num) h

end PvsNP.HakenBipolar
