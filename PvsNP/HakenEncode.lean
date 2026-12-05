/-
  PvsNP/HakenEncode.lean — Haken 路线的 G-enc：把 `php n` 的宽子句编码成
  `HakenSurvival.Clause v` 的有限集，并把 `haken_counting_kills` 直接喂给它

  `HakenStep.haken_counting_kills` 的输入是抽象的 `Finset (HakenSurvival.Clause v)`。
  `HakenStep` §10 把「把它用到 `php n` 上」登记成缺口 G-enc。本文件补这块：

  * 变量数取 `vOf n = (n+1)^2`。**不是** `(n+1)·n`：`phpVar = Nat.pair` 二次增长，
    具体 `phpVar 2 1 = 7 > 6 = 3·2`（§1）；`phpVar_lt_sq` 证 `p,h ≤ n ⇒ phpVar p h < (n+1)^2`。
  * 通用编码 `encClause`：任意子句 `l : List Lit`（变元全 `< v`、变元列表无重复）
    编成 `HakenSurvival.Clause v`，且 **`w = l.length` 按定义成立**。
  * 鸽子子句直接编码 `encPigeon n p hp`（`hp : p ≤ n`），`w = n`，与 `length`、
    `clauseWidth (pigeonClause n p)` 都相等。
  * `card_wideClauses`：编码集 `wideClauses n` 去重后 card = `n+1`；
    `count_php_wide_exact`/`nodup_pigeonClauses` 给原始列表无重复的精确关系；
    `mem_php_wide_iff`：`3 ≤ W ≤ n` 时 `php n` 的宽子句恰是 `n+1` 条鸽子子句。
  * `haken_kills_wide`：`W ≤ n` 且 `|wideClauses n|·(2/3)^W < 1` ⇒ 存在
    `ρ : Fin (vOf n) → RV` 杀死编码集每一条；`haken_kills_wide_card` 是 `card = n+1` 的常数版。
  * 非空实例：`n = 4` 时 `5·(2/3)^4 = 80/81 < 1` 真给出 `ρ`；`n = 3` 时 `32/27 > 1` 不适用。

  没做的：G-trans（`Fin v → RV` 翻回 `Partial = ℕ → Option Bool` 并证存活一致）；
  G-iter（残余 `php k` 与 `restrictCNF ρ (php n)` 逐字对接）。重言式子句（`x ∨ ¬x`）
  不进 `HakenSurvival.Clause`，`php n` 的自然子句不需要。
  零 `sorry` / 零 `admit` / 零新增 `axiom`；只 import，不改既有文件。
-/

import PvsNP.HakenStep
import PvsNP.HakenSurvival
import PvsNP.ResolutionWidth

set_option linter.unusedVariables false

namespace PvsNP.HakenEncode

open PvsNP.ProofAnalysis PvsNP.PHP
open PvsNP.HakenSurvival (RV survives)

/-! ## §1 变量上界 `vOf n = (n+1)^2` 与越界字面量 -/

/-- 编码使用的变量总数上界：`(n+1)^2`。 -/
def vOf (n : ℕ) : ℕ := (n + 1) ^ 2

/-- **越界引理（核心计数）**：`p,h ≤ n` 时 `phpVar p h < (n+1)^2`。
    `Nat.pair` 的两个分支都 ≤ `n²+2n < (n+1)²`。 -/
theorem phpVar_lt_sq {p h n : ℕ} (hp : p ≤ n) (hh : h ≤ n) :
    phpVar p h < (n + 1) ^ 2 := by
  unfold phpVar Nat.pair
  split_ifs with h
  · nlinarith
  · nlinarith

/-- 鸽子子句/洞子句里的变元界：`p < n+1`、`h < n` ⇒ `phpVar p h < vOf n`。 -/
theorem phpVar_lt_vOf {p h n : ℕ} (hp : p < n + 1) (hh : h < n) :
    phpVar p h < vOf n := by
  rw [vOf]
  exact phpVar_lt_sq (by omega) hh.le

/-- **为说明为什么不能取 `(n+1)·n`**：`phpVar 2 1 = 7`，而 `(2+1)·2 = 6`。 -/
theorem pair_two_one : phpVar 2 1 = 7 := by
  simp [phpVar, Nat.pair]

/-- 同一个 `≠` 的算术面：`6 < 7`，故 `(n+1)·n` 上界在 `n = 2` 就已越界。 -/
theorem six_lt_seven : (2 + 1) * 2 < phpVar 2 1 := by
  rw [pair_two_one]; norm_num

/-! ## §2 通用编码：任意（互异变量的）子句 → `HakenSurvival.Clause v` -/

/-- 把字面量表 `l` 编成 `HakenSurvival.Clause v`：
    `w = l.length`（**定义上**宽度 = 子句长度），
    需要每个字面量变元 `< v`（`hlt`）与变元列表无重复（`hnd`）。 -/
def encClause (v : ℕ) (l : List Lit) (hlt : ∀ x ∈ l, x.1 < v)
    (hnd : (l.map (fun x => x.1)).Nodup) : HakenSurvival.Clause v :=
  { w := l.length
    vars := fun i => ⟨(l.get i).1, hlt _ (List.get_mem l i)⟩
    inj := by
      intro i j hij
      have hij' : (⟨(l.get i).1, hlt _ (List.get_mem l i)⟩ : Fin v) =
          ⟨(l.get j).1, hlt _ (List.get_mem l j)⟩ := hij
      have hv : (l.get i).1 = (l.get j).1 := congrArg Fin.val hij'
      have e1 : (l.map (fun x => x.1))[i.val]'(by simp) = (l.get i).1 := by
        rw [List.getElem_map]; rfl
      have e2 : (l.map (fun x => x.1))[j.val]'(by simp) = (l.get j).1 := by
        rw [List.getElem_map]; rfl
      have key : i.val = j.val := by
        have h0 : (l.map (fun x => x.1))[i.val]'(by simp) =
            (l.map (fun x => x.1))[j.val]'(by simp) := by
          rw [e1, e2, hv]
        exact (hnd.getElem_inj_iff).1 h0
      exact Fin.ext key
    pol := fun i => (l.get i).2 }

/-- **宽度保持（通用版）**：`encClause` 的 `w` 就是子句长度，按定义相等。 -/
theorem encClause_w (v : ℕ) (l : List Lit) (hlt : ∀ x ∈ l, x.1 < v)
    (hnd : (l.map (fun x => x.1)).Nodup) :
    (encClause v l hlt hnd).w = l.length := rfl

/-! ## §3 鸽子子句的编码（`php n` 的宽子句） -/

/-- 鸽子子句 `pigeonClause n p`（`n` 个正文字、`n` 个互异变元）的直接编码。 -/
def encPigeon (n p : ℕ) (hp : p ≤ n) : HakenSurvival.Clause (vOf n) :=
  { w := n
    vars := fun i => ⟨phpVar p i.val, phpVar_lt_sq hp (le_of_lt i.isLt)⟩
    inj := by
      intro i j hij
      have hij' : (⟨phpVar p i.val, phpVar_lt_sq hp (le_of_lt i.isLt)⟩ : Fin (vOf n)) =
          ⟨phpVar p j.val, phpVar_lt_sq hp (le_of_lt j.isLt)⟩ := hij
      exact Fin.ext (phpVar_inj (congrArg Fin.val hij')).2
    pol := fun _ => true }

/-- 编码后宽度 = `n`（鸽子子句的字面量个数，也等于变元个数）。 -/
theorem encPigeon_w (n p : ℕ) (hp : p ≤ n) : (encPigeon n p hp).w = n := rfl

/-- **宽度 / 长度一致**：`Clause.w = (pigeonClause n p).length`。 -/
theorem encPigeon_w_eq_length (n p : ℕ) (hp : p ≤ n) :
    (encPigeon n p hp).w = (pigeonClause n p).length := by
  rw [encPigeon_w, pigeonClause]
  simp

/-- **宽度 / 子句宽度一致**：`Clause.w = clauseWidth (pigeonClause n p)`。 -/
theorem encPigeon_w_eq_clauseWidth (n p : ℕ) (hp : p ≤ n) :
    (encPigeon n p hp).w = PvsNP.ResolutionWidth.clauseWidth (pigeonClause n p) := by
  rw [PvsNP.ResolutionWidth.pigeonClause_width, encPigeon_w]

/-- 从编码子句里读回鸽子编号（`w = 0` 时定义为 `0`，只用于把「同一编码」映回 `p`）。 -/
noncomputable def decodeP (n : ℕ) (c : HakenSurvival.Clause (vOf n)) : ℕ :=
  if h : 0 < c.w then (c.vars ⟨0, h⟩).val else 0

theorem decodeP_encPigeon {n p : ℕ} (hp : p ≤ n) (hn : 0 < n) :
    decodeP n (encPigeon n p hp) = phpVar p 0 := by
  unfold decodeP
  split_ifs with h
  · rfl
  · exact absurd (show 0 < (encPigeon n p hp).w from by rw [encPigeon_w]; exact hn) h

/-- **编码是单射**（同一 `n`、`p ≤ n`）：`decodeP` 从 `vars 0` 读回 `phpVar p 0`。 -/
theorem encPigeon_inj {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n)
    (h : encPigeon n p hp = encPigeon n q hq) : p = q := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · omega
  · have hd := congrArg (decodeP n) h
    rw [decodeP_encPigeon hp hn, decodeP_encPigeon hq hn] at hd
    exact (phpVar_inj hd).1

/-! ## §4 `wideClauses n`：`php n` 的 `n+1` 条宽子句 -/

/-- `php n` 的宽子句集合：`n+1` 条鸽子子句（宽 `n`）。 -/
noncomputable def wideClauses (n : ℕ) : Finset (HakenSurvival.Clause (vOf n)) := by
  classical
  exact (Finset.univ : Finset (Fin (n + 1))).image
    (fun i => encPigeon n i.val (Nat.lt_succ_iff.mp i.isLt))

/-- **card = 宽子句数**：编码集去重后恰好 `n+1` 条。 -/
theorem card_wideClauses (n : ℕ) : (wideClauses n).card = n + 1 := by
  classical
  rw [wideClauses, Finset.card_image_of_injOn]
  · simp
  · intro i _ j _ hij
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    · have hd := congrArg (decodeP n) hij
      rw [decodeP_encPigeon (Nat.lt_succ_iff.mp i.isLt) hn,
        decodeP_encPigeon (Nat.lt_succ_iff.mp j.isLt) hn] at hd
      exact Fin.ext (phpVar_inj hd).1

/-- `wideClauses n` 里的元素都是某个显式 `encPigeon n p`。 -/
theorem exists_encPigeon_of_mem {n : ℕ} {c : HakenSurvival.Clause (vOf n)}
    (hc : c ∈ wideClauses n) :
    ∃ (p : ℕ) (hp : p < n + 1), encPigeon n p (Nat.lt_succ_iff.mp hp) = c := by
  classical
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
  exact ⟨i.val, i.isLt, rfl⟩

/-- **宽度下界**：`W ≤ n` 时编码集每条子句宽 ≥ `W`。 -/
theorem wideClauses_width {n W : ℕ} (hW : W ≤ n) :
    ∀ c ∈ wideClauses n, W ≤ c.w := by
  intro c hc
  obtain ⟨p, hp, rfl⟩ := exists_encPigeon_of_mem hc
  show W ≤ (encPigeon n p (Nat.lt_succ_iff.mp hp)).w
  rw [encPigeon_w]
  exact hW

/-! ## §5 主结果：把 `haken_counting_kills` 直接喂给编码集 -/

/-- **`haken_counting_kills` 的编码版**：若 `W ≤ n` 且编码集基数满足
    `|wideClauses n|·(2/3)^W < 1`，则存在 `ρ : Fin (vOf n) → RV`
    把编码集里每条子句都打死（`¬ survives ρ c`）。 -/
theorem haken_kills_wide {n W : ℕ} (hW : W ≤ n)
    (hsmall : ((wideClauses n).card : ℚ) * (2 / 3) ^ W < 1) :
    ∃ ρ : Fin (vOf n) → RV, ∀ c ∈ wideClauses n, ¬ survives ρ c :=
  PvsNP.HakenStep.haken_counting_kills (wideClauses n) (wideClauses_width hW) hsmall

/-- 常数版：`|wideClauses n| = n+1` 代入后的收口。 -/
theorem haken_kills_wide_card {n W : ℕ} (hW : W ≤ n)
    (hsmall : ((n : ℚ) + 1) * (2 / 3) ^ W < 1) :
    ∃ ρ : Fin (vOf n) → RV, ∀ c ∈ wideClauses n, ¬ survives ρ c := by
  refine haken_kills_wide hW ?_
  rw [card_wideClauses]
  push_cast
  exact hsmall

/-! ## §6 与 `php n` 本体的对接：宽子句恰是鸽子子句 -/

/-- 鸽子子句的头部：`n ≥ 1` 时首文字是 `(phpVar p 0, true)`。 -/
theorem pigeonClause_head {n p : ℕ} (hn : 0 < n) :
    (pigeonClause n p).head? = some (phpVar p 0, true) := by
  cases n with
  | zero => omega
  | succ m => simp [pigeonClause, List.range_succ_eq_map]

/-- 鸽子子句对 `p` 单射（`n ≥ 1`）：读头部即得 `phpVar p 0 = phpVar q 0`。 -/
theorem pigeonClause_inj {n p q : ℕ} (hn : 0 < n)
    (h : pigeonClause n p = pigeonClause n q) : p = q := by
  have hh := congrArg (fun l => l.head?) h
  rw [pigeonClause_head hn, pigeonClause_head hn] at hh
  exact (phpVar_inj (by simpa using hh)).1

/-- `php n` 的鸽子子句列表无重复。 -/
theorem nodup_pigeonClauses {n : ℕ} (hn : 0 < n) :
    ((List.range (n + 1)).map (pigeonClause n)).Nodup :=
  List.Nodup.map (fun _ _ h => pigeonClause_inj hn h) List.nodup_range

/-- **去重后的精确关系**：原始 `n+1` 条鸽子子句放进 `Finset` 还是 `n+1` 条。 -/
theorem count_php_wide_exact {n : ℕ} (hn : 0 < n) :
    (((List.range (n + 1)).map (pigeonClause n)).toFinset).card = n + 1 := by
  rw [List.toFinset_card_of_nodup (nodup_pigeonClauses hn)]
  simp

/-- **`php n` 的宽子句刻画**：`3 ≤ W ≤ n` 时，宽 ≥ `W` 的公理恰是 `n+1` 条鸽子子句
    （洞子句宽 ≤ 2，被 `W ≥ 3` 排除）。 -/
theorem mem_php_wide_iff {n W : ℕ} (hW3 : 3 ≤ W) (hWn : W ≤ n) {c : Clause} :
    (c ∈ php n ∧ W ≤ PvsNP.ResolutionWidth.clauseWidth c) ↔
      ∃ p, p < n + 1 ∧ c = pigeonClause n p := by
  constructor
  · rintro ⟨hc, hw⟩
    rcases PvsNP.ResolutionWidth.mem_php_cases hc with
      ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
    · exact ⟨p, hp, rfl⟩
    · have hle := PvsNP.ResolutionWidth.holeClause_width_le_two a b h
      omega
  · rintro ⟨p, hp, rfl⟩
    exact ⟨pigeonClause_mem_php hp,
      by rw [PvsNP.ResolutionWidth.pigeonClause_width]; exact hWn⟩

/-! ## §7 洞子句也能走通用编码（宽 2，非宽子句一侧的完整性检查） -/

/-- 洞子句的变元列表无重复（`a ≠ b`）。 -/
theorem holeClause_nodup_vars {a b h : ℕ} (hab : a ≠ b) :
    ((holeClause a b h).map (fun x => x.1)).Nodup := by
  have hne : phpVar a h ≠ phpVar b h := fun he => hab (phpVar_inj he).1
  simp [holeClause, hne]

/-- 洞子句经通用编码：宽 `2`。 -/
def encHole (n a b h : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hh : h ≤ n) (hab : a ≠ b) :
    HakenSurvival.Clause (vOf n) :=
  encClause (vOf n) (holeClause a b h)
    (by
      intro x hx
      simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact phpVar_lt_sq ha hh
      · exact phpVar_lt_sq hb hh)
    (holeClause_nodup_vars hab)

theorem encHole_w (n a b h : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hh : h ≤ n)
    (hab : a ≠ b) : (encHole n a b h ha hb hh hab).w = 2 := by
  rw [encHole, encClause_w]
  simp [holeClause]

/-! ## §8 非空实例与数字检验（防空真） -/

/-- `n = 4`：`5·(2/3)^4 = 80/81 < 1`，计数件真的给出一个限制 `ρ`。 -/
example : ∃ ρ : Fin (vOf 4) → RV, ∀ c ∈ wideClauses 4, ¬ survives ρ c := by
  refine haken_kills_wide_card (n := 4) (W := 4) (by norm_num) ?_
  norm_num

/-- `n = 3`：`4·(2/3)^3 = 32/27 > 1`，阈值不满足，收口**不**适用（诚实边界）。 -/
example : ¬ (((wideClauses 3).card : ℚ) * (2 / 3) ^ 3 < 1) := by
  rw [card_wideClauses]
  norm_num

/-- `|wideClauses 4| = 5`（具体数字）。 -/
example : (wideClauses 4).card = 5 := by rw [card_wideClauses]

/-- 编码集非空（`n = 4` 有 5 条）。 -/
example : (wideClauses 4).Nonempty := by
  rw [← Finset.card_pos, card_wideClauses]
  norm_num

/-! ## §9 `#eval` 实测 -/

-- `vOf 4 = 25`；`5·(2/3)^4 = 80/81`（n = 4 的阈值真正小于 1）。
#eval vOf 4
#eval ((5 : Rat) * (2 / 3) ^ 4)

end PvsNP.HakenEncode
