import PvsNP.Relativization
import PvsNP.OracleInPSPACE

/-!
# L14 · 填充引理：`PSPACE ⊆ P^A ⇒ PSPACE^A ⊆ P^A`

本文件交付 BGS「坍缩侧」所依赖的**填充装置**（新文件，未改任何已存在 `.lean`）。

## §0 三条结论（全部机检）

1. **填充语言的 API 是满的**（§1）：`padWord` / `padLang`，含 `padWord_injective`
   （填充词可唯一解码）、`padLang_inj`（`L ↦ padLang L c` 单射）、
   `padLang_ssubset`（**严格**单调 ⇒ 填充不是把类压平的自欺）、
   `padLang_ne_univ`（填充不是恒等）。
2. **装配是真的**（§2–§3）：`pspaceOracle_subset_p` / `collapse_of_padding`
   把「`PSPACE ⊆ P^A`」经填充搬到 `PSPACE^A ⊆ P^A`、再到 `P^A = NP^A`；
   证明体只用 `hPS` 这一条 `PSPACE` 侧前提（+ 两条**机器义务**，见 §2）。
3. **`PSPACE^A` 用的是仓库既有的 `PSPACEWith`**（`OracleInPSPACE.lean:341`，
   `OAcceptsInSpace` + `orun` 的真实形状；空间口径 `|x|^d + d`、步数 `configCount`）——
   **没有**把 `PSPACE^A` 定义成 `PSPACE`。

## §0.1 诚实审计：为什么第 3 条不能「只要 `PSPACE ⊆ P^A`」

填充推理唯一的实质步骤是 `L ∈ PSPACE^A ⇒ padLang L c ∈ PSPACE`（= 本文件 `PadLift A c`）。
这一步**不是** `PSPACE ⊆ P^A` 的推论，也**不是恒真**：

* **反例方向**：取 `A := TQBF ⊕ E`（`E` 随机，用 tag 分开）。则 `P^A ⊇ P^{TQBF} = PSPACE`，
  故前提 `PSPACE ⊆ P^A` 成立；而 `L_E := {x | ∃y, |y| = |x|, E(y) = 1} ∈ NP^E ⊆ PSPACE^A`，
  但 `L_E ∉ P^A`（`P^{TQBF⊕E}` 只许 `poly` 次 `E` 查询）。⇒ 一般情形**不成立**。
* **本仓库的具体 `A`**：`A = upspaceOracle` 时 `A` 由一台 `SpaceDecider` 定义，`PadLift`
  应当成立；但证它要「在多项式空间里跑 `M^A(x)`、并把每次询问就地算出来」——正是嵌套解释器
  （`Interp.lean` / `DeciderExists.UniversalSpaceSim` / `OracleInPSPACE.SpaceInterp` 同一个缺口）。
  §4 把这一点**机检**成：`PadLift ⟸ SpaceInterp A + PadClosurePSPACE c`，
  即填充路 = 既有缺口 **再加**一台解析机 ⇒ **不比既有 `pspaceOracle_eq_pspace` 容易**。

⇒ 第 3、4 条是「把义务钉死」的版本：前提 `hPS` + 两条**机器义务**
（`PadLift` = 提升机；`PadReduce` = 归约机），逻辑装配零缺口；义务本身是机器构造，
行数估计写在 `NOTES_L14_PADDING.md`。

## §0.2 记号

填充用仓库既有的 `tagEncode` 约定（`1^i 01 x`，见 `SpaceSim.lean:127`）：一元段在前、
`[false, true]` 作分隔、原串在尾。故

```
padWord c x = 1^{|x|^c} 0 1 x        （|padWord c x| = |x|^c + 2 + |x|）
```

前缀一元段可唯一解码（`padWord_injective`），于是 `L ↦ padLang L c` 单射（`padLang_inj`）。
-/

namespace PvsNP

/-! ## §1 填充词与填充语言 -/

/-- **填充词** `1^{|x|^c} 0 1 x`（按 `tagEncode` 的 `1^i 01 x` 约定，一元段作前缀）。 -/
def padWord (c : ℕ) (x : List Bool) : List Bool :=
  List.replicate (x.length ^ c) true ++ [false, true] ++ x

/-- **填充语言** `padLang L c = { 1^{|x|^c} 0 1 x : x ∈ L }`。 -/
def padLang (L : Language) (c : ℕ) : Language :=
  {y : List Bool | ∃ x : List Bool, y = padWord c x ∧ x ∈ L}

/-! ### §1.1 单射性（可唯一解码） -/

/-- 一元前缀 + `0 1` 分隔 + 尾串的**解码唯一性**。对一元段长度归纳：
`0` 与 `1` 开头的串不可能相等，相等只能在两边都退一格之后。 -/
theorem padWord_append_inj {m m' : ℕ} {x x' : List Bool}
    (h : List.replicate m true ++ [false, true] ++ x
       = List.replicate m' true ++ [false, true] ++ x') :
    m = m' ∧ x = x' := by
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero =>
      simp only [List.replicate_zero, List.nil_append] at h
      exact ⟨rfl, List.append_cancel_left h⟩
    | succ k =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append] at h
      cases h
  | succ k ih =>
    cases m' with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append] at h
      cases h
    | succ k' =>
      simp only [List.replicate_succ, List.cons_append] at h
      obtain ⟨-, htail⟩ := List.cons_eq_cons.mp h
      obtain ⟨hm, hx⟩ := ih htail
      exact ⟨by omega, hx⟩

/-- **填充词单射**：`padWord c x = padWord c x' ⇒ x = x'`。 -/
theorem padWord_injective {c : ℕ} {x x' : List Bool} (h : padWord c x = padWord c x') :
    x = x' := by
  unfold padWord at h
  exact (padWord_append_inj h).2

/-! ### §1.2 长度账 -/

theorem padWord_length (c : ℕ) (x : List Bool) :
    (padWord c x).length = x.length ^ c + 2 + x.length := by
  unfold padWord
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]

/-- 填充**严格**变长（`+2` 是分隔符）。 -/
theorem padWord_length_gt (c : ℕ) (x : List Bool) : x.length < (padWord c x).length := by
  rw [padWord_length]; omega

/-- `|x|^c ≤ |padWord c x|`：一元段不超过整词长度。 -/
theorem pow_length_le_padWord (c : ℕ) (x : List Bool) : x.length ^ c ≤ (padWord c x).length := by
  rw [padWord_length]; omega

/-- **多项式型长度界**：`c ≥ 1` 时 `|padWord c x| ≤ 3 (|x|+1)^c`。
这是「填充是多项式时间归约」的**数值内容**（机器那一半是 `PadReduce`）。 -/
theorem padWord_length_poly {c : ℕ} (hc : 1 ≤ c) (x : List Bool) :
    (padWord c x).length ≤ 3 * (x.length + 1) ^ c := by
  rw [padWord_length]
  set n := x.length with hn
  have hbase : 1 ≤ (n + 1) ^ c := Nat.one_le_pow c (n + 1) (by omega)
  have hle : n + 1 ≤ (n + 1) ^ c := by
    have h := Nat.pow_le_pow_right (n := n + 1) (by omega) (show 1 ≤ c from hc)
    simpa using h
  have hpow : n ^ c ≤ (n + 1) ^ c := Nat.pow_le_pow_left (by omega) c
  nlinarith [hbase, hle, hpow]

theorem padWord_ne_nil (c : ℕ) (x : List Bool) : padWord c x ≠ [] := by
  intro h
  have := padWord_length_gt c x
  rw [h] at this
  simp at this

/-! ### §1.3 语言层的 API -/

theorem padLang_mem_iff (L : Language) (c : ℕ) (y : List Bool) :
    y ∈ padLang L c ↔ ∃ x : List Bool, y = padWord c x ∧ x ∈ L := Iff.rfl

/-- **成员判定**：填充词属于 `padLang L c` 当且仅当原串属于 `L`。 -/
theorem padWord_mem_padLang {L : Language} {c : ℕ} {x : List Bool} :
    padWord c x ∈ padLang L c ↔ x ∈ L := by
  show (∃ x' : List Bool, padWord c x = padWord c x' ∧ x' ∈ L) ↔ x ∈ L
  constructor
  · rintro ⟨x', hx', hmem⟩
    obtain rfl := padWord_injective hx'
    exact hmem
  · intro hx; exact ⟨x, rfl, hx⟩

/-- `padLang` 就是**单射像**（`padWord c` 作用在 `L` 上）。 -/
theorem padLang_eq_image (L : Language) (c : ℕ) :
    padLang L c = padWord c '' L := by
  ext y
  constructor
  · rintro ⟨x, rfl, hx⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, rfl, hx⟩

theorem padLang_mono {L L' : Language} (h : L ⊆ L') (c : ℕ) : padLang L c ⊆ padLang L' c := by
  rintro y ⟨x, rfl, hx⟩
  exact ⟨x, rfl, h hx⟩

/-- **`L ↦ padLang L c` 单射**：填充不丢信息。 -/
theorem padLang_inj {L L' : Language} {c : ℕ} (h : padLang L c = padLang L' c) : L = L' := by
  ext x
  rw [← padWord_mem_padLang (L := L) (c := c) (x := x),
      ← padWord_mem_padLang (L := L') (c := c) (x := x), h]

/-- **严格单调**：`L ⊊ L' ⇒ padLang L c ⊊ padLang L' c`。
（机检的「不得自欺」守卫：填充是类格上的**严格**序嵌入，不能把类压平。） -/
theorem padLang_ssubset {L L' : Language} (h : L ⊂ L') (c : ℕ) :
    padLang L c ⊂ padLang L' c := by
  refine ⟨padLang_mono h.1 c, ?_⟩
  intro hcontra
  have heq : padLang L c = padLang L' c := Set.Subset.antisymm (padLang_mono h.1 c) hcontra
  have hLL : L = L' := padLang_inj heq
  have hsub : L' ⊆ L := by rw [← hLL]
  exact h.2 hsub

theorem padLang_empty (c : ℕ) : padLang (∅ : Language) c = ∅ := by
  ext y
  constructor
  · rintro ⟨x, -, hx⟩; exact hx
  · intro h; exact absurd h (by simp)

/-- **并保持**：填充是类格的（有限）并嵌入。 -/
theorem padLang_union (L L' : Language) (c : ℕ) :
    padLang (L ∪ L') c = padLang L c ∪ padLang L' c := by
  ext y
  constructor
  · rintro ⟨x, rfl, hx | hx⟩
    · exact Or.inl ⟨x, rfl, hx⟩
    · exact Or.inr ⟨x, rfl, hx⟩
  · rintro (⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩)
    · exact ⟨x, rfl, Or.inl hx⟩
    · exact ⟨x, rfl, Or.inr hx⟩

/-- **交保持**：填充是类格的（有限）交嵌入。（用到单射：两侧解码到同一个 `x`。） -/
theorem padLang_inter (L L' : Language) (c : ℕ) :
    padLang (L ∩ L') c = padLang L c ∩ padLang L' c := by
  ext y
  constructor
  · rintro ⟨x, rfl, hx, hx'⟩
    exact ⟨⟨x, rfl, hx⟩, ⟨x, rfl, hx'⟩⟩
  · rintro ⟨⟨x, rfl, hx⟩, ⟨x', hx', hx''⟩⟩
    obtain rfl : x = x' := padWord_injective hx'
    exact ⟨x, rfl, hx, hx''⟩

/-- **`univ` 不是填充不变的**：`padWord` 长度 `≥ 2`，故 `[] ∉ padLang univ c`。
（第二个「不得自欺」守卫：填充不是恒等映射。） -/
theorem padLang_ne_univ (c : ℕ) : padLang (Set.univ : Language) c ≠ Set.univ := by
  intro h
  have hmem : ([] : List Bool) ∈ padLang (Set.univ : Language) c := by
    rw [h]; trivial
  obtain ⟨x, hx, -⟩ := hmem
  have hlen : (padWord c x).length = x.length ^ c + 2 + x.length := padWord_length c x
  rw [← hx] at hlen
  simp only [List.length_nil] at hlen
  omega

/-! ## §2 两条机器义务，与核心装配

填充推理的全部机器内容只有两条。两者都不是「`PSPACE ⊆ P^A` 的推论」，也不是恒真
（§0.1 反例），所以在此**具名**，让调用方看清自己在赌什么。 -/

/-- **（提升机 `PadLift`）** `PSPACE^A` 里语言的填充语言落在**无 oracle** 的 `PSPACE`。

机器形状：输入 `y = 1^{m} 0 1 x`，拆出 `(m, x)`、验 `m = |x|^c`，
再在空间 `|x|^d + d` 里跑 `M`，每次询问就地算 `A`（`A ∈ PSPACE` 时是一层**嵌套**）。 -/
def PadLift (A : List Bool → Bool) (c : ℕ) : Prop :=
  ∀ L : Language, L ∈ PSPACEWith A → padLang L c ∈ PSPACE

/-- **（归约机 `PadReduce`）** 填充是 `P^A` 内的多项式时间归约。

机器形状：数 `|x|`、算 `|x|^c`（`HornerIter.accK` 那类迭代件）、把 `x` 抄到分隔符后、
再串 `padLang L c` 的判定机。（数值侧见 `padWord_length_poly`。） -/
def PadReduce (A : List Bool → Bool) (c : ℕ) : Prop :=
  ∀ L : Language, padLang L c ∈ OracleP A → L ∈ OracleP A

/-- **核心（第 3 条）**：`PSPACE ⊆ P^A` 经填充 ⇒ `PSPACE^A ⊆ P^A`。

证明体**只用** `hPS` 这一条 `PSPACE` 侧前提：固定填充指数 `c`，
`L ∈ PSPACE^A ⇒ padLang L c ∈ PSPACE`（`hLift`）`⇒ padLang L c ∈ P^A`（`hPS`）
`⇒ L ∈ P^A`（`hRed`：把答案搬回原输入）。 -/
theorem pspaceOracle_subset_p (A : List Bool → Bool) (c : ℕ)
    (hPS : PSPACE ⊆ OracleP A) (hLift : PadLift A c) (hRed : PadReduce A c) :
    PSPACEWith A ⊆ OracleP A := by
  intro L hL
  exact hRed L (hPS (hLift L hL))

/-- 逐语言细粒度版：装配对**单个** `L` 就成立（将来只对某些 `L` 造机器也能用）。 -/
theorem mem_oracleP_of_pad (A : List Bool → Bool) (c : ℕ)
    (hPS : PSPACE ⊆ OracleP A) {L : Language}
    (hLift : L ∈ PSPACEWith A → padLang L c ∈ PSPACE)
    (hRed : padLang L c ∈ OracleP A → L ∈ OracleP A) (hL : L ∈ PSPACEWith A) :
    L ∈ OracleP A :=
  hRed (hPS (hLift hL))

/-- **只差「填充语言 ∈ PSPACE」**：`PadReduce` 一旦到手，`PSPACE` 侧就只剩这一步。
（这是把第 3 条拆到最细的形状：**唯一**的 `PSPACE` 内容就是 `padLang L c ∈ PSPACE`。） -/
theorem mem_oracleP_of_padLang_mem_PSPACE (A : List Bool → Bool) (c : ℕ)
    (hPS : PSPACE ⊆ OracleP A) (hRed : PadReduce A c) {L : Language}
    (h : padLang L c ∈ PSPACE) : L ∈ OracleP A :=
  hRed L (hPS h)

/-- 固定 `c = 1` 的常用情形。 -/
theorem pspaceOracle_subset_p_one (A : List Bool → Bool)
    (hPS : PSPACE ⊆ OracleP A) (hLift : PadLift A 1) (hRed : PadReduce A 1) :
    PSPACEWith A ⊆ OracleP A :=
  pspaceOracle_subset_p A 1 hPS hLift hRed

/-! ## §3 第 4 条：坍缩

`NP^A ⊆ PSPACE^A` 是 Savitch 侧那一步（切片：在多项式空间里枚举多项式长证书，
每次用 `W ∈ P^A` 的判定机验）。配 §2 即得 `P^A = NP^A`。 -/

/-- **第 4 条**：`PSPACE ⊆ P^A` + 填充两条义务 + `NP^A ⊆ PSPACE^A` ⇒ `P^A = NP^A`。

* `P^A ⊆ NP^A` 由 `OracleNP A = OracleP A ∪ OracleNPSlice A` 直接来（`Or.inl`）；
* `NP^A ⊆ P^A` 是 `NP^A ⊆ PSPACE^A ⊆ P^A`。 -/
theorem collapse_of_padding (A : List Bool → Bool) (c : ℕ)
    (hPS : PSPACE ⊆ OracleP A) (hLift : PadLift A c) (hRed : PadReduce A c)
    (hNP : OracleNP A ⊆ PSPACEWith A) :
    OracleP A = OracleNP A := by
  refine Set.Subset.antisymm ?_ ?_
  · intro L hL; exact Or.inl hL
  · intro L hL
    exact pspaceOracle_subset_p A c hPS hLift hRed (hNP hL)

/-- `NP^A ⊆ PSPACE^A` 拆成两块（`P^A` 那块 + 切片那块），便于分头造机器。 -/
theorem oracleNP_subset_pspaceWith_of_parts (A : List Bool → Bool)
    (hP : OracleP A ⊆ PSPACEWith A) (hS : OracleNPSlice A ⊆ PSPACEWith A) :
    OracleNP A ⊆ PSPACEWith A := by
  intro L hL
  rcases hL with hL | hL
  · exact hP hL
  · exact hS hL

/-- 同上，坍缩版：`NP^A ⊆ PSPACE^A` 拆成两块递进来。 -/
theorem collapse_of_padding_slice (A : List Bool → Bool) (c : ℕ)
    (hPS : PSPACE ⊆ OracleP A) (hLift : PadLift A c) (hRed : PadReduce A c)
    (hP : OracleP A ⊆ PSPACEWith A) (hS : OracleNPSlice A ⊆ PSPACEWith A) :
    OracleP A = OracleNP A :=
  collapse_of_padding A c hPS hLift hRed (oracleNP_subset_pspaceWith_of_parts A hP hS)

/-! ## §4 `PadLift` 到底贵在哪（机检的审计）

`PSPACE` 侧的填充闭包与 `PSPACE^A ⊆ PSPACE` 是 `PadLift` 的**两块拼料**。
把它们分开命名，就机检地证明了「填充路 = 既有嵌套解释器缺口 + 一台解析机」。 -/

/-- **`PSPACE` 的填充闭包**（一台解析机 + 重入 `s`）：输入 `1^{m} 0 1 x`，验 `m = |x|^c`，
再在空间 `|x|^s.d + s.d` 内跑 `s`。注意：**这里没有 oracle**，所以只是「解析 + 复用同一台机」，
不含嵌套解释器。 -/
def PadClosurePSPACE (c : ℕ) : Prop :=
  ∀ L : Language, L ∈ PSPACE → padLang L c ∈ PSPACE

/-- **`PadLift` 的拆分**：`oracleLang A ∈ PSPACE` + `SpaceInterp A` + `PadClosurePSPACE c`
⇒ `PadLift A c`。⇒ 填充提升比既有路（`SpaceInterp`）**只多不少**：多出来的正是
`PadClosurePSPACE`（解析机）。 -/
theorem padLift_of_interp {A : List Bool → Bool} {c : ℕ}
    (hA : oracleLang A ∈ PSPACE) (hI : SpaceInterp A) (hC : PadClosurePSPACE c) :
    PadLift A c := by
  intro L hL
  exact hC L (pspaceOracle_eq_pspace hA hI hL)

/-- 同上的弱形式：不必拆成 `oracleLang A ∈ PSPACE` + `SpaceInterp A`，
直接给 `PSPACE^A ⊆ PSPACE` 也行。 -/
theorem padLift_of_pspaceWith_subset_pspace {A : List Bool → Bool} {c : ℕ}
    (h : PSPACEWith A ⊆ PSPACE) (hC : PadClosurePSPACE c) : PadLift A c := by
  intro L hL
  exact hC L (h hL)

/-- 反向的「免费」半边：`PSPACEWith A ⊆ OracleP A` 一旦成立，`PSPACE ⊆ OracleP A`
立刻成立（`PSPACE ⊆ PSPACE^A` 无条件，`OracleInPSPACE.pspace_subset_pspaceWith`）。
⇒ 这解释了为什么 §2 的 `hPS` 是**弱前提**：它可由更强的 `PSPACE^A ⊆ P^A` 提供，
但填充推理的意义恰恰在于**不**假设 `PSPACE^A ⊆ P^A`。 -/
theorem pspace_subset_oracleP_of_pspaceWith (A : List Bool → Bool)
    (h : PSPACEWith A ⊆ OracleP A) : PSPACE ⊆ OracleP A :=
  Set.Subset.trans (pspace_subset_pspaceWith A) h

end PvsNP

#print axioms PvsNP.padWord_append_inj
#print axioms PvsNP.padWord_injective
#print axioms PvsNP.padWord_length
#print axioms PvsNP.padWord_length_poly
#print axioms PvsNP.padWord_mem_padLang
#print axioms PvsNP.padLang_eq_image
#print axioms PvsNP.padLang_inj
#print axioms PvsNP.padLang_ssubset
#print axioms PvsNP.padLang_ne_univ
#print axioms PvsNP.padLang_union
#print axioms PvsNP.padLang_inter
#print axioms PvsNP.pspaceOracle_subset_p
#print axioms PvsNP.mem_oracleP_of_padLang_mem_PSPACE
#print axioms PvsNP.collapse_of_padding
#print axioms PvsNP.oracleNP_subset_pspaceWith_of_parts
#print axioms PvsNP.padLift_of_interp
#print axioms PvsNP.padLift_of_pspaceWith_subset_pspace
#print axioms PvsNP.pspace_subset_oracleP_of_pspaceWith
