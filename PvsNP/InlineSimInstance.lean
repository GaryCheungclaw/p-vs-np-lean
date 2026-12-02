import PvsNP.TableDeckTM
import PvsNP.InlineCertCompiler
import PvsNP.CollapseCodeQuerySim

/-!
# L2 · 机器链收口：`InlineSimSpec` 实例（新文件，不动已存在文件）

按 `CARD_L2_机器链收口.md` 推进。**已交**：

* §1 `tabOK` / `WF` 逐项界：`chunk3_length`、`tabOK_true`、`tabOK_of_forall`、
  `WF_chunk3_length`、`WF_chunk3_bounds`、`WF_tabAt_bounds`（把 `Bool` 判定翻成 `Prop` 界）；
* §2 布局词表：`mid6`/`deckTape`/`startCfg`/`kBlk`/`mBlk`/`tailRegion`/`C3cfg`/`Scfg`
  + `ND`/`AllNe` 工具；
* §2.2 起始相 `start_phase`：起始配置 → 状态 3 干净布局（步数 `|V|+3`，精确）；
* §2.3 **`consume3`**：状态 5 第 `j` 个未消费 `o` → 状态 11，**恰好**消费三项
  `1^t1 0 1^t2 0 1^t3 0`，步数精确 `(|midTail|+2)+(|P|+1)+Σ(tᵢ+1)`，
  左带只经 `gM :: L` 依赖输入左带 `L`（这是内层迭代的合成接缝）。

**未交（诚实清单）**：`backIter`（11/12 回程 → 状态 5；注意 `j=0` 走 `12` 的
`d12_x` 分支、`j≥1` 走 `walk12`，步数不同，故须两分支）、`innerRun`（对 `j` 归纳）、
`outerRun`（每轮末 `13/14` 重装 `m` 段 + `walk3/walk4` 回外层）、`finish`（`15/16/17/18`
还原）、`tblTM_spec` 两侧语义、步数界，以及 `InlineSimSpec` 实例本身。

`InlineSimSpec` 实例本体仍被 `InlineCertCompiler.lean` §6-2 记录的真通用机缺口挡住
（`TM (Fin k) (Fin m)` 的一致版 `stepHTM` 未形式化），本文件不冒充。

判据：零 `sorry` / 零 `admit` / 零新 `axiom`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1 `chunk3` 的段数 -/

/-- `chunk3` 的段数 = 长度的三分之一（向下取整）。 -/
theorem chunk3_length : ∀ (l : List ℕ), (chunk3 l).length = l.length / 3
  | [] => rfl
  | [_] => by simp [chunk3]
  | [_, _] => by simp [chunk3]
  | a :: b :: c :: r => by
    have ih := chunk3_length r
    show ((a, b, c) :: chunk3 r).length = (a :: b :: c :: r).length / 3
    simp only [List.length_cons]
    omega

namespace InlineCertCompiler

/-- **`tabOK` 的逐项界**：`tabOK = true` ⇒ 每个三元组的三个分量都在界内
（`目标状态 < k`、`目标符号 < m`、`方向码 < 3`）。 -/
theorem tabOK_true {k m : ℕ} {flat : List ℕ} (h : tabOK k m flat = true) :
    ∀ p ∈ chunk3 flat, p.1 < k ∧ p.2.1 < m ∧ p.2.2 < 3 := by
  intro p hp
  unfold tabOK at h
  rw [List.all_eq_true] at h
  have hh := h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hh with ⟨⟨h1, h2⟩, h3⟩
  exact ⟨h1, h2, h3⟩

/-- **`tabOK` 的逐项界（反向）**：每个三元组三个分量都在界内 ⇒ `tabOK = true`。 -/
theorem tabOK_of_forall {k m : ℕ} {flat : List ℕ}
    (h : ∀ p ∈ chunk3 flat, p.1 < k ∧ p.2.1 < m ∧ p.2.2 < 3) :
    tabOK k m flat = true := by
  unfold tabOK
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨h1, h2, h3⟩ := h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h1, h2⟩, h3⟩

/-- `WF` ⇒ 平铺表恰有 `k * m` 组。 -/
theorem WF_chunk3_length {c : Cert} (h : WF c) :
    (chunk3 c.flat).length = c.k * c.m := by
  obtain ⟨-, -, -, -, -, -, -, -, hlen, -⟩ := h
  rw [PvsNP.chunk3_length, hlen]
  omega

/-- **`WF` 的逐项界**：良构证书的每一个表项的三个分量都在界内。 -/
theorem WF_chunk3_bounds {c : Cert} (h : WF c) :
    ∀ p ∈ chunk3 c.flat, p.1 < c.k ∧ p.2.1 < c.m ∧ p.2.2 < 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hok⟩ := h
  exact tabOK_true hok

/-- **`tabAt` 越界安全**：`WF` 下，第 `i` 项（越界给 `(0,0,0)`）的三个分量仍在界内。 -/
theorem WF_tabAt_bounds {c : Cert} (h : WF c) (i : ℕ) :
    (tabAt c.flat i).1 < c.k ∧ (tabAt c.flat i).2.1 < c.m ∧ (tabAt c.flat i).2.2 < 3 := by
  obtain ⟨hk, hm, -, -, -, -, -, -, hlen, hok⟩ := h
  unfold tabAt
  rcases hp : (chunk3 c.flat)[i]? with _ | p
  · exact ⟨hk, hm, by decide⟩
  · have hmem : p ∈ chunk3 c.flat := List.mem_iff_getElem?.mpr ⟨i, hp⟩
    have := tabOK_true hok p hmem
    exact this

end InlineCertCompiler

end PvsNP

#print axioms PvsNP.chunk3_length
#print axioms PvsNP.InlineCertCompiler.tabOK_true
#print axioms PvsNP.InlineCertCompiler.tabOK_of_forall
#print axioms PvsNP.InlineCertCompiler.WF_chunk3_length
#print axioms PvsNP.InlineCertCompiler.WF_chunk3_bounds
#print axioms PvsNP.InlineCertCompiler.WF_tabAt_bounds

namespace PvsNP
namespace TableDeck

/-! ## 2 布局词表（只依赖「中段是 ND」） -/

/-- 六段不参与计数的头（`d, st, ac, rj, bl, if0`）。 -/
def mid6 (d st ac rj bl i0 : ℕ) : List Γ :=
  encNatG d ++ encNatG st ++ encNatG ac ++ encNatG rj ++ encNatG bl ++ encNatG i0

/-- `tblTM` 的起始左带（`deckTM` 铺完九段后的镜像）。 -/
def deckTape (k m : ℕ) (MD : List Γ) (i1 : ℕ) : List Γ :=
  (encNatG k ++ encNatG m ++ MD ++ encNatG i1).reverse

/-- 起始配置：头在表段起点。 -/
def startCfg (k m : ℕ) (MD : List Γ) (i1 : ℕ) (xs : List ℕ) : Cfg ℕ Γ :=
  cf 0 (deckTape k m MD i1) (encNatsG xs)

/-- `k` 块剩余部分：`1^(k-a) 0`。 -/
def kBlk (k a : ℕ) : List Γ := List.replicate (k - a) go ++ [gz]

/-- `m` 块剩余部分：`1^(m-j) 0`。 -/
def mBlk (m j : ℕ) : List Γ := List.replicate (m - j) go ++ [gz]

/-- 表段之前的「中段 + 已消费前缀 + 未消费表」。 -/
def tailRegion (MD : List Γ) (i1 : ℕ) (as bs : List ℕ) : List Γ :=
  MD ++ List.replicate i1 go ++ gH :: (markG (encNatsG as) ++ encNatsG bs)

/-- 状态 3（外层扫描位）：头在 `k` 块第一个未消费符号上，左带是已消费 `K^a`。 -/
def C3cfg (k m : ℕ) (MD : List Γ) (i1 : ℕ) (a : ℕ) (as bs : List ℕ) : Cfg ℕ Γ :=
  cf 3 (List.replicate a gK ++ [gb]) (kBlk k a ++ mBlk m 0 ++ tailRegion MD i1 as bs)

/-- 状态 5（内层扫描位）：头在 `m` 块第一个未消费符号上。 -/
def Scfg (k m : ℕ) (MD : List Γ) (i1 : ℕ) (a j : ℕ) (as bs : List ℕ) : Cfg ℕ Γ :=
  cf 5 (List.replicate j gM ++ gz :: (List.replicate (k - a) go ++ List.replicate a gK ++ [gb]))
    (mBlk m j ++ tailRegion MD i1 as bs)

/-! ### 2.1 `ND` / `AllNe` 工具 -/

theorem ND_encNatG (n : ℕ) : ND (encNatG n) := by
  intro a ha
  simp only [encNatG, List.mem_append, List.mem_replicate, List.mem_singleton] at ha
  rcases ha with ⟨-, rfl⟩ | rfl <;> simp

theorem ND_replicate_go (n : ℕ) : ND (List.replicate n go) := by
  intro a ha
  simp only [List.mem_replicate] at ha
  exact Or.inl ha.2

theorem ND_reverse {l : List Γ} (h : ND l) : ND l.reverse :=
  fun a ha => h a (List.mem_reverse.mp ha)

theorem AllNe_of_ND {s : Γ} {l : List Γ} (h : ND l) (h1 : go ≠ s) (h2 : gz ≠ s) :
    AllNe s l := by
  intro a ha
  rcases h a ha with rfl | rfl
  · exact h1
  · exact h2

theorem ND_mid6 (d st ac rj bl i0 : ℕ) : ND (mid6 d st ac rj bl i0) :=
  ND_append (ND_append (ND_append (ND_append (ND_append (ND_encNatG d) (ND_encNatG st))
    (ND_encNatG ac)) (ND_encNatG rj)) (ND_encNatG bl)) (ND_encNatG i0)

/-! ### 2.2 起始相 -/

/-- `encNatG n` 的长度。 -/
theorem encNatG_length (n : ℕ) : (encNatG n).length = n + 1 := by
  simp [encNatG]

/-- `V ^ z`（`V` 后接一个 `z`）的镜像 = `z :: V.reverse`。 -/
theorem reverse_append_gz (V : List Γ) :
    (V ++ [gz]).reverse = gz :: V.reverse := by
  rw [List.reverse_append, List.reverse_singleton]; rfl

/-- 起始两拍（左带非空）：`0` 左移，`1` 在（原 if1 段尾）写界标 `H` 并左移。 -/
theorem start_two (b : Γ) (Vr : List Γ) (hd : Γ) (tl : List Γ) :
    tblTM.run 2 ⟨0, gz :: b :: Vr, hd, tl⟩ = ⟨2, Vr, b, gH :: hd :: tl⟩ := by
  show tblTM.run (1 + 1) ⟨0, gz :: b :: Vr, hd, tl⟩ = ⟨2, Vr, b, gH :: hd :: tl⟩
  rw [TM.run_add, st0_cons gz (b :: Vr) hd tl, st1_cons b Vr gz (hd :: tl)]

/-- 起始两拍（左带只剩一个 `z`）：撞空白，头落 `b`。 -/
theorem start_two_nil (hd : Γ) (tl : List Γ) :
    tblTM.run 2 ⟨0, [gz], hd, tl⟩ = ⟨2, [], gb, gH :: hd :: tl⟩ := by
  show tblTM.run (1 + 1) ⟨0, [gz], hd, tl⟩ = ⟨2, [], gb, gH :: hd :: tl⟩
  rw [TM.run_add, st0_cons gz [] hd tl]
  rw [show tblTM.run 1 ⟨1, [], gz, hd :: tl⟩ = ⟨2, [], gb, gH :: hd :: tl⟩ from by
    rw [step1 1 (by decide) (by decide) [] gz (hd :: tl) 2 gH Dir.left (d1 gz)]; rfl]

/-- **起始相**：`|xs| ≥ 1` 时，起始配置经 `|V|+3` 步到状态 3 干净布局（`a=0`）。 -/
theorem start_phase (k m : ℕ) (MD : List Γ) (i1 : ℕ) (hMD : ND MD)
    (xs : List ℕ) (hxs : xs ≠ []) :
    tblTM.run ((encNatG k ++ encNatG m ++ MD ++ List.replicate i1 go).length + 3)
        (startCfg k m MD i1 xs)
      = C3cfg k m MD i1 0 [] xs := by
  obtain ⟨hd, tl, htab⟩ : ∃ hd tl, encNatsG xs = hd :: tl := by
    cases xs with
    | nil => exact absurd rfl hxs
    | cons x xs' =>
      cases x with
      | zero => exact ⟨gz, encNatsG xs', by simp [encNatsG, encNatG]⟩
      | succ x' =>
        exact ⟨go, List.replicate x' go ++ gz :: encNatsG xs', by
          simp [encNatsG, encNatG, List.replicate_succ]⟩
  set V := encNatG k ++ encNatG m ++ MD ++ List.replicate i1 go with hV
  have hNDV : ND V :=
    ND_append (ND_append (ND_append (ND_encNatG k) (ND_encNatG m)) hMD) (ND_replicate_go i1)
  have hVne : V ≠ [] := by
    intro h
    have h1 : (encNatG k).length ≤ V.length := by
      rw [hV]
      simp only [List.length_append]
      omega
    rw [h, encNatG_length] at h1
    simp at h1
  have hDT : deckTape k m MD i1 = gz :: V.reverse := by
    have hsplit : encNatG k ++ encNatG m ++ MD ++ encNatG i1
        = (encNatG k ++ encNatG m ++ MD ++ List.replicate i1 go) ++ [gz] := by
      simp [encNatG, List.append_assoc]
    unfold deckTape
    rw [hsplit, ← hV, reverse_append_gz]
  obtain ⟨b, Vr, hbV⟩ : ∃ b Vr, V.reverse = b :: Vr := by
    cases h : V.reverse with
    | nil => exact absurd h (by simpa using hVne)
    | cons b Vr => exact ⟨b, Vr, rfl⟩
  have hbnd : b = go ∨ b = gz := by
    have hmem : b ∈ V := by
      rw [← List.mem_reverse, hbV]
      exact List.mem_cons_self ..
    exact hNDV b hmem
  have hbne : b ≠ gb := by rcases hbnd with rfl | rfl <;> decide
  have hAllNeV : AllNe gb V.reverse := AllNe_of_ND (ND_reverse hNDV) (by decide) (by decide)
  have hAllNe : AllNe gb Vr := by
    rw [hbV] at hAllNeV
    exact hAllNeV.tail
  have hVlen : V.length + 3 = 2 + (Vr.length + 2) := by
    have h := congrArg List.length hbV
    simp only [List.length_cons, List.length_reverse] at h
    omega
  rw [startCfg, hDT, htab, hVlen, TM.run_add, hbV, cf_cons,
    start_two b Vr hd tl, walkL Vr b (gH :: hd :: tl) hAllNe hbne]
  have hVeq : Vr.reverse ++ [b] = V := by
    have h := congrArg List.reverse hbV
    simpa using h.symm
  rw [show Vr.reverse ++ b :: gH :: hd :: tl = V ++ gH :: hd :: tl from by
    rw [show b :: gH :: hd :: tl = [b] ++ (gH :: hd :: tl) from rfl,
      ← List.append_assoc, hVeq]]
  unfold C3cfg
  rw [show kBlk k 0 ++ mBlk m 0 ++ tailRegion MD i1 [] xs = V ++ gH :: hd :: tl from by
    rw [← htab]
    simp only [kBlk, mBlk, tailRegion, hV, Nat.sub_zero, encNatG, encNatsG, markG,
      List.nil_append, List.append_assoc]]
  simp



/-! ### 2.3 单项消费三段（`7→11`）：`consume3` -/

/-- `m` 块在内层第 `j` 次迭代后、到界标前的剩余段。 -/
def midTail (m j : ℕ) (MD : List Γ) (i1 : ℕ) : List Γ :=
  List.replicate (m - j - 1) go ++ gz :: (MD ++ List.replicate i1 go)

/-- 三项消费后、回程前的左带（`gM :: L` 前缀之后的完整形状）。 -/
def backList (as : List ℕ) (m j : ℕ) (MD : List Γ) (i1 : ℕ) (L : List Γ) : List Γ :=
  (markG (encNatsG as)).reverse ++
    gH :: (List.replicate i1 go ++ (MD.reverse ++ gz :: (List.replicate (m - j - 1) go ++ gM :: L)))

theorem ND_encNatsG : ∀ (xs : List ℕ), ND (encNatsG xs)
  | [] => fun a ha => by cases ha
  | x :: xs => ND_append (ND_encNatG x) (ND_encNatsG xs)

theorem ND_cons {a : Γ} {l : List Γ} (ha : a = go ∨ a = gz) (h : ND l) : ND (a :: l) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact h b hb

theorem encNatsG_append : ∀ (x y : List ℕ), encNatsG (x ++ y) = encNatsG x ++ encNatsG y
  | [], y => rfl
  | x :: xs, y => by
    show encNatG x ++ encNatsG (xs ++ y) = (encNatG x ++ encNatsG xs) ++ encNatsG y
    rw [encNatsG_append xs y, List.append_assoc]

theorem eq_headD_tail {l : List Γ} (h : l ≠ []) : l = l.headD gb :: l.tail := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

theorem ND_midTail (m j : ℕ) (MD : List Γ) (i1 : ℕ) (hMD : ND MD) : ND (midTail m j MD i1) :=
  ND_append (ND_replicate_go (m - j - 1))
    (ND_cons (Or.inr rfl) (ND_append hMD (ND_replicate_go i1)))

theorem midTail_ne (m j : ℕ) (MD : List Γ) (i1 : ℕ) : midTail m j MD i1 ≠ [] := by
  intro h
  have hl := congrArg List.length h
  simp only [midTail, List.length_append, List.length_cons, List.length_nil] at hl
  omega

/-- `(midTail ++ [gH]).reverse` 的展开（左带 `gH` 之后的形状）。 -/
theorem midTail_rev_gH (m j : ℕ) (MD : List Γ) (i1 : ℕ) :
    (midTail m j MD i1 ++ [gH]).reverse
      = gH :: (List.replicate i1 go ++ (MD.reverse ++ gz :: List.replicate (m - j - 1) go)) := by
  unfold midTail
  simp [List.append_assoc]

/-- **三项消费（不含回程）**：状态 5 第 `j` 个未消费 `o` 出发，消费表段前三项，到状态 11。
左带只通过 `gM :: L` 依赖 `L`。 -/
theorem consume3 (m j : ℕ) (MD : List Γ) (i1 : ℕ) (hMD : ND MD)
    (as : List ℕ) (t1 t2 t3 : ℕ) (bs : List ℕ) (L : List Γ) :
    tblTM.run ((midTail m j MD i1).length + 2 + ((markG (encNatsG as)).length + 1 +
        (t1 + 1 + (t2 + 1 + (t3 + 1)))))
        (cf 5 L (go :: (midTail m j MD i1 ++ gH ::
          (markG (encNatsG as) ++ encNatsG (t1 :: t2 :: t3 :: bs)))))
      = cf 11 (backList (as ++ [t1, t2, t3]) m j MD i1 L) (encNatsG bs) := by
  obtain ⟨a0, R0, hX⟩ : ∃ a0 R0, encNatsG (t1 :: t2 :: t3 :: bs) = a0 :: R0 := by
    cases t1 with
    | zero => exact ⟨gz, encNatsG (t2 :: t3 :: bs), by simp [encNatsG, encNatG]⟩
    | succ t1' =>
      exact ⟨go, List.replicate t1' go ++ gz :: encNatsG (t2 :: t3 :: bs), by
        simp [encNatsG, encNatG, List.replicate_succ]⟩
  have hMideq : midTail m j MD i1
      = (midTail m j MD i1).headD gb :: (midTail m j MD i1).tail :=
    eq_headD_tail (midTail_ne m j MD i1)
  have hbne : (midTail m j MD i1).headD gb ≠ gH := by
    have h := ND_midTail m j MD i1 hMD
    rcases h _ (by rw [hMideq]; exact List.mem_cons_self ..) with h' | h'
    · rw [h']; decide
    · rw [h']; decide
  have hAllNe : AllNe gH (midTail m j MD i1).tail := by
    refine AllNe_of_ND ?_ (by decide) (by decide)
    intro x hx
    exact ND_midTail m j MD i1 hMD x (by rw [hMideq]; exact List.mem_cons_of_mem _ hx)
  have ha0' : a0 = go ∨ a0 = gz :=
    ND_encNatsG (t1 :: t2 :: t3 :: bs) a0 (by rw [hX]; exact List.mem_cons_self ..)
  have ha0 : a0 ≠ gI ∧ a0 ≠ gC := by
    rcases ha0' with h' | h'
    · rw [h']; exact ⟨by decide, by decide⟩
    · rw [h']; exact ⟨by decide, by decide⟩
  have hPmark : Marked (markG (encNatsG as)) := marked_markG (ND_encNatsG as)
  -- 步数拆解：`|mid|+2 = 1 + (|mid.tail|+2)`
  rw [show (midTail m j MD i1).length + 2 + ((markG (encNatsG as)).length + 1 +
        (t1 + 1 + (t2 + 1 + (t3 + 1))))
      = 1 + (((midTail m j MD i1).tail.length + 2) + ((markG (encNatsG as)).length + 1 +
        (t1 + 1 + (t2 + 1 + (t3 + 1))))) from by
    rw [hMideq]; simp; omega]
  rw [TM.run_add]
  rw [show cf 5 L (go :: (midTail m j MD i1 ++ gH ::
        (markG (encNatsG as) ++ encNatsG (t1 :: t2 :: t3 :: bs))))
      = ⟨5, L, go, (midTail m j MD i1).headD gb ::
          ((midTail m j MD i1).tail ++ gH :: (markG (encNatsG as) ++ a0 :: R0))⟩ from by
    rw [hMideq, hX]; rfl]
  rw [st5_o L ((midTail m j MD i1).headD gb)
    ((midTail m j MD i1).tail ++ gH :: (markG (encNatsG as) ++ a0 :: R0))]
  rw [TM.run_add]
  rw [walk6 ((midTail m j MD i1).tail) (gM :: L) ((midTail m j MD i1).headD gb)
    (markG (encNatsG as) ++ a0 :: R0) hbne hAllNe]
  rw [show ((midTail m j MD i1).headD gb ::
        ((midTail m j MD i1).tail ++ [gH])).reverse ++ gM :: L
      = (midTail m j MD i1 ++ [gH]).reverse ++ gM :: L from by rw [hMideq]; rfl]
  rw [TM.run_add]
  rw [walk7 (markG (encNatsG as)) a0 ((midTail m j MD i1 ++ [gH]).reverse ++ gM :: L) R0
    hPmark ha0.1 ha0.2]
  rw [show (t1 + 1 + (t2 + 1 + (t3 + 1))) = (t1 + 1) + (t2 + 1 + (t3 + 1)) from by omega,
    TM.run_add]
  rw [← hX, show encNatsG (t1 :: t2 :: t3 :: bs) = encNatG t1 ++ encNatsG (t2 :: t3 :: bs) from rfl]
  rw [item8 t1 ((markG (encNatsG as)).reverse ++ ((midTail m j MD i1 ++ [gH]).reverse ++ gM :: L))
    (encNatsG (t2 :: t3 :: bs))]
  rw [show (t2 + 1 + (t3 + 1)) = (t2 + 1) + (t3 + 1) from by omega, TM.run_add]
  rw [show encNatsG (t2 :: t3 :: bs) = encNatG t2 ++ encNatsG (t3 :: bs) from rfl]
  rw [item9 t2 ((markG (encNatG t1)).reverse ++ ((markG (encNatsG as)).reverse ++
    ((midTail m j MD i1 ++ [gH]).reverse ++ gM :: L))) (encNatsG (t3 :: bs))]
  rw [show encNatsG (t3 :: bs) = encNatG t3 ++ encNatsG bs from rfl]
  rw [item10 t3 ((markG (encNatG t2)).reverse ++ ((markG (encNatG t1)).reverse ++
    ((markG (encNatsG as)).reverse ++ ((midTail m j MD i1 ++ [gH]).reverse ++ gM :: L))))
    (encNatsG bs)]
  rw [show (markG (encNatG t3)).reverse ++ ((markG (encNatG t2)).reverse ++
        ((markG (encNatG t1)).reverse ++ ((markG (encNatsG as)).reverse ++
          ((midTail m j MD i1 ++ [gH]).reverse ++ gM :: L))))
      = backList (as ++ [t1, t2, t3]) m j MD i1 L from by
    rw [midTail_rev_gH]
    unfold backList
    have e1 : encNatsG (as ++ [t1, t2, t3])
        = encNatsG as ++ encNatG t1 ++ encNatG t2 ++ encNatG t3 := by
      rw [encNatsG_append]
      simp [encNatsG, encNatG, List.append_assoc]
    rw [e1]
    simp [markG_append, List.append_assoc]]

end TableDeck
#print axioms PvsNP.TableDeck.consume3
#print axioms PvsNP.TableDeck.midTail_rev_gH

#print axioms PvsNP.TableDeck.start_phase
#print axioms PvsNP.TableDeck.start_two
#print axioms PvsNP.TableDeck.consume3
