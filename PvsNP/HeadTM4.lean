import PvsNP.HeadTM3

/-!
# G5e：`headTM4` —— 直接吃**真实**查询串（`unary v = 1^v 0`，没有 `+1` 偏移）

`headTM3` 的口径是「值 `v` 编成 `v+1` 个 `o`」（`o^(v+1) z`）；而真实编码
`CodeBits.unary v = 1^v 0`，`map inpB` 之后就是 `o^v z`（见
`HeadTM3.headTM3_input_headPrefix`）。两者差 1；更麻烦的是 `v = 0` 时段是空的，
读头一上来就压在段尾哨兵 `hz` 上——`scanGen` 的前提（读头在 `o` 上）不满足。

本文件补上这条缝（**不改** `HeadTM` / `HeadTM2` / `HeadTM3` 的任何既有定理）：

1. `scanGen0`（空段：读头压在 `hz` 上，一步写回并右移进入下一段）与 `scanGenAll`
   （任意 `j : ℕ`（含 `0`）：`o^j z` 扫完、写计数块、停在下一段首格）；
2. `decHead4` / `decHead4_spec`：解码口径 = **段里 `o` 的个数**（不再 `- 1`）；
3. `headTM4_spec_real` / `headTM4_decode_real`：输入 = `map inpB (headPrefix s z S) ++ rest`，
   停机后读头停在 `rest` 首格，解码 = `[S, |z|, k, m, d, start, accept, reject, blank, inpF, inpT]`。

机器本身不用改：`headTM3` 每个「非 `o`」分支都是「写回原符号 + 右移」，
空段自然被跳过；`scanGen0` 就是这条事实的显式形式。
并且 `headTM3` 的拷贝循环 `loop_main N` 对 `N = 0` 也已成立（`final_all 0`），
所以 `z` 为空时也不用另起炉灶。
-/

namespace PvsNP
namespace HeadTM4

open PvsNP.HeadTM3

set_option maxHeartbeats 2000000

/-- 同一台机器（`headTM3` 的转移对空段天然兼容）。 -/
abbrev headTM4 : TM ℕ ΓH := PvsNP.HeadTM3.headTM3

theorem headTM4_blank : headTM4.blank = hz := rfl

/-! ## 1. 空段 / 任意段长的扫描 -/

/-- **空段**：读头压在段尾哨兵 `hz` 上，一步写回 `σ` 并右移（进入下一段首格）。 -/
theorem scanGen0 (M : TM ℕ ΓH) (q q' : ℕ) (σ : ΓH)
    (hA : q ≠ M.accept) (hR : q ≠ M.reject) (hbl : M.blank = hz)
    (hδ : M.δ q hz = (q', σ, Dir.right)) (L : List ΓH) (t : List ΓH) :
    M.run 1 ⟨q, L, hz, t⟩ = cfH q' (σ :: L) t :=
  stepGen_stop M q q' σ hA hR hbl hδ L t

/-- **通用扫描（含空段）**：对任意 `j : ℕ`（含 `0`），段 `o^j z` 扫完、涂成 `μ^j`、
写哨兵 `σ`，停在下一段首格。`j = 0` 时读头直接压在 `hz` 上（`scanGen0`）。 -/
theorem scanGenAll (M : TM ℕ ΓH) (q q' : ℕ) (μ σ : ΓH)
    (hA : q ≠ M.accept) (hR : q ≠ M.reject) (hbl : M.blank = hz)
    (hδo : M.δ q ho = (q, μ, Dir.right))
    (hδz : M.δ q hz = (q', σ, Dir.right)) :
    ∀ (j : ℕ) (L t : List ΓH),
      M.run (j + 1) (cfH q L (List.replicate j ho ++ hz :: t))
        = cfH q' (σ :: (List.replicate j μ ++ L)) t := by
  intro j
  cases j with
  | zero =>
    intro L t
    show M.run 1 ⟨q, L, hz, t⟩ = cfH q' (σ :: L) t
    exact stepGen_stop M q q' σ hA hR hbl hδz L t
  | succ k =>
    intro L t
    show M.run (k + 1 + 1) ⟨q, L, ho, List.replicate k ho ++ hz :: t⟩
      = cfH q' (σ :: (List.replicate (k + 1) μ ++ L)) t
    rw [scanGen M q q' μ σ hA hR hbl hδo hδz k L t, rep_cons_append k μ L]

/-! ## 2. 第一二段（真实口径）：`o^S z o^n z` → 状态 2 -/

theorem phase1_raw (S n : ℕ) (t : List ΓH) :
    headTM4.run ((S + 1) + (n + 1))
      (cfH 0 [] (List.replicate S ho ++ hz :: (List.replicate n ho ++ hz :: t)))
      = cfH 2 (hz :: (List.replicate n hx ++ (hs :: List.replicate S hy))) t := by
  have h1 : headTM4.run (S + 1)
      (cfH 0 [] (List.replicate S ho ++ hz :: (List.replicate n ho ++ hz :: t)))
      = cfH 1 (hs :: List.replicate S hy) (List.replicate n ho ++ hz :: t) := by
    rw [scanGenAll headTM4 0 1 hy hs (by decide) (by decide) headTM4_blank d0_o
      (d0_other hz hz_ne_ho) S [] _]
    simp
  have h2 : headTM4.run (n + 1)
      (cfH 1 (hs :: List.replicate S hy) (List.replicate n ho ++ hz :: t))
      = cfH 2 (hz :: (List.replicate n hx ++ (hs :: List.replicate S hy))) t :=
    scanGenAll headTM4 1 2 hx hz (by decide) (by decide) headTM4_blank d1_o
      (d1_other hz hz_ne_ho) n _ t
  rw [TM.run_add (M := headTM4) (S + 1) (n + 1), h1, h2]

/-! ## 3. 前三段（读 `S`、`|z|`、`z` 块） -/

/-- 拷贝循环步数（真实口径：`z` 块 `n` 格）。 -/
def copySteps (n : ℕ) : ℕ := 2 * n * n + 7 * n + 6

/-- **前三段（真实口径）**：`o^S z o^|z| z Z R` → `y^S hs hw^|z| z hm^|z| | R`（状态 9）。
`Z` 就是 `z` 的位块（长度 `|z|`），被拷贝循环整个改写成 `hm` 块。 -/
theorem read3_raw (S zl : ℕ) (Z R : List ΓH) (hZ : Z.length = zl)
    (h : ∀ b ∈ Z ++ R, b ≠ hm) :
    headTM4.run (((S + 1) + (zl + 1)) + copySteps zl)
      (cfH 0 [] (List.replicate S ho ++ hz :: (List.replicate zl ho ++ hz :: (Z ++ R))))
      = cfH 9 (List.replicate zl hm ++
          (hz :: (List.replicate zl hw ++ (hs :: List.replicate S hy)))) R := by
  have hdrop : (Z ++ R).drop zl = R := by
    rw [← hZ]
    exact drop_of_length Z R
  rw [copySteps,
    TM.run_add (M := headTM4) ((S + 1) + (zl + 1)) (2 * zl * zl + 7 * zl + 6),
    phase1_raw S zl (Z ++ R),
    loop_main zl (List.replicate S hy) (Z ++ R) h, hdrop]

/-! ## 4. 再加 `k`、`m` 两段（状态 9 → 11） -/

def headSteps5 (S zl k m : ℕ) : ℕ := ((S + 1) + (zl + 1) + copySteps zl) + ((k + 1) + (m + 1))

theorem read5_raw (S zl k m : ℕ) (Z R : List ΓH) (hZ : Z.length = zl)
    (h : ∀ b ∈ Z ++ (List.replicate k ho ++ hz :: (List.replicate m ho ++ hz :: R)), b ≠ hm) :
    headTM4.run (headSteps5 S zl k m)
      (cfH 0 [] (List.replicate S ho ++ hz :: (List.replicate zl ho ++ hz ::
        (Z ++ (List.replicate k ho ++ hz :: (List.replicate m ho ++ hz :: R))))))
      = cfH 11 (hz :: (List.replicate m hk2 ++
          (hz :: (List.replicate k hk1 ++ (List.replicate zl hm ++
            (hz :: (List.replicate zl hw ++ (hs :: List.replicate S hy)))))))) R := by
  rw [headSteps5,
    TM.run_add (M := headTM4) ((S + 1) + (zl + 1) + copySteps zl) ((k + 1) + (m + 1)),
    read3_raw S zl Z _ hZ h,
    TM.run_add (M := headTM4) (k + 1) (m + 1),
    scanGenAll headTM4 9 10 hk1 hz (by decide) (by decide) headTM4_blank d9_o
      (d9_other hz hz_ne_ho) k _ _,
    scanGenAll headTM4 10 11 hk2 hz (by decide) (by decide) headTM4_blank d10_o
      (d10_other hz hz_ne_ho) m _ R]

/-! ## 5. 十二段全读（真实口径） -/

def headSteps4 (S zl k m d st ac rj bl f t : ℕ) : ℕ :=
  headSteps5 S zl k m + ((d + 1) + ((st + 1) + ((ac + 1) + ((rj + 1) + ((bl + 1) + ((f + 1) + ((t + 1))))))))

theorem read12_raw (S zl k m d st ac rj bl f t : ℕ) (Z R : List ΓH) (hZ : Z.length = zl)
    (h : ∀ b ∈ Z ++ (List.replicate k ho ++ hz :: (List.replicate m ho ++ hz :: (List.replicate d ho ++ hz :: (List.replicate st ho ++ hz :: (List.replicate ac ho ++ hz :: (List.replicate rj ho ++ hz :: (List.replicate bl ho ++ hz :: (List.replicate f ho ++ hz :: (List.replicate t ho ++ hz :: (R)))))))))), b ≠ hm) :
    headTM4.run (headSteps4 S zl k m d st ac rj bl f t)
      (cfH 0 [] (List.replicate S ho ++ hz :: (List.replicate zl ho ++ hz :: (Z ++ (List.replicate k ho ++ hz :: (List.replicate m ho ++ hz :: (List.replicate d ho ++ hz :: (List.replicate st ho ++ hz :: (List.replicate ac ho ++ hz :: (List.replicate rj ho ++ hz :: (List.replicate bl ho ++ hz :: (List.replicate f ho ++ hz :: (List.replicate t ho ++ hz :: (R))))))))))))))
      = cfH 18 (hz :: (List.replicate t hj ++ (hz :: (List.replicate f hj ++ (hz :: (List.replicate bl hj ++ (hz :: (List.replicate rj hj ++ (hz :: (List.replicate ac hj ++ (hz :: (List.replicate st hj ++ (hz :: (List.replicate d hj ++ (hz :: (List.replicate m hk2 ++ (hz :: (List.replicate k hk1 ++ (List.replicate zl hm ++ (hz :: (List.replicate zl hw ++ (hs :: List.replicate S hy)))))))))))))))))))))) R := by
  rw [headSteps4,
    TM.run_add (M := headTM4) (headSteps5 S zl k m) ((d + 1) + ((st + 1) + ((ac + 1) + ((rj + 1) + ((bl + 1) + ((f + 1) + ((t + 1)))))))),
    read5_raw S zl k m Z _ hZ h,
    TM.run_add (M := headTM4) (d + 1) ((st + 1) + ((ac + 1) + ((rj + 1) + ((bl + 1) + ((f + 1) + ((t + 1))))))),
    scanGenAll headTM4 11 12 hj hz (by decide) (by decide) headTM4_blank d11_o
      (d11_other hz hz_ne_ho) d _ _,
    TM.run_add (M := headTM4) (st + 1) ((ac + 1) + ((rj + 1) + ((bl + 1) + ((f + 1) + ((t + 1)))))),
    scanGenAll headTM4 12 13 hj hz (by decide) (by decide) headTM4_blank d12_o
      (d12_other hz hz_ne_ho) st _ _,
    TM.run_add (M := headTM4) (ac + 1) ((rj + 1) + ((bl + 1) + ((f + 1) + ((t + 1))))),
    scanGenAll headTM4 13 14 hj hz (by decide) (by decide) headTM4_blank d13_o
      (d13_other hz hz_ne_ho) ac _ _,
    TM.run_add (M := headTM4) (rj + 1) ((bl + 1) + ((f + 1) + ((t + 1)))),
    scanGenAll headTM4 14 15 hj hz (by decide) (by decide) headTM4_blank d14_o
      (d14_other hz hz_ne_ho) rj _ _,
    TM.run_add (M := headTM4) (bl + 1) ((f + 1) + ((t + 1))),
    scanGenAll headTM4 15 16 hj hz (by decide) (by decide) headTM4_blank d15_o
      (d15_other hz hz_ne_ho) bl _ _,
    TM.run_add (M := headTM4) (f + 1) (t + 1),
    scanGenAll headTM4 16 17 hj hz (by decide) (by decide) headTM4_blank d16_o
      (d16_other hz hz_ne_ho) f _ _,
    scanGenAll headTM4 17 18 hj hz (by decide) (by decide) headTM4_blank d17_o
      (d17_other hz hz_ne_ho) t _ R]

/-! ## 6. `hm` 缺失的成套引理（拷贝循环要求右带无标记符） -/

theorem no_hm_pre (j : ℕ) (t : List ΓH) (ht : ∀ b ∈ t, b ≠ hm) :
    ∀ b ∈ List.replicate j ho ++ hz :: t, b ≠ hm := by
  intro b hb
  rcases List.mem_append.mp hb with h1 | h2
  · exact ne_hm_rep j ho ho_ne_hm b h1
  · rcases List.mem_cons.mp h2 with rfl | h3
    · exact hz_ne_hm
    · exact ht b h3

/-- 一叠段（`foldr`）+ 尾巴都不含 `hm`。 -/
theorem no_hm_foldr : ∀ (vs : List ℕ) (t : List ΓH), (∀ b ∈ t, b ≠ hm) →
    ∀ b ∈ vs.foldr (fun v acc => List.replicate v ho ++ hz :: acc) t, b ≠ hm
  | [], t, ht => ht
  | v :: vs, t, ht => by
    have ih := no_hm_foldr vs t ht
    intro b hb
    exact no_hm_pre v (vs.foldr (fun v acc => List.replicate v ho ++ hz :: acc) t) ih b hb

/-! ## 7. 解码：口径 = 段里 `o` 的个数（不再 `- 1`） -/

/-- 跳过 `hm` 块后正好是 `hk1` 段（`k = 0` 时是它的 `z` 结尾）。 -/
theorem skipM_hm_then (j k : ℕ) (t : List ΓH) :
    skipM (List.replicate j hm ++ (List.replicate k hk1 ++ hz :: t))
      = List.replicate k hk1 ++ hz :: t := by
  rw [skipM_hm_rep]
  cases k with
  | zero => simp [skipM, hz_ne_hm]
  | succ k' => exact skipM_rep_succ k' hk1 hk1_ne_hm (hz :: t)

/-- 从带子上读十二段头（**原样计数**，不减 1）。 -/
def decHead4 (l : List ΓH) : Option (List ℕ × List ΓH) :=
  (decY l).bind (fun p =>
  (decW p.2).bind (fun q =>
  (decK (skipM q.2)).bind (fun u =>
  (decM u.2).bind (fun v =>
  (decJ v.2).bind (fun a =>
  (decJ a.2).bind (fun b =>
  (decJ b.2).bind (fun c =>
  (decJ c.2).bind (fun dd =>
  (decJ dd.2).bind (fun e =>
  (decJ e.2).bind (fun g =>
  (decJ g.2).map (fun w =>
  ([p.1, q.1, u.1, v.1, a.1, b.1, c.1, dd.1, e.1, g.1, w.1], w.2))))))))))))

/-- **解码规格（原样计数）**：`y^S hs hw^zl z hm^zl hk1^k z ... hj^t z rest` → 十一个字段 + `rest`。 -/
theorem decHead4_spec (S zl k m d st ac rj bl f t : ℕ) (rest : List ΓH) :
    decHead4 (List.replicate S hy ++ hs :: (List.replicate zl hw ++ hz :: (List.replicate zl hm ++ (List.replicate k hk1 ++ hz :: (List.replicate m hk2 ++ hz :: (List.replicate d hj ++ hz :: (List.replicate st hj ++ hz :: (List.replicate ac hj ++ hz :: (List.replicate rj hj ++ hz :: (List.replicate bl hj ++ hz :: (List.replicate f hj ++ hz :: (List.replicate t hj ++ hz :: (rest)))))))))))))
      = some ([S, zl, k, m, d, st, ac, rj, bl, f, t], rest) := by
  unfold decHead4
  rw [decY_rep S]
  simp only [Option.bind_some]
  rw [decW_rep zl]
  simp only [Option.bind_some]
  rw [skipM_hm_then zl k]
  rw [decK_rep k]
  simp only [Option.bind_some]
  rw [decM_rep m]
  simp only [Option.bind_some]
  rw [decJ_rep d]; simp only [Option.bind_some]
  rw [decJ_rep st]; simp only [Option.bind_some]
  rw [decJ_rep ac]; simp only [Option.bind_some]
  rw [decJ_rep rj]; simp only [Option.bind_some]
  rw [decJ_rep bl]; simp only [Option.bind_some]
  rw [decJ_rep f]; simp only [Option.bind_some]
  rw [decJ_rep t]
  rfl

/-- 停机左带反过来 = 左→右的十二段（原样计数）。 -/
theorem rev_left4 (S zl k m d st ac rj bl f t : ℕ) (R : List ΓH) :
    (hz :: (List.replicate t hj ++ (hz :: (List.replicate f hj ++ (hz :: (List.replicate bl hj ++ (hz :: (List.replicate rj hj ++ (hz :: (List.replicate ac hj ++ (hz :: (List.replicate st hj ++ (hz :: (List.replicate d hj ++ (hz :: (List.replicate m hk2 ++ (hz :: (List.replicate k hk1 ++ (List.replicate zl hm ++ (hz :: (List.replicate zl hw ++ (hs :: List.replicate S hy)))))))))))))))))))))).reverse ++ R = List.replicate S hy ++ hs :: (List.replicate zl hw ++ hz :: (List.replicate zl hm ++ (List.replicate k hk1 ++ hz :: (List.replicate m hk2 ++ hz :: (List.replicate d hj ++ hz :: (List.replicate st hj ++ hz :: (List.replicate ac hj ++ hz :: (List.replicate rj hj ++ hz :: (List.replicate bl hj ++ hz :: (List.replicate f hj ++ hz :: (List.replicate t hj ++ hz :: (R)))))))))))) := by
  simp only [List.reverse_append, List.reverse_cons, rev_rep, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil]

/-! ## 8. 主交付：吃真实查询串 -/

/-- **主交付**：`headTM4` 从真实的查询串 `map inpB (headPrefix s z S) ++ rest` 出发，
`headSteps4 ...` 步停机（状态 18 = accept = reject），读头停在 `rest` 首格。

`rest` 是表段（`encNats (tableFlat s)`）之后的东西；唯一假设是其中不含标记符 `hm`
（`inpB` 只产生 `ho`/`hz`，真实表段编码同样不含 `hm`，所以这条是免费的）。
`rest = []` 时读头停在空白格上（见 `headTM4_spec_real_nil`）。 -/
theorem headTM4_spec_real (s : SpaceDecider) (z : List Bool) (S : ℕ) (rest : List ΓH)
    (hrest : ∀ b ∈ rest, b ≠ hm) :
    headTM4.run (headSteps4 S z.length s.k s.m s.d s.M.start.val s.M.accept.val
        s.M.reject.val s.M.blank.val (s.M.inp false).val (s.M.inp true).val)
      (cfH 0 [] (List.map inpB (Tape.headPrefix s z S) ++ rest))
      = cfH 18 (hz :: (List.replicate (s.M.inp true).val hj ++ (hz :: (List.replicate (s.M.inp false).val hj ++ (hz :: (List.replicate s.M.blank.val hj ++ (hz :: (List.replicate s.M.reject.val hj ++ (hz :: (List.replicate s.M.accept.val hj ++ (hz :: (List.replicate s.M.start.val hj ++ (hz :: (List.replicate s.d hj ++ (hz :: (List.replicate s.m hk2 ++ (hz :: (List.replicate s.k hk1 ++ (List.replicate z.length hm ++ (hz :: (List.replicate z.length hw ++ (hs :: List.replicate S hy)))))))))))))))))))))) rest := by
  have hinp : List.map inpB (Tape.headPrefix s z S) ++ rest = List.replicate S ho ++ hz :: (List.replicate z.length ho ++ hz :: (List.map inpB z ++ (List.replicate s.k ho ++ hz :: (List.replicate s.m ho ++ hz :: (List.replicate s.d ho ++ hz :: (List.replicate s.M.start.val ho ++ hz :: (List.replicate s.M.accept.val ho ++ hz :: (List.replicate s.M.reject.val ho ++ hz :: (List.replicate s.M.blank.val ho ++ hz :: (List.replicate (s.M.inp false).val ho ++ hz :: (List.replicate (s.M.inp true).val ho ++ hz :: (rest)))))))))))) := by
    rw [headTM3_input_headPrefix]
    simp only [List.append_assoc, List.singleton_append, List.nil_append, List.cons_append]
  have hZ' : ∀ b ∈ List.map inpB z, b ≠ hm := by
    intro b hb
    obtain ⟨a, -, hab⟩ := List.mem_map.mp hb
    rw [← hab]
    exact inpB_ne_hm a
  have hbig : ∀ b ∈ List.map inpB z ++ (List.replicate s.k ho ++ hz :: (List.replicate s.m ho ++ hz :: (List.replicate s.d ho ++ hz :: (List.replicate s.M.start.val ho ++ hz :: (List.replicate s.M.accept.val ho ++ hz :: (List.replicate s.M.reject.val ho ++ hz :: (List.replicate s.M.blank.val ho ++ hz :: (List.replicate (s.M.inp false).val ho ++ hz :: (List.replicate (s.M.inp true).val ho ++ hz :: (rest)))))))))), b ≠ hm :=
    ne_hm_append hZ' (no_hm_foldr [s.k, s.m, s.d, s.M.start.val, s.M.accept.val,
      s.M.reject.val, s.M.blank.val, (s.M.inp false).val, (s.M.inp true).val] rest hrest)
  rw [hinp]
  exact read12_raw S z.length s.k s.m s.d s.M.start.val s.M.accept.val s.M.reject.val
    s.M.blank.val (s.M.inp false).val (s.M.inp true).val (List.map inpB z) rest (by simp) hbig

/-- `rest = []`：读头落在空白上（`cfH` 的惯例：右带空时读头格 = 空白 `hz`）。 -/
theorem headTM4_spec_real_nil (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    headTM4.run (headSteps4 S z.length s.k s.m s.d s.M.start.val s.M.accept.val
        s.M.reject.val s.M.blank.val (s.M.inp false).val (s.M.inp true).val)
      (cfH 0 [] (List.map inpB (Tape.headPrefix s z S)))
      = cfH 18 (hz :: (List.replicate (s.M.inp true).val hj ++ (hz :: (List.replicate (s.M.inp false).val hj ++ (hz :: (List.replicate s.M.blank.val hj ++ (hz :: (List.replicate s.M.reject.val hj ++ (hz :: (List.replicate s.M.accept.val hj ++ (hz :: (List.replicate s.M.start.val hj ++ (hz :: (List.replicate s.d hj ++ (hz :: (List.replicate s.m hk2 ++ (hz :: (List.replicate s.k hk1 ++ (List.replicate z.length hm ++ (hz :: (List.replicate z.length hw ++ (hs :: List.replicate S hy)))))))))))))))))))))) [] := by
  simpa using headTM4_spec_real s z S [] (by intro b hb; simp at hb)

/-- **解码收口**：停机带子解回来就是十一个字段（原样计数）与 `rest`。 -/
theorem headTM4_decode_real (s : SpaceDecider) (z : List Bool) (S : ℕ)
    (r : ΓH) (rs : List ΓH) (h : ∀ b ∈ r :: rs, b ≠ hm) :
    decHead4 (tapeBits (headTM4.run (headSteps4 S z.length s.k s.m s.d s.M.start.val
        s.M.accept.val s.M.reject.val s.M.blank.val (s.M.inp false).val (s.M.inp true).val)
      (cfH 0 [] (List.map inpB (Tape.headPrefix s z S) ++ r :: rs))))
      = some ([S, z.length, s.k, s.m, s.d, s.M.start.val, s.M.accept.val, s.M.reject.val,
          s.M.blank.val, (s.M.inp false).val, (s.M.inp true).val], r :: rs) := by
  rw [headTM4_spec_real s z S (r :: rs) h, tapeBits_cons,
    rev_left4 S z.length s.k s.m s.d s.M.start.val s.M.accept.val s.M.reject.val
      s.M.blank.val (s.M.inp false).val (s.M.inp true).val (r :: rs)]
  simpa using decHead4_spec S z.length s.k s.m s.d s.M.start.val s.M.accept.val
    s.M.reject.val s.M.blank.val (s.M.inp false).val (s.M.inp true).val (r :: rs)

/-- 空尾版：填空白那一格照样进解码结果（`[hz]`），与 `tapeBits_nil` 的约定一致。 -/
theorem headTM4_decode_real_nil (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    decHead4 (tapeBits (headTM4.run (headSteps4 S z.length s.k s.m s.d s.M.start.val
        s.M.accept.val s.M.reject.val s.M.blank.val (s.M.inp false).val (s.M.inp true).val)
      (cfH 0 [] (List.map inpB (Tape.headPrefix s z S)))))
      = some ([S, z.length, s.k, s.m, s.d, s.M.start.val, s.M.accept.val, s.M.reject.val,
          s.M.blank.val, (s.M.inp false).val, (s.M.inp true).val], [hz]) := by
  rw [headTM4_spec_real_nil, tapeBits_nil,
    rev_left4 S z.length s.k s.m s.d s.M.start.val s.M.accept.val s.M.reject.val
      s.M.blank.val (s.M.inp false).val (s.M.inp true).val [hz]]
  simpa using decHead4_spec S z.length s.k s.m s.d s.M.start.val s.M.accept.val
    s.M.reject.val s.M.blank.val (s.M.inp false).val (s.M.inp true).val [hz]

end HeadTM4
end PvsNP

#print axioms PvsNP.HeadTM4.scanGen0
#print axioms PvsNP.HeadTM4.scanGenAll
#print axioms PvsNP.HeadTM4.phase1_raw
#print axioms PvsNP.HeadTM4.read3_raw
#print axioms PvsNP.HeadTM4.read5_raw
#print axioms PvsNP.HeadTM4.read12_raw
#print axioms PvsNP.HeadTM4.skipM_hm_then
#print axioms PvsNP.HeadTM4.decHead4_spec
#print axioms PvsNP.HeadTM4.rev_left4
#print axioms PvsNP.HeadTM4.headTM4_spec_real
#print axioms PvsNP.HeadTM4.headTM4_spec_real_nil
#print axioms PvsNP.HeadTM4.headTM4_decode_real
#print axioms PvsNP.HeadTM4.headTM4_decode_real_nil
