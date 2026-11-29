import PvsNP.FetchToCtr

/-!
# P33 C13：真计数机 `cntTM`（扫 `hw` 段数出块数 `q` → 吐 `o^(q+1)`）

C11 的 `ctrTM`（`CtrRewrite.lean`）把 `q K p₀` 当**机器参数**，`hw` 碎料被整段覆盖。
本文件补上「真计数」：一台**无参数**的机器 `cntTM`，读带子、数 `hw`、按数出来的个数吐 `o`。

## 带上编码（复用 `ΓH` 现有 10 个符号，不新增）

* 块编码（近端在前）：`segC q = [hw, hz, hw, hz, ...]`（`q` 块，每块 `hw` 后跟一个 `hz` 分隔）；
* `hs` = 深端哨兵**兼**归位标记（home）：入口 `⟨go, segC q ++ [hs], hs, []⟩`
  —— 头格是 home，左边的带子是「段 + 深端哨兵」；
* 计数标记：数过的 `hw` 改写成 `hx`（`markC`），分隔 `hz` 不动。

## 机器（四态 + 停机，`go / scan k / back k / emit r / halt`）

1. `go`：离开 home（写回 `hs`），左行进入段；
2. `scan k`：一路**左行**扫过段：遇 `hw` → `k+1` 并写 `hx`；遇 `hz` 照写；遇 `hs`（深端）→ 转头 `back k`；
3. `back k`：一路**右行**回来（每格原样写回），直到撞上 home（`hs`）→ 在 home 写第一个 `ho`，转入 `emit k`；
4. `emit r`：再往右写 `r` 个 `ho`（写到空白区），`r = 0` 时停机。

出口：左带 = `o^(q+1) ++ (标记后的段) ++ [hs]`（`q+1` 元块在最前，是**数出来的**个数）。

## 主定理（逐字）

```lean
theorem ctrCount_run (q : ℕ) :
    cntTM.run (5*q + 4) ⟨CCSt.go, segC q ++ [hs], hs, []⟩
      = ⟨CCSt.halt, List.replicate (q+1) ho ++ ((segC q).map markC ++ [hs]), hz, []⟩
```

步数 **`5q + 4`**（线性）：`1`（go）+ `2q`（左扫）+ `1`（深端转头）+ `2q`（右回）+ `1`（home 写首 `o`）
+ `q`（补写 `o`）+ `1`（停机）`= 5q + 4`。机器**没有任何参数**：`q` 完全由带子内容决定。

零 `sorry` / 零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace CtrCount

open PvsNP.HeadTM3
open PvsNP.FetchToCtr (fetchExitRest fetchExitRest_eq)
open PvsNP.SkipMul (cntRev segsH)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 0. 编码与计数 -/

/-- 计数标记：`hw` → `hx`（已数过），其余原样。 -/
def markC (g : ΓH) : ΓH := if g = hw then hx else g

/-- 数 `hw` 的个数（逐格数，无参数）。 -/
def cntHw : List ΓH → ℕ
  | [] => 0
  | g :: t => (if g = hw then 1 else 0) + cntHw t

/-- 块编码：`q` 块，每块 `hw hz`（近端在前）。 -/
def segC : ℕ → List ΓH
  | 0 => []
  | q + 1 => hw :: hz :: segC q

theorem markC_hw : markC hw = hx := by simp [markC]

theorem markC_of_ne {g : ΓH} (h : g ≠ hw) : markC g = g := by
  unfold markC; exact if_neg h

theorem markC_ne_hs {g : ΓH} (h : g ≠ hs) : markC g ≠ hs := by
  unfold markC
  split_ifs with h1
  · exact (by decide : (hx : ΓH) ≠ hs)
  · exact h

theorem hz_ne_hw : (hz : ΓH) ≠ hw := by decide

theorem segC_succ (q : ℕ) : segC (q + 1) = hw :: hz :: segC q := rfl

theorem segC_length (q : ℕ) : (segC q).length = 2 * q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [segC_succ]; simp [ih]; omega

theorem cntHw_segC (q : ℕ) : cntHw (segC q) = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    show (if (hw : ΓH) = hw then 1 else 0)
        + ((if (hz : ΓH) = hw then 1 else 0) + cntHw (segC q)) = q + 1
    rw [if_pos rfl, if_neg hz_ne_hw, ih]
    omega

theorem segC_mem (q : ℕ) : ∀ g ∈ segC q, g = hw ∨ g = hz := by
  induction q with
  | zero => intro g hg; simp [segC] at hg
  | succ q ih =>
    intro g hg
    rw [segC_succ] at hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | rfl | h
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih g h

theorem segC_ne_hs (q : ℕ) : ∀ g ∈ segC q, g ≠ hs := by
  intro g hg
  rcases segC_mem q g hg with h | h <;> (rw [h]; decide)

theorem segC_ne_cons_hs (q : ℕ) : ∀ g ∈ segC q ++ [hs], g ≠ hs ∨ g = hs := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact Or.inl (segC_ne_hs q g h)
  · simp only [List.mem_singleton] at h; exact Or.inr h

theorem segC_map_ne_hs (q : ℕ) : ∀ g ∈ (segC q).map markC, g ≠ hs := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
  exact markC_ne_hs (segC_ne_hs q a ha)

/-- `replicate` 的移位：`o^n ++ (o :: X) = o^(n+1) ++ X`。 -/
theorem rep_ho_shift : ∀ (n : ℕ) (X : List ΓH),
    List.replicate n ho ++ (ho :: X) = List.replicate (n + 1) ho ++ X
  | 0, X => rfl
  | n + 1, X => by
    rw [show List.replicate (n + 1) ho = ho :: List.replicate n ho from rfl,
      show List.replicate (n + 1 + 1) ho = ho :: List.replicate (n + 1) ho from rfl,
      List.cons_append, List.cons_append, rep_ho_shift n X]

/-! ## 1. 状态、转移、机器 -/

/-- 状态：`go` 起步；`scan k` 左扫（已数 `k` 个 `hw`）；`back k` 右行归位；
`emit r` 还要写 `r` 个 `o`；`halt` 停机。 -/
inductive CCSt where
  | go : CCSt
  | scan : ℕ → CCSt
  | back : ℕ → CCSt
  | emit : ℕ → CCSt
  | halt : CCSt
  deriving DecidableEq

/-- 转移（**无参数**）。 -/
def cntδ : CCSt → ΓH → CCSt × ΓH × Dir
  | .go, _ => (.scan 0, hs, Dir.left)
  | .scan k, g =>
      if g = hw then (.scan (k + 1), hx, Dir.left)
      else if g = hs then (.back k, hs, Dir.right)
      else (.scan k, g, Dir.left)
  | .back k, g => if g = hs then (.emit k, ho, Dir.right) else (.back k, g, Dir.right)
  | .emit 0, g => (.halt, g, Dir.stay)
  | .emit (r + 1), _ => (.emit r, ho, Dir.right)
  | .halt, g => (.halt, g, Dir.stay)

/-- 计数机。 -/
def cntTM : TM CCSt ΓH where
  start := .go
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := cntδ

theorem cnt_halted_iff (c : Cfg CCSt ΓH) : cntTM.halted c ↔ c.state = CCSt.halt := by
  simp [TM.halted, cntTM]

theorem cnt_ne_halt {c : Cfg CCSt ΓH} (h : c.state ≠ CCSt.halt) : ¬ cntTM.halted c := by
  rw [cnt_halted_iff]; exact h

/-- 转移表的逐态形态（`simp` 友好）。 -/
theorem cntδ_scan_hw (k : ℕ) :
    cntδ (.scan k) (hw : ΓH) = (.scan (k + 1), hx, Dir.left) := by
  show (if (hw : ΓH) = hw then (CCSt.scan (k + 1), hx, Dir.left)
      else if (hw : ΓH) = hs then (CCSt.back k, hs, Dir.right)
      else (CCSt.scan k, hw, Dir.left) : CCSt × ΓH × Dir) = (CCSt.scan (k + 1), hx, Dir.left)
  rw [if_pos rfl]

theorem cntδ_scan_hs (k : ℕ) :
    cntδ (.scan k) (hs : ΓH) = (.back k, hs, Dir.right) := by
  show (if (hs : ΓH) = hw then (CCSt.scan (k + 1), hx, Dir.left)
      else if (hs : ΓH) = hs then (CCSt.back k, hs, Dir.right)
      else (CCSt.scan k, hs, Dir.left) : CCSt × ΓH × Dir) = (CCSt.back k, hs, Dir.right)
  rw [if_neg (by decide : (hs : ΓH) ≠ hw), if_pos rfl]

theorem cntδ_scan_other (k : ℕ) {g : ΓH} (h1 : g ≠ hw) (h2 : g ≠ hs) :
    cntδ (.scan k) g = (.scan k, g, Dir.left) := by
  show (if g = hw then (CCSt.scan (k + 1), hx, Dir.left)
      else if g = hs then (CCSt.back k, hs, Dir.right)
      else (CCSt.scan k, g, Dir.left) : CCSt × ΓH × Dir) = (CCSt.scan k, g, Dir.left)
  rw [if_neg h1, if_neg h2]

theorem cntδ_back_other (k : ℕ) {g : ΓH} (h : g ≠ hs) :
    cntδ (.back k) g = (.back k, g, Dir.right) := by
  show (if g = hs then (CCSt.emit k, ho, Dir.right) else (CCSt.back k, g, Dir.right)
      : CCSt × ΓH × Dir) = (CCSt.back k, g, Dir.right)
  rw [if_neg h]

theorem cntδ_back_hs (k : ℕ) :
    cntδ (.back k) (hs : ΓH) = (.emit k, ho, Dir.right) := by
  show (if (hs : ΓH) = hs then (CCSt.emit k, ho, Dir.right) else (CCSt.back k, hs, Dir.right)
      : CCSt × ΓH × Dir) = (CCSt.emit k, ho, Dir.right)
  rw [if_pos rfl]

theorem cntδ_emit_zero (g : ΓH) : cntδ (.emit 0) g = (.halt, g, Dir.stay) := rfl

theorem cntδ_emit_pos (r : ℕ) (g : ΓH) :
    cntδ (.emit (r + 1)) g = (.emit r, ho, Dir.right) := rfl

/-! ## 2. 单步（带子按「头格 → 更深处」写成 `cfC s band right`） -/

/-- 配置的带子视角：`band` = 头格 ++ 左边的带（近端在前）。 -/
def cfC (s : CCSt) (band right : List ΓH) : Cfg CCSt ΓH :=
  match band with
  | [] => ⟨s, [], hz, right⟩
  | a :: t => ⟨s, t, a, right⟩

theorem cfC_cons (s : CCSt) (a : ΓH) (t right : List ΓH) :
    cfC s (a :: t) right = ⟨s, t, a, right⟩ := rfl

theorem cfC_state (s : CCSt) (band right : List ΓH) : (cfC s band right).state = s := by
  cases band <;> rfl

/-- 一步：`x = (s', a', d)` 给出转移时，就是 `move`。 -/
theorem step_of (c : Cfg CCSt ΓH) (h : c.state ≠ CCSt.halt) (s' : CCSt) (a' : ΓH)
    (d : Dir) (he : cntδ c.state c.head = (s', a', d)) :
    cntTM.step c = TM.move cntTM s' c.left a' c.right d := by
  have he' : cntTM.δ c.state c.head = (s', a', d) := he
  simp only [TM.step, ite_eq_right (cnt_ne_halt h), he']

/-- `go`：离开 home（写回 `hs`），左行进入段。 -/
theorem step_go (a : ΓH) (t r : List ΓH) :
    cntTM.run 1 (cfC CCSt.go (a :: t) r) = cfC (CCSt.scan 0) t (hs :: r) := by
  show cntTM.step (⟨CCSt.go, t, a, r⟩ : Cfg CCSt ΓH) = cfC (CCSt.scan 0) t (hs :: r)
  rw [step_of _ (by simp) _ _ _ rfl]
  cases t <;> rfl

/-- `scan`：遇 `hw` → 数一个、写 `hx`、左移。 -/
theorem step_scan_hw (k : ℕ) (t r : List ΓH) :
    cntTM.run 1 (cfC (CCSt.scan k) (hw :: t) r) = cfC (CCSt.scan (k + 1)) t (hx :: r) := by
  show cntTM.step (⟨CCSt.scan k, t, hw, r⟩ : Cfg CCSt ΓH)
      = cfC (CCSt.scan (k + 1)) t (hx :: r)
  rw [step_of _ (by simp) _ _ _ (cntδ_scan_hw k)]
  cases t <;> rfl

/-- `scan`：遇分隔（非 `hw`、非 `hs`）→ 照写、左移。 -/
theorem step_scan_other (k : ℕ) {g : ΓH} (t r : List ΓH) (h1 : g ≠ hw) (h2 : g ≠ hs) :
    cntTM.run 1 (cfC (CCSt.scan k) (g :: t) r) = cfC (CCSt.scan k) t (g :: r) := by
  show cntTM.step (⟨CCSt.scan k, t, g, r⟩ : Cfg CCSt ΓH) = cfC (CCSt.scan k) t (g :: r)
  rw [step_of _ (by simp) _ _ _ (cntδ_scan_other k h1 h2)]
  cases t <;> rfl

/-- `scan` 遇深端 `hs`：转头。 -/
theorem step_turn (k : ℕ) (l : List ΓH) (b : ΓH) (bs : List ΓH) :
    cntTM.run 1 (⟨CCSt.scan k, l, hs, b :: bs⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.back k, hs :: l, b, bs⟩ := by
  show cntTM.step (⟨CCSt.scan k, l, hs, b :: bs⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.back k, hs :: l, b, bs⟩
  rw [step_of _ (by simp) _ _ _ (cntδ_scan_hs k)]
  rfl

/-- `back`：非 home 格照写、右移。 -/
theorem step_back (k : ℕ) {a : ΓH} (t : List ΓH) (b : ΓH) (bs : List ΓH) (h : a ≠ hs) :
    cntTM.run 1 (⟨CCSt.back k, t, a, b :: bs⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.back k, a :: t, b, bs⟩ := by
  show cntTM.step (⟨CCSt.back k, t, a, b :: bs⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.back k, a :: t, b, bs⟩
  rw [step_of _ (by simp) _ _ _ (cntδ_back_other k h)]
  rfl

/-- `back` 撞上 home：写第一个 `o`，转 `emit`。 -/
theorem step_home (k : ℕ) (l : List ΓH) :
    cntTM.run 1 (⟨CCSt.back k, l, hs, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.emit k, ho :: l, hz, []⟩ := by
  show cntTM.step (⟨CCSt.back k, l, hs, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.emit k, ho :: l, hz, []⟩
  rw [step_of _ (by simp) _ _ _ (cntδ_back_hs k)]
  rfl

/-- `emit` 补写一个 `o`（右侧空白区）。 -/
theorem step_emit (r : ℕ) (l : List ΓH) (h : ΓH) :
    cntTM.run 1 (⟨CCSt.emit (r + 1), l, h, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.emit r, ho :: l, hz, []⟩ := by
  show cntTM.step (⟨CCSt.emit (r + 1), l, h, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.emit r, ho :: l, hz, []⟩
  rw [step_of _ (by simp) _ _ _ (cntδ_emit_pos r h)]
  rfl

/-- `emit 0`：停机。 -/
theorem step_halt (l : List ΓH) (h : ΓH) (r : List ΓH) :
    cntTM.run 1 (⟨CCSt.emit 0, l, h, r⟩ : Cfg CCSt ΓH) = ⟨CCSt.halt, l, h, r⟩ := by
  show cntTM.step (⟨CCSt.emit 0, l, h, r⟩ : Cfg CCSt ΓH) = ⟨CCSt.halt, l, h, r⟩
  rw [step_of _ (by simp) _ _ _ (cntδ_emit_zero h)]
  rfl

/-! ## 3. 三段运行引理 -/

/-- **左扫**：从「头格 = 段首、带 = 段 ++ [深端]」扫 `|W|` 步，落到深端；
右带收下「标记后的段」倒序（再叠回 home 值 `r`）。 -/
theorem scan_run (W : List ΓH) (k : ℕ) (r : List ΓH) (hne : ∀ g ∈ W, g ≠ hs) :
    cntTM.run W.length (cfC (CCSt.scan k) (W ++ [hs]) r)
      = ⟨CCSt.scan (k + cntHw W), [], hs, (W.map markC).reverse ++ r⟩ := by
  induction W generalizing k r with
  | nil =>
    show cfC (CCSt.scan k) ([] ++ [hs]) r
      = ⟨CCSt.scan (k + cntHw []), [], hs, (([] : List ΓH).map markC).reverse ++ r⟩
    rfl
  | cons a t ih =>
    have ha : a ≠ hs := hne a (by simp)
    have ht : ∀ g ∈ t, g ≠ hs := fun g hg => hne g (List.mem_cons_of_mem a hg)
    have hstep : cntTM.run 1 (cfC (CCSt.scan k) ((a :: t) ++ [hs]) r)
        = cfC (CCSt.scan (k + (if a = hw then 1 else 0))) (t ++ [hs]) (markC a :: r) := by
      show cntTM.run 1 (cfC (CCSt.scan k) (a :: (t ++ [hs])) r) = _
      by_cases h : a = hw
      · subst h
        rw [if_pos rfl]
        simpa [markC_hw] using step_scan_hw k (t ++ [hs]) r
      · rw [if_neg h]
        have hm : markC a = a := markC_of_ne h
        rw [hm]
        exact step_scan_other k (t ++ [hs]) r h ha
    rw [show (a :: t).length = 1 + t.length from by rw [List.length_cons]; omega, TM.run_add, hstep,
      ih (k + (if a = hw then 1 else 0)) (markC a :: r) ht]
    rw [show k + cntHw (a :: t) = k + (if a = hw then 1 else 0) + cntHw t from by
      show k + ((if a = hw then 1 else 0) + cntHw t) = _; omega]
    simp [List.map_cons, List.reverse_cons]

/-- **右行归位**：从「头格 = 一个已扫格（`h₀ ≠ hs`）、右带 = 段 ++ [home]」走 `|B| + 2` 步，
在 home 写首个 `o`，转入 `emit k`。 -/
theorem back_walk (k : ℕ) (l₀ : List ΓH) (h₀ : ΓH) (hh : h₀ ≠ hs) :
    ∀ (B : List ΓH), (∀ g ∈ B, g ≠ hs) →
    cntTM.run (B.length + 2) (⟨CCSt.back k, l₀, h₀, B ++ [hs]⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.emit k, ho :: (B.reverse ++ (h₀ :: l₀)), hz, []⟩ := by
  intro B
  induction B generalizing l₀ h₀ with
  | nil =>
    intro _
    show cntTM.run 2 ⟨CCSt.back k, l₀, h₀, hs :: ([] : List ΓH)⟩
      = ⟨CCSt.emit k, ho :: (([] : List ΓH).reverse ++ (h₀ :: l₀)), hz, []⟩
    rw [show cntTM.run 2 ⟨CCSt.back k, l₀, h₀, hs :: ([] : List ΓH)⟩
        = cntTM.run 1 (cntTM.run 1 ⟨CCSt.back k, l₀, h₀, hs :: ([] : List ΓH)⟩) from rfl,
      step_back k l₀ hs [] hh, step_home k (h₀ :: l₀)]
    rfl
  | cons b B' ih =>
    intro hB
    have hb : b ≠ hs := hB b (by simp)
    have hB' : ∀ g ∈ B', g ≠ hs := fun g hg => hB g (List.mem_cons_of_mem b hg)
    show cntTM.run (B'.length + 1 + 2) ⟨CCSt.back k, l₀, h₀, b :: (B' ++ [hs])⟩
      = ⟨CCSt.emit k, ho :: ((b :: B').reverse ++ (h₀ :: l₀)), hz, []⟩
    rw [show B'.length + 1 + 2 = 1 + (B'.length + 2) from by omega, TM.run_add,
      step_back k l₀ b (B' ++ [hs]) hh,
      ih (h₀ :: l₀) b hb hB']
    simp [List.reverse_cons, List.cons_append]

/-- **整段归位**：从深端（`scan k` 面对 `hs`，右带 = 段标记倒序 ++ [home]）一路右行，
走 `|B| + 2` 步，在 home 写首个 `o`。 -/
theorem turn_back (k : ℕ) (l₀ : List ΓH) (a : ΓH) (B : List ΓH)
    (ha : a ≠ hs) (hB : ∀ g ∈ B, g ≠ hs) :
    cntTM.run (B.length + 3) (⟨CCSt.scan k, l₀, hs, a :: (B ++ [hs])⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.emit k, ho :: (B.reverse ++ (a :: (hs :: l₀))), hz, []⟩ := by
  rw [show B.length + 3 = 1 + (B.length + 2) from by omega, TM.run_add,
    step_turn k l₀ a (B ++ [hs])]
  rw [back_walk k (hs :: l₀) a ha B hB]

/-- **补写 `o`**：从 `emit r` 再写 `r` 个 `o` 并停机。 -/
theorem emit_run (r : ℕ) (l : List ΓH) :
    cntTM.run (r + 1) (⟨CCSt.emit r, l, hz, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.halt, List.replicate r ho ++ l, hz, []⟩ := by
  induction r generalizing l with
  | zero =>
    show cntTM.run 1 ⟨CCSt.emit 0, l, hz, []⟩ = ⟨CCSt.halt, List.replicate 0 ho ++ l, hz, []⟩
    rw [step_halt]
    rfl
  | succ r ih =>
    show cntTM.run (r + 1 + 1) ⟨CCSt.emit (r + 1), l, hz, []⟩
      = ⟨CCSt.halt, List.replicate (r + 1) ho ++ l, hz, []⟩
    rw [show r + 1 + 1 = 1 + (r + 1) from by omega, TM.run_add, step_emit r l hz,
      ih (ho :: l)]
    rw [rep_ho_shift r l]

/-! ## 4. 主定理：`ctrCount_run` -/

/-- `q = 0`：段为空，直接数到 0，吐 1 个 `o`。（4 步） -/
theorem ctrCount_run_zero :
    cntTM.run 4 (⟨CCSt.go, segC 0 ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.halt, List.replicate 1 ho ++ ((segC 0).map markC ++ [hs]), hz, []⟩ := by
  decide

/-- `q = k+1`：`go`（1）→ 左扫 `2(k+1)` → 深端转头（1）→ 右回 `2(k+1)` → home（1）
→ 补写 `k+1` 个 `o` → 停机（1）。总 `5k + 9 = 5(k+1) + 4`。 -/
theorem ctrCount_run_succ (q : ℕ) :
    cntTM.run (5 * q + 9) (⟨CCSt.go, segC (q + 1) ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.halt, List.replicate (q + 2) ho ++ ((segC (q + 1)).map markC ++ [hs]),
          hz, []⟩ := by
  set W : List ΓH := segC (q + 1) with hW
  have hWcons : W = hw :: hz :: segC q := by rw [hW]; exact segC_succ q
  have hWne : W ≠ [] := by rw [hWcons]; simp
  have hWlen : W.length = 2 * (q + 1) := by rw [hW]; exact segC_length (q + 1)
  have hcnt : cntHw W = q + 1 := by rw [hW]; exact cntHw_segC (q + 1)
  have hne : ∀ g ∈ W, g ≠ hs := by rw [hW]; exact segC_ne_hs (q + 1)
  have hmbne : (W.map markC).reverse ≠ [] := by
    intro h
    have h1 : (W.map markC).length = 0 := by
      simpa using congrArg List.length h
    rw [List.length_map, hWlen] at h1
    omega
  have hmbne_hs : ∀ g ∈ (W.map markC).reverse, g ≠ hs := by
    intro g hg
    rw [List.mem_reverse] at hg
    exact segC_map_ne_hs (q + 1) g (by rwa [hW] at hg)
  -- ① go
  have s1 : cntTM.run 1 (⟨CCSt.go, W ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
      = cfC (CCSt.scan 0) (W ++ [hs]) [hs] := by
    rw [show (⟨CCSt.go, W ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
        = cfC CCSt.go (hs :: (W ++ [hs])) [] from rfl]
    exact step_go hs (W ++ [hs]) []
  -- ② 左扫
  have s2 : cntTM.run W.length (cfC (CCSt.scan 0) (W ++ [hs]) [hs])
      = ⟨CCSt.scan (cntHw W), [], hs, (W.map markC).reverse ++ [hs]⟩ := by
    rw [scan_run W 0 [hs] hne]
    rw [Nat.zero_add]
  -- ③ 转头 + 右回 + home
  have s3 : cntTM.run ((W.map markC).reverse.length + 2)
      (⟨CCSt.scan (cntHw W), [], hs, (W.map markC).reverse ++ [hs]⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.emit (cntHw W), ho :: (W.map markC ++ [hs]), hz, []⟩ := by
    obtain ⟨a, B, hmb'⟩ : ∃ a B, (W.map markC).reverse = a :: B := by
      cases h : (W.map markC).reverse with
      | nil => exact absurd h hmbne
      | cons a B => exact ⟨a, B, rfl⟩
    have ha : a ≠ hs := hmbne_hs a (by rw [hmb']; exact List.mem_cons_self)
    have hBa : ∀ g ∈ B, g ≠ hs := by
      intro g hg
      exact hmbne_hs g (by rw [hmb']; exact List.mem_cons_of_mem _ hg)
    have hrev : W.map markC = B.reverse ++ [a] := by
      conv_lhs => rw [← List.reverse_reverse (W.map markC)]
      rw [hmb', List.reverse_cons]
    have hlen : (a :: B).length + 2 = B.length + 3 := by rw [List.length_cons]
    rw [hmb', hrev, hlen]
    simpa [List.cons_append] using turn_back (cntHw W) [] a B ha hBa
  -- ④ 补写 o 并停机
  have s4 : cntTM.run (cntHw W + 1)
      (⟨CCSt.emit (cntHw W), ho :: (W.map markC ++ [hs]), hz, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.halt, List.replicate (cntHw W) ho ++ (ho :: (W.map markC ++ [hs])), hz, []⟩ :=
    emit_run (cntHw W) (ho :: (W.map markC ++ [hs]))
  have hmlen : (W.map markC).reverse.length = W.length := by simp
  rw [show 5 * q + 9 = 1 + (W.length + ((W.map markC).reverse.length + 2 + (cntHw W + 1)))
      from by rw [hmlen, hWlen]; omega]
  rw [TM.run_add, s1]
  rw [TM.run_add, s2]
  rw [TM.run_add, s3]
  rw [s4, hcnt, rep_ho_shift (q + 1) (W.map markC ++ [hs])]

/-- **`ctrCount_run`**：从 `⟨go, segC q ++ [hs], hs, []⟩` 跑 `5q + 4` 步，
数出 `q` 个块、吐 `o^(q+1)`，停机。最终左带 = `o^(q+1) ++ (标记后的段) ++ [hs]`。 -/
theorem ctrCount_run (q : ℕ) :
    cntTM.run (5 * q + 4) (⟨CCSt.go, segC q ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.halt, List.replicate (q + 1) ho ++ ((segC q).map markC ++ [hs]), hz, []⟩ := by
  cases q with
  | zero => exact ctrCount_run_zero
  | succ q =>
    have := ctrCount_run_succ q
    rw [show 5 * (q + 1) + 4 = 5 * q + 9 from by omega]
    exact this

/-! ## 5. `decide` 小例（`q = 0, 1, 2`） -/

example : cntTM.run (5 * 0 + 4) (⟨CCSt.go, segC 0 ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
    = ⟨CCSt.halt, List.replicate 1 ho ++ ((segC 0).map markC ++ [hs]), hz, []⟩ := by
  decide

example : cntTM.run (5 * 1 + 4) (⟨CCSt.go, segC 1 ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
    = ⟨CCSt.halt, List.replicate 2 ho ++ ((segC 1).map markC ++ [hs]), hz, []⟩ := by
  decide

example : cntTM.run (5 * 2 + 4) (⟨CCSt.go, segC 2 ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
    = ⟨CCSt.halt, List.replicate 3 ho ++ ((segC 2).map markC ++ [hs]), hz, []⟩ := by
  decide

/-! ## 6. 长度对齐（纯算术）：`|fetchExitRest|` 与 `q + K + p₀ + 3`

`fetchExitRest pre s L0 = (segsH pre).reverse ++ hx^s ++ hctr :: L0`，所以

`|fetchExitRest| = |segsH pre| + s + 1 + |L0|`，取 `s = |cntRev q m g| + 1`（真实的 `hx` 个数，
即 C11 的 `K`），则**唯一**能对上的 `p₀` 是 `|segsH pre| + |L0| - (q + 2)`
（`segsH`/`L0` 那块「余料」里，`q + 2` 个格子被 `q` 个 `o` 计数区和 `hctr`/锚格吃掉）。
条件 `q + 2 ≤ |segsH pre| + |L0|` 正好是「余料够长」。 -/

/-- `p₀` 由带子长度定出来（不是参数）。 -/
def p₀Of (pre : List ℕ) (q : ℕ) (L0 : List ΓH) : ℕ :=
  (segsH pre).length + L0.length - (q + 2)

theorem fetchExitRest_len (pre : List ℕ) (s : ℕ) (L0 : List ΓH) :
    (fetchExitRest pre s L0).length = (segsH pre).length + s + 1 + L0.length := by
  rw [fetchExitRest_eq]
  simp only [List.length_append, List.length_reverse, List.length_replicate, List.length_cons]
  omega

/-- **长度对齐定理**：`|fetchExitRest| = q + K + p₀ + 3`，其中 `K = |cntRev q m g| + 1`、
`p₀ = p₀Of pre q L0`。这正是 `transportHyp_holds`（C11）里那条 `hlen` 的**构造性**版本。 -/
theorem fetchExitRest_align (pre : List ℕ) (q m g : ℕ) (L0 : List ΓH)
    (hpad : q + 2 ≤ (segsH pre).length + L0.length) :
    (fetchExitRest pre ((cntRev q m g).length + 1) L0).length
      = q + ((cntRev q m g).length + 1) + p₀Of pre q L0 + 3 := by
  rw [fetchExitRest_len]
  unfold p₀Of
  omega

/-- 余料不够时 `p₀` 被截到 0，等式差多少（诚实记账：差 `q + 2 - (|segsH|+|L0|)`）。 -/
theorem fetchExitRest_align_deficit (pre : List ℕ) (q m g : ℕ) (L0 : List ΓH) :
    (fetchExitRest pre ((cntRev q m g).length + 1) L0).length + q + 2
      = q + ((cntRev q m g).length + 1) + ((segsH pre).length + L0.length) + 3 := by
  rw [fetchExitRest_len]
  omega

/-! ## 7. 相位内「状态族不变」：`scan` / `back` / `emit` 三段 partial -/

/-- 一步：`scan` 在「非深端」格上总是留在 `scan` 族。 -/
theorem scan_step_cfC (k : ℕ) {a : ΓH} (ha : a ≠ hs) (P r : List ΓH) :
    cntTM.run 1 (cfC (CCSt.scan k) ((a :: P) ++ [hs]) r)
      = cfC (CCSt.scan (k + (if a = hw then 1 else 0))) (P ++ [hs]) (markC a :: r) := by
  by_cases h : a = hw
  · subst h
    rw [if_pos rfl]
    simpa [markC_hw] using step_scan_hw k (P ++ [hs]) r
  · rw [if_neg h]
    rw [markC_of_ne h]
    exact step_scan_other k (P ++ [hs]) r h ha

/-- 左扫段：头 `|P|` 步内状态恒在 `scan` 族（不碰停机）。 -/
theorem scanL_state (k : ℕ) (P : List ΓH) (r : List ΓH) (hP : ∀ g ∈ P, g ≠ hs) :
    ∀ j ≤ P.length, ∃ k', (cntTM.run j (cfC (CCSt.scan k) (P ++ [hs]) r)).state = CCSt.scan k' := by
  induction P generalizing k r with
  | nil =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    exact ⟨k, rfl⟩
  | cons a P' ih =>
    have ha : a ≠ hs := hP a (by simp)
    have hP' : ∀ g ∈ P', g ≠ hs := fun g hg => hP g (List.mem_cons_of_mem _ hg)
    intro j hj
    cases j with
    | zero => exact ⟨k, rfl⟩
    | succ j =>
      have hj' : j ≤ P'.length := by simpa using hj
      rw [show j + 1 = 1 + j from by omega, TM.run_add, scan_step_cfC k ha P' r]
      exact ih (k + (if a = hw then 1 else 0)) (markC a :: r) hP' j hj'

/-- 右行段：头 `|B|+1` 步内状态恒为 `back k`（home 步在第 `|B|+2` 步）。 -/
theorem back_state (k : ℕ) (l : List ΓH) (h₀ : ΓH) (B : List ΓH)
    (hh : h₀ ≠ hs) (hB : ∀ g ∈ B, g ≠ hs) :
    ∀ j ≤ B.length + 1,
      (cntTM.run j (⟨CCSt.back k, l, h₀, B ++ [hs]⟩ : Cfg CCSt ΓH)).state = CCSt.back k := by
  induction B generalizing l h₀ with
  | nil =>
    intro j hj
    have hj1 : j ≤ 1 := by simpa using hj
    interval_cases j
    · rfl
    · show (cntTM.run 1 (⟨CCSt.back k, l, h₀, [hs]⟩ : Cfg CCSt ΓH)).state = CCSt.back k
      rw [step_back k l hs [] hh]
  | cons b B' ih =>
    have hb : b ≠ hs := hB b (by simp)
    have hB' : ∀ g ∈ B', g ≠ hs := fun g hg => hB g (List.mem_cons_of_mem _ hg)
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      have hj' : j ≤ B'.length + 1 := by simpa using hj
      rw [show j + 1 = 1 + j from by omega, TM.run_add]
      rw [show ((b :: B') ++ [hs]) = b :: (B' ++ [hs]) from rfl]
      rw [step_back k l b (B' ++ [hs]) hh]
      exact ih (h₀ :: l) b hb hB' j hj'

/-- `emit (r+1)` 单步后状态是 `emit r`。 -/
theorem step_emit_state (r' : ℕ) (c : Cfg CCSt ΓH) (h : c.state = CCSt.emit (r' + 1)) :
    (cntTM.step c).state = CCSt.emit r' := by
  rcases c with ⟨st, l, hd, rt⟩
  simp only at h
  subst h
  rw [step_of _ (by simp) _ _ _ (cntδ_emit_pos r' hd)]
  cases rt <;> rfl

/-- 补写段：`emit r` 起 `r` 步内状态恒为 `emit` 族（第 `r+1` 步才可能停机）。 -/
theorem emit_state (r : ℕ) (c : Cfg CCSt ΓH) (h : c.state = CCSt.emit r) :
    ∀ i ≤ r, (cntTM.run i c).state = CCSt.emit (r - i) := by
  intro i
  induction i generalizing r c with
  | zero => intro _; show c.state = CCSt.emit (r - 0); rw [Nat.sub_zero]; exact h
  | succ i ih =>
    intro hi
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hc : c.state = CCSt.emit (r' + 1) := hr' ▸ h
    have hst : (cntTM.run 1 c).state = CCSt.emit r' := step_emit_state r' c hc
    rw [show i + 1 = 1 + i from by omega, TM.run_add]
    rw [ih r' (cntTM.run 1 c) hst (by omega)]
    congr 1
    omega

/-! ## 8. 停机时刻（一般 `q`） -/

/-- `q = 0`：4 步前不 hail。 -/
theorem ctrCount_noHalt_zero :
    ∀ t, t < 4 → (cntTM.run t (⟨CCSt.go, segC 0 ++ [hs], hs, []⟩ : Cfg CCSt ΓH)).state
      ≠ CCSt.halt := by
  intro t ht
  interval_cases t <;> decide

/-- `q = k+1`：一般情形——四段（go / scan / back / emit）各自的相位不变式拼起来。 -/
theorem ctrCount_noHalt_succ (q : ℕ) :
    ∀ t, t < 5 * q + 9 →
      (cntTM.run t (⟨CCSt.go, segC (q + 1) ++ [hs], hs, []⟩ : Cfg CCSt ΓH)).state
        ≠ CCSt.halt := by
  set W : List ΓH := segC (q + 1) with hW
  have hWlen : W.length = 2 * (q + 1) := by rw [hW]; exact segC_length (q + 1)
  have hcnt : cntHw W = q + 1 := by rw [hW]; exact cntHw_segC (q + 1)
  have hneW : ∀ g ∈ W, g ≠ hs := by rw [hW]; exact segC_ne_hs (q + 1)
  have hmbne : (W.map markC).reverse ≠ [] := by
    intro h
    have h1 : (W.map markC).length = 0 := by simpa using congrArg List.length h
    rw [List.length_map, hWlen] at h1
    omega
  have hmbne_hs : ∀ g ∈ (W.map markC).reverse, g ≠ hs := by
    intro g hg
    rw [List.mem_reverse] at hg
    exact segC_map_ne_hs (q + 1) g (by rwa [hW] at hg)
  obtain ⟨a, B, hmb'⟩ : ∃ a B, (W.map markC).reverse = a :: B := by
    cases h : (W.map markC).reverse with
    | nil => exact absurd h hmbne
    | cons a B => exact ⟨a, B, rfl⟩
  have ha : a ≠ hs := hmbne_hs a (by rw [hmb']; exact List.mem_cons_self)
  have hBa : ∀ g ∈ B, g ≠ hs := by
    intro g hg
    exact hmbne_hs g (by rw [hmb']; exact List.mem_cons_of_mem _ hg)
  -- 四个边界
  have e1 : cntTM.run 1 (⟨CCSt.go, W ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
      = cfC (CCSt.scan 0) (W ++ [hs]) [hs] := by
    rw [show (⟨CCSt.go, W ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
        = cfC CCSt.go (hs :: (W ++ [hs])) [] from rfl]
    exact step_go hs (W ++ [hs]) []
  have e2 : cntTM.run (1 + W.length) (⟨CCSt.go, W ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.scan (cntHw W), [], hs, (W.map markC).reverse ++ [hs]⟩ := by
    rw [TM.run_add, e1]
    rw [scan_run W 0 [hs] hneW, Nat.zero_add]
  have e3 : cntTM.run (2 + W.length) (⟨CCSt.go, W ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.back (cntHw W), [hs], a, B ++ [hs]⟩ := by
    rw [show 2 + W.length = (1 + W.length) + 1 from by omega, TM.run_add, e2]
    rw [show ((W.map markC).reverse ++ [hs]) = a :: (B ++ [hs]) from by rw [hmb']; rfl]
    rw [step_turn (cntHw W) [] a (B ++ [hs])]
  have e4 : cntTM.run (2 + W.length + (B.length + 2))
      (⟨CCSt.go, W ++ [hs], hs, []⟩ : Cfg CCSt ΓH)
      = ⟨CCSt.emit (cntHw W), ho :: (B.reverse ++ (a :: (hs :: []))), hz, []⟩ := by
    rw [TM.run_add, e3]
    rw [show B.length + 2 + 0 = B.length + 2 from by omega]
    exact turn_back (cntHw W) [] a B ha hBa
  -- 步数账：`5q+9 = (2+|W|+|B|+2) + (cntHw W + 1)`
  have hBl : B.length + 1 = W.length := by
    have h := congrArg List.length hmb'
    simpa using h.symm
  have hN : 5 * q + 9 = (2 + W.length + (B.length + 2)) + (cntHw W + 1) := by
    rw [hcnt]
    omega
  intro t ht
  rw [hN] at ht
  -- 分段
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0
    show (cntTM.run 0 (⟨CCSt.go, W ++ [hs], hs, []⟩ : Cfg CCSt ΓH)).state ≠ CCSt.halt
    show (CCSt.go : CCSt) ≠ CCSt.halt
    intro h; cases h
  rcases Nat.lt_or_ge t (1 + W.length + 1) with hB1 | hB1
  · -- scan 段（含 go 之后）
    obtain ⟨j, rfl⟩ : ∃ j, t = 1 + j := ⟨t - 1, by omega⟩
    have hj : j ≤ W.length := by omega
    rw [TM.run_add, e1]
    obtain ⟨k', hk'⟩ := scanL_state 0 W [hs] hneW j hj
    rw [hk']
    intro h; cases h
  rcases Nat.lt_or_ge t (2 + W.length + (B.length + 1) + 1) with hB2 | hB2
  · -- back 段
    obtain ⟨j, hj_eq⟩ : ∃ j, t = (2 + W.length) + j := ⟨t - (2 + W.length), by omega⟩
    have hj : j ≤ B.length + 1 := by omega
    rw [show t = (2 + W.length) + j from hj_eq, TM.run_add, e3]
    rw [back_state (cntHw W) [hs] a B ha hBa j hj]
    intro h; cases h
  · -- emit 段
    obtain ⟨i, hi_eq⟩ : ∃ i, t = (2 + W.length + (B.length + 2)) + i :=
      ⟨t - (2 + W.length + (B.length + 2)), by omega⟩
    have hi : i ≤ cntHw W := by omega
    rw [show t = (2 + W.length + (B.length + 2)) + i from hi_eq, TM.run_add, e4]
    rw [emit_state (cntHw W) _ rfl i hi]
    intro h; cases h

/-- **`ctrCount_noHalt`**：`5q+4` 步内不进停机态。 -/
theorem ctrCount_noHalt (q : ℕ) :
    ∀ t, t < 5 * q + 4 →
      (cntTM.run t (⟨CCSt.go, segC q ++ [hs], hs, []⟩ : Cfg CCSt ΓH)).state ≠ CCSt.halt := by
  cases q with
  | zero => exact ctrCount_noHalt_zero
  | succ q =>
    rw [show 5 * (q + 1) + 4 = 5 * q + 9 from by omega]
    exact ctrCount_noHalt_succ q

/-! ## 7. 停机时刻（`q = 0,1,2` 逐字核对）

`5q + 4` 步整才进 `halt`；之前每一步的状态都 ≠ `halt`。
本段用 `interval_cases` + `decide` 对 `q = 0,1,2` 逐拍核对（一般 `q` 的写法见
`NOTES_P31_CTRCOUNT.md` §5：需要 `scan/back` 两段的 partial-run 记账，本轮未展开）。 -/

theorem ctrCount_noHalt_small (q : ℕ) (hq : q ≤ 2) :
    ∀ t, t < 5 * q + 4 →
      (cntTM.run t (⟨CCSt.go, segC q ++ [hs], hs, []⟩ : Cfg CCSt ΓH)).state ≠ CCSt.halt := by
  have hq3 : q < 3 := by omega
  interval_cases q <;> (intro t ht; interval_cases t <;> decide)

end CtrCount
end PvsNP
