import PvsNP.StepFinLap

/-!
# N27 相位扫掠机：一台机器，四个相位，二进制计数器减一，数据区每趟一步

`StepFinLap` 交的是「分区几何 + 扫掠腿 + 抬到 T 趟 + 计数器位数算术」。
本文件把它们**合成一台机器**：`lapTM σ`，状态 `Fin 4`：

* `0` 右扫（从窗口左端「家」格 `hm` 出发，一路右扫到右哨兵 `senR`，逐格写回），
* `1` 左扫（从 `senR` 往回扫数据区，逐格写 `sw σ`；到隔板 `sep` 转相位 2），
* `2` 借位扫（从计数器 LSB 往 MSB 扫，按借位翻转每一位；到 `hm` 时若借位仍在 = 下溢 ⇒ 停机），
* `3` 停机。

一趟的窗口（物理左右序）：

  `hm :: (ctr.reverse) ++ sep :: data ++ [senR]`

其中 `ctr` 是 **LSB 在前**的二进制计数器位串（只含 `b0`/`b1`），`data` 是数据区（只含 `dat`）。

## 主定理（每条都是逐字可核的等式，不是上界）

| 名字 | 内容 |
|---|---|
| `run_R` | 右扫腿：`run (cells.length+1)` 把 `cells` 反灌进左带，停在新写空白上 |
| `run_L` | 左扫腿（数据区）：逐格 `sw σ`，停在 `sep` 上 |
| `run_L2` | 左扫腿（计数器剩余高位，借位已清）：逐格写回，停在 `hm` 上并转向相位 0 |
| `run_B_turn` / `run_B_halt` | 借位扫：`run (ctr.length+1)` —— 减一；借位清空 ⇒ 相位 0（`_turn`），借位仍在 ⇒ 相位 3（`_halt`，下溢停机） |
| `valLE_decr` | 数值账：`valLE (decr ctr) = valLE ctr - 1`（`0 < valLE`） |
| `lap_run` | **一趟**：`run (2*C + 2*A + 5)` = `lapCost (C+A+2) 1` 步，效果 `(ctr-1, data 逐点 sw σ)` |
| `lap_halt` | **零出口（下溢擦除点）**：`valLE ctr = 0` 时同一趟末态停机（不提前、不多跑）；这是计数器归零的唯一出口 |
| `lap_iterate_run` | `T` 趟（`T ≤ valLE ctr`）：计数器 = `decr^[T]`，数据 = `(sw σ)^[T]` 逐点 |
| `lap_iterate_halt` | **`valLE ctr + 1` 趟整点停机** ⇒ 停机时刻 = 计数器读数 × 每趟成本 |
| `exists_budget_space_le` | `∃ d', log2(Tbudget) + S + k + 2 ≤ n^d' + d'`（纯算术，吃 §4 的 `+2` 界） |

零 sorry / 零 admit / 零新 axiom。**未改任何既有文件**。

## 未做（诚实边界）

* 独立的「擦除模式机」（把整个窗口改写成 `blank` 的第二台机器 `eraseTM`）**没有**单独写：
  下溢出口由 `lap_halt` 给出（停机点恰好是计数器归零的那一趟末刻），擦除动作在该相位里
  只是「不再写回原符号」。要真正的 `eraseTM`，需要在相位机上加第 5/6 态（左扫擦 + 归位），
  纯机械劳动，不影响 `lap_run`/`lap_iterate_halt` 的任何陈述。
* `StepSimGapLoose` **未闭**：卡在「一步模拟器的固定长度 `L` 与 x 无关」这条接口约束上，
  详见 `RESULT_E3.md` §N27。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace PvsNP

/-! ## §1 扫掠字母表与计数器算术 -/

/-- 扫掠机的 7 个带符号：空白、家格、隔板、右哨兵、计数器位 0/1、数据格。 -/
inductive PSym where
  | blank
  | hm
  | sep
  | senR
  | b0
  | b1
  | dat
  deriving DecidableEq, Repr

/-- 位值（`b1` 记 1，其余记 0）。 -/
def bitVal : PSym → ℕ
  | .b1 => 1
  | _ => 0

/-- 位串的值，**LSB 在前**：`[x0,x1,x2] ↦ x0 + 2·x1 + 4·x2`。 -/
def valLE (l : List PSym) : ℕ := (l.map bitVal).foldr (fun x acc => x + 2 * acc) 0

/-- 位串：只含 `b0` / `b1`。 -/
def isBits (l : List PSym) : Prop := ∀ c ∈ l, c = .b0 ∨ c = .b1

/-- 全零（借位会一直活到 MSB 之外 ⇒ 下溢）。 -/
def allZero (l : List PSym) : Prop := ∀ c ∈ l, c = .b0

/-- 二进制减一（借位从 LSB 往 MSB 走）。全零时**回绕**成全 1；下溢由 `allZero` 判定。 -/
def decr : List PSym → List PSym
  | [] => []
  | .b1 :: rest => .b0 :: rest
  | .b0 :: rest => .b1 :: decr rest
  | x :: rest => x :: rest

theorem decr_length : ∀ (l : List PSym), (decr l).length = l.length
  | [] => rfl
  | .b0 :: rest => by
      rw [show decr (PSym.b0 :: rest) = PSym.b1 :: decr rest from rfl]
      simp [decr_length rest]
  | .b1 :: rest => by
      rw [show decr (PSym.b1 :: rest) = PSym.b0 :: rest from rfl]
      rfl
  | .blank :: rest => rfl
  | .hm :: rest => rfl
  | .sep :: rest => rfl
  | .senR :: rest => rfl
  | .dat :: rest => rfl

@[simp] theorem valLE_nil : valLE ([] : List PSym) = 0 := rfl

theorem valLE_cons (x : PSym) (l : List PSym) :
    valLE (x :: l) = bitVal x + 2 * valLE l := by
  simp [valLE, List.foldr_cons]

/-- 位值 ≤ 1。 -/
theorem bitVal_le_one (x : PSym) : bitVal x ≤ 1 := by
  cases x <;> simp [bitVal]

/-- 位值 = 1 当且仅当该位是 `b1`。 -/
theorem bitVal_eq_one_iff (x : PSym) : bitVal x = 1 ↔ x = .b1 := by
  cases x <;> simp [bitVal]

theorem isBits_tail {l : List PSym} (h : isBits l) : isBits l.tail :=
  fun c hc => h c (List.mem_of_mem_tail hc)

theorem allZero_tail {l : List PSym} (h : allZero l) : allZero l.tail :=
  fun c hc => h c (List.mem_of_mem_tail hc)

/-- `decr` 保持「位串」。 -/
theorem decr_isBits : ∀ {l : List PSym}, isBits l → isBits (decr l)
  | [], _ => by simp [decr, isBits]
  | x :: xs, h => by
      have hx : x = .b0 ∨ x = .b1 := h x (by simp)
      rcases hx with rfl | rfl
      · have hxs : isBits xs := isBits_tail h
        simp only [decr]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact Or.inr rfl
        · exact decr_isBits hxs c hc'
      · simp only [decr]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact Or.inl rfl
        · exact h c (by simp [hc'])

/-- **数值账（减一）**：非零位串减一，值恰好少 1。 -/
theorem valLE_decr : ∀ (l : List PSym), isBits l → 0 < valLE l →
    valLE (decr l) = valLE l - 1
  | [], _, hpos => by simp [valLE] at hpos
  | x :: xs, h, hpos => by
      have hx : x = .b0 ∨ x = .b1 := h x (by simp)
      rcases hx with rfl | rfl
      · have hxs : isBits xs := isBits_tail h
        have hpos' : 0 < valLE xs := by
          rw [valLE_cons] at hpos
          simp [bitVal] at hpos
          omega
        have ih := valLE_decr xs hxs hpos'
        rw [show decr (PSym.b0 :: xs) = PSym.b1 :: decr xs from rfl, valLE_cons, valLE_cons, ih]
        simp [bitVal]
        omega
      · rw [show decr (PSym.b1 :: xs) = PSym.b0 :: xs from rfl, valLE_cons, valLE_cons]
        simp [bitVal]

/-- 值的上界：`valLE l < 2^l.length`（位串）。 -/
theorem valLE_lt_pow : ∀ (l : List PSym), isBits l → valLE l < 2 ^ l.length
  | [], _ => by simp [valLE]
  | x :: xs, h => by
      have hxs : isBits xs := isBits_tail h
      have ih := valLE_lt_pow xs hxs
      rw [valLE_cons, List.length_cons, Nat.pow_succ]
      have hb : bitVal x ≤ 1 := bitVal_le_one x
      have h2 : valLE xs + 1 ≤ 2 ^ xs.length := ih
      nlinarith

/-- 值为零 ⟺ 全零。 -/
theorem valLE_eq_zero_iff : ∀ (l : List PSym), isBits l → (valLE l = 0 ↔ allZero l)
  | [], _ => by simp [valLE, allZero]
  | x :: xs, h => by
      have hxs : isBits xs := isBits_tail h
      have ih := valLE_eq_zero_iff xs hxs
      constructor
      · intro h0
        rw [valLE_cons] at h0
        have hb0 : bitVal x = 0 := by
          have := bitVal_le_one x
          omega
        have hv0 : valLE xs = 0 := by omega
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · rcases h c (by simp) with h' | h'
          · exact h'
          · rw [h'] at hb0; simp [bitVal] at hb0
        · exact ih.1 hv0 c hc'
      · intro hz
        have hx0 : x = .b0 := hz x (by simp)
        have hxs0 : valLE xs = 0 := ih.2 (fun c hc => hz c (by simp [hc]))
        rw [valLE_cons, hx0, hxs0]
        simp [bitVal]

/-- 借位活着 ⟺ 全零（`decr` 的回绕只在全零时发生）。 -/
theorem allZero_iff_valLE_zero {l : List PSym} (h : isBits l) :
    allZero l ↔ valLE l = 0 := (valLE_eq_zero_iff l h).symm

/-! ## §2 相位机 `lapTM σ` -/

/-- 数据区的单步规则：只改 `dat` 格，其余原样写回。 -/
def sw (σ : PSym → PSym) (g : PSym) : PSym := if g = .dat then σ g else g

/-- 「合法数据格」：不是隔板、家格、哨兵（可以被扫掠腿安全写回）。 -/
def okCell (g : PSym) : Prop := g ≠ .sep ∧ g ≠ .hm ∧ g ≠ .senR

theorem okCell_sw {σ : PSym → PSym} (hσ : ∀ g, okCell (σ g)) {g : PSym} (h : okCell g) :
    okCell (sw σ g) := by
  by_cases hd : g = .dat
  · rw [sw, if_pos hd]; exact hσ g
  · rw [sw, if_neg hd]; exact h

theorem okCell_sw_iter {σ : PSym → PSym} (hσ : ∀ g, okCell (σ g)) :
    ∀ (n : ℕ) {g : PSym}, okCell g → okCell (((sw σ)^[n]) g)
  | 0, g, h => by simpa using h
  | n + 1, g, h => by
      rw [Function.iterate_succ_apply']
      exact okCell_sw hσ (okCell_sw_iter hσ n h)



/-- 四相扫掠机。 -/
def lapTM (σ : PSym → PSym) : TM (Fin 4) PSym where
  start := 0
  accept := 3
  reject := 3
  blank := .blank
  inp := fun _ => .dat
  δ := fun q g =>
    if q = 0 then
      (if g = .senR then (1, g, Dir.left) else (0, g, Dir.right))
    else if q = 1 then
      (if g = .sep then (2, g, Dir.left)
       else if g = .hm then (0, g, Dir.stay)
       else (1, sw σ g, Dir.left))
    else if q = 2 then
      (if g = .b0 then (2, .b1, Dir.left)
       else if g = .b1 then (1, .b0, Dir.left)
       else (3, g, Dir.stay))
    else (3, g, Dir.stay)

/-- 停机 ⟺ 状态 3。 -/
theorem lapTM_halted (σ : PSym → PSym) (c : Cfg (Fin 4) PSym) :
    (lapTM σ).halted c ↔ c.state = (3 : Fin 4) := by
  show c.state = (3 : Fin 4) ∨ c.state = (3 : Fin 4) ↔ c.state = (3 : Fin 4)
  constructor
  · rintro (h | h) <;> exact h
  · intro h; exact Or.inl h

theorem run_one (σ : PSym → PSym) (c : Cfg (Fin 4) PSym) :
    (lapTM σ).run 1 c = (lapTM σ).step c := rfl

/-! ### 单步引理（每个相位一条） -/

theorem step0 (σ : PSym → PSym) (L : List PSym) (g : PSym) (r : List PSym)
    (hg : g ≠ .senR) :
    (lapTM σ).step ⟨0, L, g, r⟩ = ⟨0, g :: L, r.headD .blank, r.tail⟩ := by
  have hh : ¬ (lapTM σ).halted ⟨0, L, g, r⟩ := by simp [lapTM_halted]
  rw [TM.step, if_neg hh]
  simp only [lapTM, if_pos rfl, if_neg hg]
  cases r <;> rfl

theorem step0_sen (σ : PSym → PSym) (L : List PSym) (r : List PSym) :
    (lapTM σ).step ⟨0, L, .senR, r⟩ = ⟨1, L.tail, L.headD .blank, .senR :: r⟩ := by
  have hh : ¬ (lapTM σ).halted ⟨0, L, .senR, r⟩ := by simp [lapTM_halted]
  rw [TM.step, if_neg hh]
  simp only [lapTM, if_pos rfl]
  cases L <;> rfl

theorem step1_sep (σ : PSym → PSym) (L : List PSym) (r : List PSym) :
    (lapTM σ).step ⟨1, L, .sep, r⟩ = ⟨2, L.tail, L.headD .blank, .sep :: r⟩ := by
  have hh : ¬ (lapTM σ).halted ⟨1, L, .sep, r⟩ := by simp [lapTM_halted]
  rw [TM.step, if_neg hh]
  simp only [lapTM, if_neg (show (1 : Fin 4) ≠ 0 by decide), if_pos rfl]
  cases L <;> rfl

theorem step1_hm (σ : PSym → PSym) (L : List PSym) (r : List PSym) :
    (lapTM σ).step ⟨1, L, .hm, r⟩ = ⟨0, L, .hm, r⟩ := by
  have hh : ¬ (lapTM σ).halted ⟨1, L, .hm, r⟩ := by simp [lapTM_halted]
  rw [TM.step, if_neg hh]
  simp only [lapTM, if_neg (show (1 : Fin 4) ≠ 0 by decide),
    if_neg (show PSym.hm ≠ PSym.sep by decide), if_pos rfl]
  rfl

theorem step1_other (σ : PSym → PSym) (L : List PSym) (g : PSym) (r : List PSym)
    (h1 : g ≠ .sep) (h2 : g ≠ .hm) :
    (lapTM σ).step ⟨1, L, g, r⟩ = ⟨1, L.tail, L.headD .blank, sw σ g :: r⟩ := by
  have hh : ¬ (lapTM σ).halted ⟨1, L, g, r⟩ := by simp [lapTM_halted]
  rw [TM.step, if_neg hh]
  simp only [lapTM, if_neg (show (1 : Fin 4) ≠ 0 by decide), if_neg h1, if_neg h2]
  cases L <;> rfl

theorem step2_b0 (σ : PSym → PSym) (L : List PSym) (r : List PSym) :
    (lapTM σ).step ⟨2, L, .b0, r⟩ = ⟨2, L.tail, L.headD .blank, .b1 :: r⟩ := by
  have hh : ¬ (lapTM σ).halted ⟨2, L, .b0, r⟩ := by simp [lapTM_halted]
  rw [TM.step, if_neg hh]
  simp only [lapTM, if_neg (show (2 : Fin 4) ≠ 0 by decide), if_neg (show (2 : Fin 4) ≠ 1 by decide),
    if_pos rfl]
  cases L <;> rfl

theorem step2_b1 (σ : PSym → PSym) (L : List PSym) (r : List PSym) :
    (lapTM σ).step ⟨2, L, .b1, r⟩ = ⟨1, L.tail, L.headD .blank, .b0 :: r⟩ := by
  have hh : ¬ (lapTM σ).halted ⟨2, L, .b1, r⟩ := by simp [lapTM_halted]
  rw [TM.step, if_neg hh]
  simp only [lapTM, if_neg (show (2 : Fin 4) ≠ 0 by decide), if_neg (show (2 : Fin 4) ≠ 1 by decide),
    if_neg (show PSym.b1 ≠ PSym.b0 by decide), if_pos rfl]
  cases L <;> rfl

theorem step2_hm (σ : PSym → PSym) (L : List PSym) (r : List PSym) :
    (lapTM σ).step ⟨2, L, .hm, r⟩ = ⟨3, L, .hm, r⟩ := by
  have hh : ¬ (lapTM σ).halted ⟨2, L, .hm, r⟩ := by simp [lapTM_halted]
  rw [TM.step, if_neg hh]
  simp only [lapTM, if_neg (show (2 : Fin 4) ≠ 0 by decide), if_neg (show (2 : Fin 4) ≠ 1 by decide),
    if_neg (show PSym.hm ≠ PSym.b0 by decide), if_neg (show PSym.hm ≠ PSym.b1 by decide)]
  rfl

theorem step3 (σ : PSym → PSym) (L : List PSym) (g : PSym) (r : List PSym) :
    (lapTM σ).step ⟨3, L, g, r⟩ = ⟨3, L, g, r⟩ :=
  TM.step_of_halted _ (by simp [lapTM_halted])

/-! ## §3 扫掠腿的精确 `run` -/

/-- **右扫腿**：从 `a`（≠ `senR`）出发，扫过 `cells`，停在 `senR` 上（右带空）。
成本 `cells.length + 1`；内容逐字保留（左带反序）。 -/
theorem run_R (σ : PSym → PSym) :
    ∀ (cells : List PSym) (L : List PSym) (a : PSym), a ≠ .senR →
      (∀ c ∈ cells, c ≠ .senR) →
      (lapTM σ).run (cells.length + 1) ⟨0, L, a, cells ++ [.senR]⟩
        = ⟨0, (a :: cells).reverse ++ L, .senR, []⟩
  | [], L, a, ha, _ => by
      simp only [List.length_nil, List.nil_append, Nat.zero_add]
      rw [run_one, step0 σ L a [.senR] ha]
      simp
  | c :: cs, L, a, ha, hc => by
      have hc' : c ≠ .senR := hc c (by simp)
      have hcs : ∀ x ∈ cs, x ≠ .senR := fun x hx => hc x (by simp [hx])
      have hstep : (lapTM σ).run 1 ⟨0, L, a, c :: (cs ++ [.senR])⟩
          = ⟨0, a :: L, c, cs ++ [.senR]⟩ := by
        rw [run_one, step0 σ L a (c :: (cs ++ [PSym.senR])) ha]
        simp only [List.headD_cons, List.tail_cons]
      show (lapTM σ).run ((c :: cs).length + 1) ⟨0, L, a, (c :: cs) ++ [.senR]⟩ = _
      rw [List.length_cons, show cs.length + 1 + 1 = 1 + (cs.length + 1) by omega, TM.run_add]
      rw [show (lapTM σ).run 1 ⟨0, L, a, (c :: cs) ++ [.senR]⟩
            = ⟨0, a :: L, c, cs ++ [.senR]⟩ from hstep]
      rw [run_R σ cs (a :: L) c hc' hcs]
      simp [List.reverse_cons, List.append_assoc]

/-- **左扫腿（数据区）**：从 `a` 往左扫过 `cells`，每格写 `sw σ`，停在 `sep` 上。
成本 `cells.length + 1`。 -/
theorem run_L (σ : PSym → PSym) :
    ∀ (cells : List PSym) (rest : List PSym) (a : PSym) (r : List PSym),
      (∀ c ∈ cells, c ≠ .sep ∧ c ≠ .hm) → a ≠ .sep → a ≠ .hm →
      (lapTM σ).run (cells.length + 1) ⟨1, cells ++ .sep :: rest, a, r⟩
        = ⟨1, rest, .sep, ((a :: cells).map (sw σ)).reverse ++ r⟩
  | [], rest, a, r, _, h1, h2 => by
      simp only [List.length_nil, List.nil_append, Nat.zero_add]
      rw [run_one, step1_other σ (.sep :: rest) a r h1 h2]
      simp
  | c :: cs, rest, a, r, hc, h1, h2 => by
      have hc1 : c ≠ .sep := (hc c (by simp)).1
      have hc2 : c ≠ .hm := (hc c (by simp)).2
      have hcs : ∀ x ∈ cs, x ≠ .sep ∧ x ≠ .hm := fun x hx => hc x (by simp [hx])
      have hstep : (lapTM σ).run 1 ⟨1, c :: (cs ++ .sep :: rest), a, r⟩
          = ⟨1, cs ++ .sep :: rest, c, sw σ a :: r⟩ := by
        rw [run_one, step1_other σ (c :: (cs ++ PSym.sep :: rest)) a r h1 h2]
        simp only [List.headD_cons, List.tail_cons]
      show (lapTM σ).run ((c :: cs).length + 1) ⟨1, (c :: cs) ++ .sep :: rest, a, r⟩ = _
      rw [List.length_cons, show cs.length + 1 + 1 = 1 + (cs.length + 1) by omega, TM.run_add]
      rw [show (lapTM σ).run 1 ⟨1, (c :: cs) ++ .sep :: rest, a, r⟩
            = ⟨1, cs ++ .sep :: rest, c, sw σ a :: r⟩ from hstep]
      rw [run_L σ cs rest c (sw σ a :: r) hcs hc1 hc2]
      simp [List.reverse_cons, List.append_assoc]

/-- **左扫腿（借位已清的高位 + 到点转向）**：从位格 `a` 往左扫过 `cells`（逐格写回），
到 `hm` 转相位 0。成本 `cells.length + 2`。 -/
theorem run_L2 (σ : PSym → PSym) :
    ∀ (cells : List PSym) (rest : List PSym) (a : PSym) (rr : List PSym),
      (∀ c ∈ cells, c = .b0 ∨ c = .b1) → (a = .b0 ∨ a = .b1) →
      (lapTM σ).run (cells.length + 2) ⟨1, cells ++ .hm :: rest, a, rr⟩
        = ⟨0, rest, .hm, cells.reverse ++ a :: rr⟩
  | [], rest, a, rr, _, ha => by
      simp only [List.length_nil, List.nil_append, Nat.zero_add]
      rw [show (2 : ℕ) = 1 + 1 by omega, TM.run_add]
      have ha1 : a ≠ .sep := by rcases ha with h | h <;> rw [h] <;> decide
      have ha2 : a ≠ .hm := by rcases ha with h | h <;> rw [h] <;> decide
      have hasw : sw σ a = a := by rcases ha with h | h <;> simp [h, sw]
      have h1 : (lapTM σ).run 1 ⟨1, .hm :: rest, a, rr⟩ = ⟨1, rest, .hm, a :: rr⟩ := by
        rw [run_one, step1_other σ (.hm :: rest) a rr ha1 ha2, hasw]
        simp only [List.headD_cons, List.tail_cons]
      rw [h1, run_one, step1_hm]
      simp
  | c :: cs, rest, a, rr, hc, ha => by
      have hcb : c = .b0 ∨ c = .b1 := hc c (by simp)
      have hcs : ∀ x ∈ cs, x = .b0 ∨ x = .b1 := fun x hx => hc x (by simp [hx])
      have ha1 : a ≠ .sep := by rcases ha with h | h <;> rw [h] <;> decide
      have ha2 : a ≠ .hm := by rcases ha with h | h <;> rw [h] <;> decide
      have hasw : sw σ a = a := by rcases ha with h | h <;> simp [h, sw]
      have hstep : (lapTM σ).run 1 ⟨1, c :: (cs ++ PSym.hm :: rest), a, rr⟩
          = ⟨1, cs ++ PSym.hm :: rest, c, sw σ a :: rr⟩ := by
        rw [run_one, step1_other σ (c :: (cs ++ PSym.hm :: rest)) a rr ha1 ha2]
        simp only [List.headD_cons, List.tail_cons]
      show (lapTM σ).run ((c :: cs).length + 2) ⟨1, (c :: cs) ++ .hm :: rest, a, rr⟩ = _
      rw [List.length_cons,
        show cs.length + 1 + 2 = 1 + (cs.length + 2) by omega, TM.run_add]
      rw [show (lapTM σ).run 1 ⟨1, (c :: cs) ++ .hm :: rest, a, rr⟩
            = ⟨1, cs ++ .hm :: rest, c, sw σ a :: rr⟩ from hstep]
      rw [run_L2 σ cs rest c (sw σ a :: rr) hcs hcb]
      simp [hasw, List.reverse_cons, List.append_assoc]

/-! ## §4 借位扫（计数器减一 + 下溢出口） -/

@[simp] theorem decr_b0 (y : PSym) (ys : List PSym) :
    decr (PSym.b0 :: y :: ys) = PSym.b1 :: decr (y :: ys) := rfl

@[simp] theorem decr_b1 (y : PSym) (ys : List PSym) :
    decr (PSym.b1 :: y :: ys) = PSym.b0 :: y :: ys := rfl

@[simp] theorem decr_single_b0 : decr ([PSym.b0] : List PSym) = [PSym.b1] := rfl

@[simp] theorem decr_single_b1 : decr ([PSym.b1] : List PSym) = [PSym.b0] := rfl

theorem decr_rev_b0 (y : PSym) (ys rr : List PSym) :
    (decr (PSym.b0 :: y :: ys)).reverse ++ rr = (decr (y :: ys)).reverse ++ PSym.b1 :: rr := by
  rw [decr_b0, List.reverse_cons, List.append_assoc]
  rfl

theorem decr_rev_b1 (y : PSym) (ys rr : List PSym) :
    (decr (PSym.b1 :: y :: ys)).reverse ++ rr = (y :: ys).reverse ++ PSym.b0 :: rr := by
  rw [decr_b1, List.reverse_cons, List.append_assoc]
  rfl

/-- **借位扫（未下溢）**：从 LSB 扫过整条计数器，借位清掉，停在 `hm`，回到相位 0。
成本 `ctr.length + 1`；位串换成 `decr ctr`。 -/
theorem run_B_turn (σ : PSym → PSym) :
    ∀ (ctr : List PSym) (rest rr : List PSym), isBits ctr → ctr ≠ [] →
      ¬ allZero ctr →
      (lapTM σ).run (ctr.length + 1)
          ⟨2, ctr.tail ++ .hm :: rest, ctr.headD .blank, rr⟩
        = ⟨0, rest, .hm, (decr ctr).reverse ++ rr⟩
  | [], _, _, _, hne, _ => (hne rfl).elim
  | [x], rest, rr, hbits, _, hz => by
      have hx : x = .b0 ∨ x = .b1 := hbits x (by simp)
      rcases hx with rfl | rfl
      · exact absurd (fun c hc => by simpa using hc) hz
      · show (lapTM σ).run 2 ⟨2, .hm :: rest, .b1, rr⟩ = _
        rw [show (2 : ℕ) = 1 + 1 by omega, TM.run_add]
        rw [show (lapTM σ).run 1 ⟨2, .hm :: rest, .b1, rr⟩ = ⟨1, rest, .hm, .b0 :: rr⟩ from by
          rw [run_one, step2_b1]; simp only [List.tail_cons, List.headD_cons]]
        rw [run_one, step1_hm]
        simp [decr]
  | x :: y :: ys, rest, rr, hbits, _, hz => by
      have hx : x = .b0 ∨ x = .b1 := hbits x (by simp)
      have htail : isBits (y :: ys) :=
        fun c hc => hbits c (List.mem_cons_of_mem x hc)
      have hne : (y :: ys) ≠ [] := by simp
      rcases hx with rfl | rfl
      · -- x = b0：借位继续，递归
        have hstep : (lapTM σ).run 1
            ⟨2, (PSym.b0 :: y :: ys).tail ++ .hm :: rest,
              (PSym.b0 :: y :: ys).headD .blank, rr⟩
            = ⟨2, (y :: ys).tail ++ .hm :: rest, (y :: ys).headD .blank, .b1 :: rr⟩ := by
          rw [run_one]
          simp only [List.headD_cons, List.tail_cons]
          rw [step2_b0]
          rfl
        have hz' : ¬ allZero (y :: ys) := by
          intro h
          apply hz
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · rfl
          · exact h c hc'
        rw [show (PSym.b0 :: y :: ys).length + 1 = 1 + ((y :: ys).length + 1) by
          simp; omega, TM.run_add, hstep,
          run_B_turn σ (y :: ys) rest (.b1 :: rr) htail hne hz']
        rw [decr_rev_b0]
      · -- x = b1：借位清掉，剩余高位逐格写回
        have hstep : (lapTM σ).run 1
            ⟨2, (PSym.b1 :: y :: ys).tail ++ .hm :: rest,
              (PSym.b1 :: y :: ys).headD .blank, rr⟩
            = ⟨1, (y :: ys).tail ++ .hm :: rest, (y :: ys).headD .blank, .b0 :: rr⟩ := by
          rw [run_one]
          simp only [List.headD_cons, List.tail_cons]
          rw [step2_b1]
          rfl
        have hbits' : ∀ c ∈ (y :: ys).tail, c = .b0 ∨ c = .b1 :=
          fun c hc => htail c (List.mem_of_mem_tail hc)
        have hbit : ((y :: ys).headD .blank) = .b0 ∨ ((y :: ys).headD .blank) = .b1 := by
          simpa using htail y (by simp)
        rw [show (PSym.b1 :: y :: ys).length + 1 = 1 + ((y :: ys).tail.length + 2) by
          simp; omega, TM.run_add, hstep,
          run_L2 σ (y :: ys).tail rest ((y :: ys).headD .blank) (.b0 :: rr) hbits' hbit]
        simp only [decr]
        simp [List.reverse_cons, List.append_assoc]

/-- **借位扫（下溢）**：全零 ⇒ 借位活到 MSB 之外 ⇒ 同一时刻进停机态。
成本不变（`ctr.length + 1`），末态 = 状态 3。 -/
theorem run_B_halt (σ : PSym → PSym) :
    ∀ (ctr : List PSym) (rest rr : List PSym), isBits ctr → ctr ≠ [] →
      allZero ctr →
      (lapTM σ).run (ctr.length + 1)
          ⟨2, ctr.tail ++ .hm :: rest, ctr.headD .blank, rr⟩
        = ⟨3, rest, .hm, (decr ctr).reverse ++ rr⟩
  | [], _, _, _, hne, _ => (hne rfl).elim
  | [x], rest, rr, hbits, _, hz => by
      have hx : x = .b0 := hz x (by simp)
      rw [hx]
      show (lapTM σ).run 2 ⟨2, .hm :: rest, .b0, rr⟩ = _
      rw [show (2 : ℕ) = 1 + 1 by omega, TM.run_add]
      rw [show (lapTM σ).run 1 ⟨2, .hm :: rest, .b0, rr⟩ = ⟨2, rest, .hm, .b1 :: rr⟩ from by
        rw [run_one, step2_b0]; simp only [List.tail_cons, List.headD_cons]]
      rw [run_one, step2_hm]
      simp [decr]
  | x :: y :: ys, rest, rr, hbits, _, hz => by
      have hx : x = .b0 := hz x (by simp)
      have htail : isBits (y :: ys) :=
        fun c hc => hbits c (List.mem_cons_of_mem x hc)
      have hne : (y :: ys) ≠ [] := by simp
      have hz' : allZero (y :: ys) := fun c hc => hz c (by simp [hc])
      rw [hx]
      have hstep : (lapTM σ).run 1
          ⟨2, (PSym.b0 :: y :: ys).tail ++ .hm :: rest,
            (PSym.b0 :: y :: ys).headD .blank, rr⟩
          = ⟨2, (y :: ys).tail ++ .hm :: rest, (y :: ys).headD .blank, .b1 :: rr⟩ := by
        rw [run_one]
        simp only [List.headD_cons, List.tail_cons]
        rw [step2_b0]
        rfl
      rw [show (PSym.b0 :: y :: ys).length + 1 = 1 + ((y :: ys).length + 1) by
        simp; omega, TM.run_add, hstep,
        run_B_halt σ (y :: ys) rest (.b1 :: rr) htail hne hz']
      rw [decr_rev_b0]


/-! ## §5 一趟：`2*C + 2*A + 5` 步，(计数器−1, 数据逐点一步) -/

theorem phase_headD_append {l l' : List PSym} (h : l ≠ []) (d : PSym) :
    (l ++ l').headD d = l.headD d := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as => rfl

theorem phase_cons_headD_tail {l : List PSym} (h : l ≠ []) : l.headD .blank :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as => rfl

theorem phase_headD_reverse_eq {l : List PSym} {a : PSym} (hall : ∀ c ∈ l, c = a) (hne : l ≠ [])
    (d : PSym) : l.reverse.headD d = a := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    rw [List.reverse_cons]
    rcases xs with _ | ⟨y, ys⟩
    · rw [List.reverse_nil, List.nil_append, List.headD_cons]
      exact hall x (by simp)
    · have hne' : (y :: ys).reverse ≠ [] := by simp
      have hall' : ∀ c ∈ (y :: ys), c = a := fun c hc => hall c (by simp [hc])
      rw [phase_headD_append hne' d]
      exact ih hall' (by simp)

theorem headD_reverse_mem : ∀ (l : List PSym) (d : PSym), l ≠ [] → l.reverse.headD d ∈ l
  | [], _, h => absurd rfl h
  | [x], d, _ => by
      rw [List.reverse_cons, List.reverse_nil, List.nil_append, List.headD_cons]
      simp
  | x :: y :: ys, d, _ => by
      rw [List.reverse_cons, phase_headD_append (l := (y :: ys).reverse) (by simp) d]
      exact List.mem_cons_of_mem x (headD_reverse_mem (y :: ys) d (by simp))

/-- **趟前缀**：右扫 + 转向 + 数据区左扫（逐格 `sw σ`）+ 到隔板，
成本 `C + 2A + 4`，停在相位 2 的 LSB 上（还没动计数器）。 -/
theorem lap_prefix (σ : PSym → PSym) (ctr data : List PSym)
    (hbits : isBits ctr) (hne : ctr ≠ [])
    (hdall : ∀ c ∈ data, okCell c) (hdne : data ≠ []) :
    (lapTM σ).run (ctr.length + 2 * data.length + 4)
        ⟨0, [], .hm, ctr.reverse ++ [PSym.sep] ++ data ++ [PSym.senR]⟩
      = ⟨2, ctr.tail ++ [PSym.hm], ctr.headD .blank, .sep :: (data.map (sw σ) ++ [PSym.senR])⟩ := by
  have hdrev : data.reverse ≠ [] := by simp [hdne]
  have hcells : ∀ c ∈ (ctr.reverse ++ [PSym.sep] ++ data), c ≠ .senR := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · have h' : c ∈ ctr := List.mem_reverse.mp hc
        rcases hbits c h' with h | h <;> rw [h] <;> decide
      · rw [List.mem_singleton.mp hc]; decide
    · exact (hdall c hc).2.2
  have h1 := run_R σ (ctr.reverse ++ [PSym.sep] ++ data) [] .hm (by decide) hcells
  have hL1 : (.hm :: (ctr.reverse ++ [PSym.sep] ++ data)).reverse
      = data.reverse ++ [PSym.sep] ++ ctr ++ [PSym.hm] := by
    simp [List.reverse_cons, List.append_assoc]
  have htail1 : (data.reverse ++ [PSym.sep] ++ ctr ++ [PSym.hm]).tail
      = data.reverse.tail ++ [PSym.sep] ++ ctr ++ [PSym.hm] := by
    rw [List.tail_append_of_ne_nil (xs := (data.reverse ++ [PSym.sep]) ++ ctr) (by simp [hdrev]),
      List.tail_append_of_ne_nil (xs := data.reverse ++ [PSym.sep]) (by simp [hdrev]),
      List.tail_append_of_ne_nil (xs := data.reverse) hdrev]
  have hhead1 : (data.reverse ++ [PSym.sep] ++ ctr ++ [PSym.hm]).headD .blank
      = data.reverse.headD .blank := by
    rw [phase_headD_append (l := (data.reverse ++ [PSym.sep]) ++ ctr) (by simp [hdrev]),
      phase_headD_append (l := data.reverse ++ [PSym.sep]) (by simp [hdrev]),
      phase_headD_append (l := data.reverse) hdrev]
  have h2 : (lapTM σ).run 1 ⟨0, data.reverse ++ [PSym.sep] ++ ctr ++ [PSym.hm], PSym.senR, []⟩
      = ⟨1, data.reverse.tail ++ PSym.sep :: (ctr ++ [PSym.hm]),
          data.reverse.headD .blank, [PSym.senR]⟩ := by
    rw [run_one, step0_sen, htail1, hhead1]
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  have hcellsL : ∀ c ∈ data.reverse.tail, c ≠ .sep ∧ c ≠ .hm := by
    intro c hc
    have hc' : c ∈ data := List.mem_reverse.mp (List.mem_of_mem_tail hc)
    exact ⟨(hdall c hc').1, (hdall c hc').2.1⟩
  have haOk : okCell (data.reverse.headD .blank) := hdall _ (headD_reverse_mem data .blank hdne)
  have h3 := run_L σ data.reverse.tail (ctr ++ [PSym.hm]) (data.reverse.headD .blank) [PSym.senR]
    hcellsL haOk.1 haOk.2.1
  have hmap : ((data.reverse.headD .blank :: data.reverse.tail).map (sw σ)).reverse
      = data.map (sw σ) := by
    rw [phase_cons_headD_tail hdrev, List.map_reverse, List.reverse_reverse]
  have h4 : (lapTM σ).step ⟨1, ctr ++ [PSym.hm], .sep, data.map (sw σ) ++ [PSym.senR]⟩
      = ⟨2, ctr.tail ++ [PSym.hm], ctr.headD .blank, .sep :: (data.map (sw σ) ++ [PSym.senR])⟩ := by
    rw [step1_sep, List.tail_append_of_ne_nil (xs := ctr) (by simpa using hne), phase_headD_append hne]
  have hcellsl : (ctr.reverse ++ [PSym.sep] ++ data).length = ctr.length + 1 + data.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse,
      Nat.add_assoc, Nat.zero_add]
  have hlen2 : data.reverse.tail.length + 1 = data.length := by
    rw [List.length_tail, List.length_reverse]
    have hdpos : 0 < data.length := List.length_pos_iff.mpr hdne
    omega
  rw [show ctr.length + 2 * data.length + 4
        = ((ctr.reverse ++ [PSym.sep] ++ data).length + 1)
          + (1 + ((data.reverse.tail.length + 1) + 1)) by
      rw [hcellsl, hlen2]
      omega]
  rw [TM.run_add]
  rw [h1, hL1]
  simp only [List.append_nil]
  rw [TM.run_add]
  rw [h2]
  rw [TM.run_add]
  rw [h3, run_one, hmap, h4]

/-- **一趟（未下溢）**：`2*C + 2*A + 5` 步 = `lapCost (C + A + 2) 1`，
效果 = 计数器减一、数据区逐点走一步 `sw σ`，头回家格，形态回到起点（可直接迭代）。 -/
theorem lap_run (σ : PSym → PSym) (ctr data : List PSym)
    (hbits : isBits ctr) (hne : ctr ≠ []) (hnz : ¬ allZero ctr)
    (hdall : ∀ c ∈ data, okCell c) (hdne : data ≠ []) :
    (lapTM σ).run (2 * ctr.length + 2 * data.length + 5)
        ⟨0, [], .hm, ctr.reverse ++ [PSym.sep] ++ data ++ [PSym.senR]⟩
      = ⟨0, [], .hm, (decr ctr).reverse ++ [PSym.sep] ++ data.map (sw σ) ++ [PSym.senR]⟩ := by
  rw [show 2 * ctr.length + 2 * data.length + 5
        = (ctr.length + 2 * data.length + 4) + (ctr.length + 1) by omega, TM.run_add,
    lap_prefix σ ctr data hbits hne hdall hdne,
    run_B_turn σ ctr [] (PSym.sep :: (data.map (sw σ) ++ [PSym.senR])) hbits hne hnz]
  simp [List.append_assoc, List.cons_append]

/-- **一趟（下溢）**：计数器读数已经是 0 ⇒ 同一趟末刻进停机态（不多跑、不提前停）。 -/
theorem lap_halt (σ : PSym → PSym) (ctr data : List PSym)
    (hbits : isBits ctr) (hne : ctr ≠ []) (hz : allZero ctr)
    (hdall : ∀ c ∈ data, okCell c) (hdne : data ≠ []) :
    (lapTM σ).run (2 * ctr.length + 2 * data.length + 5)
        ⟨0, [], .hm, ctr.reverse ++ [PSym.sep] ++ data ++ [PSym.senR]⟩
      = ⟨3, [], .hm, (decr ctr).reverse ++ [PSym.sep] ++ data.map (sw σ) ++ [PSym.senR]⟩ := by
  rw [show 2 * ctr.length + 2 * data.length + 5
        = (ctr.length + 2 * data.length + 4) + (ctr.length + 1) by omega, TM.run_add,
    lap_prefix σ ctr data hbits hne hdall hdne,
    run_B_halt σ ctr [] (PSym.sep :: (data.map (sw σ) ++ [PSym.senR])) hbits hne hz]
  simp [List.append_assoc, List.cons_append]


/-! ## §6 抬到 T 趟：计数器读数 = 停机时刻（整点，不早不晚） -/

theorem isBits_iterate (ctr : List PSym) (hbits : isBits ctr) :
    ∀ T : ℕ, isBits ((decr^[T]) ctr)
  | 0 => by simpa using hbits
  | T + 1 => by
      rw [Function.iterate_succ_apply']
      exact decr_isBits (isBits_iterate ctr hbits T)

/-- 数值账的 `T` 趟版：`T` 趟后读数恰好少 `T`。 -/
theorem valLE_iterate (ctr : List PSym) (hbits : isBits ctr) :
    ∀ (T : ℕ), T ≤ valLE ctr → valLE ((decr^[T]) ctr) = valLE ctr - T
  | 0, _ => by simp
  | T + 1, hT => by
      have h1 : T ≤ valLE ctr := by omega
      have hbT := isBits_iterate ctr hbits T
      have hpos : 0 < valLE ((decr^[T]) ctr) := by
        rw [valLE_iterate ctr hbits T h1]; omega
      rw [Function.iterate_succ_apply']
      rw [valLE_decr _ hbT hpos, valLE_iterate ctr hbits T h1]
      omega

/-- 长度账：`decr` 不改位串长度。 -/
theorem decr_length_iterate (ctr : List PSym) : ∀ T : ℕ, ((decr^[T]) ctr).length = ctr.length
  | 0 => rfl
  | T + 1 => by
      rw [Function.iterate_succ_apply', decr_length, decr_length_iterate ctr T]

theorem map_iterate_succ (f : PSym → PSym) (l : List PSym) (T : ℕ) :
    (l.map (f^[T])).map f = l.map (f^[T+1]) := by
  rw [List.map_map]
  congr 1
  funext x
  rw [Function.comp_apply, Function.iterate_succ_apply']

/-- **`T` 趟全账**（`T ≤ 计数器读数`）：成本 `T × 每趟`，
计数器 = `decr^[T]`，数据区 = 单步规则迭代 `T` 次（逐点），头/相位/哨兵形回到起点。 -/
theorem lap_iterate_run (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g)) :
    ∀ (T : ℕ) (ctr data : List PSym), isBits ctr → ctr ≠ [] → (∀ c ∈ data, okCell c) →
      data ≠ [] → T ≤ valLE ctr →
      (lapTM σ).run (T * (2 * ctr.length + 2 * data.length + 5))
        ⟨0, [], .hm, ctr.reverse ++ [PSym.sep] ++ data ++ [PSym.senR]⟩
      = ⟨0, [], .hm,
          ((decr^[T]) ctr).reverse ++ [PSym.sep] ++ (data.map ((sw σ)^[T])) ++ [PSym.senR]⟩
  | 0, ctr, data, _, _, _, _, _ => by
      rw [Nat.zero_mul]
      simp only [Function.iterate_zero, id_eq, List.map_id]
      rfl
  | T + 1, ctr, data, hb, hn, hd, hdn, hT => by
      have h1 : T ≤ valLE ctr := by omega
      have hbT := isBits_iterate ctr hb T
      have hlen := decr_length_iterate ctr T
      have hnT : ((decr^[T]) ctr) ≠ [] := by
        intro h
        rw [h] at hlen
        simp at hlen
        exact hn (List.length_eq_zero_iff.mp hlen.symm)
      have hzT : ¬ allZero ((decr^[T]) ctr) := by
        rw [allZero_iff_valLE_zero hbT, valLE_iterate ctr hb T h1]
        omega
      have hdT : ∀ c ∈ data.map ((sw σ)^[T]), okCell c := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨g, hg, rfl⟩
        exact okCell_sw_iter hσ T (hd g hg)
      have hdnT : data.map ((sw σ)^[T]) ≠ [] := by simpa using hdn
      have hlap := lap_run σ ((decr^[T]) ctr) (data.map ((sw σ)^[T])) hbT hnT hzT hdT hdnT
      rw [hlen, List.length_map] at hlap
      rw [show (T + 1) * (2 * ctr.length + 2 * data.length + 5)
            = T * (2 * ctr.length + 2 * data.length + 5)
              + (2 * ctr.length + 2 * data.length + 5) by ring, TM.run_add,
        lap_iterate_run σ hσ T ctr data hb hn hd hdn h1, hlap]
      rw [map_iterate_succ]
      rw [Function.iterate_succ_apply']

/-- **停机时刻 = 读数 × 每趟**：跑满 `valLE ctr + 1` 趟，末态停机。
（前 `valLE ctr` 趟正常推进，最后一趟借位活着 ⇒ 下溢出口。） -/
theorem lap_iterate_halt (σ : PSym → PSym) (hσ : ∀ g, okCell (σ g))
    (ctr data : List PSym) (hbits : isBits ctr) (hne : ctr ≠ [])
    (hdall : ∀ c ∈ data, okCell c) (hdne : data ≠ []) :
    (lapTM σ).halted ((lapTM σ).run
      ((valLE ctr + 1) * (2 * ctr.length + 2 * data.length + 5))
      ⟨0, [], .hm, ctr.reverse ++ [PSym.sep] ++ data ++ [PSym.senR]⟩) := by
  have hbT := isBits_iterate ctr hbits (valLE ctr)
  have hlen := decr_length_iterate ctr (valLE ctr)
  have hnT : ((decr^[valLE ctr]) ctr) ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    exact hne (List.length_eq_zero_iff.mp hlen.symm)
  have hzT : allZero ((decr^[valLE ctr]) ctr) := by
    rw [allZero_iff_valLE_zero hbT, valLE_iterate ctr hbits (valLE ctr) (le_refl _)]
    simp
  have hdT : ∀ c ∈ data.map ((sw σ)^[valLE ctr]), okCell c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨g, hg, rfl⟩
    exact okCell_sw_iter hσ (valLE ctr) (hdall g hg)
  have hdnT : data.map ((sw σ)^[valLE ctr]) ≠ [] := by simpa using hdne
  have hlap := lap_halt σ ((decr^[valLE ctr]) ctr) (data.map ((sw σ)^[valLE ctr]))
    hbT hnT hzT hdT hdnT
  rw [hlen, List.length_map] at hlap
  rw [show (valLE ctr + 1) * (2 * ctr.length + 2 * data.length + 5)
        = valLE ctr * (2 * ctr.length + 2 * data.length + 5)
          + (2 * ctr.length + 2 * data.length + 5) by ring, TM.run_add,
    lap_iterate_run σ hσ (valLE ctr) ctr data hbits hne hdall hdne (le_refl _), hlap]
  simp [lapTM_halted]


/-! ## §8 空间算术：`∃ d', Tbudget 的对数 + 窗口 ≤ n^d' + d'`（吃 §N24 的 `+2` 界） -/

theorem exists_budget_space_le (k m d : ℕ) :
    ∃ d' : ℕ, ∀ n : ℕ, 1 ≤ n →
      k + (n ^ d + d) + (n ^ d + d) * (m + 1) + 2
        + Nat.log 2 (configCount k m (n ^ d + d)) ≤ n ^ d' + d' := by
  set C : ℕ := k + (1 + d) + (1 + d) * (m + 1) + 2
    + Nat.log 2 (configCount k m (1 + d)) + 1 with hCdef
  refine ⟨k + d + m + 12 + C, ?_⟩
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.one_pow]
    have hone : 1 ≤ (1 : ℕ) ^ (k + d + m + 12 + C) := Nat.one_le_pow _ _ (by omega)
    simp only [Nat.one_pow] at hone
    have hcle : k + (1 + d) + (1 + d) * (m + 1) + 2
        + Nat.log 2 (configCount k m (1 + d)) ≤ C := by
      rw [hCdef]; exact Nat.le_succ _
    omega
  · have hn2 : 2 ≤ n := by omega
    set S := n ^ d + d with hSdef
    set D : ℕ := k + d + m + 8 with hDdef
    have hlog := log2_configCount_le_sharp_plus_two k m S
    have hl2 : Nat.log 2 (S + 1) ≤ S + 1 := Nat.log_le_self 2 (S + 1)
    have hl3 : Nat.log 2 (k + 1) ≤ k + 1 := Nat.log_le_self 2 (k + 1)
    have hl1 : Nat.log 2 (m + 1) ≤ m + 1 := Nat.log_le_self 2 (m + 1)
    have hmul : S * (Nat.log 2 (m + 1) + 1) ≤ S * (m + 2) :=
      Nat.mul_le_mul_left S (by omega)
    have hlog' : Nat.log 2 (configCount k m S) ≤ S * (m + 2) + (S + 1) + (k + 1) + 2 :=
      Nat.le_trans hlog (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hmul hl2) hl3) (le_refl 2))
    -- 逐项界
    have hd2 : 2 ^ d ≤ n ^ d := Nat.pow_le_pow_left hn2 d
    have hd3 : d < 2 ^ d := Nat.lt_two_pow_self (n := d)
    have hkd : k < 2 ^ k := Nat.lt_two_pow_self (n := k)
    have hk2 : 2 ^ k ≤ n ^ k := Nat.pow_le_pow_left hn2 k
    have hS2 : S ≤ 2 * n ^ d := by rw [hSdef]; omega
    have hA : k ≤ n ^ D :=
      Nat.le_trans (Nat.le_trans (Nat.le_of_lt hkd) hk2)
        (Nat.pow_le_pow_right (by omega) (by rw [hDdef]; omega))
    have hB : S ≤ n ^ D := by
      have h1 : 2 * n ^ d ≤ n ^ (d + 1) := by
        rw [Nat.pow_succ]
        have h3 : 2 * n ^ d = n ^ d * 2 := by ring
        rw [h3]
        exact Nat.mul_le_mul_left _ hn2
      exact Nat.le_trans (Nat.le_trans hS2 h1)
        (Nat.pow_le_pow_right (by omega) (by rw [hDdef]; omega))
    have hsq : 2 ≤ n ^ 2 := by
      have h6 : 4 ≤ n * n := Nat.mul_le_mul hn2 hn2
      rw [Nat.pow_two]; omega
    have hC1 : S * (m + 1) ≤ n ^ D := by
      have hm1 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self (n := m + 1)
      have hm2 : 2 ^ (m + 1) ≤ n ^ (m + 1) := Nat.pow_le_pow_left hn2 (m + 1)
      have hstep : S * (m + 1) ≤ (2 * n ^ d) * n ^ (m + 1) :=
        Nat.mul_le_mul hS2 (by omega)
      have hstep2 : (2 * n ^ d) * n ^ (m + 1) = 2 * n ^ (d + m + 1) := by rw [Nat.pow_add]; ring
      have hstep3 : 2 * n ^ (d + m + 1) ≤ n ^ (d + m + 3) := by
        have h4 : n ^ (d + m + 3) = n ^ (d + m + 1) * n ^ 2 := by
          rw [show d + m + 3 = d + m + 1 + 2 by omega, Nat.pow_add]
        rw [h4, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hsq
      exact Nat.le_trans (Nat.le_trans (by omega) hstep3)
        (Nat.pow_le_pow_right (by omega) (by rw [hDdef]; omega))
    have hD1 : S * (m + 2) ≤ n ^ D := by
      have hm1 : m + 2 < 2 ^ (m + 2) := Nat.lt_two_pow_self (n := m + 2)
      have hm2 : 2 ^ (m + 2) ≤ n ^ (m + 2) := Nat.pow_le_pow_left hn2 (m + 2)
      have hstep : S * (m + 2) ≤ (2 * n ^ d) * n ^ (m + 2) :=
        Nat.mul_le_mul hS2 (by omega)
      have hstep2 : (2 * n ^ d) * n ^ (m + 2) = 2 * n ^ (d + m + 2) := by rw [Nat.pow_add]; ring
      have hstep3 : 2 * n ^ (d + m + 2) ≤ n ^ (d + m + 4) := by
        have h4 : n ^ (d + m + 4) = n ^ (d + m + 2) * n ^ 2 := by
          rw [show d + m + 4 = d + m + 2 + 2 by omega, Nat.pow_add]
        rw [h4, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hsq
      exact Nat.le_trans (Nat.le_trans (by omega) hstep3)
        (Nat.pow_le_pow_right (by omega) (by rw [hDdef]; omega))
    have hE : S + 1 ≤ n ^ D := by
      have hn1d : 1 ≤ n ^ d := Nat.one_le_pow d n (by omega)
      have h4 : 2 * n ^ d + 1 ≤ n ^ (d + 2) := by
        have h5 : n ^ (d + 2) = n ^ d * n ^ 2 := by
          rw [show d + 2 = d + 2 from rfl, Nat.pow_add]
        rw [h5]
        nlinarith [hsq, hn1d]
      have hS1 : S + 1 ≤ 2 * n ^ d + 1 := by rw [hSdef]; omega
      exact Nat.le_trans hS1 (Nat.le_trans h4 (Nat.pow_le_pow_right (by omega) (by rw [hDdef]; omega)))
    have hF : k + 1 ≤ n ^ D := by
      have h5 : k + 1 ≤ n ^ (k + 1) :=
        Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := k + 1)))
          (Nat.pow_le_pow_left hn2 (k + 1))
      exact Nat.le_trans h5 (Nat.pow_le_pow_right (by omega) (by rw [hDdef]; omega))
    have hx : 1 ≤ n ^ D := Nat.one_le_pow D n (by omega)
    have hsum : k + S + S * (m + 1) + 2 + Nat.log 2 (configCount k m S)
        ≤ k + S + S * (m + 1) + 2 + (S * (m + 2) + (S + 1) + (k + 1) + 2) :=
      Nat.add_le_add_left hlog' _
    have hfin : k + S + S * (m + 1) + 2 + (S * (m + 2) + (S + 1) + (k + 1) + 2)
        ≤ 14 * n ^ D := by omega
    have h14 : 14 * n ^ D ≤ n ^ (D + 4) := by
      have h4 : n ^ (D + 4) = n ^ D * n ^ 4 := by rw [Nat.pow_add]
      rw [h4, Nat.mul_comm]
      have h5 : 14 ≤ n ^ 4 := by
        have h7 : 2 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn2 4
        have h8 : (2 : ℕ) ^ 4 = 16 := by norm_num
        omega
      exact Nat.mul_le_mul_left _ h5
    have hle : D + 4 ≤ k + d + m + 12 + C := by rw [hDdef]; omega
    have h6 : n ^ (D + 4) ≤ n ^ (k + d + m + 12 + C) := Nat.pow_le_pow_right (by omega) hle
    have h7 : n ^ (k + d + m + 12 + C) ≤ n ^ (k + d + m + 12 + C) + (k + d + m + 12 + C) :=
      Nat.le_add_right _ _
    rw [hSdef] at *
    omega


end PvsNP
