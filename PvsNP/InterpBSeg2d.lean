import PvsNP.InterpBSeg2c

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# L181 · `InlineSimSpecB_weak` 段 2d：双指针搬运机（右扫到区界、再左扫回）

**不改任何已存在的 `.lean`。** 详见 `NOTES_L181_SEG2D.md`。

## 这一块要交什么

段 2c（`InterpBSeg2c.lean`）把 **位打包 `pack` ↔ 块 `Blk4`** 的接口给全了，
并留了两条边界形状 `CopyInSpec` / `CopyOutSpec`（都是 `seg = pack t`），
**只给命题、不造机器**。段 2d 把「造机器」这部分补上：

* **§1 左扫** `sweepLeft` / `sweepRunL`：2b 只给了右扫 `sweepRight`，双指针需要左扫。
  它与库里的 `TM.move … Dir.left` **逐字相同**（一条 `rfl`）。
* **§2 双指针机 `copyTM`**：状态 `Fin 4`（`0` 右扫、`1` 左扫、`2` 接受、`3` 拒绝），
  字母表直接用给定的 `Γ`，**不新建**任何状态/字母表类型；`δ` 只有相等判断、无算术。
  语义：从 `markL` 出发**右扫**到 `markR`，转左扫，**左扫**回 `markL`，接受。
  两趟把整个内层区「过了一遍」（指针右→左），带子内容**一格没动、块数不变**。
* **§3 主定理 `copyTM_run`**：`2·|seg| + 3` 步后停在接受态，带形
  `⟨2, [], markL, seg ++ markR :: tl⟩` —— 区段 `seg` **原样**留在 `markL`/`markR` 之间。
* **§4 步数/空间账**：步数 `2L+3 ≤ 4·(L+1)`；`Cfg.space` 逐字守恒。
* **§5 兑现 `CopyInSpec` / `CopyOutSpec`**：对 `seg = pack t`（`t : List G10`）即时成立，
  且机器跑完的区段解包回 `t`（接 2c 的 `unpack_pack`）。

## 诚实边界

* `copyTM` 是**真 `TM`**（给了 `δ`），主定理是**具体的 `run` 等式**，不是抽象的「存在」。
* 它做的是「**让读写头把整段过一遍**、内容守恒」这类搬运（块数不变、空间不涨），
  **不是**把一段搬去另一个物理位置（那需要 `Θ(L·n)` 或双带）。凡「同一段」的结论
  都写成带形等式，不退化成 `rfl` 的命题。
* 不含任何 `sorry`；公理只有 Lean 内核默认的。
-/

namespace PvsNP
namespace InterpBSeg2d

open PvsNP.InterpBSeg2

/-! ## §1 左扫：`sweepLeft` 及「与 `TM.move … Dir.left` 同一动作」 -/

section SweepLeft

variable {Q Γ : Type}

/-- **带内左扫一格**：左邻格成为新 head，旧 head 格并入右侧段。 -/
def sweepLeft (blank : Γ) (c : Cfg Q Γ) : Cfg Q Γ :=
  match c.left with
  | [] => ⟨c.state, [], blank, c.head :: c.right⟩
  | b :: l' => ⟨c.state, l', b, c.head :: c.right⟩

/-- 与库里的 `TM.move … Dir.left` **同一台机器同一动作**（一条 `rfl`）。 -/
theorem sweepLeft_eq_move (M : TM Q Γ) (c : Cfg Q Γ) :
    sweepLeft M.blank c = M.move c.state c.left c.head c.right Dir.left := by
  rcases c with ⟨q, l, a, r⟩
  cases l <;> rfl

/-- `n` 次左扫。 -/
def sweepRunL (blank : Γ) : ℕ → Cfg Q Γ → Cfg Q Γ
  | 0, c => c
  | n + 1, c => sweepRunL blank n (sweepLeft blank c)

/-- 左扫不改状态。 -/
theorem sweepLeft_state (blank : Γ) (c : Cfg Q Γ) : (sweepLeft blank c).state = c.state := by
  rcases c with ⟨q, l, a, r⟩
  cases l <;> rfl

end SweepLeft

/-! ## §2 双指针机 `copyTM`（状态 `Fin 4`、字母表直接用 `Γ`、`δ` 零算术） -/

section Machine

variable {Γ : Type} [DecidableEq Γ] (blank markL markR : Γ)

/-- **双指针搬运机**：状态 `0` 右扫、`1` 左扫、`2` 接受、`3` 拒绝。 -/
def copyTM : TM (Fin 4) Γ where
  start := 0
  accept := 2
  reject := 3
  blank := blank
  inp := fun _ => blank
  δ := fun q g =>
    if q.val = 0 then
      if g = markR then ((1 : Fin 4), g, Dir.left)
      else ((0 : Fin 4), g, Dir.right)
    else if q.val = 1 then
      if g = markL then ((2 : Fin 4), g, Dir.stay)
      else ((1 : Fin 4), g, Dir.left)
    else (q, g, Dir.stay)

/-- 状态 `0` 不停机。 -/
theorem halted_0 (l : List Γ) (g : Γ) (r : List Γ) :
    ¬ (copyTM blank markL markR).halted ⟨(0 : Fin 4), l, g, r⟩ := by
  intro h
  rw [TM.halted] at h
  rcases h with h | h <;> exact absurd h (by simp [copyTM])

/-- 状态 `1` 不停机。 -/
theorem halted_1 (l : List Γ) (g : Γ) (r : List Γ) :
    ¬ (copyTM blank markL markR).halted ⟨(1 : Fin 4), l, g, r⟩ := by
  intro h
  rw [TM.halted] at h
  rcases h with h | h <;> exact absurd h (by simp [copyTM])

/-! ### §2.0 `δ` 的取值（四个具体的转移） -/

/-- 状态 `0`、非 `markR`：保持、右移。 -/
theorem delta_0 (g : Γ) (hg : g ≠ markR) :
    (copyTM blank markL markR).δ (0 : Fin 4) g = ((0 : Fin 4), g, Dir.right) := by
  simp [copyTM, hg]

/-- 状态 `0`、读到 `markR`：转 `1`、左移。 -/
theorem delta_0_markR :
    (copyTM blank markL markR).δ (0 : Fin 4) markR = ((1 : Fin 4), markR, Dir.left) := by
  simp [copyTM]

/-- 状态 `1`、非 `markL`：保持、左移。 -/
theorem delta_1_left (g : Γ) (hg : g ≠ markL) :
    (copyTM blank markL markR).δ (1 : Fin 4) g = ((1 : Fin 4), g, Dir.left) := by
  simp [copyTM, hg]

/-- 状态 `1`、读到 `markL`：转 `2`、原地。 -/
theorem delta_1_markL :
    (copyTM blank markL markR).δ (1 : Fin 4) markL = ((2 : Fin 4), markL, Dir.stay) := by
  simp [copyTM]

/-! ### §2.1 单步语义 -/

/-- 状态 `0`、读到非 `markR`：右移，状态仍 `0`（= `sweepRight`）。 -/
theorem step_0_right (l : List Γ) (g : Γ) (r : List Γ) (hg : g ≠ markR) :
    (copyTM blank markL markR).step ⟨(0 : Fin 4), l, g, r⟩ =
      ⟨(0 : Fin 4), g :: l, r.headD blank, r.tail⟩ := by
  have hnh := halted_0 blank markL markR l g r
  rw [TM.step, if_neg hnh, delta_0 blank markL markR g hg]
  cases r <;> rfl

/-- 状态 `0`、读到 `markR`：转 `1` 并左移一格（`markR` 是区界）。 -/
theorem step_0_markR (b : Γ) (l' : List Γ) (r : List Γ) :
    (copyTM blank markL markR).step ⟨(0 : Fin 4), b :: l', markR, r⟩ =
      ⟨(1 : Fin 4), l', b, markR :: r⟩ := by
  have hnh := halted_0 blank markL markR (b :: l') markR r
  rw [TM.step, if_neg hnh, delta_0_markR blank markL markR]
  rfl

/-- 状态 `1`、读到非 `markL`、左邻非空：左移一格，状态仍 `1`（= `sweepLeft`）。 -/
theorem step_1_left (b : Γ) (l' : List Γ) (g : Γ) (r : List Γ) (hg : g ≠ markL) :
    (copyTM blank markL markR).step ⟨(1 : Fin 4), b :: l', g, r⟩ =
      ⟨(1 : Fin 4), l', b, g :: r⟩ := by
  have hnh := halted_1 blank markL markR (b :: l') g r
  rw [TM.step, if_neg hnh, delta_1_left blank markL markR g hg]
  rfl

/-- 状态 `1`、读到 `markL`：原地接受（左扫回到了起点区界）。 -/
theorem step_1_markL (l : List Γ) (r : List Γ) :
    (copyTM blank markL markR).step ⟨(1 : Fin 4), l, markL, r⟩ =
      ⟨(2 : Fin 4), l, markL, r⟩ := by
  have hnh := halted_1 blank markL markR l markL r
  rw [TM.step, if_neg hnh, delta_1_markL blank markL markR]
  rfl

/-! ### §2.2 右扫主引理：穿越 `xs`（每格 ≠ `markR`）到 `markR` -/

/-- **右扫穿越**：从 `head = h` 出发，`|xs| + 1` 步右扫穿过 `xs` 落到 `markR`；
左上下文变成 `xs.reverse ++ [h] ++ l`。 -/
theorem scanR (xs : List Γ) (l : List Γ) (h : Γ) (tl : List Γ)
    (hxs : ∀ x ∈ h :: xs, x ≠ markR) :
    (copyTM blank markL markR).run (xs.length + 1) ⟨(0 : Fin 4), l, h, xs ++ markR :: tl⟩
      = ⟨(0 : Fin 4), xs.reverse ++ (h :: l), markR, tl⟩ := by
  induction xs generalizing l h with
  | nil =>
      show (copyTM blank markL markR).run 1 ⟨(0 : Fin 4), l, h, markR :: tl⟩
        = ⟨(0 : Fin 4), ([] : List Γ).reverse ++ (h :: l), markR, tl⟩
      show (copyTM blank markL markR).step ⟨(0 : Fin 4), l, h, markR :: tl⟩ = _
      rw [step_0_right blank markL markR l h (markR :: tl) (hxs h (by simp))]
      simp
  | cons x xs ih =>
      have hlen : (x :: xs).length + 1 = 1 + (xs.length + 1) := by
        simp only [List.length_cons]; omega
      rw [hlen, (copyTM blank markL markR).run_add 1 (xs.length + 1)]
      show (copyTM blank markL markR).run (xs.length + 1)
          ((copyTM blank markL markR).step ⟨(0 : Fin 4), l, h, x :: (xs ++ markR :: tl)⟩) = _
      rw [step_0_right blank markL markR l h (x :: (xs ++ markR :: tl)) (hxs h (by simp))]
      simp only [List.headD_cons, List.tail_cons]
      rw [ih (h :: l) x (fun y hy => hxs y (by simp at hy ⊢; tauto))]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ### §2.3 左扫主引理：从 `mids ++ [markL]` 左扫回到 `markL` -/

/-- **左扫返回**：`head = h`、左上下文 `mids ++ [markL]`，
`|mids| + 1` 步后 head 落回 `markL`、左上下文清空，右边累积成 `mids.reverse ++ [h] ++ r`。 -/
theorem scanL (mids : List Γ) (h : Γ) (r : List Γ)
    (hne : ∀ x ∈ mids ++ [h], x ≠ markL) :
    (copyTM blank markL markR).run (mids.length + 1) ⟨(1 : Fin 4), mids ++ [markL], h, r⟩
      = ⟨(1 : Fin 4), [], markL, mids.reverse ++ (h :: r)⟩ := by
  induction mids generalizing h r with
  | nil =>
      show (copyTM blank markL markR).run 1 ⟨(1 : Fin 4), ([] : List Γ) ++ [markL], h, r⟩
        = ⟨(1 : Fin 4), [], markL, ([] : List Γ).reverse ++ (h :: r)⟩
      show (copyTM blank markL markR).step ⟨(1 : Fin 4), markL :: [], h, r⟩ = _
      rw [step_1_left blank markL markR markL [] h r (hne h (by simp))]
      simp
  | cons a as ih =>
      have hlen : (a :: as).length + 1 = 1 + (as.length + 1) := by
        simp only [List.length_cons]; omega
      rw [hlen, (copyTM blank markL markR).run_add 1 (as.length + 1)]
      show (copyTM blank markL markR).run (as.length + 1)
          ((copyTM blank markL markR).step ⟨(1 : Fin 4), a :: (as ++ [markL]), h, r⟩) = _
      rw [step_1_left blank markL markR a (as ++ [markL]) h r (hne h (by simp))]
      rw [ih a (h :: r) (fun y hy => hne y (by simp at hy ⊢; tauto))]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ### §2.4 左相位：`⟨0, sr ++ [markL], markR, tl⟩ → ⟨2, [], markL, sr.reverse ++ markR :: tl⟩` -/

/-- **左相位**：从「右扫刚撞到 `markR`」的格局出发，`|sr| + 2` 步完成
「撞 `markR` 一步 → 左扫回 `markL` → 在 `markL` 接受」。 -/
theorem leftPhase (sr : List Γ) (tl : List Γ) (hne : ∀ x ∈ sr, x ≠ markL) :
    (copyTM blank markL markR).run (sr.length + 2) ⟨(0 : Fin 4), sr ++ [markL], markR, tl⟩
      = ⟨(2 : Fin 4), [], markL, sr.reverse ++ markR :: tl⟩ := by
  cases sr with
  | nil =>
      show (copyTM blank markL markR).run 2 ⟨(0 : Fin 4), ([] : List Γ) ++ [markL], markR, tl⟩ = _
      show (copyTM blank markL markR).run 1
          ((copyTM blank markL markR).step ⟨(0 : Fin 4), markL :: [], markR, tl⟩) = _
      rw [step_0_markR blank markL markR markL [] tl]
      show (copyTM blank markL markR).step ⟨(1 : Fin 4), [], markL, markR :: tl⟩ = _
      rw [step_1_markL blank markL markR [] (markR :: tl)]
      simp
  | cons sL mids =>
      have hlen : (sL :: mids).length + 2 = 1 + ((mids.length + 1) + 1) := by
        simp only [List.length_cons]; omega
      rw [hlen, (copyTM blank markL markR).run_add 1 ((mids.length + 1) + 1)]
      show (copyTM blank markL markR).run ((mids.length + 1) + 1)
          ((copyTM blank markL markR).step ⟨(0 : Fin 4), sL :: (mids ++ [markL]), markR, tl⟩) = _
      rw [step_0_markR blank markL markR sL (mids ++ [markL]) tl]
      rw [(copyTM blank markL markR).run_add (mids.length + 1) 1]
      show (copyTM blank markL markR).run 1
          ((copyTM blank markL markR).run (mids.length + 1)
            ⟨(1 : Fin 4), mids ++ [markL], sL, markR :: tl⟩) = _
      rw [scanL blank markL markR mids sL (markR :: tl)
            (fun y hy => hne y (by simp at hy ⊢; tauto))]
      show (copyTM blank markL markR).step
          ⟨(1 : Fin 4), [], markL, mids.reverse ++ (sL :: markR :: tl)⟩ = _
      rw [step_1_markL blank markL markR [] (mids.reverse ++ (sL :: markR :: tl))]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

end Machine

/-! ## §3 主定理：`copyTM` 跑完整段 `seg`（`2·|seg| + 3` 步） -/

section MainRun

variable {Γ : Type} [DecidableEq Γ] (blank markL markR : Γ)

/-- **主定理（一般字母表）**：从 `⟨0, [], markL, seg ++ markR :: tl⟩` 出发，
`2·|seg| + 3` 步后停在接受态，带形 `⟨2, [], markL, seg ++ markR :: tl⟩`。 -/
theorem copyTM_run (seg : List Γ) (tl : List Γ)
    (hRm : ∀ x ∈ seg, x ≠ markR) (hLm : ∀ x ∈ seg, x ≠ markL) (hLR : markL ≠ markR) :
    (copyTM blank markL markR).run (2 * seg.length + 3) ⟨(0 : Fin 4), [], markL, seg ++ markR :: tl⟩
      = ⟨(2 : Fin 4), [], markL, seg ++ markR :: tl⟩ := by
  have hstep : (2 * seg.length + 3) = (seg.length + 1) + (seg.length + 2) := by omega
  rw [hstep, (copyTM blank markL markR).run_add (seg.length + 1) (seg.length + 2)]
  rw [show (copyTM blank markL markR).run (seg.length + 1)
        ⟨(0 : Fin 4), [], markL, seg ++ markR :: tl⟩
      = ⟨(0 : Fin 4), seg.reverse ++ (markL :: []), markR, tl⟩ from
      scanR blank markL markR seg [] markL tl
        (fun x hx => by
          rcases List.mem_cons.mp hx with h | h
          · subst h; exact hLR
          · exact hRm x h)]
  rw [show seg.length + 2 = seg.reverse.length + 2 from by rw [List.length_reverse]]
  rw [leftPhase blank markL markR seg.reverse tl
        (fun x hx => hLm x (by simpa using List.mem_reverse.mp hx))]
  simp only [List.reverse_reverse]

end MainRun

/-! ## §4 步数 / 空间账 -/

section Budget

variable {Γ : Type} [DecidableEq Γ] (blank markL markR : Γ)

/-- **步数界**：`2·|seg| + 3 ≤ 4·(|seg| + 1)` —— 正是「`≤ C·(块数+1)`」形状（`C = 4`）。 -/
theorem steps_le (seg : List Γ) : 2 * seg.length + 3 ≤ 4 * (seg.length + 1) := by
  omega

/-- **空间守恒**：搬运前后 `Cfg.space`（= 占格数）逐字相等 —— 块数不变。 -/
theorem space_eq (seg : List Γ) (tl : List Γ) :
    (⟨(2 : Fin 4), [], markL, seg ++ markR :: tl⟩ : Cfg (Fin 4) Γ).space
      = (⟨(0 : Fin 4), [], markL, seg ++ markR :: tl⟩ : Cfg (Fin 4) Γ).space := by
  simp [Cfg.space]

/-- **块数不变（带形层面）**：总格数 `left+right` 搬运前后相等。 -/
theorem blocks_eq (seg : List Γ) (tl : List Γ) :
    ((⟨(2 : Fin 4), [], markL, seg ++ markR :: tl⟩ : Cfg (Fin 4) Γ).left.length
        + (⟨(2 : Fin 4), [], markL, seg ++ markR :: tl⟩ : Cfg (Fin 4) Γ).right.length)
      = ((⟨(0 : Fin 4), [], markL, seg ++ markR :: tl⟩ : Cfg (Fin 4) Γ).left.length
        + (⟨(0 : Fin 4), [], markL, seg ++ markR :: tl⟩ : Cfg (Fin 4) Γ).right.length) := by
  simp

end Budget

/-! ## §5 兑现段 2c 的 `CopyInSpec` / `CopyOutSpec`（`seg = pack t`） -/

section CopySpec

open PvsNP.InterpBSeg2c

variable {m B : ℕ}

/-- `pack t` 的每一格都是某个比特格。 -/
theorem pack_cells_are_bits (t : List G10) :
    ∀ x ∈ pack (m := m) (B := B) t, ∃ b : Bool, x = bitEmbed (m := m) (B := B) b := by
  induction t with
  | nil => intro x hx; simp [pack] at hx
  | cons g gs ih =>
      intro x hx
      simp only [pack, List.mem_append] at hx
      rcases hx with hx | hx
      · exact simCells_cells_are_bits (m := m) (B := B) g x hx
      · exact ih x hx

/-- `pack t` 里没有 `markEmbed j`（位区与标记区不交）。 -/
theorem pack_ne_mark (t : List G10) (j : Fin B) :
    ∀ x ∈ pack (m := m) (B := B) t, x ≠ markEmbed (m := m) (B := B) j := by
  intro x hx h
  obtain ⟨b, hb⟩ := pack_cells_are_bits (m := m) (B := B) t x hx
  exact bitEmbed_ne_markEmbed (m := m) (B := B) b j (hb.symm.trans h)

/-- 两个不同标记 `markEmbed 0` 与 `markEmbed 1` 不相等（`B ≥ 2`）。 -/
theorem mark_z_ne_o (B2 : 2 ≤ B) :
    markEmbed (m := m) (B := B) ⟨0, by omega⟩ ≠ markEmbed (m := m) (B := B) ⟨1, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [markEmbed] at hv
  omega

variable (B2 : 2 ≤ B)

/-- **`copyIn` 的机器兑现**：把 `pack t` 放在 `markL`/`markR` 之间，
双指针机 `2·|pack t| + 3` 步跑完停在接受态，区段仍是 `pack t`。 -/
theorem copyIn_run (t : List G10) (tl : List (Fin (altCount m B))) :
    (copyTM (bitEmbed (m := m) (B := B) false)
        (markEmbed (m := m) (B := B) ⟨0, by omega⟩)
        (markEmbed (m := m) (B := B) ⟨1, by omega⟩)).run
        (2 * (pack (m := m) (B := B) t).length + 3)
        ⟨(0 : Fin 4), [],
          markEmbed (m := m) (B := B) ⟨0, by omega⟩,
          pack (m := m) (B := B) t ++ markEmbed (m := m) (B := B) ⟨1, by omega⟩ :: tl⟩
      = ⟨(2 : Fin 4), [],
          markEmbed (m := m) (B := B) ⟨0, by omega⟩,
          pack (m := m) (B := B) t ++ markEmbed (m := m) (B := B) ⟨1, by omega⟩ :: tl⟩ :=
  copyTM_run
    (bitEmbed (m := m) (B := B) false)
    (markEmbed (m := m) (B := B) ⟨0, by omega⟩)
    (markEmbed (m := m) (B := B) ⟨1, by omega⟩)
    (pack (m := m) (B := B) t) tl
    (pack_ne_mark (m := m) (B := B) t ⟨1, by omega⟩)
    (pack_ne_mark (m := m) (B := B) t ⟨0, by omega⟩)
    (mark_z_ne_o (m := m) B2)

/-- **`CopyInSpec` 兑现**：跑完的区段形状 = `pack t`，2c 的接口即时满足。 -/
theorem copyIn_spec (t : List G10) :
    CopyInSpec (m := m) (B := B) t (pack (m := m) (B := B) t)
      ∧ unpack (m := m) (B := B) (pack (m := m) (B := B) t) = some t :=
  ⟨rfl, copyIn_unpack (m := m) (B := B) (t := t) (seg := pack (m := m) (B := B) t) rfl⟩

/-- **`CopyOutSpec` 兑现**：跑完的区段原样被读出（内容守恒），即 `CopyOutSpec` 的段。 -/
theorem copyOut_run (t : List G10) (tl : List (Fin (altCount m B))) :
    ∃ seg : List (Fin (altCount m B)),
      CopyOutSpec (m := m) (B := B) t seg
        ∧ seg = pack (m := m) (B := B) t
        ∧ (copyTM (bitEmbed (m := m) (B := B) false)
            (markEmbed (m := m) (B := B) ⟨0, by omega⟩)
            (markEmbed (m := m) (B := B) ⟨1, by omega⟩)).run
            (2 * (pack (m := m) (B := B) t).length + 3)
            ⟨(0 : Fin 4), [],
              markEmbed (m := m) (B := B) ⟨0, by omega⟩,
              pack (m := m) (B := B) t ++ markEmbed (m := m) (B := B) ⟨1, by omega⟩ :: tl⟩
          = ⟨(2 : Fin 4), [],
              markEmbed (m := m) (B := B) ⟨0, by omega⟩,
              pack (m := m) (B := B) t ++ markEmbed (m := m) (B := B) ⟨1, by omega⟩ :: tl⟩ :=
  ⟨pack (m := m) (B := B) t, rfl, rfl, copyIn_run (m := m) B2 t tl⟩

/-- **段 2d 总交付（一处拿全）**：机器跑完的带形、步数界、空间守恒、进出形状。 -/
theorem seg2d_summary :
    (∀ (seg : List (Fin (altCount m B))) (tl : List (Fin (altCount m B))),
        (∀ x ∈ seg, x ≠ markEmbed (m := m) (B := B) ⟨1, by omega⟩) →
        (∀ x ∈ seg, x ≠ markEmbed (m := m) (B := B) ⟨0, by omega⟩) →
        (copyTM (bitEmbed (m := m) (B := B) false)
            (markEmbed (m := m) (B := B) ⟨0, by omega⟩)
            (markEmbed (m := m) (B := B) ⟨1, by omega⟩)).run (2 * seg.length + 3)
            ⟨(0 : Fin 4), [],
              markEmbed (m := m) (B := B) ⟨0, by omega⟩,
              seg ++ markEmbed (m := m) (B := B) ⟨1, by omega⟩ :: tl⟩
          = ⟨(2 : Fin 4), [],
              markEmbed (m := m) (B := B) ⟨0, by omega⟩,
              seg ++ markEmbed (m := m) (B := B) ⟨1, by omega⟩ :: tl⟩)
    ∧ (∀ seg : List (Fin (altCount m B)), 2 * seg.length + 3 ≤ 4 * (seg.length + 1))
    ∧ (∀ (seg tl : List (Fin (altCount m B))),
        (⟨(2 : Fin 4), [],
            markEmbed (m := m) (B := B) ⟨0, by omega⟩,
            seg ++ markEmbed (m := m) (B := B) ⟨1, by omega⟩ :: tl⟩ : Cfg (Fin 4) (Fin (altCount m B))).space
          = (⟨(0 : Fin 4), [],
              markEmbed (m := m) (B := B) ⟨0, by omega⟩,
              seg ++ markEmbed (m := m) (B := B) ⟨1, by omega⟩ :: tl⟩ : Cfg (Fin 4) (Fin (altCount m B))).space)
    ∧ (∀ t : List G10,
        CopyInSpec (m := m) (B := B) t (pack (m := m) (B := B) t)
          ∧ unpack (m := m) (B := B) (pack (m := m) (B := B) t) = some t) :=
  ⟨fun seg tl hR hL =>
      copyTM_run
        (bitEmbed (m := m) (B := B) false)
        (markEmbed (m := m) (B := B) ⟨0, by omega⟩)
        (markEmbed (m := m) (B := B) ⟨1, by omega⟩)
        seg tl hR hL (mark_z_ne_o (m := m) B2),
   fun seg => by omega,
   fun seg tl => by simp [Cfg.space],
   fun t => copyIn_spec (m := m) t⟩

end CopySpec

end InterpBSeg2d
end PvsNP

#print axioms PvsNP.InterpBSeg2d.sweepLeft_eq_move
#print axioms PvsNP.InterpBSeg2d.step_0_right
#print axioms PvsNP.InterpBSeg2d.step_0_markR
#print axioms PvsNP.InterpBSeg2d.step_1_left
#print axioms PvsNP.InterpBSeg2d.step_1_markL
#print axioms PvsNP.InterpBSeg2d.scanR
#print axioms PvsNP.InterpBSeg2d.scanL
#print axioms PvsNP.InterpBSeg2d.leftPhase
#print axioms PvsNP.InterpBSeg2d.copyTM_run
#print axioms PvsNP.InterpBSeg2d.steps_le
#print axioms PvsNP.InterpBSeg2d.space_eq
#print axioms PvsNP.InterpBSeg2d.pack_cells_are_bits
#print axioms PvsNP.InterpBSeg2d.pack_ne_mark
#print axioms PvsNP.InterpBSeg2d.copyIn_run
#print axioms PvsNP.InterpBSeg2d.copyIn_spec
#print axioms PvsNP.InterpBSeg2d.copyOut_run
#print axioms PvsNP.InterpBSeg2d.seg2d_summary
