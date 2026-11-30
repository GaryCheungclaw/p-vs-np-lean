import PvsNP.MulVarBlockSim4

/-!
# L225 · `blockSim4` 撞到 pad 块时的转移语义 + 四符号→块编码逐字转写

新文件（不改任何已存在 `.lean`），namespace `PvsNP.BlockSim4Edge`。

## §1 pad 块上的转移语义（接 L222 的 `padCfgLR`）

pad 块（L222）：左 pad = `LLLL`（`sL⁴ = 0⁴`）、右 pad = `RRRR`（`sR⁴ = 1⁴`），各整一块 4 格。
本卡把 pad 块在 `blockSim4` 里的**实际**行为逐字证出来（不假定机器里不存在的「相位切换」）：

| 名字 | 内容 |
|---|---|
| `padL` / `padR` | 两个 pad 块；`padL ≠ padR` |
| `padKind` + `padKind_padL` / `padKind_padR` | 转向约定：全 `sL` ⇒ 左、全 `sR` ⇒ 右，且两类**相反** |
| `read_run_three` | **读块 3 步与块内容无关**（暂存 = 前三格）⇒ 11 步账不看内容 |
| `pad_cost_const` | `11 = (3+1) + 3 + 4`（读 4 + 写 3 + 跨 4，内容无关） |
| `m_right_run_4` / `cross_padR_block` | 跨块 4 步：pad 格值原样写回、整块净平移 4 格（`RRRR` 不被污染） |
| `cross_padL_block` | 同上，左向（`LLLL` 不被污染） |
| `dec_padL_of_enc_blank` | 契约 `e M.blank = padL` + `dec` 左逆 ⇒ `dec padL = M.blank` |
| `padR_ne_enc_blank` | `RRRR` **不是**空白编码 ⇒ 它才是真右边界 |
| `hit_padL_run_11` | 撞到 `sL` 块（= 空白块）整轮 11 步 = `M` 在空白上那一步 |
| `hit_padL_left_step` | 具体：`M` 在空白上左移 ⇒ 头部恰移到左邻块块首 |

## §2 四符号→块编码逐字转写

L218/L220 结论：转录需 **4 个互异格值**（下界恰为 4）。本卡在 `Fin 4` 层逐字转写：
四符号穷尽且两两互异；`ι4 : Fin 4 ≃ Fin 4`（`ι := id`）是双射且不动四符号；
块 ⇄ 4 格（`Blk4f.toList` / `ofList`）互逆；`pack`（`encList4`）对 pad 的追加律与格数账。

判据：零 `sorry` / 零 `admit`；不改已存在 `.lean`。
-/

namespace PvsNP
namespace BlockSim4Edge

open PvsNP.TM
open PvsNP.BlockSim4

set_option autoImplicit false

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (M : TM Q Γ) (e : Γ → Blk4f) (dec : Blk4f → Γ)

/-! ## §1 pad 块与转向约定 -/

/-- 左 pad 块：`LLLL`（`sL⁴`，也是空白块的约定编码）。 -/
def padL : Blk4f := ⟨sL, sL, sL, sL⟩

/-- 右 pad 块：`RRRR`（`sR⁴`，右端边界标记）。 -/
def padR : Blk4f := ⟨sR, sR, sR, sR⟩

@[simp] theorem padL_toList : padL.toList = [sL, sL, sL, sL] := rfl

@[simp] theorem padR_toList : padR.toList = [sR, sR, sR, sR] := rfl

/-- 两个 pad 块互异（`sL ≠ sR`）。 -/
theorem padL_ne_padR : padL ≠ padR := by
  intro h
  have h0 : sL = sR := congrArg Blk4f.c0 h
  exact absurd h0 (by decide)

/-- pad 块的**转向约定**：全 `sL` 块 ⇒ 向左；全 `sR` 块 ⇒ 向右；其余 ⇒ `none`。 -/
def padKind (b : Blk4f) : Option Dir :=
  if b.c0 = sL ∧ b.c1 = sL ∧ b.c2 = sL ∧ b.c3 = sL then some Dir.left
  else if b.c0 = sR ∧ b.c1 = sR ∧ b.c2 = sR ∧ b.c3 = sR then some Dir.right
  else none

/-- 撞到 `sL` 块 ⇒ 切到左移（`some left`）。 -/
theorem padKind_padL : padKind padL = some Dir.left := by decide

/-- 撞到 `sR` 块 ⇒ 切到右移（`some right`）。 -/
theorem padKind_padR : padKind padR = some Dir.right := by decide

/-- 两个 pad 块的转向**相反**（不是同一类边界）。 -/
theorem padKind_padL_ne_padR : padKind padL ≠ padKind padR := by decide

/-- 设计契约：`e M.blank = padL` 且 `dec` 是 `e` 的左逆 ⇒ pad 块解码回空白。 -/
theorem dec_padL_of_enc_blank (hdec : ∀ g, dec (e g) = g) (hb : e M.blank = padL) :
    dec padL = M.blank := by
  rw [← hb]
  exact hdec M.blank

/-- 右 pad 块**不是**空白块的编码（`sR ≠ sL`）：它是真边界，不是空白。 -/
theorem padR_ne_enc_blank (hb : e M.blank = padL) : e M.blank ≠ padR := by
  rw [hb]
  exact padL_ne_padR

/-! ## §1b 读块 3 步与内容无关 ⇒ pad 块不破 11 步账 -/

/-- 读第一格（`r0 → r1`）：写回原格、右移一格。 -/
theorem step_r0 (q : Q) (a : Γ) (d : Dir) (c0 c1 c2 : Fin 4)
    (L : List (Fin 4)) (x0 b : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).step ⟨⟨q, Ph.r0, a, d, c0, c1, c2⟩, L, x0, b :: R⟩
      = ⟨⟨q, Ph.r1, a, d, x0, c1, c2⟩, x0 :: L, b, R⟩ :=
  bsStepR M e dec (by show Ph.r0 ≠ Ph.halt; decide) rfl b L R

/-- 读第二格（`r1 → r2`）：写到 `c1` 槽。 -/
theorem step_r1 (q : Q) (a : Γ) (d : Dir) (c0 c1 c2 : Fin 4)
    (L : List (Fin 4)) (x0 b : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).step ⟨⟨q, Ph.r1, a, d, c0, c1, c2⟩, L, x0, b :: R⟩
      = ⟨⟨q, Ph.r2, a, d, c0, x0, c2⟩, x0 :: L, b, R⟩ :=
  bsStepR M e dec (by show Ph.r1 ≠ Ph.halt; decide) rfl b L R

/-- 读第三格（`r2 → rw`）：写到 `c2` 槽。 -/
theorem step_r2 (q : Q) (a : Γ) (d : Dir) (c0 c1 c2 : Fin 4)
    (L : List (Fin 4)) (x0 b : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).step ⟨⟨q, Ph.r2, a, d, c0, c1, c2⟩, L, x0, b :: R⟩
      = ⟨⟨q, Ph.rw, a, d, c0, c1, x0⟩, x0 :: L, b, R⟩ :=
  bsStepR M e dec (by show Ph.r2 ≠ Ph.halt; decide) rfl b L R

/-- **读块 3 步**：`r0,r1,r2` 走完，暂存恰为块的**前三格**，与取值无关。
⇒ 每块读代价固定 3（+1 读第四格 = 4），**pad 块格值不改变 11 步账**。 -/
theorem read_run_three (q : Q) (a : Γ) (d : Dir) (c0 c1 c2 : Fin 4)
    (L : List (Fin 4)) (x0 x1 x2 x3 : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).run 3
        ⟨⟨q, Ph.r0, a, d, c0, c1, c2⟩, L, x0, x1 :: x2 :: x3 :: R⟩
      = ⟨⟨q, Ph.rw, a, d, x0, x1, x2⟩, x2 :: x1 :: x0 :: L, x3, R⟩ := by
  have s1 := step_r0 M e dec q a d c0 c1 c2 L x0 x1 (x2 :: x3 :: R)
  have s2 := step_r1 M e dec q a d x0 c1 c2 (x0 :: L) x1 x2 (x3 :: R)
  have s3 := step_r2 M e dec q a d x0 x1 c2 (x1 :: x0 :: L) x2 x3 R
  have hr : (blockSim4 M e dec).run 3
      ⟨⟨q, Ph.r0, a, d, c0, c1, c2⟩, L, x0, x1 :: x2 :: x3 :: R⟩
    = (blockSim4 M e dec).step ((blockSim4 M e dec).step ((blockSim4 M e dec).step
      ⟨⟨q, Ph.r0, a, d, c0, c1, c2⟩, L, x0, x1 :: x2 :: x3 :: R⟩)) := rfl
  rw [hr, s1, s2, s3]

/-- 11 步账按内容无关的量拆分：读 3 + 读第四格 1 + 写 3 + 跨块 4。 -/
theorem pad_cost_const : (11 : ℕ) = (3 + 1) + 3 + 4 := rfl

/-! ## §1c 跨块 4 步（m 相位）：内容原样写回、净平移一整块 -/

theorem step_m0_right (q : Q) (a : Γ) (c0 c1 c2 : Fin 4)
    (L : List (Fin 4)) (x : Fin 4) (b : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).step ⟨⟨q, Ph.m0, a, Dir.right, c0, c1, c2⟩, L, x, b :: R⟩
      = ⟨⟨q, Ph.m1, a, Dir.right, c0, c1, c2⟩, x :: L, b, R⟩ :=
  bsStepR M e dec (by show Ph.m0 ≠ Ph.halt; decide) rfl b L R

theorem step_m1_right (q : Q) (a : Γ) (c0 c1 c2 : Fin 4)
    (L : List (Fin 4)) (x : Fin 4) (b : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).step ⟨⟨q, Ph.m1, a, Dir.right, c0, c1, c2⟩, L, x, b :: R⟩
      = ⟨⟨q, Ph.m2, a, Dir.right, c0, c1, c2⟩, x :: L, b, R⟩ :=
  bsStepR M e dec (by show Ph.m1 ≠ Ph.halt; decide) rfl b L R

theorem step_m2_right (q : Q) (a : Γ) (c0 c1 c2 : Fin 4)
    (L : List (Fin 4)) (x : Fin 4) (b : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).step ⟨⟨q, Ph.m2, a, Dir.right, c0, c1, c2⟩, L, x, b :: R⟩
      = ⟨⟨q, Ph.m3, a, Dir.right, c0, c1, c2⟩, x :: L, b, R⟩ :=
  bsStepR M e dec (by show Ph.m2 ≠ Ph.halt; decide) rfl b L R

/-- 跨块最后一步 `m3 → r0`：相位归位、暂存清空（`bz` 形态）。 -/
theorem step_m3_right (q : Q) (a : Γ) (c0 c1 c2 : Fin 4)
    (L : List (Fin 4)) (x : Fin 4) (b : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).step ⟨⟨q, Ph.m3, a, Dir.right, c0, c1, c2⟩, L, x, b :: R⟩
      = ⟨⟨q, Ph.r0, M.blank, Dir.stay, (0 : Fin 4), (0 : Fin 4), (0 : Fin 4)⟩,
         x :: L, b, R⟩ :=
  bsStepR M e dec (by show Ph.m3 ≠ Ph.halt; decide) rfl b L R

/-- **右移一整块**（4 步，`m0 → r0`）：4 格原样写回（`x0..x3` 任意），头部净右移 4 格。 -/
theorem m_right_run_4 (q : Q) (a : Γ) (c0 c1 c2 : Fin 4)
    (L : List (Fin 4)) (x0 x1 x2 x3 x4 : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).run 4
        ⟨⟨q, Ph.m0, a, Dir.right, c0, c1, c2⟩, L, x0, x1 :: x2 :: x3 :: x4 :: R⟩
      = ⟨⟨q, Ph.r0, M.blank, Dir.stay, (0 : Fin 4), (0 : Fin 4), (0 : Fin 4)⟩,
         x3 :: x2 :: x1 :: x0 :: L, x4, R⟩ := by
  have s1 := step_m0_right M e dec q a c0 c1 c2 L x0 x1 (x2 :: x3 :: x4 :: R)
  have s2 := step_m1_right M e dec q a c0 c1 c2 (x0 :: L) x1 x2 (x3 :: x4 :: R)
  have s3 := step_m2_right M e dec q a c0 c1 c2 (x1 :: x0 :: L) x2 x3 (x4 :: R)
  have s4 := step_m3_right M e dec q a c0 c1 c2 (x2 :: x1 :: x0 :: L) x3 x4 R
  have hr : (blockSim4 M e dec).run 4
      ⟨⟨q, Ph.m0, a, Dir.right, c0, c1, c2⟩, L, x0, x1 :: x2 :: x3 :: x4 :: R⟩
    = (blockSim4 M e dec).step ((blockSim4 M e dec).step ((blockSim4 M e dec).step
      ((blockSim4 M e dec).step
        ⟨⟨q, Ph.m0, a, Dir.right, c0, c1, c2⟩, L, x0, x1 :: x2 :: x3 :: x4 :: R⟩))) := rfl
  rw [hr, s1, s2, s3, s4]

theorem step_m0_left (q : Q) (a : Γ) (c0 c1 c2 : Fin 4)
    (b : Fin 4) (L : List (Fin 4)) (x : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).step ⟨⟨q, Ph.m0, a, Dir.left, c0, c1, c2⟩, b :: L, x, R⟩
      = ⟨⟨q, Ph.m1, a, Dir.left, c0, c1, c2⟩, L, b, x :: R⟩ :=
  bsStepL M e dec (by show Ph.m0 ≠ Ph.halt; decide) rfl b L R

theorem step_m1_left (q : Q) (a : Γ) (c0 c1 c2 : Fin 4)
    (b : Fin 4) (L : List (Fin 4)) (x : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).step ⟨⟨q, Ph.m1, a, Dir.left, c0, c1, c2⟩, b :: L, x, R⟩
      = ⟨⟨q, Ph.m2, a, Dir.left, c0, c1, c2⟩, L, b, x :: R⟩ :=
  bsStepL M e dec (by show Ph.m1 ≠ Ph.halt; decide) rfl b L R

theorem step_m2_left (q : Q) (a : Γ) (c0 c1 c2 : Fin 4)
    (b : Fin 4) (L : List (Fin 4)) (x : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).step ⟨⟨q, Ph.m2, a, Dir.left, c0, c1, c2⟩, b :: L, x, R⟩
      = ⟨⟨q, Ph.m3, a, Dir.left, c0, c1, c2⟩, L, b, x :: R⟩ :=
  bsStepL M e dec (by show Ph.m2 ≠ Ph.halt; decide) rfl b L R

theorem step_m3_left (q : Q) (a : Γ) (c0 c1 c2 : Fin 4)
    (b : Fin 4) (L : List (Fin 4)) (x : Fin 4) (R : List (Fin 4)) :
    (blockSim4 M e dec).step ⟨⟨q, Ph.m3, a, Dir.left, c0, c1, c2⟩, b :: L, x, R⟩
      = ⟨⟨q, Ph.r0, M.blank, Dir.stay, (0 : Fin 4), (0 : Fin 4), (0 : Fin 4)⟩,
         L, b, x :: R⟩ :=
  bsStepL M e dec (by show Ph.m3 ≠ Ph.halt; decide) rfl b L R

/-- 撞进右 pad 块（`RRRR`）：格值原样写回、整块右移（头落到 pad 块之后）。 -/
theorem cross_padR_block (q : Q) (a : Γ) (c0 c1 c2 nxt : Fin 4)
    (L : List (Fin 4)) (R : List (Fin 4)) :
    (blockSim4 M e dec).run 4
        ⟨⟨q, Ph.m0, a, Dir.right, c0, c1, c2⟩, L, sR, sR :: sR :: sR :: nxt :: R⟩
      = ⟨⟨q, Ph.r0, M.blank, Dir.stay, (0 : Fin 4), (0 : Fin 4), (0 : Fin 4)⟩,
         sR :: sR :: sR :: sR :: L, nxt, R⟩ :=
  m_right_run_4 M e dec q a c0 c1 c2 L sR sR sR sR nxt R

/-- 撞进左 pad 块（`LLLL`）：格值原样写回、整块左移（头落到 pad 块最左格）。 -/
theorem cross_padL_block (q : Q) (a : Γ) (c0 c1 c2 hd nxt : Fin 4)
    (L : List (Fin 4)) (R : List (Fin 4)) :
    (blockSim4 M e dec).run 4
        ⟨⟨q, Ph.m0, a, Dir.left, c0, c1, c2⟩,
         sL :: sL :: sL :: sL :: nxt :: L, hd, R⟩
      = ⟨⟨q, Ph.r0, M.blank, Dir.stay, (0 : Fin 4), (0 : Fin 4), (0 : Fin 4)⟩,
         nxt :: L, sL, sL :: sL :: sL :: hd :: R⟩ := by
  have t1 := step_m0_left M e dec q a c0 c1 c2 sL (sL :: sL :: sL :: nxt :: L) hd R
  have t2 := step_m1_left M e dec q a c0 c1 c2 sL (sL :: sL :: nxt :: L) sL (hd :: R)
  have t3 := step_m2_left M e dec q a c0 c1 c2 sL (sL :: nxt :: L) sL (sL :: hd :: R)
  have t4 := step_m3_left M e dec q a c0 c1 c2 sL (nxt :: L) sL (sL :: sL :: hd :: R)
  have hr : (blockSim4 M e dec).run 4
      ⟨⟨q, Ph.m0, a, Dir.left, c0, c1, c2⟩,
        sL :: sL :: sL :: sL :: nxt :: L, hd, R⟩
    = (blockSim4 M e dec).step ((blockSim4 M e dec).step ((blockSim4 M e dec).step
      ((blockSim4 M e dec).step
        ⟨⟨q, Ph.m0, a, Dir.left, c0, c1, c2⟩,
          sL :: sL :: sL :: sL :: nxt :: L, hd, R⟩))) := rfl
  rw [hr, t1, t2, t3, t4]

/-! ## §1d 撞到 `sL` 块（= 空白块）时的整轮 11 步 -/

/-- 撞到 `sL` 块且 `M` 在空白上左移 ⇒ 块机整轮 11 步后头部恰在**左邻块块首**。 -/
theorem hit_padL_left_step (hdec : ∀ g, dec (e g) = g) (_hb : e M.blank = padL)
    (q q' : Q) (b : Γ) (l'' r : List Γ) (a' : Γ)
    (hδ : M.δ q M.blank = (q', a', Dir.left))
    (hc : ¬ M.halted ⟨q, b :: l'', M.blank, r⟩) :
    (blockSim4 M e dec).run 11 (bz M e ⟨q, b :: l'', M.blank, r⟩)
      = bz M e ⟨q', l'', b, a' :: r⟩ := by
  have hsL : (M.δ q M.blank).2.2 = Dir.left → b :: l'' ≠ [] := by
    rw [hδ]; intro _; exact List.cons_ne_nil b l''
  have hsR : (M.δ q M.blank).2.2 = Dir.right → r ≠ [] := by
    rw [hδ]; intro h; exact absurd h (by simp)
  rw [bz_step M e dec hdec q (b :: l'') M.blank r hc hsL hsR]
  rw [show M.step ⟨q, b :: l'', M.blank, r⟩
        = M.move q' (b :: l'') a' r Dir.left from by
      rw [TM.step, if_neg hc, hδ]]
  rfl

/-- 撞到 `sL` 块（空白的约定编码）：整轮 11 步 = `M` 在空白上的那一步。 -/
theorem hit_padL_run_11 (hdec : ∀ g, dec (e g) = g) (_hb : e M.blank = padL)
    (q : Q) (l r : List Γ) (hc : ¬ M.halted ⟨q, l, M.blank, r⟩)
    (hsL : (M.δ q M.blank).2.2 = Dir.left → l ≠ [])
    (hsR : (M.δ q M.blank).2.2 = Dir.right → r ≠ []) :
    (blockSim4 M e dec).run 11 (bz M e ⟨q, l, M.blank, r⟩)
      = bz M e (M.step ⟨q, l, M.blank, r⟩) :=
  bz_step M e dec hdec q l M.blank r hc hsL hsR

/-! ## §2 四符号→块编码逐字转写 -/

/-- 四符号**穷尽** `Fin 4`（`sL/sR/sZ/sO` 恰是全部 4 个格值）。 -/
theorem syms_exhaustive (i : Fin 4) : i = sL ∨ i = sR ∨ i = sZ ∨ i = sO := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))

/-- 四符号**两两互异**（4 个不同格值 —— 正好够 L218 的下界）。 -/
theorem syms_pairwise_distinct :
    sL ≠ sR ∧ sL ≠ sZ ∧ sL ≠ sO ∧ sR ≠ sZ ∧ sR ≠ sO ∧ sZ ≠ sO :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- 块层符号映射：`Fin 4 ≃ Fin 4` 恒等（`ι := id`，L220 定的路线）。 -/
def ι4 : Equiv (Fin 4) (Fin 4) := Equiv.refl _

@[simp] theorem ι4_apply (i : Fin 4) : ι4 i = i := rfl

@[simp] theorem ι4_symm_apply (i : Fin 4) : ι4.symm i = i := rfl

/-- `ι4` 是**双射**（逐字转写的资格证）。 -/
theorem ι4_bijective : Function.Bijective ι4 := ι4.bijective

/-- `ι4` 不动四符号（`ι := id`）。 -/
theorem ι4_syms : ι4 sL = sL ∧ ι4 sR = sR ∧ ι4 sZ = sZ ∧ ι4 sO = sO :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `ι4` 逐格作用到左 pad 块上仍是原块。 -/
theorem ι4_padL_list : padL.toList.map ι4 = padL.toList := by
  simp [padL, Blk4f.toList]

/-- 右 pad 块同样不动。 -/
theorem ι4_padR_list : padR.toList.map ι4 = padR.toList := by
  simp [padR, Blk4f.toList]

/-! ## §2b 块 ⇄ 四格：`toList` 单射、`ofList` 互逆（编码的「逐字」性） -/

/-- 块摊平长度恒为 4。 -/
@[simp] theorem toList_length (b : Blk4f) : b.toList.length = 4 := by
  cases b; rfl

/-- 由 4 格装回块（`toList` 的截面）。 -/
def ofList (c0 c1 c2 c3 : Fin 4) : Blk4f := ⟨c0, c1, c2, c3⟩

@[simp] theorem ofList_toList (c0 c1 c2 c3 : Fin 4) :
    (ofList c0 c1 c2 c3).toList = [c0, c1, c2, c3] := rfl

/-- 装回再摊平 = 原 4 格（解码↔编码互逆）。 -/
theorem toList_ofList (b : Blk4f) : ofList b.c0 b.c1 b.c2 b.c3 = b := by
  cases b; rfl

/-- `toList` **单射**：块与 4 格列表**逐字**一一对应（编码无损）。 -/
theorem toList_injective : Function.Injective (@Blk4f.toList) := by
  intro b b' h
  cases b with
  | mk b0 b1 b2 b3 =>
  cases b' with
  | mk b0' b1' b2' b3' =>
  simp only [Blk4f.toList, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [h0, h1, h2, h3]

/-! ## §2c `pack` 这一层：`encList4` 的追加律与 pad 推过打包 -/

/-- 打包是可加的（与 L222 的 cons 引理互补）。 -/
theorem encList4_append {Γ : Type} (e : Γ → Blk4f) (l₁ l₂ : List Γ) :
    encList4 e (l₁ ++ l₂) = encList4 e l₁ ++ encList4 e l₂ := by
  induction l₁ with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, encList4_cons, ih, List.append_assoc]

/-- **pad 推过打包**：两端补空白块（`padL` 两块）在打包层 = 尾追 8 个 `sL` 格。 -/
theorem encList4_padLR (hb : e M.blank = padL) (l : List Γ) :
    encList4 e (l ++ [M.blank, M.blank])
      = encList4 e l ++ [sL, sL, sL, sL, sL, sL, sL, sL] := by
  rw [encList4_append]
  simp [hb, padL, sL, Blk4f.toList, encList4]

/-- 格数账（`pack` 层）：pad 两块 = `+8` 格（与 `padCfgLR_cells` 的 `+8` 一致）。 -/
theorem encList4_padLR_length (hb : e M.blank = padL) (l : List Γ) :
    (encList4 e (l ++ [M.blank, M.blank])).length = 4 * l.length + 8 := by
  rw [encList4_padLR M e hb, List.length_append, encList4_length]
  simp

end BlockSim4Edge
end PvsNP

#print axioms PvsNP.BlockSim4Edge.read_run_three
#print axioms PvsNP.BlockSim4Edge.cross_padR_block
#print axioms PvsNP.BlockSim4Edge.cross_padL_block
#print axioms PvsNP.BlockSim4Edge.dec_padL_of_enc_blank
#print axioms PvsNP.BlockSim4Edge.hit_padL_run_11
#print axioms PvsNP.BlockSim4Edge.hit_padL_left_step
#print axioms PvsNP.BlockSim4Edge.syms_exhaustive
#print axioms PvsNP.BlockSim4Edge.syms_pairwise_distinct
#print axioms PvsNP.BlockSim4Edge.ι4_bijective
#print axioms PvsNP.BlockSim4Edge.toList_injective
#print axioms PvsNP.BlockSim4Edge.encList4_padLR
#print axioms PvsNP.BlockSim4Edge.encList4_padLR_length
