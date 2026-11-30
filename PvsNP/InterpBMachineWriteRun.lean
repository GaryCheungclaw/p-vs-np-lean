import PvsNP.InterpBMachineWrite

/-!
# L205 · 6′ 写回相：补齐 `run` 等式（把扫描引理从 `Fin 4` 搬到 `Fin (stateCount …)`）

**不改任何已存在的 `.lean`。** 详见 `NOTES_L205_WRITE_RUN.md`。

L201 给了 6′ 写回相的**机器本体**（`writePhaseTM`）以及五条单步语义，
但「跑 `2·|pack t| + 4` 步真落到出口」只写成 `def WritePhaseRunPending : Prop`
（显式缺口，不声称成立）。

本文件把缺口补上：

1. 三条**泛化**组合引理（状态类型 `Fin (stateCount k P ki ctrl)`）：
   `scanR_w`（右扫穿越，通用左上下文）、
   `scanL_w`（左扫返回，**保留 `mL` 右侧的 `L₀`**）、
   `leftPhase_w`（撞 `mR` → 左扫 → 进接受，`L₀` 版）。
2. `writePhase_run`：`2·|pack t| + 4` 步真 `run` 等式。
3. `writePhase_decode`：解码回（区段 `= pack t`、答案格 `= wAns`、状态 `Sum.inl (p, ans)`）。
4. `writePhase_space`：写回前后 `Cfg.space` **逐字相等**（精确 `=`）。
5. `writePhaseRunPending_holds`：兑现 L201 的 `WritePhaseRunPending`。
6. `WritebackPhaseObligation` / `writebackPhaseObligation_holds`：一条拿全。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBMachineWriteRun

open PvsNP.TM
open PvsNP.InterpBSeg2
open PvsNP.InterpBSeg2c
open PvsNP.InterpBSeg2d
open PvsNP.InterpBSeg3
open PvsNP.InterpBMachineWrite

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k m P ki ctrl B : ℕ}

section Scan

variable (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))

/-! ## 1. 三条泛化扫描引理 -/

/-- **右扫穿越（通用左上下文）**：从 `head = h` 出发，`|xs| + 1` 步右扫穿过 `xs`
落到 `mR`；左上下文变成 `xs.reverse ++ (h :: l)`。（`InterpBSeg2d.scanR` 的泛化版。） -/
theorem scanR_w (xs : List (Fin (altCount m B))) (l : List (Fin (altCount m B)))
    (h : Fin (altCount m B)) (tl : List (Fin (altCount m B)))
    (hxs : ∀ x ∈ h :: xs, x ≠ wmR (m := m) (B := B) B2) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
        (xs.length + 1)
        ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, l, h,
          xs ++ wmR (m := m) (B := B) B2 :: tl⟩
      = ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, xs.reverse ++ (h :: l),
          wmR (m := m) (B := B) B2, tl⟩ := by
  induction xs generalizing l h with
  | nil =>
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
          1 ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, l, h,
              wmR (m := m) (B := B) B2 :: tl⟩ = _
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
          ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, l, h,
            wmR (m := m) (B := B) B2 :: tl⟩ = _
      rw [step_0_right (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) l h
            (wmR (m := m) (B := B) B2 :: tl) (hxs h (by simp))]
      simp
  | cons x xs ih =>
      have hlen : (x :: xs).length + 1 = 1 + (xs.length + 1) := by
        simp only [List.length_cons]; omega
      rw [hlen]
      rw [(WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run_add
            1 (xs.length + 1)]
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
          (xs.length + 1)
          ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
            ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, l, h,
              x :: (xs ++ wmR (m := m) (B := B) B2 :: tl)⟩) = _
      rw [step_0_right (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) l h
            (x :: (xs ++ wmR (m := m) (B := B) B2 :: tl)) (hxs h (by simp))]
      simp only [List.headD_cons, List.tail_cons]
      rw [ih (h :: l) x (fun y hy => hxs y (by simp at hy ⊢; tauto))]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **左扫返回（保留 `mL` 右侧的 `L₀`）**：`head = h`、左上下文 `mids ++ (mL :: L₀)`，
`|mids| + 1` 步后 head 落回 `mL`、左上下文恢复成 `L₀`，右边累积成 `mids.reverse ++ (h :: r)`。
（`InterpBSeg2d.scanL` 只是 `L₀ = []` 的特例。） -/
theorem scanL_w (mids : List (Fin (altCount m B))) (L₀ : List (Fin (altCount m B)))
    (h : Fin (altCount m B)) (r : List (Fin (altCount m B)))
    (hne : ∀ x ∈ mids ++ [h], x ≠ wmL (m := m) (B := B) B2) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
        (mids.length + 1)
        ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, mids ++ (wmL (m := m) (B := B) B2 :: L₀), h, r⟩
      = ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, L₀,
          wmL (m := m) (B := B) B2, mids.reverse ++ (h :: r)⟩ := by
  induction mids generalizing h r with
  | nil =>
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
          1 ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
              ([] : List (Fin (altCount m B))) ++ (wmL (m := m) (B := B) B2 :: L₀), h, r⟩ = _
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
          ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
            wmL (m := m) (B := B) B2 :: L₀, h, r⟩ = _
      rw [step_1_left (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M)
            (wmL (m := m) (B := B) B2) L₀ h r (hne h (by simp))]
      simp
  | cons a as ih =>
      have hlen : (a :: as).length + 1 = 1 + (as.length + 1) := by
        simp only [List.length_cons]; omega
      rw [hlen]
      rw [(WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run_add
            1 (as.length + 1)]
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
          (as.length + 1)
          ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
            ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
              a :: (as ++ (wmL (m := m) (B := B) B2 :: L₀)), h, r⟩) = _
      rw [step_1_left (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M)
            a (as ++ (wmL (m := m) (B := B) B2 :: L₀)) h r (hne h (by simp))]
      rw [ih a (h :: r) (fun y hy => hne y (by simp at hy ⊢; tauto))]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **左相位（`L₀` 版）**：从「右扫刚撞到 `mR`」的格局出发，`|sr| + 2` 步完成
「撞 `mR` 一步 → 左扫回 `mL` → 在 `mL` 进接受态」；`mL` 右侧的 `L₀` 保留。
（`InterpBSeg2d.leftPhase` 的泛化版。） -/
theorem leftPhase_w (sr : List (Fin (altCount m B))) (L₀ : List (Fin (altCount m B)))
    (tl : List (Fin (altCount m B)))
    (hne : ∀ x ∈ sr, x ≠ wmL (m := m) (B := B) B2) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
        (sr.length + 2)
        ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
          sr ++ (wmL (m := m) (B := B) B2 :: L₀), wmR (m := m) (B := B) B2, tl⟩
      = ⟨outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans, L₀,
          wmL (m := m) (B := B) B2, sr.reverse ++ wmR (m := m) (B := B) B2 :: tl⟩ := by
  cases sr with
  | nil =>
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
          2 ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
              ([] : List (Fin (altCount m B))) ++ (wmL (m := m) (B := B) B2 :: L₀),
              wmR (m := m) (B := B) B2, tl⟩ = _
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
          1 ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
            ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
              wmL (m := m) (B := B) B2 :: L₀, wmR (m := m) (B := B) B2, tl⟩) = _
      rw [step_0_mR (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M)
            (wmL (m := m) (B := B) B2) L₀ tl]
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
          ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, L₀,
            wmL (m := m) (B := B) B2, wmR (m := m) (B := B) B2 :: tl⟩ = _
      rw [step_1_mL (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M)
            L₀ (wmR (m := m) (B := B) B2 :: tl)]
      simp
  | cons sL mids =>
      have hlen : (sL :: mids).length + 2 = 1 + ((mids.length + 1) + 1) := by
        simp only [List.length_cons]; omega
      rw [hlen]
      rw [(WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run_add
            1 ((mids.length + 1) + 1)]
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
          ((mids.length + 1) + 1)
          ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
            ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
              sL :: (mids ++ (wmL (m := m) (B := B) B2 :: L₀)),
              wmR (m := m) (B := B) B2, tl⟩) = _
      rw [step_0_mR (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M)
            sL (mids ++ (wmL (m := m) (B := B) B2 :: L₀)) tl]
      rw [(WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run_add
            (mids.length + 1) 1]
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
          1 ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
              (mids.length + 1)
              ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
                mids ++ (wmL (m := m) (B := B) B2 :: L₀), sL,
                wmR (m := m) (B := B) B2 :: tl⟩) = _
      rw [scanL_w (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) mids L₀ sL
            (wmR (m := m) (B := B) B2 :: tl) (fun y hy => hne y (by simp at hy ⊢; tauto))]
      show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
          ⟨q1 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, L₀,
            wmL (m := m) (B := B) B2,
            mids.reverse ++ (sL :: wmR (m := m) (B := B) B2 :: tl)⟩ = _
      rw [step_1_mL (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M)
            L₀ (mids.reverse ++ (sL :: wmR (m := m) (B := B) B2 :: tl))]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 2. 主 `run` 等式：`2·|pack t| + 4` 步真落到出口 -/

/-- **主定理**：6′ 相从入口跑 `2·|pack t| + 4` 步后落到出口
（状态 `outerState p ans`、答案位已写、内层区一格未动）。 -/
theorem writePhase_run (t : List G10) (L₀ : List (Fin (altCount m B)))
    (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))) :
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
        (2 * (pack (m := m) (B := B) t).length + 4)
        (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl)
      = writePhaseOut (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) B2 p ans M t L₀ tl := by
  have hIn : writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl
      = ⟨q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, L₀, a,
          wmL (m := m) (B := B) B2 :: (pack (m := m) (B := B) t
            ++ wmR (m := m) (B := B) B2 :: tl)⟩ := rfl
  have hsteps : 2 * (pack (m := m) (B := B) t).length + 4
      = 1 + (((pack (m := m) (B := B) t).length + 1)
          + ((pack (m := m) (B := B) t).reverse.length + 2)) := by
    rw [List.length_reverse]; omega
  rw [hIn, hsteps]
  rw [(WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run_add
        1 (((pack (m := m) (B := B) t).length + 1)
          + ((pack (m := m) (B := B) t).reverse.length + 2))]
  rw [(WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run_add
        ((pack (m := m) (B := B) t).length + 1) ((pack (m := m) (B := B) t).reverse.length + 2)]
  rw [show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run 1
        ⟨q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, L₀, a,
          wmL (m := m) (B := B) B2 :: (pack (m := m) (B := B) t
            ++ wmR (m := m) (B := B) B2 :: tl)⟩
      = ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
          wAns (m := m) (B := B) ans M :: L₀, wmL (m := m) (B := B) B2,
          pack (m := m) (B := B) t ++ wmR (m := m) (B := B) B2 :: tl⟩ from by
    show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).step
        ⟨q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, L₀, a,
          wmL (m := m) (B := B) B2 :: (pack (m := m) (B := B) t
            ++ wmR (m := m) (B := B) B2 :: tl)⟩ = _
    rw [step_write (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) L₀ a
          (wmL (m := m) (B := B) B2) (pack (m := m) (B := B) t
            ++ wmR (m := m) (B := B) B2 :: tl)]]
  rw [show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
        ((pack (m := m) (B := B) t).length + 1)
        ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
          wAns (m := m) (B := B) ans M :: L₀, wmL (m := m) (B := B) B2,
          pack (m := m) (B := B) t ++ wmR (m := m) (B := B) B2 :: tl⟩
      = ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
          (pack (m := m) (B := B) t).reverse
            ++ (wmL (m := m) (B := B) B2 :: (wAns (m := m) (B := B) ans M :: L₀)),
          wmR (m := m) (B := B) B2, tl⟩ from
    scanR_w (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M)
      (pack (m := m) (B := B) t) (wAns (m := m) (B := B) ans M :: L₀)
      (wmL (m := m) (B := B) B2) tl
      (fun x hx => by
        rcases List.mem_cons.mp hx with h | h
        · subst h; exact wmL_ne_wmR (m := m) (B := B) B2
        · exact pack_ne_mark (m := m) (B := B) t ⟨1, by omega⟩ x h)]
  rw [show (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
        ((pack (m := m) (B := B) t).reverse.length + 2)
        ⟨q0 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc,
          (pack (m := m) (B := B) t).reverse
            ++ (wmL (m := m) (B := B) B2 :: (wAns (m := m) (B := B) ans M :: L₀)),
          wmR (m := m) (B := B) B2, tl⟩
      = ⟨outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans,
          wAns (m := m) (B := B) ans M :: L₀, wmL (m := m) (B := B) B2,
          (pack (m := m) (B := B) t).reverse.reverse
            ++ wmR (m := m) (B := B) B2 :: tl⟩ from
    leftPhase_w (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M)
      (pack (m := m) (B := B) t).reverse (wAns (m := m) (B := B) ans M :: L₀) tl
      (fun x hx => pack_ne_mark (m := m) (B := B) t ⟨0, by omega⟩ x
        (by simpa using List.mem_reverse.mp hx))]
  simp only [List.reverse_reverse]
  rfl

/-! ## 3. 解码 + 空间（精确 `=`） -/

/-- **解码**：写回后 —— 区段读出的仍是 `pack t`（`unpack = some t`）、
答案格 = `wAns`、状态解码成 `Sum.inl (p, ans)`。 -/
theorem writePhase_decode (hk : 0 < k) (t : List G10) (L₀ : List (Fin (altCount m B)))
    (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))) :
    (unpack (m := m) (B := B)
        (readRegion (wmR (m := m) (B := B) B2)
          ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
            (2 * (pack (m := m) (B := B) t).length + 4)
            (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl)).right) = some t)
    ∧ ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
            (2 * (pack (m := m) (B := B) t).length + 4)
            (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl)).left.head?
        = some (wAns (m := m) (B := B) ans M)
    ∧ stateDecode (ki := ki) (ctrl := ctrl) hk
        ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
            (2 * (pack (m := m) (B := B) t).length + 4)
            (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl)).state
        = Sum.inl (p, ans) := by
  rw [writePhase_run (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M)]
  refine ⟨?_, by simp [writePhaseOut],
    stateDecode_outerState (ki := ki) (ctrl := ctrl) hk p ans⟩
  show unpack (m := m) (B := B)
      (readRegion (markEmbed (m := m) (B := B) ⟨1, by omega⟩)
        (pack (m := m) (B := B) t
          ++ markEmbed (m := m) (B := B) ⟨1, by omega⟩ :: tl)) = some t
  rw [readRegion_append _ _ _
        (pack_ne_mark (m := m) (B := B) t ⟨1, by omega⟩)]
  exact unpack_pack (m := m) (B := B) t

/-- **空间精确相等**：写回前后 `Cfg.space` 逐字相等（不是 `≤`）。
`acceptsInSpace` 对预算不单调（`BudgetGap`），故「写回零开销」必须写成等式。 -/
theorem writePhase_space (t : List G10) (L₀ : List (Fin (altCount m B)))
    (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))) :
    ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
        (2 * (pack (m := m) (B := B) t).length + 4)
        (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl)).space
      = (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl).space := by
  rw [writePhase_run (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M)]
  show (⟨outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans,
        wAns (m := m) (B := B) ans M :: L₀, wmL (m := m) (B := B) B2,
        pack (m := m) (B := B) t ++ wmR (m := m) (B := B) B2 :: tl⟩ :
      Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B))).space
    = (⟨q3 (k := k) (P := P) (ki := ki) (ctrl := ctrl) hc, L₀, a,
        wmL (m := m) (B := B) B2 :: (pack (m := m) (B := B) t
          ++ wmR (m := m) (B := B) B2 :: tl)⟩ :
      Cfg (Fin (stateCount k P ki ctrl)) (Fin (altCount m B))).space
  simp [Cfg.space]
  omega

end Scan

/-! ## 4. 兑现 L201 的缺口 + 一条总交付 -/

/-- **兑现 L201 的 `WritePhaseRunPending`**（那条显式缺口现在是定理）。 -/
theorem writePhaseRunPending_holds : WritePhaseRunPending := by
  intro k m P ki ctrl B hc B2 t p ans M L₀ a tl
  exact writePhase_run (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
    (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) t L₀ a tl

/-- **写回相义务（内容版）**：一台具体机器、步数 `= 2·|pack t| + 4`、
区段内容不变 + 答案位已写 + 状态解回 `(p, ans)` + 空间精确相等。
这是 L194 `Seg3WritebackFix`（状态层、`steps ≤ 8`）的**内容层加强**。 -/
def WritebackPhaseObligation : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (hc : 4 ≤ ctrl) (B2 : 2 ≤ B) (hk : 0 < k)
    (t : List G10) (p : Fin P) (ans : Fin k) (M : OTM (Fin k) (Fin m))
    (L₀ : List (Fin (altCount m B))) (a : Fin (altCount m B)) (tl : List (Fin (altCount m B))),
    (WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
        (2 * (pack (m := m) (B := B) t).length + 4)
        (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl)
      = writePhaseOut (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) B2 p ans M t L₀ tl
    ∧ unpack (m := m) (B := B)
        (readRegion (wmR (m := m) (B := B) B2)
          ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
            (2 * (pack (m := m) (B := B) t).length + 4)
            (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl)).right) = some t
    ∧ ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
            (2 * (pack (m := m) (B := B) t).length + 4)
            (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl)).left.head?
        = some (wAns (m := m) (B := B) ans M)
    ∧ stateDecode (ki := ki) (ctrl := ctrl) hk
        ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
            (2 * (pack (m := m) (B := B) t).length + 4)
            (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl)).state = Sum.inl (p, ans)
    ∧ ((WTM (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 p ans M).run
            (2 * (pack (m := m) (B := B) t).length + 4)
            (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl)).space
        = (writePhaseIn (k := k) (P := P) (ki := ki) (ctrl := ctrl) (m := m) (B := B) hc B2 t L₀ a tl).space

/-- **写回相义务成立**。 -/
theorem writebackPhaseObligation_holds : WritebackPhaseObligation := by
  intro k m P ki ctrl B hc B2 hk t p ans M L₀ a tl
  refine ⟨writePhase_run (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
            (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) t L₀ a tl,
          (writePhase_decode (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
            (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) hk t L₀ a tl).1,
          (writePhase_decode (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
            (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) hk t L₀ a tl).2.1,
          (writePhase_decode (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
            (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) hk t L₀ a tl).2.2,
          writePhase_space (k := k) (m := m) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
            (hc := hc) (B2 := B2) (p := p) (ans := ans) (M := M) t L₀ a tl⟩

end InterpBMachineWriteRun
end PvsNP

#print axioms PvsNP.InterpBMachineWriteRun.scanR_w
#print axioms PvsNP.InterpBMachineWriteRun.scanL_w
#print axioms PvsNP.InterpBMachineWriteRun.leftPhase_w
#print axioms PvsNP.InterpBMachineWriteRun.writePhase_run
#print axioms PvsNP.InterpBMachineWriteRun.writePhase_decode
#print axioms PvsNP.InterpBMachineWriteRun.writePhase_space
#print axioms PvsNP.InterpBMachineWriteRun.writePhaseRunPending_holds
#print axioms PvsNP.InterpBMachineWriteRun.writebackPhaseObligation_holds
