import PvsNP.MatchScanFull

/-!
# L7aq · `matchScan` 三条推广到「开世界」（真 5 格项）

`MatchScanFull` 的三条定理把世界钉死成 `zc k (keyS …) (entry k q a) []`（左恰 `2k+3` 格、
右空）。真实 5 格项走完左侧是 `entry ++ rest`、右侧是余表 `acc`。

本文件不改机器，只补「机器不读窗口外」的桥：

* `run_state_frame`：左带在**窗口外侧**多接一段 `rest`（读到的是 `ys ++ rest`；读序 = 先
  `ys[0..]`、后 `rest`），前 `t ≤ |ys|` 步的**状态**逐字相同 —— 窗口内的读头符号完全一样，
  `rest` 从未被读作读头符号（读头最多走到 `ys[|ys|-1]`）。
* 三条开世界版：`matchScan_accept_open` / `matchScan_reject_q_open` /
  `matchScan_reject_a_open`，`rest`/`acc` 被原封不动带着。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace MatchScanOpen

open PvsNP.TapeV3 PvsNP.MatchScanTM PvsNP.MatchScanFull

/-! ## 1. `zc` 上的一步（不停机时） -/

/-- 不停机的 `zc` 格局：一步 = 按 `δ` 的读出（状态 `s`、写回 `a`、方向 `d`）走带。 -/
theorem step_zc_of {k : ℕ} (n0 : Q k) {q : Q k} {s : Q k} {a : Γ} {d : Dir}
    {ys acc : List Γ} (hδ : matchScanδ k q (headOpt ys) = (s, a, d))
    (hn : ¬ (matchScanTM k n0).halted (zc k q ys acc)) :
    (matchScanTM k n0).step (zc k q ys acc) = (matchScanTM k n0).move s ys.tail a acc d := by
  rw [TM.step, ite_eq_right hn]
  simp only [zc, matchScanTM_δ]
  rw [hδ]

/-- `move` 不改状态。 -/
theorem move_state {k : ℕ} (n0 : Q k) (s : Q k) (l : List Γ) (a : Γ) (r : List Γ)
    (d : Dir) : ((matchScanTM k n0).move s l a r d).state = s := by
  cases d with
  | left => cases l <;> rfl
  | stay => rfl
  | right => cases r <;> rfl

/-! ## 2. 桥：窗口外多一段左带不影响前 `t` 步 -/

/-- **帧引理**：`ys` 是窗口（前 `|ys|` 格），`rest` 是窗口外的余带（更远处）。
前 `t ≤ |ys|` 步里，两台（开/闭世界）的状态逐字相同。 -/
theorem run_state_frame (k : ℕ) (n0 : Q k) (t : ℕ) :
    ∀ (ys rest : List Γ) (q : Q k) (acc acc2 : List Γ), t ≤ ys.length →
      ((matchScanTM k n0).run t (zc k q (ys ++ rest) acc)).state
        = ((matchScanTM k n0).run t (zc k q ys acc2)).state := by
  induction t with
  | zero => intro ys rest q acc acc2 _; rfl
  | succ t ih =>
    intro ys rest q acc acc2 h
    have hys : ys ≠ [] := by rintro rfl; simp at h
    by_cases hh : (matchScanTM k n0).halted (zc k q ys acc2)
    · have hh1 : (matchScanTM k n0).halted (zc k q (ys ++ rest) acc) := by
        simpa [TM.halted, zc] using hh
      have e1 : (matchScanTM k n0).run (t + 1) (zc k q (ys ++ rest) acc)
          = (matchScanTM k n0).run t (zc k q (ys ++ rest) acc) := by
        show (matchScanTM k n0).run t
            ((matchScanTM k n0).step (zc k q (ys ++ rest) acc)) = _
        rw [show (matchScanTM k n0).step (zc k q (ys ++ rest) acc)
              = zc k q (ys ++ rest) acc from by simp [TM.step, hh1]]
      have e2 : (matchScanTM k n0).run (t + 1) (zc k q ys acc2)
          = (matchScanTM k n0).run t (zc k q ys acc2) := by
        show (matchScanTM k n0).run t ((matchScanTM k n0).step (zc k q ys acc2)) = _
        rw [show (matchScanTM k n0).step (zc k q ys acc2)
              = zc k q ys acc2 from by simp [TM.step, hh]]
      rw [e1, e2]
      exact ih ys rest q acc acc2 (by omega)
    · have hn1 : ¬ (matchScanTM k n0).halted (zc k q (ys ++ rest) acc) := by
        intro hc
        exact hh (by simpa [TM.halted, zc] using hc)
      have hhead : headOpt (ys ++ rest) = headOpt ys := by
        cases ys with
        | nil => contradiction
        | cons y ys' => rfl
      obtain ⟨s, a, d, hδ⟩ :
          ∃ (s : Q k) (a : Γ) (d : Dir), matchScanδ k q (headOpt ys) = (s, a, d) :=
        ⟨_, _, _, rfl⟩
      have hδ' : matchScanδ k q (headOpt (ys ++ rest)) = (s, a, d) := by
        rw [hhead]; exact hδ
      have st1 := step_zc_of (n0 := n0) (q := q) hδ hh
      have st2 := step_zc_of (n0 := n0) (q := q) (ys := ys ++ rest) hδ' hn1
      have e1 : (matchScanTM k n0).run (t + 1) (zc k q (ys ++ rest) acc)
          = (matchScanTM k n0).run t
              ((matchScanTM k n0).move s ((ys ++ rest).tail) a acc d) := by
        show (matchScanTM k n0).run t
            ((matchScanTM k n0).step (zc k q (ys ++ rest) acc)) = _
        rw [st2]
      have e2 : (matchScanTM k n0).run (t + 1) (zc k q ys acc2)
          = (matchScanTM k n0).run t
              ((matchScanTM k n0).move s ys.tail a acc2 d) := by
        show (matchScanTM k n0).run t ((matchScanTM k n0).step (zc k q ys acc2)) = _
        rw [st1]
      rw [e1, e2]
      rcases Nat.eq_zero_or_pos t with h0 | ht
      · subst h0
        show ((matchScanTM k n0).move s ((ys ++ rest).tail) a acc d).state
            = ((matchScanTM k n0).move s ys.tail a acc2 d).state
        rw [move_state, move_state]
      · have hlen : t ≤ ys.tail.length := by
          have h1 : ys.length = ys.tail.length + 1 := by
            cases ys with
            | nil => contradiction
            | cons y ys' => simp
          omega
        have hmem : ys.tail ≠ [] := by
          intro hnil; rw [hnil] at hlen; simp at hlen; omega
        have htail : (ys ++ rest).tail = ys.tail ++ rest := by
          cases ys with
          | nil => contradiction
          | cons y ys' => rfl
        have hne : d ≠ Dir.right := by
          intro hdr
          exact δ_dir k q (headOpt ys) (by rw [hδ]; exact hdr)
        cases d with
        | left =>
          have hm1 : (matchScanTM k n0).move s ((ys ++ rest).tail) a acc Dir.left
              = zc k s (ys.tail ++ rest) (a :: acc) := by
            rw [htail]
            cases ys.tail ++ rest with
            | nil => rfl
            | cons b l => rfl
          have hm2 : (matchScanTM k n0).move s ys.tail a acc2 Dir.left
              = zc k s ys.tail (a :: acc2) := by
            cases ys.tail with
            | nil => rfl
            | cons b l => rfl
          rw [hm1, hm2]
          exact ih ys.tail rest s (a :: acc) (a :: acc2) hlen
        | stay =>
          have hwrite : a = headOpt ys := by
            have hs := δ_snd k q (headOpt ys)
            rw [hδ] at hs
            exact hs
          have hm1 : (matchScanTM k n0).move s ((ys ++ rest).tail) a acc Dir.stay
              = zc k s (ys ++ rest) acc := by
            rw [hwrite]
            simp only [zc]
            rw [hhead]
            rfl
          have hm2 : (matchScanTM k n0).move s ys.tail a acc2 Dir.stay
              = zc k s ys acc2 := by
            rw [hwrite]
            simp only [zc]
            rfl
          rw [hm1, hm2]
          exact ih ys rest s acc acc2 (by omega)
        | right => exact absurd rfl hne

/-- `entry` 宽 `2k+3`。 -/
theorem entry_length (k q a : ℕ) : (entry k q a).length = 2 * k + 3 := by
  simp [entry, bitsHi, bits_length]
  omega

/-- **命中（开世界）**：窗口外多 `rest`、右侧有余表 `acc`，`2k+3` 步后照样 accept。 -/
theorem matchScan_accept_open {k q a : ℕ} (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (hkey : q * 2 ^ k + a < A k) (rest acc : List Γ) :
    ((matchScanTM k (keyS k q a hkey)).run (2 * k + 3)
        (zc k (keyS k q a hkey) (entry k q a ++ rest) acc)).state = acceptS k := by
  have hlen : 2 * k + 3 ≤ (entry k q a).length := by rw [entry_length]
  exact (run_state_frame k (keyS k q a hkey) (2 * k + 3) (entry k q a) rest
    (keyS k q a hkey) acc [] hlen).trans (matchScan_accept hq ha hkey)

/-- **第一块不符（开世界）**：`k+2` 步后 reject。 -/
theorem matchScan_reject_q_open {k q q' a : ℕ} (hq : q < 2 ^ k) (hq' : q' < 2 ^ k)
    (ha : a < 2 ^ k) (hkey : q * 2 ^ k + a < A k) (hne : q' ≠ q)
    (rest acc : List Γ) :
    ((matchScanTM k (keyS k q a hkey)).run (k + 2)
        (zc k (keyS k q a hkey) (entry k q' a ++ rest) acc)).state = rejectS k := by
  have hlen : k + 2 ≤ (entry k q' a).length := by rw [entry_length]; omega
  exact (run_state_frame k (keyS k q a hkey) (k + 2) (entry k q' a) rest
    (keyS k q a hkey) acc [] hlen).trans (matchScan_reject_q hq hq' ha hkey hne)

/-- **第二块不符（开世界）**：`2k+3` 步后 reject。 -/
theorem matchScan_reject_a_open {k q a a' : ℕ} (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (ha' : a' < 2 ^ k) (hkey : q * 2 ^ k + a < A k) (hne : a' ≠ a)
    (rest acc : List Γ) :
    ((matchScanTM k (keyS k q a hkey)).run (2 * k + 3)
        (zc k (keyS k q a hkey) (entry k q a' ++ rest) acc)).state = rejectS k := by
  have hlen : 2 * k + 3 ≤ (entry k q a').length := by rw [entry_length]
  exact (run_state_frame k (keyS k q a hkey) (2 * k + 3) (entry k q a') rest
    (keyS k q a hkey) acc [] hlen).trans (matchScan_reject_a hq ha ha' hkey hne)

/-- 卡面形状对照：`⟨keyS, entry.tail ++ rest, some sep, acc⟩ = zc … (entry ++ rest) acc`。 -/
theorem open_shape (k q a : ℕ) (hkey : q * 2 ^ k + a < A k) (rest acc : List Γ) :
    (⟨keyS k q a hkey, (entry k q a).tail ++ rest, some V3Sym.sep, acc⟩ : PvsNP.Cfg (Q k) Γ)
      = zc k (keyS k q a hkey) (entry k q a ++ rest) acc := by
  simp [entry, zc, headOpt]

end MatchScanOpen
end PvsNP
