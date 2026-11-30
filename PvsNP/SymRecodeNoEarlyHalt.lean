import PvsNP.MulVarTapeAlign

/-!
# L188 · `symRecode` 绝不提前停机（`symRecode_noEarlyHalt`）

`UnivSymRecode.symRecode_run` 说：从入口块首格出发，`12w+4` 步后态到 `(0,9)` 并停。
本文件交它的**中间态**形态：对**一切** `i < 12w+4`，第 `i` 步的态都不是停机态 `(0,9)`。

装配照 `NOTES_L184_TAPEALIGN.md` §B 的 7 段偏移表：

| 段 | `i` 范围 | 相 | 态 |
|---|---|---|---|
| 1 | `[0, 5w]` | 右走 `tag=0` | `(5w-i, 0)` |
| 2 | `5w+1` | 读邻格 | `(4w, 2+v)` |
| 3 | `[5w+2, 9w+1]` | 左走 `tag=2+v` | `(4w-j, 2+v)` |
| 4 | `9w+2` | 切写相 | `(w, 21+v)` |
| 5a | `j ≤ v+1` | 写 `1`（`tag=21+v-j`） | `(w-j, 21+v-j)` |
| 5b | `v+1 ≤ j ≤ w` | 写 `0`（`tag=20`） | `(w-j, 20)` |
| 6 | `10w+3` | 切回走相 | `(2w, 11)` |
| 7 | `[10w+4, 12w+3]` | 左走 `tag=11` | `(2w-j, 11)` |

每段都套 `MulVarTapeAlign` §4 的计数引理，边界配置照抄 `symRecode_run` 的
`hleft3 / hright5` 洗法。判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace MulVarTapeAlign

open PvsNP.UnivFinS1 (Ent)
open PvsNP.UnivFinS2 (EntFits padU padU_length)
open PvsNP.UnivFinS10 (Sym6)
open PvsNP.UnivSymRecode (symRecode symIdx symIdx_le phi enc6
  stepRead stepFieldStart stepWriteDone
  walkR_run walkL_run walkL11_run writeOnes_run writeZeros_run)

/-- **`sym` 字段重编码机绝不提前进停机态**：`12w+4` 步内任何时刻态都 `≠ (0,9)`。 -/
theorem symRecode_noEarlyHalt (w : ℕ) (e : Ent) (a : Sym6) (l rest : List Sym6)
    (hfit : EntFits w e) (hw : 4 ≤ w) (hav : symIdx a + 1 < w) :
    ∀ i < 12 * w + 4,
      ((symRecode w).run i
        ⟨(5 * w, 0), l, phi true,
          ((padU w e.dst).tail.map phi
            ++ (phi true :: (padU w e.sym).tail.map phi)
            ++ (phi true :: (padU w e.dir).tail.map phi)
            ++ (enc6 (padU w 0) ++ enc6 (padU w 0))) ++ a :: rest⟩).state ≠ (0, 9) := by
  obtain ⟨hd, hs, hdir⟩ := hfit
  set v : ℕ := symIdx a with hv
  set D : List Sym6 := (padU w e.dst).tail.map phi with hD
  set S₁ : List Sym6 := (padU w e.sym).tail.map phi with hS
  set Pd : List Sym6 := (padU w e.dir).tail.map phi with hPd
  set Z : List Sym6 := enc6 (padU w 0) ++ enc6 (padU w 0) with hZ
  set K1 : List Sym6 := D ++ (phi true :: S₁) ++ (phi true :: Pd) ++ Z with hK1
  have hDlen : D.length = w - 1 := by
    rw [hD, List.length_map, List.length_tail, padU_length w e.dst (by omega)]
  have hSlen : S₁.length = w - 1 := by
    rw [hS, List.length_map, List.length_tail, padU_length w e.sym (by omega)]
  have hPdlen : Pd.length = w - 1 := by
    rw [hPd, List.length_map, List.length_tail, padU_length w e.dir (by omega)]
  have hp0 : (padU w 0).length = w := padU_length w 0 (by omega)
  have hZlen : Z.length = 2 * w := by
    rw [hZ]
    simp only [enc6, List.length_map, List.length_append, hp0]
    omega
  have hK1len : K1.length + 1 = 5 * w := by
    rw [hK1]
    simp only [List.length_append, List.length_cons, hDlen, hSlen, hPdlen, hZlen]
    omega
  have hv2 : v ≤ 2 := by rw [hv]; exact symIdx_le a
  have htakeLen : (S₁.take v).length = v := by rw [List.length_take, hSlen]; omega
  set C0 : Cfg (ℕ × ℕ) Sym6 := ⟨(5 * w, 0), l, phi true, K1 ++ a :: rest⟩ with hC0
  -- 左走的段首洗法（照抄 `symRecode_run` 的 `hleft3`）
  have hleft3 : (K1.reverse ++ phi true :: l)
      = (Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse)
        ++ (phi true :: (D.reverse ++ phi true :: l)) := by
    rw [hK1]
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.singleton_append, List.nil_append, List.reverse_reverse]
  -- 写相的右带洗法（照抄 `symRecode_run` 的 `hright5`）
  have hright5 : ((Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse).reverse ++ a :: rest)
      = S₁ ++ (phi true :: (Pd ++ Z ++ a :: rest)) := by
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.singleton_append, List.nil_append, List.reverse_reverse]
  -- ===== 边界配置链 =====
  -- 段1 末：`5w` 步后
  have hC1 : (symRecode w).run (5 * w) C0
      = ⟨(0, 0), K1.reverse ++ phi true :: l, a, rest⟩ := by
    rw [hC0, show 5 * w = K1.length + 1 from by omega]
    exact walkR_run (k := K1) (x := a) (h := phi true) (l := l) (rest := rest)
  -- 段2 末：`5w+1` 步后（读邻格）
  have hC2 : (symRecode w).run (5 * w + 1) C0
      = ⟨(4 * w, 2 + v), K1.reverse ++ phi true :: l, a, rest⟩ := by
    rw [TM.run_add, hC1, run_one]
    rw [stepRead]
  have hK3len : (Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse).length + 1 = 4 * w := by
    simp only [List.length_append, List.length_reverse, List.length_cons, hZlen, hSlen, hPdlen,
      List.length_nil]
    omega
  -- 段3 末：`9w+1` 步后（左走 `4w`）
  have hC3 : (symRecode w).run (9 * w + 1) C0
      = ⟨(0, 2 + v), D.reverse ++ phi true :: l, phi true,
          (Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse).reverse ++ a :: rest⟩ := by
    rw [show 9 * w + 1 = 5 * w + 1 + 4 * w from by omega, TM.run_add, hC2]
    rw [show 4 * w = (Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse).length + 1
      from hK3len.symm]
    rw [hleft3]
    exact walkL_run (k := Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse)
      (x := phi true) (h := a) (pre' := D.reverse ++ phi true :: l) (r := rest) (t := 2 + v)
      (by omega) (by omega)
  have hC3' := hC3
  rw [hright5] at hC3'
  -- 段4 末：`9w+2` 步后（切写相）
  have hC4 : (symRecode w).run (9 * w + 2) C0
      = ⟨(w, 21 + v), D.reverse ++ phi true :: l, phi true,
          S₁ ++ (phi true :: (Pd ++ Z ++ a :: rest))⟩ := by
    rw [show 9 * w + 2 = 9 * w + 1 + 1 from by omega, TM.run_add, hC3', run_one]
    rw [stepFieldStart (2 + v) (by omega) (by omega)]
    rw [show 20 + (2 + v - 1) = 21 + v from by omega]
  -- 把 `S₁` 在第 `v` 位切开（写相两段的接缝）
  obtain ⟨y, F2, hF2⟩ : ∃ y F2, S₁.drop v = y :: F2 := by
    cases hdr : S₁.drop v with
    | nil =>
      exfalso
      have hh : (S₁.drop v).length = 0 := by rw [hdr]; rfl
      rw [List.length_drop, hSlen] at hh
      omega
    | cons y F2 => exact ⟨y, F2, rfl⟩
  have hF2len : F2.length = w - v - 2 := by
    have hh : (S₁.drop v).length = F2.length + 1 := by rw [hF2]; rfl
    rw [List.length_drop, hSlen] at hh
    omega
  have hsplit : S₁ ++ (phi true :: (Pd ++ Z ++ a :: rest))
      = (S₁.take v) ++ y :: (F2 ++ (phi true :: (Pd ++ Z ++ a :: rest))) := by
    conv_lhs => rw [← List.take_append_drop (i := v) (l := S₁)]
    simp only [hF2, List.append_assoc, List.cons_append]
  -- 段5a 末：写 `v+1` 个 `1`
  have hC5 : (symRecode w).run (9 * w + 2 + (v + 1)) C0
      = ⟨(w - (v + 1), 20),
          (List.replicate (v + 1) (phi true)).reverse ++ (D.reverse ++ phi true :: l),
          y, F2 ++ (phi true :: (Pd ++ Z ++ a :: rest))⟩ := by
    rw [show 9 * w + 2 + (v + 1) = 9 * w + 2 + ((S₁.take v).length + 1) from by
      rw [htakeLen]]
    rw [TM.run_add, hC4]
    rw [show 21 + v = 20 + ((S₁.take v).length + 1) from by rw [htakeLen]; omega]
    rw [hsplit]
    rw [writeOnes_run (k := S₁.take v) (x := y) (C := w) (hC := by rw [htakeLen]; omega)
      (l := D.reverse ++ phi true :: l) (h := phi true)
      (rest := F2 ++ (phi true :: (Pd ++ Z ++ a :: rest)))]
    rw [show w - ((S₁.take v).length + 1) = w - (v + 1) from by rw [htakeLen]]
    rw [show (S₁.take v).length + 1 = v + 1 from by rw [htakeLen]]
  -- 段5b 末：再写 `w-v-1` 个 `0`（`10w+2`）
  have hC6 : (symRecode w).run (10 * w + 2) C0
      = ⟨(0, 20),
          (List.replicate (F2.length + 1) (phi false)).reverse
            ++ ((List.replicate (v + 1) (phi true)).reverse ++ (D.reverse ++ phi true :: l)),
          phi true, Pd ++ Z ++ a :: rest⟩ := by
    rw [show 10 * w + 2 = 9 * w + 2 + (v + 1) + (F2.length + 1) from by omega]
    rw [TM.run_add, hC5]
    rw [show w - (v + 1) = F2.length + 1 from by omega]
    rw [writeZeros_run (k := F2) (x := phi true) (C := F2.length + 1) (hC := by omega)
      (l := (List.replicate (v + 1) (phi true)).reverse ++ (D.reverse ++ phi true :: l))
      (h := y) (rest := Pd ++ Z ++ a :: rest)]
    rw [show F2.length + 1 - (F2.length + 1) = 0 from by omega]
  -- 左/右带都聚成 `enc6 (padU w v)` 的形态（照抄 `writeField_run` 的收尾）
  have hW2 : ((List.replicate (F2.length + 1) (phi false)).reverse
        ++ ((List.replicate (v + 1) (phi true)).reverse ++ (D.reverse ++ phi true :: l)))
      = ((enc6 (padU w v)).reverse ++ D.reverse) ++ (phi true :: l) := by
    rw [List.append_assoc]
    rw [← List.append_assoc]
    congr 1
    rw [show padU w v
        = List.replicate (v + 1) true ++ List.replicate (w - (v + 1)) false from rfl]
    rw [show w - (v + 1) = w - v - 1 from by omega]
    simp only [enc6, List.map_append, List.map_replicate, List.reverse_append]
    rw [show F2.length + 1 = w - v - 1 from by omega]
  have hK7len : ((enc6 (padU w v)).reverse ++ D.reverse).length + 1 = 2 * w := by
    simp only [List.length_append, List.length_reverse, List.length_map, enc6]
    rw [padU_length w v (by omega), hDlen]
    omega
  -- 段6 末：`10w+3` 步后（切回走相）
  have hC7 : (symRecode w).run (10 * w + 3) C0
      = ⟨(2 * w, 11),
          (List.replicate (F2.length + 1) (phi false)).reverse
            ++ ((List.replicate (v + 1) (phi true)).reverse ++ (D.reverse ++ phi true :: l)),
          phi true, Pd ++ Z ++ a :: rest⟩ := by
    rw [show 10 * w + 3 = 10 * w + 2 + 1 from by omega, TM.run_add, hC6, run_one]
    rw [stepWriteDone]
  -- ===== 逐段 =====
  intro i hi
  by_cases h1 : i ≤ 5 * w
  · -- 段1：右走相
    rw [hC0, show 5 * w = K1.length + 1 from by omega]
    rw [walkR_state (k := K1) (x := a) (h := phi true) (l := l) (rest := rest) i (by omega)]
    exact pair_ne_nine _ 0 (by omega)
  · by_cases h2 : i = 5 * w + 1
    · -- 段2：读邻格
      rw [h2, hC2]
      exact pair_ne_nine _ (2 + v) (by omega)
    · by_cases h3 : i ≤ 9 * w + 1
      · -- 段3：左走相
        rw [show i = 5 * w + 1 + (i - (5 * w + 1)) from by omega, TM.run_add, hC2]
        rw [show 4 * w = (Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse).length + 1 from by
          simp only [List.length_append, List.length_reverse, List.length_cons, hZlen, hSlen, hPdlen,
            List.length_nil]
          omega]
        rw [hleft3]
        rw [walkL_state (k := Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse)
          (x := phi true) (h := a) (pre' := D.reverse ++ phi true :: l) (r := rest) (t := 2 + v)
          (by omega) (by omega) (i - (5 * w + 1)) (by omega)]
        exact pair_ne_nine _ (2 + v) (by omega)
      · by_cases h4 : i = 9 * w + 2
        · -- 段4：切写相
          rw [h4, hC4]
          exact pair_ne_nine _ (21 + v) (by omega)
        · by_cases h5 : i ≤ 10 * w + 2
          · -- 段5：写相
            by_cases hjA : i - (9 * w + 2) ≤ v + 1
            · -- 段5a：写 `1` 相（`tag ≥ 20`）
              rw [show i = 9 * w + 2 + (i - (9 * w + 2)) from by omega, TM.run_add, hC4]
              rw [hsplit]
              rw [show 21 + v = 20 + ((S₁.take v).length + 1) from by rw [htakeLen]; omega]
              rw [writeOnes_state (k := S₁.take v) (x := y) (C := w)
                (hC := by rw [htakeLen]; omega) (l := D.reverse ++ phi true :: l) (h := phi true)
                (rest := F2 ++ (phi true :: (Pd ++ Z ++ a :: rest)))
                (i - (9 * w + 2)) (by rw [htakeLen]; omega)]
              exact pair_ne_nine _ _ (by omega)
            · -- 段5b：写 `0` 相（`tag = 20`）
              rw [show i = 9 * w + 2 + (v + 1) + (i - (9 * w + 2 + (v + 1))) from by omega,
                TM.run_add, hC5]
              rw [show w - (v + 1) = F2.length + 1 from by omega]
              rw [writeZeros_state (k := F2) (x := phi true) (C := F2.length + 1) (hC := by omega)
                (l := (List.replicate (v + 1) (phi true)).reverse ++ (D.reverse ++ phi true :: l))
                (h := y) (rest := Pd ++ Z ++ a :: rest)
                (i - (9 * w + 2 + (v + 1))) (by omega)]
              exact pair_ne_nine _ 20 (by omega)
          · by_cases h6 : i = 10 * w + 3
            · -- 段6：切回走相
              rw [h6, hC7]
              exact pair_ne_nine _ 11 (by omega)
            · -- 段7：回走相（`tag = 11`）
              rw [show i = 10 * w + 3 + (i - (10 * w + 3)) from by omega, TM.run_add, hC7]
              rw [hW2]
              rw [show 2 * w = ((enc6 (padU w v)).reverse ++ D.reverse).length + 1
                from hK7len.symm]
              rw [walkL11_state (k := (enc6 (padU w v)).reverse ++ D.reverse) (x := phi true)
                (h := phi true) (pre' := l) (r := Pd ++ Z ++ a :: rest)
                (i - (10 * w + 3)) (by omega)]
              exact pair_ne_nine _ 11 (by omega)

end MulVarTapeAlign
end PvsNP
