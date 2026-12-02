import PvsNP.MatchKeyTM

/-!
# L6q · `matchKeyTM` 续证（`get?` 路线）

交接卡：`CARD_L6q_键匹配续.md`。复用 `PvsNP.MatchKeyTM` 的机器定义（只读不改），
在新文件里用 `List.get?` 路线重证：

* 位表读取用 `get?`，绕开 `Fin` 证明项对齐；
* 步数/读头/带面一律用「好前缀 + 坏位 + 剩余」的形状陈述；
* 结论：`matchKey_accept`、`matchKey_tape_eq`、`matchKey_reject_q` / `matchKey_reject_a`。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace MatchKeyTM

open PvsNP.TapeL5g PvsNP.StateBlock PvsNP.ReadBlockTM PvsNP.TableV3

/-! ## 1. 位块：`get` / `get?` -/

/-- 块第 `i` 位（低位在前）。 -/
theorem digits_get (k v i : ℕ) (hi : i < k) :
    ((stateBlock k v).map symBit)[i]'(by rw [List.length_map, stateBlock_length]; exact hi)
      = v / 2 ^ i % 2 := by
  rw [List.getElem_map]
  simp only [stateBlock, List.getElem_map, List.getElem_range]
  exact symBit_st _ (Nat.mod_lt _ (by decide))

/-- 反序块第 `i` 位（读序第 `i` 位）。 -/
theorem digits_rev_get (k v i : ℕ) (hi : i < k) :
    (((stateBlock k v).map symBit).reverse)[i]'
        (by rw [List.length_reverse, List.length_map, stateBlock_length]; exact hi)
      = v / 2 ^ (k - 1 - i) % 2 :=
  blk_rev_get k v i hi

/-- 反序块取位的 `get?` 版本：域外是 `none`。 -/
theorem digits_rev_get? (k v i : ℕ) :
    (((stateBlock k v).map symBit).reverse)[i]?
      = if i < k then some (v / 2 ^ (k - 1 - i) % 2) else none := by
  have hlen : ((stateBlock k v).map symBit).length = k := by
    rw [List.length_map, stateBlock_length]
  by_cases hi : i < k
  · rw [ite_eq_left hi]
    rw [List.getElem?_reverse (by rw [hlen]; exact hi)]
    rw [hlen]
    rw [List.getElem?_eq_getElem (by omega)]
    exact congrArg some (digits_get k v (k - 1 - i) (by omega))
  · rw [ite_eq_right hi]
    apply List.getElem?_eq_none
    rw [List.length_reverse, List.length_map, stateBlock_length]
    omega

/-- `bitSym ∘ symBit` 把 `stateBlock` 的位格还原成原符号格。 -/
theorem block_bitSym_comp (k v : ℕ) :
    (stateBlock k v).map (bitSym ∘ symBit) = (stateBlock k v).map some := by
  simp only [stateBlock, List.map_map]
  apply List.map_congr_left
  intro i _
  show bitSym (symBit (LSym.st (v / 2 ^ i % 2))) = some (LSym.st (v / 2 ^ i % 2))
  rw [symBit_st _ (Nat.mod_lt _ (by decide))]
  rfl

/-! ## 2. 读序位表与 `get?` 命中 -/

/-- 读序位表：先 a 块（从高位到低位），再 q 块。 -/
def scanBits (k q a : ℕ) : List ℕ :=
  ((stateBlock k a).map symBit).reverse ++ ((stateBlock k q).map symBit).reverse

theorem scanBits_length (k q a : ℕ) : (scanBits k q a).length = k + k := by
  simp only [scanBits, List.length_append, List.length_reverse, List.length_map,
    stateBlock_length]

/-- 读序位表的符号像（反序拼接，正好是把带面反着摊回来）。 -/
theorem scanBits_map_bitSym (k q a : ℕ) :
    (scanBits k q a).map bitSym
      = ((stateBlock k a).map some).reverse ++ ((stateBlock k q).map some).reverse := by
  unfold scanBits
  rw [List.map_append, List.map_reverse, List.map_reverse, List.map_map, List.map_map,
    block_bitSym_comp, block_bitSym_comp]

/-- 第 `i` 位恰好是 `expBit`。 -/
theorem scanBits_get? (k q a i : ℕ) (hi : i < k + k) :
    (scanBits k q a)[i]? = some (expBit k q a i) := by
  unfold scanBits expBit
  have hlenA : (((stateBlock k a).map symBit).reverse).length = k := by
    rw [List.length_reverse, List.length_map, stateBlock_length]
  by_cases hk : i < k
  · rw [List.getElem?_append_left (by rw [hlenA]; exact hk)]
    rw [digits_rev_get?, ite_eq_left hk, ite_eq_left hk]
  · rw [ite_eq_right hk]
    rw [List.getElem?_append_right (by rw [hlenA]; omega)]
    rw [hlenA]
    rw [digits_rev_get?]
    have hik : i - k < k := by omega
    have hexp : k - 1 - (i - k) = k + k - 1 - i := by omega
    rw [ite_eq_left hik, hexp]

/-! ## 3. 好前缀扫描（`get?` 版 `run_scan`） -/

/-- 读 `P`（好前缀）后，读头前进 `|P|`、`P` 的位反序压进 `acc`，其余不动。 -/
theorem run_scan_prefix (k q a : ℕ) :
    ∀ (P rest : List ℕ) (s : ℕ) (pre acc : List (Option LSym))
      (hbound : s + (P.length + rest.length) ≤ k + k)
      (_hgood : ∀ i, i < P.length → P[i]? = some (expBit k q a (s + i))),
      (matchKeyTM k q a).run (P.length) (cfgScan k (P ++ rest) s (by omega) pre acc)
        = cfgScan k rest (s + P.length) (by omega) pre ((P.map bitSym).reverse ++ acc)
  | [], rest, s, pre, acc, _, _ => rfl
  | b :: P', rest, s, pre, acc, hbound, hgood => by
      have hb : b = expBit k q a s := by
        have h := hgood 0 (by simp)
        rwa [List.getElem?_cons_zero, Option.some.injEq] at h
      have hb2 : b < 2 := by rw [hb]; exact expBit_lt_two k q a s
      have hlen_cons : (b :: P').length = P'.length + 1 := List.length_cons
      have hs : s < k + k := by omega
      have hgood' : ∀ i, i < P'.length → P'[i]? = some (expBit k q a (s + 1 + i)) := by
        intro i hi
        have h := hgood (i + 1) (by simpa using hi)
        rw [List.getElem?_cons_succ] at h
        have hs1 : s + (i + 1) = s + 1 + i := by omega
        simpa [hs1] using h
      have hbound' : s + 1 + (P'.length + rest.length) ≤ k + k := by omega
      rw [show ((b :: P') ++ rest) = b :: (P' ++ rest) from rfl]
      rw [show (matchKeyTM k q a).run ((b :: P').length)
              (cfgScan k (b :: (P' ++ rest)) s (by omega) pre acc)
            = (matchKeyTM k q a).run P'.length
              ((matchKeyTM k q a).step (cfgScan k (b :: (P' ++ rest)) s (by omega) pre acc))
            from rfl]
      rw [step_match k q a hb2 hs hb pre acc (by omega)]
      rw [run_scan_prefix k q a P' rest (s + 1) pre (bitSym b :: acc) hbound' hgood']
      simp only [cfgScan, List.map_cons, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append, List.length_cons]
      simp only [Nat.add_comm, Nat.add_left_comm]

/-! ## 4. 停机配置与 accept -/

/-- 手搭初始配置恰好是 `cfgScan` 的读序位表形式。 -/
theorem mkCfg_eq_cfgScan (k q a : ℕ) (rest : List (Option LSym)) :
    mkCfg k (stateBlock k q) (stateBlock k a) rest
      = cfgScan k (scanBits k q a) 0 (by omega) [sepSym] rest := by
  unfold mkCfg cfgScan
  rw [scanBits_map_bitSym, List.reverse_append]
  rfl

/-- **正常接受**：`2k` 步后正好是 `⟨accept, [], sep, Q ++ A ++ rest⟩`（带子原样）。 -/
theorem matchKey_accept_run (k q a : ℕ) (rest : List (Option LSym)) :
    (matchKeyTM k q a).run (k + k) (mkCfg k (stateBlock k q) (stateBlock k a) rest)
      = ⟨acceptMK k, [], sepSym,
          ((stateBlock k q).map some ++ (stateBlock k a).map some) ++ rest⟩ := by
  rw [mkCfg_eq_cfgScan]
  have hlen : (scanBits k q a).length = k + k := scanBits_length k q a
  have hrun : (matchKeyTM k q a).run ((scanBits k q a).length)
      (cfgScan k (scanBits k q a) 0 (by omega) [sepSym] rest)
      = cfgScan k [] (0 + (scanBits k q a).length) (by omega) [sepSym]
        (((scanBits k q a).map bitSym).reverse ++ rest) := by
    simpa using run_scan_prefix k q a (scanBits k q a) [] 0 [sepSym] rest
      (by rw [hlen]; simp)
      (by
        intro i hi
        rw [hlen] at hi
        simpa using scanBits_get? k q a i hi)
  have hcongr : (matchKeyTM k q a).run (k + k)
        (cfgScan k (scanBits k q a) 0 (by omega) [sepSym] rest)
      = (matchKeyTM k q a).run ((scanBits k q a).length)
        (cfgScan k (scanBits k q a) 0 (by omega) [sepSym] rest) := by
    rw [hlen]
  rw [hcongr, hrun]
  rw [scanBits_map_bitSym, List.reverse_append, List.reverse_reverse, List.reverse_reverse]
  rw [Cfg.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    simp [cfgScan, acceptMK, hlen]
  · simp [cfgScan]
  · simp [cfgScan, headOpt]
  · simp [cfgScan]

/-- **`matchKey_accept`**：`2k` 步后状态是 `accept`。 -/
theorem matchKey_accept (k q a : ℕ) (rest : List (Option LSym)) :
    ((matchKeyTM k q a).run (k + k) (mkCfg k (stateBlock k q) (stateBlock k a) rest)).state
      = acceptMK k := by
  rw [matchKey_accept_run]

/-- **`matchKey_tape_eq`**：读头落回 `sep`、左侧清空、右侧逐字恢复原带面。 -/
theorem matchKey_tape_eq (k q a : ℕ) (rest : List (Option LSym)) :
    ((matchKeyTM k q a).run (k + k) (mkCfg k (stateBlock k q) (stateBlock k a) rest)).left = []
      ∧ ((matchKeyTM k q a).run (k + k)
          (mkCfg k (stateBlock k q) (stateBlock k a) rest)).head = sepSym
      ∧ ((matchKeyTM k q a).run (k + k)
          (mkCfg k (stateBlock k q) (stateBlock k a) rest)).right
        = ((stateBlock k q).map some ++ (stateBlock k a).map some) ++ rest := by
  rw [matchKey_accept_run]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 5. reject：精确步数与读头位置 -/

/-- 通用拒绝：好前缀 `P` 之后第 `|P|` 位读 `b` 不等期望 ⇒ 恰 `|P|+1` 步 reject，
读头停在该坏位上，右侧已读位按带序压回。 -/
theorem matchKey_reject_at (k q a : ℕ) (P R : List ℕ) (b s : ℕ)
    (hb : b < 2)
    (hbound : s + (P.length + (b :: R).length) ≤ k + k)
    (hgood : ∀ i, i < P.length → P[i]? = some (expBit k q a (s + i)))
    (hne : b ≠ expBit k q a (s + P.length)) (pre acc : List (Option LSym)) :
    (matchKeyTM k q a).run (P.length + 1)
        (cfgScan k (P ++ b :: R) s (by omega) pre acc)
      = ⟨rejectMK k, R.map bitSym ++ pre, bitSym b, (P.map bitSym).reverse ++ acc⟩ := by
  have hboundP : s + (P.length + (b :: R).length) ≤ k + k := hbound
  have hpos : 1 ≤ (b :: R).length := by simp
  rw [TM.run_add]
  rw [run_scan_prefix k q a P (b :: R) s pre acc hboundP hgood]
  show (matchKeyTM k q a).step
      (cfgScan k (b :: R) (s + P.length) (by omega) pre ((P.map bitSym).reverse ++ acc))
    = ⟨rejectMK k, R.map bitSym ++ pre, bitSym b, (P.map bitSym).reverse ++ acc⟩
  rw [step_bad k q a hb (by omega) hne pre ((P.map bitSym).reverse ++ acc) (by omega)]

/-- **`matchKey_reject_a`**：a 块读序第 `|P|` 位（< `k`）读成 `b` ≠ 期望 ⇒
恰 `|P|+1` 步 reject（`|P| < k`），读头停在该坏位。 -/
theorem matchKey_reject_a (k q a : ℕ) (P R : List ℕ) (b : ℕ) (hb : b < 2)
    (hlen : P.length + 1 + R.length = k)
    (hgood : ∀ i, i < P.length → P[i]? = some (a / 2 ^ (k - 1 - i) % 2))
    (hne : b ≠ a / 2 ^ (k - 1 - P.length) % 2) (rest : List (Option LSym)) :
    (matchKeyTM k q a).run (P.length + 1)
        (cfgScan k (P ++ (b :: (R ++ ((stateBlock k q).map symBit).reverse))) 0 (by omega)
          [sepSym] rest)
      = ⟨rejectMK k, (R ++ ((stateBlock k q).map symBit).reverse).map bitSym ++ [sepSym],
          bitSym b, (P.map bitSym).reverse ++ rest⟩ := by
  have hPk : P.length < k := by omega
  have hlen' : (P ++ b :: R ++ ((stateBlock k q).map symBit).reverse).length = k + k := by
    simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map,
      stateBlock_length]
    omega
  have hbound : 0 + (P.length + (b :: (R ++ ((stateBlock k q).map symBit).reverse)).length)
      ≤ k + k := by
    simp only [List.length_cons, List.length_append, List.length_reverse, List.length_map,
      stateBlock_length]
    omega
  have hgood' : ∀ i, i < P.length → P[i]? = some (expBit k q a (0 + i)) := by
    intro i hi
    rw [Nat.zero_add]
    rw [hgood i hi]
    rw [expBit, ite_eq_left (by omega : i < k)]
  have hne' : b ≠ expBit k q a (0 + P.length) := by
    intro h
    apply hne
    have h0 : 0 + P.length < k := by omega
    rw [expBit, ite_eq_left h0] at h
    rw [show k - 1 - (0 + P.length) = k - 1 - P.length from by omega] at h
    exact h
  exact matchKey_reject_at k q a P (R ++ ((stateBlock k q).map symBit).reverse) b 0 hb hbound
    hgood' hne' [sepSym] rest

/-- **`matchKey_reject_q`**：a 块全对、q 块读序第 `|P|` 位（< `k`）读成 `b` ≠ 期望 ⇒
恰 `k + |P| + 1` 步 reject，读头停在该坏位。 -/
theorem matchKey_reject_q (k q a : ℕ) (P R : List ℕ) (b : ℕ) (hb : b < 2)
    (hlen : P.length + 1 + R.length = k)
    (hgood : ∀ i, i < P.length → P[i]? = some (q / 2 ^ (k - 1 - i) % 2))
    (hne : b ≠ q / 2 ^ (k - 1 - P.length) % 2) (rest : List (Option LSym)) :
    (matchKeyTM k q a).run (k + P.length + 1)
        (cfgScan k (((stateBlock k a).map symBit).reverse ++ P ++ b :: R) 0 (by omega)
          [sepSym] rest)
      = ⟨rejectMK k, R.map bitSym ++ [sepSym], bitSym b,
          ((((stateBlock k a).map symBit).reverse ++ P).map bitSym).reverse ++ rest⟩ := by
  have hPk : P.length < k := by omega
  have hbound : 0 + ((((stateBlock k a).map symBit).reverse ++ P).length
      + (b :: R).length) ≤ k + k := by
    simp only [List.length_append, List.length_reverse, List.length_map, stateBlock_length,
      List.length_cons]
    omega
  have hlenA : (((stateBlock k a).map symBit).reverse).length = k := by
    rw [List.length_reverse, List.length_map, stateBlock_length]
  have hgood' : ∀ i, i < (((stateBlock k a).map symBit).reverse ++ P).length →
      (((stateBlock k a).map symBit).reverse ++ P)[i]? = some (expBit k q a (0 + i)) := by
    intro i hi
    by_cases hi1 : i < k
    · rw [List.getElem?_append_left (by rw [hlenA]; exact hi1)]
      rw [digits_rev_get?, ite_eq_left hi1]
      rw [Nat.zero_add, expBit, ite_eq_left hi1]
    · rw [List.getElem?_append_right (by rw [hlenA]; omega)]
      rw [hlenA]
      have hik : i - k < P.length := by
        have h2 : i < k + P.length := by
          simpa only [List.length_append, List.length_reverse, List.length_map,
            stateBlock_length] using hi
        omega
      rw [hgood (i - k) hik]
      simp only [Nat.zero_add]
      have hexp : k - 1 - (i - k) = k + k - 1 - i := by omega
      rw [expBit, ite_eq_right (by omega : ¬ i < k), hexp]
  have hne' : b ≠ expBit k q a (0 + (((stateBlock k a).map symBit).reverse ++ P).length) := by
    intro h
    apply hne
    rw [expBit, ite_eq_right (by
      rw [List.length_append, List.length_reverse, List.length_map, stateBlock_length]
      omega)] at h
    rw [List.length_append, List.length_reverse, List.length_map, stateBlock_length] at h
    have h' : k + k - 1 - (0 + (k + P.length)) = k - 1 - P.length := by
      rw [Nat.sub_sub, Nat.sub_sub]
      have h2 : 1 + (0 + (k + P.length)) = k + (1 + P.length) := by omega
      rw [h2, Nat.add_sub_add_left]
    rw [h'] at h
    exact h
  have hcnt : (((stateBlock k a).map symBit).reverse ++ P).length + 1 = k + P.length + 1 := by
    rw [List.length_append, List.length_reverse, List.length_map, stateBlock_length]
  simpa only [hcnt] using
    (matchKey_reject_at k q a (((stateBlock k a).map symBit).reverse ++ P) R b 0 hb hbound
      hgood' hne' [sepSym] rest)

/-! ## 6. 状态类型的有限性抽查 -/

#check fun (k q a : ℕ) => (matchKeyTM k q a : TM (Fin (k + k + 2)) (Option LSym))
#check @matchKey_accept
#check @matchKey_tape_eq
#check @matchKey_reject_q
#check @matchKey_reject_a
#print axioms matchKey_accept_run
#print axioms matchKey_reject_q

end MatchKeyTM
end PvsNP
