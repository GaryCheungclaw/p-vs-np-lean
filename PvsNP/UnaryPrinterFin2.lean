import PvsNP.UnaryPrinterFin

/-!
# L35 · 有限状态一元打印机：空间界 + 精确步数 + 接链

L33（`UnaryPrinterFin.lean`）把 `writeTM` 的擦除/回程相换成「哨兵扫」，状态数降到
`2|W| + 6`（纯码依赖），并给了出口带形 `mkTM_run`。它自己标了两件没做：

1. **空间界**没证（旧机 `writeTM_space : ≤ |W| + |x| + 2`，`OracleP` 成员要用）；
2. `encInputTM` 还没换成有限状态版 `encInputTMF`，接链（`ChainFront`）没落地。

本文件补齐这四件，且**不改任何已存在 `.lean`**。

## 交付清单

| 名字 | 内容 |
|---|---|
| `padQ` / `firstTime` | 出口空白格数 / 首次接受时刻（按 `x` 是否为空分支）|
| `mkTM_run_first_nil` / `mkTM_run_first_cons` | **精确**首次接受出口（`Q` 显式）|
| `mkTM_final_space` / `writeTMF_final_space` / `writeTMF_space` | **空间**：全程 `≤ |W| + |x| + 2`（与旧机同一条界）|
| `encInputTMF` | 目标字 `encWord m tab` 的 `Fin K` 打印机，`K = 2|encWord m tab| + 6` |
| `encWord_length` / `encInputTMF_card` | `K = 4m + 2|tab| + 8`（只依赖 `m`、`tab`）|
| `encInputTMF_run` / `_padded` / `_space` | 出口带形（与 `encInputTM_run` 同形）+ 空白化 + 空间 |
| `encInputTMF_noHalt` | 首次接受前不停机 |
| `encInputTMF_seq_run` | 与任意枚举机 `N` 的复合（步数相加）|
| `certChainTMF` | 复合机 `encInputTMF ▸ certEnumTM`（`= EnumLoop.loopTM`）|
| `unaryPrinterFin_ready` | `ChainFront` 实例（`Fin K` 有限状态）|
| `unaryPrinterFin_chain_accept_iff` | 出口接受条件**逐字**同 `unaryPrinter_chain_accept_iff` |

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace UnaryPrinterFin2

open PvsNP.UnaryPrinter (hdOf tlOf exitTape rep_cons replicate_tail replicate_headD
  tail_map_some tap_init_cons encWord encWord_ne_nil encWord_eq)
open PvsNP.UnaryPrinterFin
open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape ChainFront entryTape
  chainFront_accept_iff)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## 0. 精确时刻与出口空白 -/

/-- 出口右文铺的空白格数（精确值）：空输入时 `2 - |W|`，非空时 `|x| + 1 - |W|`。 -/
def padQ (W : List Bool) (x : List Bool) : ℕ :=
  match x with
  | [] => 2 - W.length
  | b :: bs => (b :: bs).length + 1 - W.length

/-- 首次接受时刻（精确值）：空输入 `2|W|+5`，非空 `2|W| + 2|x| + 3`。 -/
def firstTime (W : List Bool) (x : List Bool) : ℕ :=
  match x with
  | [] => 2 * W.length + 5
  | b :: bs => 2 * W.length + 2 * (b :: bs).length + 3

theorem padQ_le (W : List Bool) (x : List Bool) : padQ W x ≤ x.length + 2 := by
  cases x with
  | nil => simp only [padQ, List.length_nil]; omega
  | cons b bs => simp only [padQ]; omega

/-! ## 1. 精确首次接受出口（两条，按输入是否为空） -/

/-- **空输入**：`2|W| + 5` 步后到出口，`Q = 2 - |W|`。 -/
theorem mkTM_run_first_nil (W : List Bool) (hpos : 0 < W.length) :
    (mkTM W).run (2 * W.length + 5) ((mkTM W).init [])
      = ⟨StF.acc, [none], hdOf W, W.tail.map some ++ List.replicate (2 - W.length) none⟩ := by
  rw [show 2 * W.length + 5 = 4 + (2 * W.length + 1) by omega,
    TM.run_add (M := mkTM W) (m := 4) (n := 2 * W.length + 1),
    pre_run_nil W hpos, UnaryPrinterFin.tail_run W hpos 1]

/-- **非空输入**：`2|W| + 2|x| + 3` 步后到出口，`Q = |x| + 1 - |W|`。 -/
theorem mkTM_run_first_cons (W : List Bool) (hpos : 0 < W.length) (b : Bool) (bs : List Bool) :
    (mkTM W).run (2 * W.length + 2 * (b :: bs).length + 3) ((mkTM W).init (b :: bs))
      = ⟨StF.acc, [none], hdOf W,
          W.tail.map some ++ List.replicate ((b :: bs).length + 1 - W.length) none⟩ := by
  rw [show 2 * W.length + 2 * (b :: bs).length + 3
      = (2 * (b :: bs).length + 2) + (2 * W.length + 1) by omega,
    TM.run_add (M := mkTM W) (m := 2 * (b :: bs).length + 2) (n := 2 * W.length + 1),
    pre_run_cons W hpos b bs, UnaryPrinterFin.tail_run W hpos (b :: bs).length]

/-- 合并：`firstTime` 步后的精确出口（`Fin K` 版）。 -/
theorem writeTMF_run_first (W : List Bool) (hpos : 0 < W.length) (x : List Bool) :
    (writeTMF W).run (firstTime W x) ((writeTMF W).init x)
      = ⟨(writeTMF W).accept, [none], hdOf W,
          W.tail.map some ++ List.replicate (padQ W x) none⟩ := by
  cases x with
  | nil =>
    unfold writeTMF
    rw [TM.reindex_init, TM.reindex_run]
    show Cfg.reindex (stEquiv W) ((mkTM W).run (2 * W.length + 5) ((mkTM W).init [])) = _
    rw [mkTM_run_first_nil W hpos]
    rfl
  | cons b bs =>
    unfold writeTMF
    rw [TM.reindex_init, TM.reindex_run]
    show Cfg.reindex (stEquiv W)
        ((mkTM W).run (2 * W.length + 2 * (b :: bs).length + 3) ((mkTM W).init (b :: bs))) = _
    rw [mkTM_run_first_cons W hpos b bs]
    rfl

/-- **出口只差远端空白**（`Fin K` 版，对应旧机的 `writeTM_padded`）。 -/
theorem writeTMF_padded (W : List Bool) (hpos : 0 < W.length) (x : List Bool) :
    PaddedTape (exitTape W)
      (tap ((writeTMF W).run (2 * W.length + 2 * x.length + 5) ((writeTMF W).init x))) := by
  have hex := writeTMF_run_first W hpos x
  have hhalt : (writeTMF W).haltsWithin x (firstTime W x) := by
    show (writeTMF W).halted ((writeTMF W).run (firstTime W x) ((writeTMF W).init x))
    rw [hex]; exact Or.inl rfl
  have hle : firstTime W x ≤ 2 * W.length + 2 * x.length + 5 := by
    cases x with
    | nil => simp only [firstTime]; omega
    | cons b bs => simp only [firstTime]; omega
  rw [TM.run_stable (M := writeTMF W) hhalt hle, hex]
  exact ⟨rfl, 1, padQ W x, rfl, rfl⟩

/-! ## 2. 空间界 -/

/-- 出口格局的占格 `≤ |W| + |x| + 2`（用精确 `Q`）。 -/
theorem exit_space_le (W : List Bool) (hpos : 0 < W.length) (x : List Bool) :
    (⟨StF.acc, [none], hdOf W, W.tail.map some ++ List.replicate (padQ W x) none⟩ :
        Cfg (StF W.length) (Option Bool)).space ≤ W.length + x.length + 2 := by
  cases x with
  | nil =>
    show (1 + 1 + (W.tail.map some ++ List.replicate (2 - W.length) none).length)
      ≤ W.length + 0 + 2
    rw [List.length_append, List.length_map, List.length_replicate]
    simp only [List.length_tail]
    omega
  | cons b bs =>
    show (1 + 1 + (W.tail.map some
        ++ List.replicate ((b :: bs).length + 1 - W.length) none).length)
      ≤ W.length + (b :: bs).length + 2
    rw [List.length_append, List.length_map, List.length_replicate]
    simp only [List.length_tail]
    omega

/-- **终点空间**：`2|W| + 2|x| + 5` 步后占格 `≤ |W| + |x| + 2`。 -/
theorem mkTM_final_space (W : List Bool) (x : List Bool) :
    ((mkTM W).run (2 * W.length + 2 * x.length + 5) ((mkTM W).init x)).space
      ≤ W.length + x.length + 2 := by
  cases W with
  | nil =>
    obtain ⟨T, Q, hT, hQ, hrun⟩ := mkTM_run_nilW x
    have hh : (mkTM []).haltsWithin x T := by
      show (mkTM []).halted ((mkTM []).run T ((mkTM []).init x))
      rw [hrun]; exact Or.inl rfl
    have hle : T ≤ 2 * ([] : List Bool).length + 2 * x.length + 5 := by simpa using hT
    rw [TM.run_stable (M := mkTM []) hh hle, hrun]
    simp only [Cfg.space, List.length_nil, List.length_replicate]
    omega
  | cons w0 ws =>
    have hpos : 0 < (w0 :: ws).length := by simp
    cases x with
    | nil =>
      have hex := mkTM_run_first_nil (w0 :: ws) hpos
      show ((mkTM (w0 :: ws)).run (2 * (w0 :: ws).length + 5)
          ((mkTM (w0 :: ws)).init [])).space ≤ (w0 :: ws).length + 0 + 2
      rw [hex]
      exact exit_space_le (w0 :: ws) hpos []
    | cons b bs =>
      have hex := mkTM_run_first_cons (w0 :: ws) hpos b bs
      have hh : (mkTM (w0 :: ws)).haltsWithin (b :: bs)
          (2 * (w0 :: ws).length + 2 * (b :: bs).length + 3) := by
        show (mkTM (w0 :: ws)).halted
          ((mkTM (w0 :: ws)).run (2 * (w0 :: ws).length + 2 * (b :: bs).length + 3)
            ((mkTM (w0 :: ws)).init (b :: bs)))
        rw [hex]; exact Or.inl rfl
      have hle : 2 * (w0 :: ws).length + 2 * (b :: bs).length + 3
          ≤ 2 * (w0 :: ws).length + 2 * (b :: bs).length + 5 := by omega
      rw [TM.run_stable (M := mkTM (w0 :: ws)) hh hle, hex]
      exact exit_space_le (w0 :: ws) hpos (b :: bs)

/-- **终点空间（`Fin K` 版）**。 -/
theorem writeTMF_final_space (W : List Bool) (x : List Bool) :
    ((writeTMF W).run (2 * W.length + 2 * x.length + 5) ((writeTMF W).init x)).space
      ≤ W.length + x.length + 2 := by
  have := mkTM_final_space W x
  unfold writeTMF
  rw [TM.reindex_init, TM.reindex_run, Cfg.reindex_space]
  exact this

/-- **空间界**（第 1 条）：全程 `≤ |W| + |x| + 2`（`OracleP` 成员要用的那条）。 -/
theorem writeTMF_space (W : List Bool) (x : List Bool) :
    ∀ j ≤ 2 * W.length + 2 * x.length + 5,
      ((writeTMF W).run j ((writeTMF W).init x)).space ≤ W.length + x.length + 2 :=
  init_run_space_le_of_final (writeTMF W) x (writeTMF_final_space W x)

/-! ## 3. 中途状态（供「首次接受前不停机」用） -/

/-- 相 1′ 中段：`1 + j` 步（`j ≤ |bs|`）后仍是擦除相。 -/
theorem midF_erase (W : List Bool) (b : Bool) (bs : List Bool) :
    ∀ j ≤ bs.length,
      (mkTM W).run (1 + j) ((mkTM W).init (b :: bs))
        = ⟨StF.eraseR, List.replicate j none ++ [some true],
            hdOf (bs.drop j), tlOf (bs.drop j)⟩ := by
  intro j hj
  rw [TM.run_add (M := mkTM W) (m := 1) (n := j),
    show (mkTM W).run 1 ((mkTM W).init (b :: bs))
      = ⟨StF.eraseR, [some true], hdOf bs, tlOf bs⟩ from step_seed_init W b bs]
  have hlen : (bs.take j).length = j := by rw [List.length_take]; omega
  rw [show (⟨StF.eraseR, ([some true] : List (Option Bool)), hdOf bs, tlOf bs⟩ :
        Cfg (StF W.length) (Option Bool))
      = ⟨StF.eraseR, [some true], hdOf (bs.take j ++ bs.drop j),
          tlOf (bs.take j ++ bs.drop j)⟩ from by rw [List.take_append_drop]]
  have htr := eraseF_trace W [some true] (bs.take j) (bs.drop j)
  rw [hlen] at htr
  exact htr

/-- 相 2′ 起点：`|bs| + 2` 步后进回程相。 -/
theorem midF_back_base (W : List Bool) (b : Bool) (bs : List Bool) :
    (mkTM W).run (bs.length + 2) ((mkTM W).init (b :: bs))
      = ⟨StF.backR, List.replicate bs.length none ++ [some true], none, []⟩ := by
  rw [show bs.length + 2 = 1 + (bs.length + 1) by omega,
    TM.run_add (M := mkTM W) (m := 1) (n := bs.length + 1),
    show (mkTM W).run 1 ((mkTM W).init (b :: bs))
      = ⟨StF.eraseR, [some true], hdOf bs, tlOf bs⟩ from step_seed_init W b bs,
    erase_phase W (some true) bs]

/-- 相 2′ 中段：`i ≤ |bs|` 步左行，仍回程相。 -/
theorem midF_back (W : List Bool) (b : Bool) (bs : List Bool) :
    ∀ i ≤ bs.length,
      (mkTM W).run (bs.length + 2 + i) ((mkTM W).init (b :: bs))
        = ⟨StF.backR, List.replicate (bs.length - i) none ++ [some true], none,
            List.replicate i none⟩ := by
  intro i hi
  rw [show bs.length + 2 + i = (bs.length + 2) + i by omega,
    TM.run_add (M := mkTM W) (m := bs.length + 2) (n := i), midF_back_base W b bs]
  have hrep : (List.replicate bs.length none : List (Option Bool))
      = List.replicate i none ++ List.replicate (bs.length - i) none := by
    rw [← List.replicate_add, show i + (bs.length - i) = bs.length by omega]
  rw [show (List.replicate bs.length none ++ [some true] : List (Option Bool))
      = List.replicate i none ++ (List.replicate (bs.length - i) none ++ [some true]) by
    rw [hrep, List.append_assoc]]
  rw [backF_trace W i (List.replicate (bs.length - i) none ++ [some true]) []]
  simp

/-- 相 2′ 最后一格（`j = 2|bs|+3`）：仍回程相。 -/
theorem midF_back_last (W : List Bool) (b : Bool) (bs : List Bool) :
    (mkTM W).run (2 * bs.length + 3) ((mkTM W).init (b :: bs))
      = ⟨StF.backR, [], some true, none :: List.replicate bs.length none⟩ := by
  rw [show 2 * bs.length + 3 = (bs.length + 2 + bs.length) + 1 by omega,
    TM.run_add (M := mkTM W) (m := bs.length + 2 + bs.length) (n := 1),
    show bs.length + 2 + bs.length = bs.length + 2 + bs.length from rfl,
    midF_back W b bs bs.length le_rfl,
    show bs.length - bs.length = 0 from Nat.sub_self _]
  show (mkTM W).run 1 ⟨StF.backR, List.replicate 0 none ++ [some true], none,
      List.replicate bs.length none⟩ = _
  exact step_backF_none W [] (some true) (List.replicate bs.length none)

/-- 相 3′ 中段：`i < |W|` 步右行。 -/
theorem midF_fwd (W : List Bool) (b : Bool) (bs : List Bool) (hpos : 0 < W.length)
    (i : ℕ) (hi : i < W.length) :
    (mkTM W).run (2 * (b :: bs).length + 2 + i) ((mkTM W).init (b :: bs))
      = ⟨StF.fwd ⟨i, hi⟩, List.replicate i none, none,
          List.replicate ((b :: bs).length - i) none⟩ := by
  rw [show 2 * (b :: bs).length + 2 + i = (2 * (b :: bs).length + 2) + i by omega,
    TM.run_add (M := mkTM W) (m := 2 * (b :: bs).length + 2) (n := i),
    pre_run_cons W hpos b bs]
  rw [fwdF_trace W hpos [] (b :: bs).length i hi]
  simp

/-- 相 4′ 起点：进倒写相。 -/
theorem midF_wR_base (W : List Bool) (b : Bool) (bs : List Bool) (hpos : 0 < W.length) :
    (mkTM W).run (2 * (b :: bs).length + 2 + (W.length - 1) + 1) ((mkTM W).init (b :: bs))
      = ⟨StF.wR ⟨0, by omega⟩, List.replicate (W.length - 1) none, none,
          List.replicate ((b :: bs).length - (W.length - 1)) none⟩ := by
  rw [show 2 * (b :: bs).length + 2 + (W.length - 1) + 1
      = (2 * (b :: bs).length + 2 + (W.length - 1)) + 1 by omega,
    TM.run_add (M := mkTM W) (m := 2 * (b :: bs).length + 2 + (W.length - 1)) (n := 1),
    midF_fwd W b bs hpos (W.length - 1) (by omega)]
  show (mkTM W).step ⟨StF.fwd ⟨W.length - 1, by omega⟩, List.replicate (W.length - 1) none,
      none, List.replicate ((b :: bs).length - (W.length - 1)) none⟩ = _
  rw [step_fwd_stop W (W.length - 1) (by omega) (by omega)]

/-- 相 4′ 中段：`k ≤ |W|` 步倒写。 -/
theorem midF_wR (W : List Bool) (b : Bool) (bs : List Bool) (hpos : 0 < W.length)
    (k : ℕ) (hk : k < W.length + 1) :
    (mkTM W).run (2 * (b :: bs).length + 2 + (W.length - 1) + 1 + k)
        ((mkTM W).init (b :: bs))
      = ⟨StF.wR ⟨k, hk⟩,
          List.replicate ((W.length - 1) - k) none, none,
          ((W.reverse.drop 0).take k).reverse.map some
            ++ List.replicate ((b :: bs).length - (W.length - 1)) none⟩ := by
  rw [show 2 * (b :: bs).length + 2 + (W.length - 1) + 1 + k
      = (2 * (b :: bs).length + 2 + (W.length - 1) + 1) + k by omega,
    TM.run_add (M := mkTM W) (m := 2 * (b :: bs).length + 2 + (W.length - 1) + 1) (n := k),
    midF_wR_base W b bs hpos,
    wR_trace W k 0 (by omega) (W.length - 1)
      (List.replicate ((b :: bs).length - (W.length - 1)) none)]
  simp

/-! ## 4. 首次接受前不停机 -/

/-- **非空输入**：`2|W| + 2|x| + 3` 步前不停机。 -/
theorem mkTM_noHalt_cons (W : List Bool) (hpos : 0 < W.length) (b : Bool) (bs : List Bool) :
    ∀ j < 2 * W.length + 2 * (b :: bs).length + 3,
      ((mkTM W).run j ((mkTM W).init (b :: bs))).state ≠ StF.acc ∧
      ((mkTM W).run j ((mkTM W).init (b :: bs))).state ≠ StF.rej := by
  intro j hj
  have hn : (b :: bs).length = bs.length + 1 := rfl
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    rw [show (mkTM W).run 0 ((mkTM W).init (b :: bs))
        = ⟨StF.seed, [], hdOf (b :: bs), tlOf (b :: bs)⟩ from initF W (b :: bs)]
    simp
  · by_cases h1 : j ≤ bs.length + 1
    · have hi : j - 1 ≤ bs.length := by omega
      rw [show j = 1 + (j - 1) by omega, midF_erase W b bs (j - 1) hi]
      simp
    · by_cases h2 : j ≤ 2 * bs.length + 3
      · by_cases h3 : j ≤ 2 * bs.length + 2
        · have hi : j - (bs.length + 2) ≤ bs.length := by omega
          rw [show j = bs.length + 2 + (j - (bs.length + 2)) by omega,
            midF_back W b bs (j - (bs.length + 2)) hi]
          simp
        · have hj' : j = 2 * bs.length + 3 := by omega
          rw [hj', midF_back_last W b bs]
          simp
      · by_cases h4 : j ≤ 2 * bs.length + W.length + 3
        · have hi : j - (2 * (b :: bs).length + 2) < W.length := by omega
          rw [show j = 2 * (b :: bs).length + 2 + (j - (2 * (b :: bs).length + 2)) by omega,
            midF_fwd W b bs hpos (j - (2 * (b :: bs).length + 2)) hi]
          simp
        · have hk : j - (2 * (b :: bs).length + 2 + (W.length - 1) + 1) < W.length + 1 := by omega
          rw [show j = 2 * (b :: bs).length + 2 + (W.length - 1) + 1
                + (j - (2 * (b :: bs).length + 2 + (W.length - 1) + 1)) by omega,
            midF_wR W b bs hpos
              (j - (2 * (b :: bs).length + 2 + (W.length - 1) + 1)) hk]
          simp

/-- **空输入**：`2|W| + 5` 步前不停机。 -/
theorem mkTM_noHalt_nil (W : List Bool) (hpos : 0 < W.length) :
    ∀ j < 2 * W.length + 5,
      ((mkTM W).run j ((mkTM W).init [])).state ≠ StF.acc ∧
      ((mkTM W).run j ((mkTM W).init [])).state ≠ StF.rej := by
  intro j hj
  by_cases a0 : j = 0
  · subst a0
    rw [show (mkTM W).run 0 ((mkTM W).init [])
        = ⟨StF.seed, [], hdOf [], tlOf []⟩ from initF W []]
    simp
  · by_cases a1 : j = 1
    · subst a1
      rw [show (mkTM W).run 1 ((mkTM W).init []) = _ from step_seed_init_nil W]
      simp
    · by_cases a2 : j = 2
      · subst a2
        rw [show (mkTM W).run 2 ((mkTM W).init [])
            = (mkTM W).step ((mkTM W).step ((mkTM W).init [])) from rfl,
          show (mkTM W).step ((mkTM W).init []) = ⟨StF.eraseR, [some true], none, []⟩
            from step_seed_init_nil W, step_eraseF_none]
        simp
      · by_cases a3 : j = 3
        · subst a3
          rw [show (mkTM W).run 3 ((mkTM W).init [])
              = (mkTM W).step ((mkTM W).step ((mkTM W).step ((mkTM W).init []))) from rfl,
            show (mkTM W).step ((mkTM W).init []) = ⟨StF.eraseR, [some true], none, []⟩
              from step_seed_init_nil W, step_eraseF_none,
            show (mkTM W).step ⟨StF.backR, [some true], none, []⟩
              = ⟨StF.backR, [], some true, [none]⟩ from step_backF_none W [] (some true) []]
          simp
        · by_cases a4 : j ≤ W.length + 3
          · have hi : j - 4 < W.length := by omega
            rw [show j = 4 + (j - 4) by omega,
              TM.run_add (M := mkTM W) (m := 4) (n := j - 4),
              pre_run_nil W hpos,
              fwdF_trace W hpos [] 1 (j - 4) hi]
            simp
          · have hk : j - (4 + (W.length - 1) + 1) < W.length + 1 := by omega
            have hbase : (mkTM W).run (4 + (W.length - 1) + 1) ((mkTM W).init [])
                = ⟨StF.wR ⟨0, by omega⟩, List.replicate (W.length - 1) none, none,
                    List.replicate (1 - (W.length - 1)) none⟩ := by
              rw [show 4 + (W.length - 1) + 1 = (4 + (W.length - 1)) + 1 by omega,
                TM.run_add (M := mkTM W) (m := 4 + (W.length - 1)) (n := 1),
                TM.run_add (M := mkTM W) (m := 4) (n := W.length - 1),
                pre_run_nil W hpos,
                fwdF_trace W hpos [] 1 (W.length - 1) (by omega)]
              simp only [List.append_nil]
              show (mkTM W).step ⟨StF.fwd ⟨W.length - 1, by omega⟩,
                  List.replicate (W.length - 1) none, none,
                  List.replicate (1 - (W.length - 1)) none⟩ = _
              rw [step_fwd_stop W (W.length - 1) (by omega) (by omega)]
            rw [show j = 4 + (W.length - 1) + 1 + (j - (4 + (W.length - 1) + 1)) by omega,
              TM.run_add (M := mkTM W) (m := 4 + (W.length - 1) + 1)
                (n := j - (4 + (W.length - 1) + 1)),
              hbase,
              wR_trace W (j - (4 + (W.length - 1) + 1)) 0 (by omega) (W.length - 1)
                (List.replicate (1 - (W.length - 1)) none)]
            simp

/-- **首次接受前不停机**（合并版）。 -/
theorem mkTM_noHalt_first (W : List Bool) (hpos : 0 < W.length) (x : List Bool) :
    ∀ j < firstTime W x,
      ((mkTM W).run j ((mkTM W).init x)).state ≠ StF.acc ∧
      ((mkTM W).run j ((mkTM W).init x)).state ≠ StF.rej := by
  cases x with
  | nil => exact mkTM_noHalt_nil W hpos
  | cons b bs => exact mkTM_noHalt_cons W hpos b bs

/-- **首次接受前不停机（`Fin K` 版）**。 -/
theorem writeTMF_noHalt_first (W : List Bool) (hpos : 0 < W.length) (x : List Bool) :
    ∀ j < firstTime W x,
      ((writeTMF W).run j ((writeTMF W).init x)).state ≠ (writeTMF W).accept ∧
      ((writeTMF W).run j ((writeTMF W).init x)).state ≠ (writeTMF W).reject := by
  intro j hj
  obtain ⟨h1, h2⟩ := mkTM_noHalt_first W hpos x j hj
  have hrun : (writeTMF W).run j ((writeTMF W).init x)
      = ((mkTM W).run j ((mkTM W).init x)).reindex (stEquiv W) := by
    unfold writeTMF; rw [TM.reindex_init, TM.reindex_run]
  rw [hrun, Cfg.reindex_state]
  exact ⟨fun h => h1 ((stEquiv W).injective h), fun h => h2 ((stEquiv W).injective h)⟩

/-! ## 5. 入口机 `encInputTMF`（`K` 只依赖 `m`、`tab`） -/

/-- 目标字长度：`|encWord m tab| = 2m + 1 + |tab|`。 -/
theorem encWord_length (m : ℕ) (tab : List Bool) :
    (encWord m tab).length = 2 * m + 1 + tab.length := by
  rw [encWord_eq, List.length_append, List.length_append, EnumLoop.encM,
    List.length_append, List.length_replicate, List.length_replicate, List.length_singleton]
  omega

/-- **入口机（`Fin K`）**：`K = 2|encWord m tab| + 6`，只依赖 `m`、`tab`。 -/
noncomputable abbrev encInputTMF (m : ℕ) (tab : List Bool) :
    TM (StFin (encWord m tab).length) (Option Bool) :=
  writeTMF (encWord m tab)

/-- `K` 的显式值：状态数 `= 4m + 2|tab| + 8`。 -/
theorem encInputTMF_card (m : ℕ) (tab : List Bool) :
    Fintype.card (StFin (encWord m tab).length) = 4 * m + 2 * tab.length + 8 := by
  have hcard : Fintype.card (StFin (encWord m tab).length)
      = 2 * (encWord m tab).length + 6 := by
    show Fintype.card (Fin (2 * (encWord m tab).length + 6)) = _
    simp
  rw [hcard, encWord_length]; omega

/-- 目标字非空 ⇒ 正长度。 -/
theorem encWord_pos (m : ℕ) (tab : List Bool) : 0 < (encWord m tab).length :=
  List.length_pos_iff.mpr (encWord_ne_nil m tab)

/-- 入口机的出口带形（与 `encInputTM_run` 同形）。 -/
theorem encInputTMF_run (m : ℕ) (tab : List Bool) (x : List Bool) :
    (encInputTMF m tab).run (firstTime (encWord m tab) x) ((encInputTMF m tab).init x)
      = ⟨(encInputTMF m tab).accept, [none], hdOf (encWord m tab),
          (encWord m tab).tail.map some ++ List.replicate (padQ (encWord m tab) x) none⟩ :=
  writeTMF_run_first (encWord m tab) (encWord_pos m tab) x

/-- 入口机出口 = 理想形状只差远端空白。 -/
theorem encInputTMF_padded (m : ℕ) (tab : List Bool) (x : List Bool) :
    PaddedTape (exitTape (encWord m tab))
      (tap ((encInputTMF m tab).run (firstTime (encWord m tab) x)
        ((encInputTMF m tab).init x))) := by
  rw [encInputTMF_run]
  exact ⟨rfl, 1, padQ (encWord m tab) x, rfl, rfl⟩

/-- 入口机空间（第 3 条）：`≤ |encWord m tab| + |x| + 2`。 -/
theorem encInputTMF_space (m : ℕ) (tab : List Bool) (x : List Bool) :
    ∀ i ≤ firstTime (encWord m tab) x,
      ((encInputTMF m tab).run i ((encInputTMF m tab).init x)).space
        ≤ (encWord m tab).length + x.length + 2 := by
  intro i hi
  have hle : i ≤ 2 * (encWord m tab).length + 2 * x.length + 5 := by
    rw [show 2 * (encWord m tab).length + 2 * x.length + 5
        = 2 * (encWord m tab).length + 2 * x.length + 5 from rfl]
    cases x with
    | nil => simp only [firstTime] at hi; omega
    | cons b bs => simp only [firstTime] at hi; omega
  exact writeTMF_space (encWord m tab) x i hle

/-- 入口机首次接受前不停机。 -/
theorem encInputTMF_noHalt (m : ℕ) (tab : List Bool) (x : List Bool) :
    ∀ j < firstTime (encWord m tab) x,
      ((encInputTMF m tab).run j ((encInputTMF m tab).init x)).state
          ≠ (encInputTMF m tab).accept ∧
      ((encInputTMF m tab).run j ((encInputTMF m tab).init x)).state
          ≠ (encInputTMF m tab).reject :=
  writeTMF_noHalt_first (encWord m tab) (encWord_pos m tab) x

/-! ## 6. 与枚举机复合（步数相加） -/

/-- **复合机定理**：打印机跑 `firstTime` 步接受、`1` 步交接、`N` 再跑 `s` 步。 -/
theorem encInputTMF_seq_run {Qb : Type} [DecidableEq Qb] (N : TM Qb (Option Bool))
    (hbl : N.blank = none) (m : ℕ) (tab : List Bool) (x : List Bool) {s : ℕ}
    (hN : ∀ i < s, (N.run i ⟨N.start, [none], hdOf (encWord m tab),
        (encWord m tab).tail.map some ++ List.replicate (padQ (encWord m tab) x) none⟩).state
          ≠ N.accept ∧
      (N.run i ⟨N.start, [none], hdOf (encWord m tab),
        (encWord m tab).tail.map some ++ List.replicate (padQ (encWord m tab) x) none⟩).state
          ≠ N.reject) :
    ((encInputTMF m tab).seq N).run (firstTime (encWord m tab) x + 1 + s)
        (((encInputTMF m tab).seq N).init x)
      = ⟨Sum.inr (N.run s ⟨N.start, [none], hdOf (encWord m tab),
            (encWord m tab).tail.map some
              ++ List.replicate (padQ (encWord m tab) x) none⟩).state,
          (N.run s ⟨N.start, [none], hdOf (encWord m tab),
            (encWord m tab).tail.map some
              ++ List.replicate (padQ (encWord m tab) x) none⟩).left,
          (N.run s ⟨N.start, [none], hdOf (encWord m tab),
            (encWord m tab).tail.map some
              ++ List.replicate (padQ (encWord m tab) x) none⟩).head,
          (N.run s ⟨N.start, [none], hdOf (encWord m tab),
            (encWord m tab).tail.map some
              ++ List.replicate (padQ (encWord m tab) x) none⟩).right⟩ := by
  have hex := encInputTMF_run m tab x
  have hM := encInputTMF_noHalt m tab x
  have hacc : ((encInputTMF m tab).run (firstTime (encWord m tab) x)
      ((encInputTMF m tab).init x)).state = (encInputTMF m tab).accept := by rw [hex]
  have hbl' : (encInputTMF m tab).blank = N.blank := by
    show none = N.blank; exact hbl.symm
  have hN' : ∀ i < s, (N.run i ⟨N.start,
      ((encInputTMF m tab).run (firstTime (encWord m tab) x)
        ((encInputTMF m tab).init x)).left,
      ((encInputTMF m tab).run (firstTime (encWord m tab) x)
        ((encInputTMF m tab).init x)).head,
      ((encInputTMF m tab).run (firstTime (encWord m tab) x)
        ((encInputTMF m tab).init x)).right⟩).state ≠ N.accept ∧
      (N.run i ⟨N.start,
      ((encInputTMF m tab).run (firstTime (encWord m tab) x)
        ((encInputTMF m tab).init x)).left,
      ((encInputTMF m tab).run (firstTime (encWord m tab) x)
        ((encInputTMF m tab).init x)).head,
      ((encInputTMF m tab).run (firstTime (encWord m tab) x)
        ((encInputTMF m tab).init x)).right⟩).state ≠ N.reject := by
    intro i hi
    simpa only [hex] using hN i hi
  have hres := TM.seq_run_accept (M := encInputTMF m tab) (N := N) hbl' x hM hacc s hN'
  simpa only [hex] using hres

/-- **复合机（打印机 ▸ 枚举机 `certEnumTM`，即 `EnumLoop.loopTM`）**。 -/
noncomputable abbrev certChainTMF {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (tab : List Bool) :
    TM (Fin (2 * (encWord m tab).length + 6) ⊕ (Qb ⊕ Fin 6)) (Option Bool) :=
  (encInputTMF m tab).seq (EnumLoop.loopTM B)

/-- **复合机运行**：`certChainTMF` 跑到 `N` 的第 `s` 步，步数 `firstTime + 1 + s`。 -/
theorem certChainTMF_run {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (tab : List Bool) (x : List Bool) {s : ℕ}
    (hN : ∀ i < s, ((EnumLoop.loopTM B).run i ⟨(EnumLoop.loopTM B).start, [none],
        hdOf (encWord m tab),
        (encWord m tab).tail.map some ++ List.replicate (padQ (encWord m tab) x) none⟩).state
          ≠ (EnumLoop.loopTM B).accept ∧
      ((EnumLoop.loopTM B).run i ⟨(EnumLoop.loopTM B).start, [none], hdOf (encWord m tab),
        (encWord m tab).tail.map some ++ List.replicate (padQ (encWord m tab) x) none⟩).state
          ≠ (EnumLoop.loopTM B).reject) :
    (certChainTMF B m tab).run (firstTime (encWord m tab) x + 1 + s)
        ((certChainTMF B m tab).init x)
      = ⟨Sum.inr ((EnumLoop.loopTM B).run s ⟨(EnumLoop.loopTM B).start, [none],
            hdOf (encWord m tab),
            (encWord m tab).tail.map some
              ++ List.replicate (padQ (encWord m tab) x) none⟩).state,
          ((EnumLoop.loopTM B).run s ⟨(EnumLoop.loopTM B).start, [none], hdOf (encWord m tab),
            (encWord m tab).tail.map some
              ++ List.replicate (padQ (encWord m tab) x) none⟩).left,
          ((EnumLoop.loopTM B).run s ⟨(EnumLoop.loopTM B).start, [none], hdOf (encWord m tab),
            (encWord m tab).tail.map some
              ++ List.replicate (padQ (encWord m tab) x) none⟩).head,
          ((EnumLoop.loopTM B).run s ⟨(EnumLoop.loopTM B).start, [none], hdOf (encWord m tab),
            (encWord m tab).tail.map some
              ++ List.replicate (padQ (encWord m tab) x) none⟩).right⟩ :=
  encInputTMF_seq_run (EnumLoop.loopTM B) rfl m tab x hN

/-! ## 7. `ChainFront` 实例：出口直接接整链 -/

/-- **`unaryPrinterFin_ready`**：`Fin K` 有限状态的入口机是 D1 前端接口 `ChainFront`
的实例 —— `m` 是显式参数，定义域取全集，`p x = firstTime (encWord m tab) x`。 -/
theorem unaryPrinterFin_ready {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    ChainFront B l (fun _ => m) (fun _ => True)
      (encInputTMF m (l.flatMap CodeBits.unary))
      (fun x => firstTime (encWord m (l.flatMap CodeBits.unary)) x) := by
  refine ⟨rfl, ?_⟩
  intro x _
  have hpos : 0 < (encWord m (l.flatMap CodeBits.unary)).length :=
    encWord_pos m (l.flatMap CodeBits.unary)
  obtain ⟨Q, hQ⟩ : ∃ Q, padQ (encWord m (l.flatMap CodeBits.unary)) x = Q := ⟨_, rfl⟩
  refine ⟨[none], hdOf (encWord m (l.flatMap CodeBits.unary)),
    (List.map some (encWord m (l.flatMap CodeBits.unary))).tail ++ List.replicate Q none,
    ?_, ?_, ?_⟩
  · rw [tail_map_some]
    simpa only [hQ] using encInputTMF_run m (l.flatMap CodeBits.unary) x
  · have hinit : entryTape B l m
        = tap ((EnumChain.chainTM B l.length).init (encWord m (l.flatMap CodeBits.unary))) := rfl
    rw [hinit]
    have hinp : (EnumChain.chainTM B l.length).inp = some := rfl
    have hbl : (EnumChain.chainTM B l.length).blank = none :=
      EnumChain.chainTM_blank B l.length
    cases hW : encWord m (l.flatMap CodeBits.unary) with
    | nil => exact absurd hW (encWord_ne_nil m _)
    | cons b bs =>
      rw [tap_init_cons (EnumChain.chainTM B l.length) hbl hinp b bs]
      refine ⟨rfl, 1, Q, rfl, ?_⟩
      simp only [exitTape]
      rw [tail_map_some]
  · intro j hj
    exact encInputTMF_noHalt m (l.flatMap CodeBits.unary) x j hj

/-- **整链判定（有限状态打印机版）**：与 `unaryPrinter_chain_accept_iff` **逐字**同一条。 -/
theorem unaryPrinterFin_chain_accept_iff {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m : ℕ)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (hl : l ≠ []) {x : List Bool} (hm : 1 ≤ m)
    {b : ℕ} (hclean : PvsNP.EnumLoop.CleanHaltsPTB B m b 1) :
    (∃ T : ℕ,
        (((encInputTMF m (l.flatMap CodeBits.unary)).seq
          (PvsNP.EnumChain.chainTM B l.length)).run T
          (((encInputTMF m (l.flatMap CodeBits.unary)).seq
            (PvsNP.EnumChain.chainTM B l.length)).init x)).state
        = ((encInputTMF m (l.flatMap CodeBits.unary)).seq
            (PvsNP.EnumChain.chainTM B l.length)).accept)
      ↔ (∃ (t : ℕ) (s : List Bool), s.length = m ∧
          B.run t (PvsNP.EnumLoop.homeBlanks B.start s 1) = PvsNP.EnumLoop.homeBlanks B.reject s 1) :=
  chainFront_accept_iff (unaryPrinterFin_ready B l m) hblank hne hsA hsR hl trivial hm hclean

end UnaryPrinterFin2
end PvsNP

#print axioms PvsNP.UnaryPrinterFin2.writeTMF_space
#print axioms PvsNP.UnaryPrinterFin2.encInputTMF_run
#print axioms PvsNP.UnaryPrinterFin2.encInputTMF_space
#print axioms PvsNP.UnaryPrinterFin2.encInputTMF_seq_run
#print axioms PvsNP.UnaryPrinterFin2.unaryPrinterFin_ready
#print axioms PvsNP.UnaryPrinterFin2.unaryPrinterFin_chain_accept_iff
