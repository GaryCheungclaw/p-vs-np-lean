import PvsNP.UnaryPrinter

/-!
# L33 · 一元打印机：有限状态版（哨兵扫）

`FiniteState.lean` 的判定 A 说 `UnaryPrinter.writeTM` **过不了状态闸**：
`St.erase k` / `St.back k` 的 `k` 是「已擦/已回格数」，第 `j` 步正好 `erase j`，
于是 `erase 0 … erase |x|` 全部可达（`writeTM_erase_reach`），两两不同
（`St.erase_inj`）⇒ 状态数 `K ≥ |x| + 1`，依赖输入长度（`writeTM_needs_input_length`）。

本文件给**救法**并机检：擦除/回程两相**去掉计数器**，改成「哨兵 + 停止条件」的
单状态扫，于是状态集只剩 `2|W| + 6` 个（`card_StF`），纯码依赖。

## 新机器（相 1′/2′ 重写，相 3′/4′ 与旧机同构）

```
输入 x（读头第 0 格）
 │ 相 0′  seed    ：第 0 格写哨兵 `some true`，右移一格          1 步
 │ 相 1′  eraseR  ：见非空 → 改空白、右移；见空白 → 停          |x| 步
 │ 相 2′  backR   ：一路左行；见哨兵 → 停、抹哨兵、stay          |x|+1 步
 │ 相 3′  fwd ⟨k⟩  ：右走 |W|-1 步（k 递增，纯 |W| 个状态）        |W| 步
 │ 相 4′  wR ⟨j⟩   ：倒写 W（j = 已写格数，|W|+1 个状态）         |W|+1 步
出口  ⟨acc, [空白], W 首格, W 尾 ++ 空白…⟩   ← 与 `writeTM_run` 同一条带形
```

`wR ⟨j⟩` 写第 `|W|-1-j` 个符号，符号从 `W.reverse.drop j` 现读（`headD`），
所以状态里不存字、只存 `Fin (|W|+1)` 下标。字母表仍是 `Option Bool`，哨兵 `some true`
在字母表内；相 1′ 之后它是带上**唯一**的非空格，于是 `backR` 一读到非空就知道到站。

## 交付清单

| 名字 | 内容 |
|---|---|
| `StF n` | 工作状态集（`seed/eraseR/backR` + `fwd (Fin n)` + `wR (Fin (n+1))` + `acc/rej`）|
| `card_StF` | `Fintype.card (StF n) = 2n + 6` |
| `mkTM W` | 新机器（状态 `StF |W|`）|
| `step_*` / `eraseF_trace` / `backF_trace` / `fwdF_trace` / `wR_trace` | 四条相轨迹 |
| `pre_run_cons` / `pre_run_nil` | 相 0′–2′：`2|x|+2` / `4` 步到 `fwd` 起手格，右文 = `0^|x|` |
| `mkTM_run` | **主定理**：`T = 2|x|+2|W|+5` 步到与 `writeTM_run` **同一条**带形 |
| `StFin n` / `writeTMF W` | 把 `StF` 重贴标签成 `Fin (2|W|+6)`（`finCongr` + `equivFin`）|
| `writeTMF_run` | 同一出口，状态类型是 `Fin (2|W|+6)` |
| `writeTM_can_be_finite` | **资格定理**：`∃ K = 2|W|+6`，`Fin K` 机完成同样任务 |

判据：零 sorry / 零 admit；`#print axioms` 见文件尾。
-/

namespace PvsNP
namespace UnaryPrinterFin

open PvsNP.UnaryPrinter (hdOf tlOf exitTape rep_cons replicate_tail replicate_headD tail_map_some)
open PvsNP.EnumChainFull (Triple tap PaddedTape)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## 0. 状态集（有限，大小只依赖 `|W|`） -/

/-- 工作状态集：`n = |W|`。`fwd` 的分支数是 `n`，`wR` 的分支数是 `n + 1`
（`|W| + 1` 个「已写格数」）。 -/
inductive StF (n : ℕ) where
  | seed : StF n
  | eraseR : StF n
  | backR : StF n
  | fwd : Fin n → StF n
  | wR : Fin (n + 1) → StF n
  | acc : StF n
  | rej : StF n
  deriving DecidableEq, Repr, Fintype

/-- 状态集大小：`3 + n + (n+1) + 2 = 2n + 6`。 -/
theorem card_StF (n : ℕ) : Fintype.card (StF n) = 2 * n + 6 := by
  rw [show Fintype.card (StF n) =
      Fintype.card (Unit ⊕ Unit ⊕ Unit ⊕ Fin n ⊕ Fin (n + 1) ⊕ Unit ⊕ Unit)
      from Fintype.card_congr (StF.proxyTypeEquiv n).symm]
  simp
  omega

/-! ## 1. 转移表 -/

/-- 转移。哨兵 = `some true`（字母表 `Option Bool` 内）。
`wR ⟨j⟩` 写 `W.reverse.drop j` 的**首**符号（`headD false`：`j < |W|` 时就是真首符号）。 -/
def fdelta (W : List Bool) : StF W.length → Option Bool → StF W.length × Option Bool × Dir
  | .seed, _ => (.eraseR, some true, .right)
  | .eraseR, none => (.backR, none, .stay)
  | .eraseR, some _ => (.eraseR, none, .right)
  | .backR, none => (.backR, none, .left)
  | .backR, some _ =>
    if h : 0 < W.length then (.fwd ⟨0, h⟩, none, .stay)
    else (.acc, none, .stay)
  | .fwd k, g =>
    if h : k.val + 1 < W.length then (.fwd ⟨k.val + 1, h⟩, g, .right)
    else (.wR ⟨0, by omega⟩, g, .stay)
  | .wR ⟨j, _⟩, g =>
    if h : j < W.length then
      (.wR ⟨j + 1, by omega⟩, some ((W.reverse.drop j).headD false), .left)
    else (.acc, g, .right)
  | .acc, g => (.acc, g, .stay)
  | .rej, g => (.rej, g, .stay)

/-- 新机器：`W` 的固定字打印机（有限状态版）。 -/
def mkTM (W : List Bool) : TM (StF W.length) (Option Bool) where
  start := .seed
  accept := .acc
  reject := .rej
  blank := none
  inp := some
  δ := fdelta W

/-! ## 2. 列表助手 -/

/-- `headD` 与 `getElem 0` 一致。 -/
theorem headD_eq_get {α : Type} (l : List α) (h : 0 < l.length) (d : α) :
    l.headD d = l.get ⟨0, h⟩ := by
  cases l with
  | nil => simp at h
  | cons a t => rfl

/-- `(a ++ [x]).reverse = x :: a.reverse`。 -/
theorem reverse_append_single {α : Type} (a : List α) (x : α) :
    (a ++ [x]).reverse = x :: a.reverse := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- 非空时 `l.take (k+1) = l.take k ++ [l[k]]`。 -/
theorem take_succ_eq {α : Type} (l : List α) (k : ℕ) (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.get ⟨k, h⟩] := by
  rw [List.take_add, List.take_one_drop_eq_of_lt_length (l := l) (n := k) h]

/-! ## 3. 起点 -/

@[simp] theorem headD_map_some (l : List Bool) : (l.map some).headD none = hdOf l := by
  cases l <;> rfl

/-- 起点格局。 -/
theorem initF (W : List Bool) (x : List Bool) :
    (mkTM W).init x = ⟨.seed, [], hdOf x, tlOf x⟩ := by
  cases x <;> rfl

/-! ## 4. 逐相单步 -/

/-- 相 0′：写哨兵，右移一格。 -/
theorem step_seed (W : List Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    (mkTM W).step ⟨.seed, L, g, R⟩ = ⟨.eraseR, some true :: L, R.headD none, R.tail⟩ := by
  cases R <;> simp [TM.step, TM.halted, mkTM, fdelta, TM.move]

/-- 相 0′ 作用在初始格局上（非空输入）。 -/
theorem step_seed_init (W : List Bool) (b : Bool) (bs : List Bool) :
    (mkTM W).step ((mkTM W).init (b :: bs)) = ⟨.eraseR, [some true], hdOf bs, tlOf bs⟩ := by
  rw [initF]
  show (mkTM W).step ⟨.seed, [], some b, bs.map some⟩ = _
  rw [step_seed, headD_map_some, tail_map_some]
  cases bs <;> rfl

/-- 相 0′ 作用在空输入上。 -/
theorem step_seed_init_nil (W : List Bool) :
    (mkTM W).step ((mkTM W).init []) = ⟨.eraseR, [some true], none, []⟩ := by
  rw [initF]
  show (mkTM W).step ⟨.seed, [], none, []⟩ = _
  rw [step_seed]
  rfl

/-- 相 1′：擦掉一个非空格并右移。 -/
theorem step_eraseF_some (W : List Bool) (L : List (Option Bool)) (b : Bool)
    (t : List Bool) :
    (mkTM W).step ⟨.eraseR, L, some b, t.map some⟩
      = ⟨.eraseR, none :: L, hdOf t, tlOf t⟩ := by
  cases t with
  | nil => simp [TM.step, TM.halted, mkTM, fdelta, TM.move]
  | cons c t' => simp [TM.step, TM.halted, mkTM, fdelta, TM.move]

/-- 相 1′ 见空白：停，转回程。 -/
theorem step_eraseF_none (W : List Bool) (L R : List (Option Bool)) :
    (mkTM W).step ⟨.eraseR, L, none, R⟩ = ⟨.backR, L, none, R⟩ := by
  simp [TM.step, TM.halted, mkTM, fdelta, TM.move]

/-- 相 2′：左走一格。 -/
theorem step_backF_none (W : List Bool) (L' : List (Option Bool)) (c : Option Bool)
    (R : List (Option Bool)) :
    (mkTM W).step ⟨.backR, c :: L', none, R⟩ = ⟨.backR, L', c, none :: R⟩ := by
  simp [TM.step, TM.halted, mkTM, fdelta, TM.move]

/-- 相 2′ 见哨兵（`W ≠ []`）：抹哨兵，转走位。 -/
theorem step_backF_sentinel (W : List Bool) (hpos : 0 < W.length) (b : Bool)
    (R : List (Option Bool)) :
    (mkTM W).step ⟨.backR, [], some b, R⟩
      = ⟨.fwd ⟨0, hpos⟩, [], none, R⟩ := by
  simp [TM.step, TM.halted, mkTM, fdelta, TM.move, dite_eq_left hpos]

/-- 相 2′ 见哨兵（`W = []`）：直接接受。 -/
theorem step_backF_nil (W : List Bool) (hW : W = []) (b : Bool)
    (R : List (Option Bool)) :
    (mkTM W).step ⟨.backR, [], some b, R⟩ = ⟨.acc, [], none, R⟩ := by
  subst hW
  simp [TM.step, TM.halted, mkTM, fdelta, TM.move]

/-- 相 3′：右走一格（`k + 1 < |W|`）。 -/
theorem step_fwd_move (W : List Bool) (k : ℕ) (hk : k < W.length)
    (hk2 : k + 1 < W.length) (L : List (Option Bool)) (q : ℕ) :
    (mkTM W).step ⟨.fwd ⟨k, hk⟩, L, none, List.replicate q none⟩
      = ⟨.fwd ⟨k + 1, hk2⟩, none :: L, none, List.replicate (q - 1) none⟩ := by
  cases q with
  | zero => simp [TM.step, TM.halted, mkTM, fdelta, TM.move, dite_eq_left hk2]
  | succ q' =>
    simp [TM.step, TM.halted, mkTM, fdelta, TM.move, dite_eq_left hk2, List.replicate_succ]

/-- 相 3′ 结束：转倒写。 -/
theorem step_fwd_stop (W : List Bool) (k : ℕ) (hk : k < W.length)
    (hk2 : W.length ≤ k + 1) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    (mkTM W).step ⟨.fwd ⟨k, hk⟩, L, g, R⟩ = ⟨.wR ⟨0, by omega⟩, L, g, R⟩ := by
  simp [TM.step, TM.halted, mkTM, fdelta, TM.move, dite_eq_right (by omega : ¬ k + 1 < W.length)]

/-- 相 4′：写一格并左移（`j < |W|`）。 -/
theorem step_wR_write (W : List Bool) (j : ℕ) (hj : j < W.length)
    (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)) :
    (mkTM W).step ⟨.wR ⟨j, by omega⟩, L, g, R⟩
      = ⟨.wR ⟨j + 1, by omega⟩, L.tail, L.headD none,
          some ((W.reverse.drop j).headD false) :: R⟩ := by
  cases L <;> simp [TM.step, TM.halted, mkTM, fdelta, TM.move, dite_eq_left hj]

/-- 相 4′ 结束：右挪一格接受（读头落回第 0 格）。 -/
theorem step_wR_acc (W : List Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    (mkTM W).step ⟨.wR ⟨W.length, by omega⟩, L, g, R⟩
      = ⟨.acc, g :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [TM.step, TM.halted, mkTM, fdelta, TM.move]
  | cons c R' => simp [TM.step, TM.halted, mkTM, fdelta, TM.move]

/-! ## 5. 相 1′ 轨迹 -/

/-- **相 1′ 轨迹**：吃掉 `pre` 后左文多 `|pre|` 格空白，读头在 `rest` 首格。 -/
theorem eraseF_trace (W : List Bool) (L : List (Option Bool)) (pre rest : List Bool) :
    (mkTM W).run pre.length ⟨.eraseR, L, hdOf (pre ++ rest), tlOf (pre ++ rest)⟩
      = ⟨.eraseR, List.replicate pre.length none ++ L, hdOf rest, tlOf rest⟩ := by
  induction pre generalizing L with
  | nil => rfl
  | cons b pre' ih =>
    rw [show (b :: pre').length = pre'.length + 1 by simp]
    rw [show (mkTM W).run (pre'.length + 1)
        ⟨.eraseR, L, hdOf ((b :: pre') ++ rest), tlOf ((b :: pre') ++ rest)⟩
        = (mkTM W).run pre'.length
            ((mkTM W).step ⟨.eraseR, L, hdOf (b :: (pre' ++ rest)),
              tlOf (b :: (pre' ++ rest))⟩) from rfl]
    rw [show hdOf (b :: (pre' ++ rest)) = some b from rfl,
      show tlOf (b :: (pre' ++ rest)) = (pre' ++ rest).map some from rfl]
    rw [step_eraseF_some, ih (none :: L), rep_cons]

/-! ## 6. 相 2′ 轨迹（无计数器：只是「按 `i` 格预先放好的空白行走」） -/

/-- **相 2′ 轨迹**：左走 `i` 步，右侧铺 `i` 格空白。 -/
theorem backF_trace (W : List Bool) (i : ℕ) (L R : List (Option Bool)) :
    (mkTM W).run i ⟨.backR, List.replicate i none ++ L, none, R⟩
      = ⟨.backR, L, none, List.replicate i none ++ R⟩ := by
  induction i generalizing L R with
  | zero => rfl
  | succ k ih =>
    rw [TM.run_succ, ← rep_cons k L, ih (none :: L) R, step_backF_none]
    simp [List.replicate_succ]

/-! ## 7. 相 3′ 轨迹 -/

/-- **相 3′ 轨迹**：`i < |W|` 步右走后左边铺 `i` 格空白。 -/
theorem fwdF_trace (W : List Bool) (hpos : 0 < W.length) (L : List (Option Bool)) (q : ℕ)
    (i : ℕ) (hi : i < W.length) :
    (mkTM W).run i ⟨.fwd ⟨0, hpos⟩, L, none, List.replicate q none⟩
      = ⟨.fwd ⟨i, hi⟩, List.replicate i none ++ L, none,
          List.replicate (q - i) none⟩ := by
  induction i with
  | zero => rfl
  | succ k ih =>
    rw [TM.run_succ, ih (by omega)]
    rw [step_fwd_move W k (by omega) (by omega)]
    rw [show q - k - 1 = q - (k + 1) by omega]
    rfl

/-! ## 8. 相 4′ 轨迹 -/

/-- **相 4′ 轨迹**：从 `wR ⟨j⟩` 走 `k` 步，写 `W.reverse.drop j` 的头 `k` 个符号（倒序入右文）。 -/
theorem wR_trace (W : List Bool) (k j : ℕ) (hjk : j + k ≤ W.length) (qL : ℕ)
    (R : List (Option Bool)) :
    (mkTM W).run k ⟨.wR ⟨j, by omega⟩, List.replicate qL none, none, R⟩
      = ⟨.wR ⟨j + k, by omega⟩, List.replicate (qL - k) none, none,
          ((W.reverse.drop j).take k).reverse.map some ++ R⟩ := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [TM.run_succ, ih (j := j) (hjk := by omega)]
    have hj : j + k < W.length := by omega
    rw [step_wR_write W (j + k) hj, replicate_tail, replicate_headD]
    have hlen : (W.reverse.drop j).length = W.length - j := by
      rw [List.length_drop, List.length_reverse]
    have hk' : k < (W.reverse.drop j).length := by rw [hlen]; omega
    have hsym : (W.reverse.drop (j + k)).headD false
        = (W.reverse.drop j).get ⟨k, hk'⟩ := by
      have h1 : 0 < (W.reverse.drop (j + k)).length := by
        rw [List.length_drop, List.length_reverse]; omega
      rw [headD_eq_get _ h1]
      show (W.reverse.drop (j + k))[0]'h1 = (W.reverse.drop j)[k]'hk'
      rw [List.getElem_drop, List.getElem_drop]
      rfl
    rw [take_succ_eq (W.reverse.drop j) k hk']
    rw [show (List.take k (List.drop j W.reverse) ++
          [List.get (List.drop j W.reverse) ⟨k, hk'⟩]).reverse.map some
        = some (List.get (List.drop j W.reverse) ⟨k, hk'⟩) ::
            (List.take k (List.drop j W.reverse)).reverse.map some from by
      rw [reverse_append_single, List.map_cons]]
    rw [← hsym, List.cons_append]
    rw [show qL - k - 1 = qL - (k + 1) by omega]
    have hfin : (⟨j + k + 1, by omega⟩ : Fin (W.length + 1)) = ⟨j + (k + 1), by omega⟩ :=
      Fin.ext (by show j + k + 1 = j + (k + 1); omega)
    rw [hfin]

/-- 相 4′ 最后一步（抹掉 `[none]` 夹层，直接用 `W.map some` 形态）。 -/
theorem step_wR_acc_final (W : List Bool) (hW : W ≠ []) (L : List (Option Bool)) (A : ℕ) :
    (mkTM W).step ⟨.wR ⟨W.length, by omega⟩, L, none, W.map some ++ List.replicate A none⟩
      = ⟨.acc, none :: L, hdOf W, W.tail.map some ++ List.replicate A none⟩ := by
  cases W with
  | nil => exact absurd rfl hW
  | cons b bs => rw [step_wR_acc]; simp

/-! ## 9. 相 0′–2′：到 `fwd` 起手格（右文 = `0^|x|`） -/

/-- 相 1′ 终点（`bs` = 擦掉的尾巴）：回程起手，左文 = `0^|bs|` + 哨兵。 -/
theorem erase_phase (W : List Bool) (s : Option Bool) (bs : List Bool) :
    (mkTM W).run (bs.length + 1) ⟨.eraseR, [s], hdOf bs, tlOf bs⟩
      = ⟨.backR, List.replicate bs.length none ++ [s], none, []⟩ := by
  rw [TM.run_add (M := mkTM W) (m := bs.length) (n := 1)]
  rw [show (mkTM W).run bs.length ⟨.eraseR, [s], hdOf bs, tlOf bs⟩
      = (mkTM W).run bs.length ⟨.eraseR, [s], hdOf (bs ++ []), tlOf (bs ++ [])⟩ from by
    simp]
  rw [eraseF_trace W [s] bs []]
  simp only [PvsNP.UnaryPrinter.hdOf_nil, PvsNP.UnaryPrinter.tlOf_nil]
  rw [show (mkTM W).run 1 ⟨.eraseR, List.replicate bs.length none ++ [s], none, []⟩
      = (mkTM W).step ⟨.eraseR, List.replicate bs.length none ++ [s], none, []⟩ from rfl,
    step_eraseF_none]

/-- 相 2′ 终点（非空 `W`）：`n + 2` 步回到第 0 格，抹掉哨兵。 -/
theorem backF_end (W : List Bool) (hpos : 0 < W.length) (n : ℕ) :
    (mkTM W).run (n + 2) ⟨.backR, List.replicate n none ++ [some true], none, []⟩
      = ⟨.fwd ⟨0, hpos⟩, [], none, List.replicate (n + 1) none⟩ := by
  rw [TM.run_add (M := mkTM W) (m := n) (n := 2)]
  rw [backF_trace W n [some true] []]
  rw [List.append_nil]
  rw [show (mkTM W).run 2 ⟨.backR, [some true], none, List.replicate n none⟩
      = (mkTM W).step ((mkTM W).step ⟨.backR, [some true], none,
          List.replicate n none⟩) from rfl]
  rw [show (mkTM W).step ⟨.backR, [some true], none, List.replicate n none⟩
      = ⟨.backR, [], some true, none :: List.replicate n none⟩ from
    step_backF_none W [] (some true) (List.replicate n none)]
  rw [show (mkTM W).step ⟨.backR, [], some true, none :: List.replicate n none⟩
      = ⟨.fwd ⟨0, hpos⟩, [], none, none :: List.replicate n none⟩ from
    step_backF_sentinel W hpos true (none :: List.replicate n none)]
  rw [show (none :: List.replicate n none : List (Option Bool))
      = List.replicate (n + 1) none from List.replicate_succ]

/-- **相 0′–2′（非空输入）**：`2|x|+2` 步到 `fwd` 起手格。 -/
theorem pre_run_cons (W : List Bool) (hpos : 0 < W.length) (b : Bool) (bs : List Bool) :
    (mkTM W).run (2 * (b :: bs).length + 2) ((mkTM W).init (b :: bs))
      = ⟨.fwd ⟨0, hpos⟩, [], none, List.replicate (b :: bs).length none⟩ := by
  rw [show 2 * (b :: bs).length + 2 = 1 + ((bs.length + 1) + (bs.length + 2)) by
    simp [List.length_cons]; omega]
  rw [TM.run_add (M := mkTM W) (m := 1) (n := (bs.length + 1) + (bs.length + 2)),
    TM.run_add (M := mkTM W) (m := bs.length + 1) (n := bs.length + 2),
    show (mkTM W).run 1 ((mkTM W).init (b :: bs)) = _ from step_seed_init W b bs,
    erase_phase W (some true) bs, backF_end W hpos bs.length]
  rw [show bs.length + 1 = (b :: bs).length by simp [List.length_cons]]

/-- **相 0′–2′（空输入）**：`4` 步到 `fwd` 起手格，右文一格空白。 -/
theorem pre_run_nil (W : List Bool) (hpos : 0 < W.length) :
    (mkTM W).run 4 ((mkTM W).init [])
      = ⟨.fwd ⟨0, hpos⟩, [], none, List.replicate 1 none⟩ := by
  rw [show (mkTM W).run 4 ((mkTM W).init [])
      = (mkTM W).step ((mkTM W).step ((mkTM W).step ((mkTM W).step
          ((mkTM W).init [])))) from rfl]
  rw [show (mkTM W).step ((mkTM W).init []) = _ from step_seed_init_nil W]
  rw [step_eraseF_none]
  rw [show (mkTM W).step ⟨.backR, [some true], none, []⟩
      = ⟨.backR, [], some true, [none]⟩ from
    step_backF_none W [] (some true) []]
  rw [show (mkTM W).step ⟨.backR, [], some true, [none]⟩
      = ⟨.fwd ⟨0, hpos⟩, [], none, [none]⟩ from
    step_backF_sentinel W hpos true [none]]
  rw [show (List.replicate 1 none : List (Option Bool)) = [none] from by
    simp [List.replicate_succ]]

/-! ## 10. 相 3′–4′：从 `fwd` 起手格到出口 -/

/-- **相 3′–4′（`W ≠ []`）**：`2|W|+1` 步到出口带形。 -/
theorem tail_run (W : List Bool) (hpos : 0 < W.length) (q : ℕ) :
    (mkTM W).run (2 * W.length + 1) ⟨.fwd ⟨0, hpos⟩, [], none,
        List.replicate q none⟩
      = ⟨.acc, [none], hdOf W, W.tail.map some ++ List.replicate (q + 1 - W.length) none⟩ := by
  rw [show 2 * W.length + 1 = ((W.length - 1) + (1 + W.length)) + 1 by omega]
  rw [TM.run_add (M := mkTM W) (m := (W.length - 1) + (1 + W.length)) (n := 1),
    TM.run_add (M := mkTM W) (m := W.length - 1) (n := 1 + W.length),
    TM.run_add (M := mkTM W) (m := 1) (n := W.length),
    fwdF_trace W hpos [] q (W.length - 1) (by omega)]
  rw [List.append_nil]
  rw [show (mkTM W).run 1 ⟨.fwd ⟨W.length - 1, by omega⟩, List.replicate (W.length - 1) none,
      none, List.replicate (q - (W.length - 1)) none⟩
      = (mkTM W).step ⟨.fwd ⟨W.length - 1, by omega⟩, List.replicate (W.length - 1) none,
        none, List.replicate (q - (W.length - 1)) none⟩ from rfl]
  rw [step_fwd_stop W (W.length - 1) (by omega) (by omega)]
  rw [wR_trace W W.length 0 (by omega) (W.length - 1)
    (List.replicate (q - (W.length - 1)) none)]
  rw [show (((W.reverse.drop 0).take W.length).reverse) = W from by
    rw [List.drop_zero, ← List.length_reverse, List.take_length, List.reverse_reverse]]
  rw [show q - (W.length - 1) = q + 1 - W.length by omega]
  have hfin : (⟨0 + W.length, by omega⟩ : Fin (W.length + 1)) = ⟨W.length, by omega⟩ :=
    Fin.ext (by simp)
  rw [hfin]
  rw [show (mkTM W).run 1 ⟨.wR ⟨W.length, by omega⟩,
      List.replicate ((W.length - 1) - W.length) none, none,
      W.map some ++ List.replicate (q + 1 - W.length) none⟩
      = (mkTM W).step ⟨.wR ⟨W.length, by omega⟩,
        List.replicate ((W.length - 1) - W.length) none, none,
        W.map some ++ List.replicate (q + 1 - W.length) none⟩ from rfl]
  rw [step_wR_acc_final W (by rw [List.length_pos_iff] at hpos; exact hpos)
    (List.replicate ((W.length - 1) - W.length) none) (q + 1 - W.length)]
  rw [show (W.length - 1) - W.length = 0 from Nat.sub_eq_zero_of_le (by omega)]
  rfl

/-! ## 11. 主定理：`mkTM` 与 `writeTM` 同一条出口带形 -/

/-- **主定理**：`W ≠ []` 时，`2|x| + 2|W| + 5` 步后到
`⟨acc, [空白], W 首格, W 尾 ++ 0^Q⟩`，`Q ≤ |x| + 2`——与 `writeTM_run` 带形相同。 -/
theorem mkTM_run (W : List Bool) (hW : W ≠ []) (x : List Bool) :
    ∃ (T Q : ℕ), T ≤ 2 * W.length + 2 * x.length + 5 ∧ Q ≤ x.length + 2 ∧
      (mkTM W).run T ((mkTM W).init x)
        = ⟨.acc, [none], hdOf W, W.tail.map some ++ List.replicate Q none⟩ := by
  have hpos : 0 < W.length := List.length_pos_iff.mpr hW
  cases x with
  | nil =>
    refine ⟨2 * W.length + 5, 2 - W.length, ?_, ?_, ?_⟩
    · simp only [List.length_nil]; omega
    · simp only [List.length_nil]; omega
    · rw [show 2 * W.length + 5 = 4 + (2 * W.length + 1) by omega,
        TM.run_add (M := mkTM W) (m := 4) (n := 2 * W.length + 1),
        pre_run_nil W hpos, tail_run W hpos 1]
  | cons b bs =>
    refine ⟨2 * W.length + 2 * (b :: bs).length + 3, (b :: bs).length + 1 - W.length,
      ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · rw [show 2 * W.length + 2 * (b :: bs).length + 3 =
          (2 * (b :: bs).length + 2) + (2 * W.length + 1) by simp [List.length_cons]; omega,
        TM.run_add (M := mkTM W) (m := 2 * (b :: bs).length + 2)
          (n := 2 * W.length + 1),
        pre_run_cons W hpos b bs, tail_run W hpos (b :: bs).length]

/-- `W = []` 的退化情形：直接接受（`fwd`/`wR` 都不用跑）。 -/
theorem mkTM_run_nilW (x : List Bool) :
    ∃ (T Q : ℕ), T ≤ 2 * x.length + 5 ∧ Q ≤ x.length + 1 ∧
      (mkTM []).run T ((mkTM []).init x)
        = ⟨.acc, [], none, List.replicate Q none⟩ := by
  cases x with
  | nil =>
    refine ⟨4, 1, by omega, by omega, ?_⟩
    rw [show (mkTM []).run 4 ((mkTM []).init [])
        = (mkTM []).step ((mkTM []).step ((mkTM []).step ((mkTM []).step
            ((mkTM []).init [])))) from rfl]
    rw [show (mkTM []).step ((mkTM []).init []) = _ from step_seed_init_nil []]
    rw [step_eraseF_none]
    rw [show (mkTM []).step ⟨.backR, [some true], none, []⟩
        = ⟨.backR, [], some true, [none]⟩ from
      step_backF_none [] [] (some true) []]
    rw [show (mkTM []).step ⟨.backR, [], some true, [none]⟩
        = ⟨.acc, [], none, [none]⟩ from step_backF_nil [] rfl true [none]]
    rfl
  | cons b bs =>
    refine ⟨2 * (b :: bs).length + 2, (b :: bs).length, by omega, by omega, ?_⟩
    rw [show 2 * (b :: bs).length + 2 = 1 + ((bs.length + 1) + (bs.length + 2)) by
      simp [List.length_cons]; omega]
    rw [TM.run_add (M := mkTM []) (m := 1) (n := (bs.length + 1) + (bs.length + 2)),
      TM.run_add (M := mkTM []) (m := bs.length + 1) (n := bs.length + 2),
      TM.run_add (M := mkTM []) (m := bs.length) (n := 2),
      show (mkTM []).run 1 ((mkTM []).init (b :: bs)) = _ from step_seed_init [] b bs,
      erase_phase [] (some true) bs, backF_trace [] bs.length [some true] []]
    rw [List.append_nil]
    rw [show (mkTM []).run 2 ⟨.backR, [some true], none, List.replicate bs.length none⟩
        = (mkTM []).step ((mkTM []).step ⟨.backR, [some true], none,
            List.replicate bs.length none⟩) from rfl]
    rw [show (mkTM []).step ⟨.backR, [some true], none, List.replicate bs.length none⟩
        = ⟨.backR, [], some true, none :: List.replicate bs.length none⟩ from
      step_backF_none [] [] (some true) (List.replicate bs.length none)]
    rw [show (mkTM []).step ⟨.backR, [], some true, none :: List.replicate bs.length none⟩
        = ⟨.acc, [], none, none :: List.replicate bs.length none⟩ from
      step_backF_nil [] rfl true (none :: List.replicate bs.length none)]
    rw [show (none :: List.replicate bs.length none : List (Option Bool))
        = List.replicate (bs.length + 1) none from List.replicate_succ]
    rw [show bs.length + 1 = (b :: bs).length by simp [List.length_cons]]

/-! ## 12. 重贴标签到 `Fin K`：`StFin` / `writeTMF` -/

/-- `Fin K` 形态的状态集（`K = 2|W| + 6`）。 -/
abbrev StFin (n : ℕ) := Fin (2 * n + 6)

/-- `StF` 与 `Fin (2n+6)` 的等价（`equivFin` 复合上基数相等的 `finCongr`）。 -/
noncomputable def stEquiv (W : List Bool) : StF W.length ≃ StFin W.length :=
  (Fintype.equivFin (StF W.length)).trans (finCongr (card_StF W.length))

/-- **`Fin K` 版打印机**（`K = 2|W| + 6`，只依赖 `W`）。 -/
noncomputable def writeTMF (W : List Bool) : TM (StFin W.length) (Option Bool) :=
  (mkTM W).reindex (stEquiv W)

/-- **出口定理（`Fin K` 版）**：与 `writeTM_run` 同一条带形，`T ≤ 2|W| + 2|x| + 5`。 -/
theorem writeTMF_run (W : List Bool) (hW : W ≠ []) (x : List Bool) :
    ∃ (T Q : ℕ), T ≤ 2 * W.length + 2 * x.length + 5 ∧ Q ≤ x.length + 2 ∧
      (writeTMF W).run T ((writeTMF W).init x)
        = ⟨(writeTMF W).accept, [none], hdOf W, W.tail.map some ++ List.replicate Q none⟩ := by
  obtain ⟨T, Q, hT, hQ, hrun⟩ := mkTM_run W hW x
  refine ⟨T, Q, hT, hQ, ?_⟩
  unfold writeTMF
  rw [TM.reindex_init, TM.reindex_run, hrun]
  rfl

/-- `W = []` 的出口定理（`Fin K` 版）。 -/
theorem writeTMF_run_nilW (x : List Bool) :
    ∃ (T Q : ℕ), T ≤ 2 * x.length + 5 ∧ Q ≤ x.length + 1 ∧
      (writeTMF []).run T ((writeTMF []).init x)
        = ⟨(writeTMF []).accept, [], none, List.replicate Q none⟩ := by
  obtain ⟨T, Q, hT, hQ, hrun⟩ := mkTM_run_nilW x
  refine ⟨T, Q, hT, hQ, ?_⟩
  unfold writeTMF
  rw [TM.reindex_init, TM.reindex_run, hrun]
  rfl

/-! ## 13. 资格定理：存在 `Fin K` 机完成同样任务 -/

/-- **资格定理**：`K = 2|W| + 6` 只依赖码。存在状态集 `Fin K` 的机器 `N`，
对任意输入 `x`，`T ≤ 2|W| + 2|x| + 5` 步后带形是 `exitTape W`（只差远端空白，
`PaddedTape`），且已接受。 -/
theorem writeTM_can_be_finite (W : List Bool) :
    ∃ (K : ℕ) (N : TM (Fin K) (Option Bool)),
      K = 2 * W.length + 6 ∧
      ∀ x : List Bool, ∃ T : ℕ,
        T ≤ 2 * W.length + 2 * x.length + 5 ∧
        PaddedTape (exitTape W) (tap (N.run T (N.init x))) ∧
        (N.run T (N.init x)).state = N.accept := by
  refine ⟨2 * W.length + 6, writeTMF W, rfl, fun x => ?_⟩
  cases hW : W with
  | nil =>
    subst hW
    obtain ⟨T, Q, hT, hQ, hrun⟩ := writeTMF_run_nilW x
    refine ⟨T, by simpa using hT, ?_, ?_⟩
    · rw [hrun]
      exact ⟨rfl, 0, Q, rfl, rfl⟩
    · rw [hrun]
  | cons b bs =>
    subst hW
    obtain ⟨T, Q, hT, hQ, hrun⟩ := writeTMF_run (b :: bs) (by simp) x
    refine ⟨T, by simpa using hT, ?_, ?_⟩
    · rw [hrun]
      exact ⟨rfl, 1, Q, rfl, rfl⟩
    · rw [hrun]

end UnaryPrinterFin
end PvsNP

#print axioms PvsNP.UnaryPrinterFin.card_StF
#print axioms PvsNP.UnaryPrinterFin.mkTM_run
#print axioms PvsNP.UnaryPrinterFin.mkTM_run_nilW
#print axioms PvsNP.UnaryPrinterFin.writeTMF_run
#print axioms PvsNP.UnaryPrinterFin.writeTMF_run_nilW
#print axioms PvsNP.UnaryPrinterFin.writeTM_can_be_finite
