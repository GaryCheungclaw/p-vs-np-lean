import PvsNP.UnivKernel

/-!
# Tag 前置打印机（printer）：机器 + 单步语义

B 路线要把「机器表 / 编号」写进查询串，第一步是给输入**左边**贴固定前缀
`tagPrefix j = replicate j true ++ [false, true]`（一元编号 + 分隔符）。

本文件交付**机器定义与单步语义**（首步左移、中间写符号、末步写并存停）。
整段轨迹与空间账下一步做。

状态数 `j+6`：`0` 首步、`1..j+2` 逐位写前缀、`j+3` 接受、`j+4` 拒绝、`j+5` 兜底。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 前缀：一元编号 + 分隔符。 -/
def tagPrefix (j : ℕ) : List (Option Bool) :=
  List.replicate j (some true) ++ [some false, some true]

@[simp] theorem tagPrefix_length (j : ℕ) : (tagPrefix j).length = j + 2 := by
  simp [tagPrefix]

variable {j : ℕ}

/-- 打印机。停机态 `j+3`（接受）/ `j+4`（拒绝）；`j+5` 是运行中到不了的兜底态。 -/
def tagPrinter (j : ℕ) : TM (Fin (j + 6)) (Option Bool) where
  start := 0
  accept := ⟨j + 3, by omega⟩
  reject := ⟨j + 4, by omega⟩
  blank := none
  inp := some
  δ := fun q a =>
    if (q : ℕ) = 0 then
      (⟨1 % (j + 6), Nat.mod_lt _ (by omega)⟩, a, Dir.left)
    else if (q : ℕ) = j + 2 then
      (⟨j + 3, by omega⟩, (tagPrefix j).getD 0 none, Dir.stay)
    else
      (⟨((q : ℕ) + 1) % (j + 6), Nat.mod_lt _ (by omega)⟩,
        (tagPrefix j).getD (j + 2 - (q : ℕ)) none, Dir.left)

/-- 运行中的状态（`< j+3`）不会停机。 -/
theorem printer_not_halted {s : ℕ} (hs : s < j + 3) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) :
    ¬ (tagPrinter j).halted ⟨⟨s, by omega⟩, l, a, r⟩ := by
  intro h
  unfold TM.halted at h
  have hvA : ((tagPrinter j).accept : ℕ) = j + 3 := rfl
  have hvR : ((tagPrinter j).reject : ℕ) = j + 4 := rfl
  have hs' : ((⟨s, by omega⟩ : Fin (j + 6)) : ℕ) = s := rfl
  rcases h with h' | h'
  · have h2 : s = j + 3 := by
      have := congrArg Fin.val h'
      simpa [hvA] using this
    omega
  · have h2 : s = j + 4 := by
      have := congrArg Fin.val h'
      simpa [hvR] using this
    omega

/-- **首步**（状态 `0`）：左移一格，头符号原样保留在右边。 -/
theorem printer_step_zero (a : Option Bool) (r : List (Option Bool)) :
    (tagPrinter j).step ⟨⟨0, by omega⟩, [], a, r⟩ =
      ⟨⟨1, by omega⟩, [], none, a :: r⟩ := by
  have hnh := printer_not_halted (j := j) (s := 0) (by omega) [] a r
  have hmod : (1 : ℕ) % (j + 6) = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [TM.step, hnh, if_false]
  simp [tagPrinter, hmod, TM.move]

/-- **中间步**（状态 `s`，`2 ≤ s ≤ j+1`）：写第 `j+2-s` 个前缀符号，再左移。 -/
theorem printer_step_mid {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ j + 1) (r : List (Option Bool)) :
    (tagPrinter j).step ⟨⟨s, by omega⟩, [], none, r⟩ =
      ⟨⟨s + 1, by omega⟩, [], none, (tagPrefix j).getD (j + 2 - s) none :: r⟩ := by
  have hnh := printer_not_halted (j := j) (s := s) (by omega) [] none r
  have hne0 : ¬ ((⟨s, by omega⟩ : Fin (j + 6)) : ℕ) = 0 := by simp; omega
  have hne2 : ¬ ((⟨s, by omega⟩ : Fin (j + 6)) : ℕ) = j + 2 := by simp; omega
  have hmod : (s + 1) % (j + 6) = s + 1 := Nat.mod_eq_of_lt (by omega)
  simp only [TM.step, hnh, if_false]
  simp [tagPrinter, hne0, hne2, hmod, TM.move]

/-- **末步**（状态 `j+2`）：写前缀第 `0` 个符号并停住，头正好落在前缀头上。 -/
theorem printer_step_last (r : List (Option Bool)) :
    (tagPrinter j).step ⟨⟨j + 2, by omega⟩, [], none, r⟩ =
      ⟨⟨j + 3, by omega⟩, [], (tagPrefix j).getD 0 none, r⟩ := by
  have hne0 : ¬ ((⟨j + 2, by omega⟩ : Fin (j + 6)) : ℕ) = 0 := by simp
  have hne2 : ((⟨j + 2, by omega⟩ : Fin (j + 6)) : ℕ) = j + 2 := by simp
  have hnh : ¬ (tagPrinter j).halted ⟨⟨j + 2, by omega⟩, [], none, r⟩ :=
    printer_not_halted (by omega) [] none r
  simp only [TM.step, hnh, if_false]
  simp [tagPrinter, hne2, TM.move]


/-! ## 整段轨迹 -/

/-- 从状态 `s` 起连续写 `m` 个前缀符号，写出的块（按带上从左到右）。 -/
def tagBlock (j : ℕ) : ℕ → ℕ → List (Option Bool)
  | s, 0 => []
  | s, m + 1 => tagBlock j (s + 1) m ++ [(tagPrefix j).getD (j + 2 - s) none]

/-- 界内时 `getD` 就是 `getElem`。 -/
theorem getD_eq_getElem_of_lt {l : List (Option Bool)} {i : ℕ} (h : i < l.length) :
    l.getD i none = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- 取 `m+1` 个 = 取 `m` 个再拼上第 `m` 个（在界内时）。 -/
theorem take_succ_drop {L : List (Option Bool)} {a m : ℕ} (h : a + m < L.length) :
    (L.drop a).take (m + 1) = (L.drop a).take m ++ [L.getD (a + m) none] := by
  have hm : m < (L.drop a).length := by simp; omega
  have h1 : L.getD (a + m) none = L[a + m] := getD_eq_getElem_of_lt (by omega)
  rw [h1]
  refine (List.take_append_getElem hm).symm.trans ?_
  congr 1
  rw [List.getElem_drop]

/-- `tagBlock` 的闭式：正好是 `drop (j+3-s-m) |>.take m`。 -/
theorem tagBlock_eq (m s : ℕ) (hs : 1 ≤ s) (hm : s + m ≤ j + 2) :
    tagBlock j s m = ((tagPrefix j).drop (j + 3 - s - m)).take m := by
  induction m generalizing s with
  | zero => simp [tagBlock]
  | succ m ih =>
    rw [tagBlock, ih (s + 1) (by omega) (by omega)]
    have e1 : j + 3 - (s + 1) - m = j + 2 - s - m := by omega
    have e2 : j + 3 - s - (m + 1) = j + 2 - s - m := by omega
    rw [e1, e2]
    have hlt : (j + 2 - s - m) + m < (tagPrefix j).length := by simp; omega
    rw [take_succ_drop hlt]
    have harith : j + 2 - s - m + m = j + 2 - s := by omega
    rw [harith]

/-- `run 1 = step`。 -/
theorem printer_run_one (c : Cfg (Fin (j + 6)) (Option Bool)) :
    (tagPrinter j).run 1 c = (tagPrinter j).step c := rfl

/-- 从状态 `s` 走 `m` 步中间步。 -/
theorem printer_run_block (m s : ℕ) (r : List (Option Bool)) (hs1 : 1 ≤ s) (hs2 : s + m ≤ j + 2) :
    (tagPrinter j).run m ⟨⟨s, by omega⟩, [], none, r⟩ =
      ⟨⟨s + m, by omega⟩, [], none, tagBlock j s m ++ r⟩ := by
  induction m generalizing s r with
  | zero => simp [TM.run, tagBlock]
  | succ m ih =>
    rw [show (tagPrinter j).run (m + 1) ⟨⟨s, by omega⟩, [], none, r⟩
        = (tagPrinter j).run m ((tagPrinter j).step ⟨⟨s, by omega⟩, [], none, r⟩) from rfl]
    erw [printer_step_mid hs1 (by omega) r]
    erw [ih (s + 1) ((tagPrefix j).getD (j + 2 - s) none :: r) (by omega) (by omega)]
    simp [tagBlock, List.append_assoc]
    omega

/-- 整机轨迹：跑完 `j+3` 步，带子是 `tagPrefix j ++ x`（`x` 非空）。 -/
theorem printer_run_cons (b : Bool) (bs : List Bool) :
    (tagPrinter j).run (j + 3) ((tagPrinter j).init (b :: bs)) =
      ⟨⟨j + 3, by omega⟩, [], (tagPrefix j).getD 0 none,
        (tagPrefix j).drop 1 ++ (b :: bs).map some⟩ := by
  -- 第一步（首步）
  have e : (tagPrinter j).run (j + 3) ((tagPrinter j).init (b :: bs)) =
      (tagPrinter j).run ((j + 1) + 1) ((tagPrinter j).step ((tagPrinter j).init (b :: bs))) := by
    rw [show j + 3 = 1 + ((j + 1) + 1) from by omega, TM.run_add]
    rfl
  rw [e]
  rw [show (tagPrinter j).init (b :: bs) = ⟨⟨0, by omega⟩, [], some b, bs.map some⟩ from rfl]
  rw [printer_step_zero]
  -- 中间 j+1 步
  rw [TM.run_add]
  erw [printer_run_block (j + 1) 1 (some b :: bs.map some) (by omega) (by omega)]
  erw [tagBlock_eq (j + 1) 1 (by omega) (by omega)]
  rw [show j + 3 - 1 - (j + 1) = 1 from by omega, List.take_of_length_le (by simp)]
  -- 末步
  rw [printer_run_one]
  have hst : (⟨1 + (j + 1), by omega⟩ : Fin (j + 6)) = ⟨j + 2, by omega⟩ := by
    apply Fin.ext
    simp
    omega
  erw [hst]
  erw [printer_step_last]
  simp

end PvsNP
#print axioms PvsNP.printer_step_zero
#print axioms PvsNP.printer_step_mid
#print axioms PvsNP.printer_step_last
#print axioms PvsNP.printer_run_block
#print axioms PvsNP.tagBlock_eq
#print axioms PvsNP.printer_run_cons
