import PvsNP.TranscodeU

/-!
# D6：`ΓH` 上的一元乘法机 `mulU`（`hw^a ++ [hx] ++ hw^b ↦ hw^{a*b}`）

`HornerUnary.horner_chain` 的 A 槽位要「`hw^n ↦ hw^m`」的算术机。D5 交了 `m = 2n`（`dblH`）；
本文件交任意 `a*b`：`mulU`（两个一元块相乘）。

## 输入 / 输出形状（本文件钉死）

* 入口：`cfH 0 L (hw^a ++ [hx] ++ hw^b ++ [hz])`（`hx` 是分隔符，`hz` 是块尾空白）；
* 出口：`cfH 9 (hz^{a+b+1} ++ L) (hw^{a*b} ++ [hz])`。

⚠️ 出口左带比入口多了 `a+b+1` 个空白，**读头停在输出块首格**。原因：单带机不能删格
（`NOTES_E2_SHIFT` / C6 那条「格数不增」），被吃掉的模板格（`a` 个）、分隔符（`hx`）
和计数器格（`b` 个）只能改写成空白留在原地；输出块因此整体落在它们右边。对下游解码器
来说等价于「左带多了一段空白，块仍是一整块 `hw^m` 紧接一个空白」——语义够用。

## 算法（模板 + 计数器，O((a*b)^2) 量级，如实）

* 起始：块首写哨兵 `hs`（模板 = `hs hw^{a-1}`），右行到 `hx`，再右移一格到计数器首格；
* 每轮（消耗一个计数器格 `hw → hm`）：在右端空白写**一个** `ho` 拷贝；再左行回模板，
  把模板上最左一个未标记 `hw` 标成 `hy`，右行穿过 `hy`/计数器/拷贝到右端再写一个 `ho`；
  如此重复到模板全部 `hy`（共 `a-1` 个标记 + 起始那 1 个拷贝 = `a` 个拷贝/轮）；
* 一轮收尾：`hy → hw` 归零（状态 8），回计数器首格；计数器吃完（读到 `ho`）转收尾；
* 收尾：左行把模板/分隔符/计数器全部改写成 `hz`，右行把 `ho` 全部改写成 `hw`，
  反向走回块首（块首 = 前缀之后的第一个 `hw`），接受。

## 步数（如实，二次方量级）

`a, b ≥ 1` 时总步数 `mulSteps a b = (a+1) + loop b + final`（`loop` 是显式递归，
每轮 `a²`+`ab` 量级 → 全体 `O((a*b)^2)`）。见 §8 的 `mulSteps` 与 `mulU_run` 里的分段账。

## 判据

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound]`。
-/

namespace PvsNP
namespace MulU

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 0. 符号不等式（`ΓH = Fin 10`） -/

theorem hw_ne_hy : hw ≠ hy := by decide
theorem hy_ne_hz : hy ≠ hz := by decide
theorem hz_ne_hy : hz ≠ hy := hy_ne_hz.symm
theorem hy_ne_hx : hy ≠ hx := by decide
theorem hy_ne_hw : hy ≠ hw := hw_ne_hy.symm
theorem hy_ne_hm : hy ≠ hm := by decide
theorem hy_ne_ho : hy ≠ ho := by decide
theorem hy_ne_hs : hy ≠ hs := by decide
theorem hm_ne_hx : hm ≠ hx := by decide
theorem hm_ne_ho : hm ≠ ho := by decide
theorem hm_ne_hw : hm ≠ hw := by decide
theorem ho_ne_hx : ho ≠ hx := by decide
theorem ho_ne_hz : ho ≠ hz := by decide
theorem ho_ne_hs : ho ≠ hs := by decide
theorem ho_ne_hm : ho ≠ hm := by decide
theorem ho_ne_hw : ho ≠ hw := by decide
theorem hx_ne_hz : hx ≠ hz := by decide
theorem hx_ne_hw : hx ≠ hw := by decide
theorem hx_ne_hs : hx ≠ hs := by decide
theorem hx_ne_ho : hx ≠ ho := by decide
theorem hx_ne_hm : hx ≠ hm := by decide
theorem hx_ne_hy : hx ≠ hy := by decide
theorem hw_ne_hz : hw ≠ hz := by decide
theorem hs_ne_hz : hs ≠ hz := by decide
theorem hs_ne_hw : hs ≠ hw := by decide
theorem hs_ne_hy : hs ≠ hy := by decide
theorem hs_ne_hx : hs ≠ hx := by decide
theorem hs_ne_ho : hs ≠ ho := by decide
theorem hs_ne_hm : hs ≠ hm := by decide

/-! ## 1. 机器

状态表（`accept = 9`，`reject = 99`）：

| 状态 | 作用 |
|---|---|
| `0` | 起始：块首 `hw → hs`；`hx`（即 `a = 0`）走清零路；其余接受 |
| `1` | 右行过模板剩余 `hw`，撞 `hx` 右移 |
| `2` | 轮首判定：`hw` → 消耗一格开一轮；`ho` → 收尾；`hz`（`b = 0`）→ 清零路 |
| `3` | 右行过剩余计数器 `hw` 与拷贝 `ho`，撞空白写一个 `ho` |
| `4` | 左行（`ho/hw/hm/hx/hy` 全跨过），撞 `hs` 转 `5` |
| `5` | 模板扫：`hy` 跳过（右），`hw` 标 `hy` 转 `6`；撞 `hs` 说明标满 → `8` 归零相 |
| `6` | 右行（`hy/hx/hw/hm/ho`）到空白写 `ho`，回 `4` |
| `8` | `hy → hw` 归零，撞 `hx` 回轮首 `2` |
| `10` | 收尾左行：材料全改 `hz`（`ho` 留着），撞 `hs` 改 `hz` 转 `11` |
| `11` | 右行过 `hz` 找块首 `ho`，改 `hw` 转 `12` |
| `12` | `ho → hw` 右行，撞空白回头转 `13` |
| `13` | 左行过 `hw`，撞 `hz` 右移一格停在块首接受 |
| `20` | `b = 0` 清零路：左行全改 `hz`（留 `ho` 标记在右端），撞 `hs` 转 `21` |
| `21` | 右行过 `hz` 到 `ho` 标记，改 `hz` 接受 |
| `30` | `a = 0` 清零路：右行过 `hw` 全改 `hz`，撞空白接受 | -/

def mulU : TM ℕ ΓH where
  start := 0
  accept := 9
  reject := 99
  blank := hz
  inp := fun b => PvsNP.TranscodeU.c2h (some b)
  δ := fun q g =>
    match q with
    | 0 => if g = hw then (1, hs, Dir.stay)
           else if g = hx then (30, hz, Dir.right) else (9, g, Dir.stay)
    | 1 => if g = hw then (1, hw, Dir.right)
           else if g = hs then (1, hs, Dir.right)
           else if g = hx then (2, hx, Dir.right) else (9, g, Dir.stay)
    | 2 => if g = hw then (3, hm, Dir.right)
           else if g = ho then (10, ho, Dir.left)
           else if g = hz then (20, ho, Dir.left) else (9, g, Dir.stay)
    | 3 => if g = hw then (3, hw, Dir.right)
           else if g = ho then (3, ho, Dir.right)
           else if g = hz then (4, ho, Dir.right) else (9, g, Dir.stay)
    | 4 => if g = hs then (5, hs, Dir.stay) else (4, g, Dir.left)
    | 5 => if g = hs then (5, hs, Dir.right)
           else if g = hy then (5, hy, Dir.right)
           else if g = hw then (6, hy, Dir.right)
           else if g = hx then (7, hx, Dir.left) else (9, g, Dir.stay)
    | 7 => if g = hy then (7, hw, Dir.left)
           else if g = hs then (8, hs, Dir.right) else (9, g, Dir.stay)
    | 6 => if g = hz then (4, ho, Dir.right) else (6, g, Dir.right)
    | 8 => if g = hs then (8, hs, Dir.right)
           else if g = hy then (8, hw, Dir.right)
           else if g = hx then (8, hx, Dir.right)
           else if g = hm then (8, hm, Dir.right)
           else if g = hw then (2, hw, Dir.stay)
           else if g = ho then (2, ho, Dir.stay) else (9, g, Dir.stay)
    | 10 => if g = hs then (11, hz, Dir.right)
            else if g = ho then (10, ho, Dir.left) else (10, hz, Dir.left)
    | 11 => if g = hz then (11, hz, Dir.right)
            else if g = ho then (12, hw, Dir.right) else (9, g, Dir.stay)
    | 12 => if g = ho then (12, hw, Dir.right)
            else if g = hz then (13, hz, Dir.left) else (9, g, Dir.stay)
    | 13 => if g = hw then (13, hw, Dir.left)
            else if g = hz then (9, hz, Dir.right) else (9, g, Dir.stay)
    | 20 => if g = hs then (21, hz, Dir.right) else (20, hz, Dir.left)
    | 21 => if g = hz then (21, hz, Dir.right)
            else if g = ho then (9, hz, Dir.stay) else (9, g, Dir.stay)
    | 30 => if g = hw then (30, hz, Dir.right)
            else if g = hz then (9, hz, Dir.stay) else (9, g, Dir.stay)
    | _ => (9, g, Dir.stay)

/-! ## 2. 单步骨架 -/

theorem step_cfH (q : ℕ) (hq : q ≠ mulU.accept) (hq' : q ≠ mulU.reject)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    mulU.step (cfH q L (g :: R)) =
      (let r := mulU.δ q g; mulU.move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ mulU.halted (cfH q L (g :: R)) := by
    simp only [TM.halted, cfH]
    rintro (h | h)
    · exact hq h
    · exact hq' h
  rw [TM.step, if_neg hh]
  rfl

theorem run_one (c : Cfg ℕ ΓH) : mulU.run 1 c = mulU.step c := rfl

theorem step_left (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 99)
    (hd : mulU.δ q a = (q', a', Dir.left)) (b : ΓH) (L R : List ΓH) :
    mulU.step (cfH q (b :: L) (a :: R)) = cfH q' L (b :: a' :: R) := by
  have h : mulU.step (cfH q (b :: L) (a :: R))
      = (let r := mulU.δ q a; mulU.move r.1 (b :: L) r.2.1 R r.2.2) :=
    step_cfH q hq hq' (b :: L) a R
  rw [h, hd]; simp [TM.move, cfH]

theorem step_right_cons (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 99)
    (hd : mulU.δ q a = (q', a', Dir.right)) (b : ΓH) (L R : List ΓH) :
    mulU.step (cfH q L (a :: b :: R)) = cfH q' (a' :: L) (b :: R) := by
  have h : mulU.step (cfH q L (a :: b :: R))
      = (let r := mulU.δ q a; mulU.move r.1 L r.2.1 (b :: R) r.2.2) :=
    step_cfH q hq hq' L a (b :: R)
  rw [h, hd]; simp [TM.move, cfH]

theorem step_right_blank (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 99)
    (hd : mulU.δ q a = (q', a', Dir.right)) (L : List ΓH) :
    mulU.step (cfH q L [a]) = cfH q' (a' :: L) [] := by
  show mulU.step (cfH q L (a :: [])) = cfH q' (a' :: L) []
  have h : mulU.step (cfH q L (a :: []))
      = (let r := mulU.δ q a; mulU.move r.1 L r.2.1 [] r.2.2) :=
    step_cfH q hq hq' L a []
  rw [h, hd]; simp [TM.move, cfH, mulU]

/-- 右移一格（右带任意，空则撞新空白）—— 统一版，调用处不用再拆 `R`。 -/
theorem step_right (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 99)
    (hd : mulU.δ q a = (q', a', Dir.right)) (L R : List ΓH) :
    mulU.step (cfH q L (a :: R)) = cfH q' (a' :: L) R := by
  cases R with
  | nil => simpa using step_right_blank q q' a a' hq hq' hd L
  | cons b R' => simpa using step_right_cons q q' a a' hq hq' hd b L R'

/-- `cfH q L []` 与 `cfH q L [hz]` 是同一配置（尾部空白显式/隐式）。 -/
theorem cfH_blank_tail (q : ℕ) (L : List ΓH) :
    cfH q L ([] : List ΓH) = cfH q L ([hz] : List ΓH) := rfl

/-- 显式版 `List.cons_append` 反向：`x :: (l ++ l') = (x :: l) ++ l'`。 -/
theorem cons_app {x : ΓH} (l l' : List ΓH) : x :: (l ++ l') = (x :: l) ++ l' := rfl

theorem step_stay (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 9) (hq' : q ≠ 99)
    (hd : mulU.δ q a = (q', a', Dir.stay)) (L R : List ΓH) :
    mulU.step (cfH q L (a :: R)) = cfH q' L (a' :: R) := by
  have h : mulU.step (cfH q L (a :: R))
      = (let r := mulU.δ q a; mulU.move r.1 L r.2.1 R r.2.2) :=
    step_cfH q hq hq' L a R
  rw [h, hd]; simp [TM.move, cfH]

/-! ## 3. 转移表（逐条） -/

theorem d0_hw : mulU.δ 0 hw = (1, hs, Dir.stay) := by decide
theorem d0_hx : mulU.δ 0 hx = (30, hz, Dir.right) := by decide
theorem d0_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ hx) :
    mulU.δ 0 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all

theorem d1_hw : mulU.δ 1 hw = (1, hw, Dir.right) := by decide
theorem d1_hs : mulU.δ 1 hs = (1, hs, Dir.right) := by decide
theorem d1_hx : mulU.δ 1 hx = (2, hx, Dir.right) := by decide
theorem d1_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ hs) (h3 : g ≠ hx) :
    mulU.δ 1 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all

theorem d2_hw : mulU.δ 2 hw = (3, hm, Dir.right) := by decide
theorem d2_ho : mulU.δ 2 ho = (10, ho, Dir.left) := by decide
theorem d2_hz : mulU.δ 2 hz = (20, ho, Dir.left) := by decide
theorem d2_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ ho) (h3 : g ≠ hz) :
    mulU.δ 2 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all

theorem d3_hw : mulU.δ 3 hw = (3, hw, Dir.right) := by decide
theorem d3_ho : mulU.δ 3 ho = (3, ho, Dir.right) := by decide
theorem d3_hz : mulU.δ 3 hz = (4, ho, Dir.right) := by decide
theorem d3_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ ho) (h3 : g ≠ hz) :
    mulU.δ 3 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all

theorem d4_hs : mulU.δ 4 hs = (5, hs, Dir.stay) := by decide
theorem d4_other (g : ΓH) (h : g ≠ hs) : mulU.δ 4 g = (4, g, Dir.left) := by
  simp only [mulU]; split <;> simp_all

theorem d5_hs : mulU.δ 5 hs = (5, hs, Dir.right) := by decide
theorem d5_hy : mulU.δ 5 hy = (5, hy, Dir.right) := by decide
theorem d5_hw : mulU.δ 5 hw = (6, hy, Dir.right) := by decide
theorem d5_hx : mulU.δ 5 hx = (7, hx, Dir.left) := by decide
theorem d5_other (g : ΓH) (h1 : g ≠ hs) (h2 : g ≠ hy) (h3 : g ≠ hw) (h4 : g ≠ hx) :
    mulU.δ 5 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all

theorem d7_hy : mulU.δ 7 hy = (7, hw, Dir.left) := by decide
theorem d7_hs : mulU.δ 7 hs = (8, hs, Dir.right) := by decide
theorem d7_other (g : ΓH) (h1 : g ≠ hy) (h2 : g ≠ hs) :
    mulU.δ 7 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all



theorem d6_hz : mulU.δ 6 hz = (4, ho, Dir.right) := by decide
theorem d6_other (g : ΓH) (h : g ≠ hz) : mulU.δ 6 g = (6, g, Dir.right) := by
  simp only [mulU]; split <;> simp_all

theorem d8_hs : mulU.δ 8 hs = (8, hs, Dir.right) := by decide
theorem d8_hy : mulU.δ 8 hy = (8, hw, Dir.right) := by decide
theorem d8_hx : mulU.δ 8 hx = (8, hx, Dir.right) := by decide
theorem d8_hm : mulU.δ 8 hm = (8, hm, Dir.right) := by decide
theorem d8_hw : mulU.δ 8 hw = (2, hw, Dir.stay) := by decide
theorem d8_ho : mulU.δ 8 ho = (2, ho, Dir.stay) := by decide
theorem d8_other (g : ΓH) (h1 : g ≠ hs) (h2 : g ≠ hy) (h3 : g ≠ hx) (h4 : g ≠ hm) (h5 : g ≠ hw) (h6 : g ≠ ho) :
    mulU.δ 8 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all

theorem d10_hs : mulU.δ 10 hs = (11, hz, Dir.right) := by decide
theorem d10_ho : mulU.δ 10 ho = (10, ho, Dir.left) := by decide
theorem d10_other (g : ΓH) (h1 : g ≠ hs) (h2 : g ≠ ho) :
    mulU.δ 10 g = (10, hz, Dir.left) := by
  simp only [mulU]; split <;> simp_all

theorem d11_hz : mulU.δ 11 hz = (11, hz, Dir.right) := by decide
theorem d11_ho : mulU.δ 11 ho = (12, hw, Dir.right) := by decide
theorem d11_other (g : ΓH) (h1 : g ≠ hz) (h2 : g ≠ ho) :
    mulU.δ 11 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all

theorem d12_ho : mulU.δ 12 ho = (12, hw, Dir.right) := by decide
theorem d12_hz : mulU.δ 12 hz = (13, hz, Dir.left) := by decide
theorem d12_other (g : ΓH) (h1 : g ≠ ho) (h2 : g ≠ hz) :
    mulU.δ 12 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all

theorem d13_hw : mulU.δ 13 hw = (13, hw, Dir.left) := by decide
theorem d13_hz : mulU.δ 13 hz = (9, hz, Dir.right) := by decide
theorem d13_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ hz) :
    mulU.δ 13 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all

theorem d20_hs : mulU.δ 20 hs = (21, hz, Dir.right) := by decide
theorem d20_other (g : ΓH) (h : g ≠ hs) : mulU.δ 20 g = (20, hz, Dir.left) := by
  simp only [mulU]; split <;> simp_all

theorem d21_hz : mulU.δ 21 hz = (21, hz, Dir.right) := by decide
theorem d21_ho : mulU.δ 21 ho = (9, hz, Dir.stay) := by decide
theorem d21_other (g : ΓH) (h1 : g ≠ hz) (h2 : g ≠ ho) :
    mulU.δ 21 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all

theorem d30_hw : mulU.δ 30 hw = (30, hz, Dir.right) := by decide
theorem d30_hz : mulU.δ 30 hz = (9, hz, Dir.stay) := by decide
theorem d30_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ hz) :
    mulU.δ 30 g = (9, g, Dir.stay) := by
  simp only [mulU]; split <;> simp_all

/-! ## 4. 走路引理（右行/左行，可选逐格改写 `g ↦ f g`） -/

/-- 右行，走过 `l`（每格改写为 `f g`）、停在 `R` 首（`l` 走完）。 -/
theorem rwR_map (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 99) (f : ΓH → ΓH) :
    ∀ (l : List ΓH) (L R : List ΓH),
      (∀ g ∈ l, mulU.δ q g = (q, f g, Dir.right)) →
      mulU.run l.length (cfH q L (l ++ R)) = cfH q (l.reverse.map f ++ L) R
  | [], L, R, _ => by simp [TM.run]
  | x :: xs, L, R, hp => by
    show mulU.run xs.length (mulU.step (cfH q L ((x :: xs) ++ R)))
        = cfH q ((x :: xs).reverse.map f ++ L) R
    have hstep : mulU.step (cfH q L ((x :: xs) ++ R)) = cfH q (f x :: L) (xs ++ R) := by
      cases xs with
      | nil =>
        cases R with
        | nil => simpa using step_right_blank q q x (f x) hq hq' (hp x (by simp)) L
        | cons b R' => simpa using step_right_cons q q x (f x) hq hq' (hp x (by simp)) b L R'
      | cons y ys => simpa using step_right_cons q q x (f x) hq hq' (hp x (by simp)) y L (ys ++ R)
    rw [hstep, rwR_map q hq hq' f xs (f x :: L) R (fun g hg => hp g (by simp [hg]))]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

/-- 左行，走过 `x :: l`（每格改写为 `f g`）、停在 `b` 上。 -/
theorem rwL_map (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 99) (f : ΓH → ΓH) :
    ∀ (x : ΓH) (l : List ΓH) (b : ΓH) (L R : List ΓH),
      (∀ g ∈ (x :: l), mulU.δ q g = (q, f g, Dir.left)) →
      mulU.run (l.length + 1) (cfH q (l ++ b :: L) (x :: R))
        = cfH q L (b :: (x :: l).reverse.map f ++ R)
  | x, [], b, L, R, hp => by
    show mulU.run 1 (cfH q (b :: L) (x :: R)) = cfH q L (b :: [x].reverse.map f ++ R)
    rw [run_one, step_left q q x (f x) hq hq' (hp x (by simp)) b L R]
    simp
  | x, y :: l', b, L, R, hp => by
    show mulU.run (l'.length + 1) (mulU.step (cfH q ((y :: l') ++ b :: L) (x :: R)))
        = cfH q L (b :: (x :: y :: l').reverse.map f ++ R)
    have hstep : mulU.step (cfH q ((y :: l') ++ b :: L) (x :: R))
        = cfH q (l' ++ b :: L) (y :: f x :: R) := by
      simpa using step_left q q x (f x) hq hq' (hp x (by simp)) y (l' ++ b :: L) R
    rw [hstep, rwL_map q hq hq' f y l' b L (f x :: R) (fun g hg => hp g (by simp [hg]))]
    simp [List.reverse_cons, List.map_append, List.append_assoc]

/-- 右行「原样不动」停在 `b` 上。 -/
theorem walkR_to (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 99)
    (l : List ΓH) (b : ΓH) (L R : List ΓH)
    (h : ∀ g ∈ l, mulU.δ q g = (q, g, Dir.right)) :
    mulU.run l.length (cfH q L (l ++ b :: R)) = cfH q (l.reverse ++ L) (b :: R) := by
  have h' := rwR_map q hq hq' id l L (b :: R) (by
    intro g hg; rw [h g hg]; rfl)
  simpa using h'

/-- 右行「原样不动」停在右端空白。 -/
theorem walkR_blank (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 99)
    (l : List ΓH) (L : List ΓH)
    (h : ∀ g ∈ l, mulU.δ q g = (q, g, Dir.right)) :
    mulU.run l.length (cfH q L l) = cfH q (l.reverse ++ L) [] := by
  have h' := rwR_map q hq hq' id l L [] (by
    intro g hg; rw [h g hg]; rfl)
  simpa using h'

/-- 左行「原样不动」停在 `b` 上。 -/
theorem walkL_gen (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 99)
    (x : ΓH) (l : List ΓH) (b : ΓH) (L R : List ΓH)
    (h : ∀ g ∈ (x :: l), mulU.δ q g = (q, g, Dir.left)) :
    mulU.run (l.length + 1) (cfH q (l ++ b :: L) (x :: R))
      = cfH q L (b :: (x :: l).reverse ++ R) := by
  have h' := rwL_map q hq hq' id x l b L R (by
    intro g hg; rw [h g hg]; rfl)
  simpa using h'

/-- `replicate n x ++ (x :: l) = replicate (n+1) x ++ l`。 -/
theorem rep_cons_eq (n : ℕ) (x : ΓH) (l : List ΓH) :
    List.replicate n x ++ (x :: l) = List.replicate (n+1) x ++ l := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, ih, List.cons_append]

/-- 右行走过 `x^n`，停在后面那一格（`x` 每格「写回自己、右移」）。 -/
theorem walkR_rep (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 99) (x : ΓH)
    (hdx : mulU.δ q x = (q, x, Dir.right)) :
    ∀ (n : ℕ) (L R : List ΓH),
      mulU.run n (cfH q L (List.replicate n x ++ R))
        = cfH q (List.replicate n x ++ L) R
  | 0, L, R => by simp [TM.run]
  | (n+1), L, R => by
    rw [List.replicate_succ]
    show mulU.run n (mulU.step (cfH q L (x :: (List.replicate n x ++ R))))
        = cfH q (List.replicate (n+1) x ++ L) R
    rw [step_right q q x x hq hq' hdx L (List.replicate n x ++ R)]
    rw [walkR_rep q hq hq' x hdx n (x :: L) R, rep_cons_eq]

/-- 左行走过任意 `X`（每格写回自己、左移），停在 `X` 左边那一格 `b` 上（`stay`）。 -/
theorem walkL_all (q q' : ℕ) (hq : q ≠ 9) (hq' : q ≠ 99) (x : ΓH) :
    ∀ (X : List ΓH) (b : ΓH) (L R : List ΓH),
      (∀ g ∈ x :: X, mulU.δ q g = (q, g, Dir.left)) →
      mulU.δ q b = (q', b, Dir.stay) →
      mulU.run (X.length + 2) (cfH q (X ++ (b :: L)) (x :: R))
        = cfH q' L (b :: ((x :: X).reverse ++ R))
  | [], b, L, R, hp, hb => by
    show mulU.run 2 (cfH q ([] ++ (b :: L)) (x :: R)) = cfH q' L (b :: ([x].reverse ++ R))
    rw [show (2:ℕ) = 1 + 1 from rfl, TM.run_add, run_one, run_one, List.nil_append]
    rw [step_left q q x x hq hq' (hp x (by simp)) b L R]
    rw [step_stay q q' b b hq hq' hb L (x :: R)]
    simp
  | y :: X', b, L, R, hp, hb => by
    show mulU.run (X'.length + 2) (mulU.step (cfH q (y :: (X' ++ (b :: L))) (x :: R)))
        = cfH q' L (b :: ((x :: y :: X').reverse ++ R))
    rw [step_left q q x x hq hq' (hp x (by simp)) y (X' ++ (b :: L)) R]
    rw [walkL_all q q' hq hq' y X' b L (x :: R) (fun g hg => hp g (by simp [hg])) hb]
    rw [List.reverse_cons]
    simp [List.append_assoc]

/-- 三段 `run` 拆分。 -/
theorem run_three (a b c : ℕ) (c₀ : Cfg ℕ ΓH) :
    mulU.run (a + b + c) c₀ = mulU.run c (mulU.run b (mulU.run a c₀)) := by
  rw [TM.run_add, TM.run_add]

/-- `replicate m x = x :: replicate (m-1) x`（`m ≥ 1`）。 -/
theorem rep_succ₀ {m : ℕ} (hm : 1 ≤ m) (x : ΓH) :
    List.replicate m x = x :: List.replicate (m-1) x := by
  cases m with
  | zero => omega
  | succ j => rfl

/-! ## 5. 两个主不变式 -/

/-- 外层轮首：状态 2，读头在第一个未消耗计数器格；`k` 格已消耗，拷贝 `k*a` 个，
尾部一个显式空白。带子（左→右）= `L ++ hs ++ hw^{a-1} ++ hx ++ hm^k ++ hw^{b-k} ++ ho^{k*a} ++ hz`。 -/
def S (a b k : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  cfH 2 (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))
    (List.replicate (b-k) hw ++ (List.replicate (k*a) ho ++ [hz]))

/-- 内层轮内：状态 5，读头在第 0 格 `hs`；模板左起 `j` 格已标 `hy`，
计数器已消耗 `k+1` 格，拷贝 `k*a+1+j` 个。 -/
def E (a b k j : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  cfH 5 L (hs :: (List.replicate j hy
        ++ (List.replicate (a-1-j) hw
            ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
                      ++ (List.replicate (k*a+1+j) ho ++ [hz])))))))

/-! ## 6. 起始相：`hw^a ++ [hx] ++ hw^b` → `S a b 0`（`a+1` 步） -/

theorem phase0 (a b : ℕ) (L : List ΓH) (ha : 1 ≤ a) :
    mulU.run (a + 2)
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = S a b 0 L := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hshape : cfH 0 L (List.replicate (a'+1) hw ++ (hx :: (List.replicate b hw ++ [hz])))
      = cfH 0 L (hw :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ [hz])))) := by
    simp [List.replicate_succ]
  rw [hshape]
  rw [show a' + 1 + 2 = 1 + ((a' + 1) + 1) from by omega]
  rw [TM.run_add (m := 1), run_one]
  rw [step_stay 0 1 hw hs (by decide) (by decide) d0_hw L
        (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ [hz])))]
  rw [TM.run_add (m := a' + 1)]
  rw [show (hs :: (List.replicate a' hw ++ (hx :: (List.replicate b hw ++ [hz]))))
        = (hs :: List.replicate a' hw) ++ (hx :: (List.replicate b hw ++ [hz])) from rfl]
  rw [show a' + 1 = (hs :: List.replicate a' hw).length from by
        simp [List.length_replicate]]
  rw [rwR_map 1 (by decide) (by decide) id (hs :: List.replicate a' hw) L
        (hx :: (List.replicate b hw ++ [hz])) (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · rw [d1_hs]; rfl
          · rw [List.eq_of_mem_replicate hg', d1_hw]; rfl)]
  rw [List.map_id, List.reverse_cons, rev_rep, run_one]
  rw [show List.replicate a' hw ++ [hs] ++ L = List.replicate a' hw ++ hs :: L from by
        rw [List.append_assoc, List.singleton_append]]
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    rw [List.replicate_zero, List.nil_append]
    rw [step_right 1 2 hx hx (by decide) (by decide) d1_hx
          (List.replicate a' hw ++ hs :: L) ([hz] : List ΓH)]
    simp [S]
  · rw [rep_succ₀ hb hw]
    rw [step_right 1 2 hx hx (by decide) (by decide) d1_hx
          (List.replicate a' hw ++ hs :: L) ((hw :: List.replicate (b-1) hw) ++ [hz])]
    rw [S]
    simp only [Nat.sub_zero, Nat.zero_mul, List.replicate_zero, List.nil_append,
      List.append_nil, Nat.succ_sub_one]
    rw [rep_succ₀ hb hw, List.cons_append]


/-! ## 7. 内层循环：`E j → E (j+1)` -/

/-- 内层步左行要穿过的尾巴（不含头格 `ho`，也不含停点 `hs`）。 -/
def inTail (a b k j : ℕ) : List ΓH :=
  List.replicate (k*a+1+j) ho
    ++ (List.replicate (b-k-1) hw
        ++ (List.replicate (k+1) hm
            ++ (hx :: (List.replicate (a-1-j-1) hw ++ List.replicate (j+1) hy))))

/-- 内层一步的步数（显式分段和，按机器实际走的段序）。 -/
def innerSteps (a b k j : ℕ) : ℕ :=
  1 + ((j + 1) + ((a-1-j-1) + (1 + ((k+1) + ((b-k-1) + ((k*a+1+j)
    + (1 + (1 + ((inTail a b k j).length + 2)))))))))

theorem inner_step (a b k j : ℕ) (L : List ΓH) (hj2 : j + 2 ≤ a) (hbk : k + 1 ≤ b) :
    mulU.run (innerSteps a b k j) (E a b k j L) = E a b k (j+1) L := by
  have hj1 : 1 ≤ a - 1 - j := by omega
  have hj0 : a - 1 - (j+1) = a - 1 - j - 1 := by omega
  have hk1 : k*a + 1 + j + 1 = k*a + 1 + (j+1) := by omega
  simp only [E, innerSteps]
  rw [rep_succ₀ hj1 hw, List.cons_append]
  -- 段 1：状态 51 从 `hs` 右移进模板
  rw [TM.run_add (m := 1)]
  rw [run_one]
  trace_state
  rw [step_right 5 5 hs hs (by decide) (by decide) d5_hs L
        (List.replicate j hy
              ++ (hw :: (List.replicate (a-1-j-1) hw
                  ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
                        ++ (List.replicate (k*a+1+j) ho ++ [hz])))))))]
  -- 段 2：状态 5 跳过 `hy^j`，停在最左未标 `hw` 上
  rw [TM.run_add (m := j + 1)]
  rw [show j + 1 = (List.replicate j hy).length + 1 from by simp]
  rw [TM.run_add (m := (List.replicate j hy).length) (n := 1)]
  rw [rwR_map 5 (by decide) (by decide) id (List.replicate j hy) (hs :: L)
        (hw :: (List.replicate (a-1-j-1) hw
              ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
                    ++ (List.replicate (k*a+1+j) ho ++ [hz]))))))
        (by
          intro g hg
          rw [List.eq_of_mem_replicate hg, d5_hy]; rfl)]
  rw [List.map_id, rev_rep, run_one]
  -- 段 3：标记 `hw → hy`，右移
  rw [step_right 5 6 hw hy (by decide) (by decide) d5_hw
        (List.replicate j hy ++ (hs :: L))
        (List.replicate (a-1-j-1) hw
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
                ++ (List.replicate (k*a+1+j) ho ++ [hz])))))]
  -- 段 4：状态 6 右行过剩余模板
  rw [TM.run_add (m := a-1-j-1)]
  rw [walkR_rep 6 (by decide) (by decide) hw (d6_other hw (by decide)) (a-1-j-1)
        (hy :: (List.replicate j hy ++ (hs :: L)))
        (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
              ++ (List.replicate (k*a+1+j) ho ++ [hz]))))]
  -- 段 5：跨过 `hx`
  rw [TM.run_add (m := 1)]
  rw [run_one]
  rw [step_right 6 6 hx hx (by decide) (by decide) (d6_other hx (by decide))
        (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))
        (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
          ++ (List.replicate (k*a+1+j) ho ++ [hz])))]
  -- 段 6：过计数器已消耗段
  rw [TM.run_add (m := k+1)]
  rw [walkR_rep 6 (by decide) (by decide) hm (d6_other hm (by decide)) (k+1)
        (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))
        (List.replicate (b-k-1) hw ++ (List.replicate (k*a+1+j) ho ++ [hz]))]
  -- 段 7：过计数器未消耗段
  rw [TM.run_add (m := b-k-1)]
  rw [walkR_rep 6 (by decide) (by decide) hw (d6_other hw (by decide)) (b-k-1)
        (List.replicate (k+1) hm ++ (hx :: (List.replicate (a-1-j-1) hw
          ++ (hy :: (List.replicate j hy ++ (hs :: L))))))
        (List.replicate (k*a+1+j) ho ++ [hz])]
  -- 段 8：过拷贝段
  rw [TM.run_add (m := k*a+1+j)]
  rw [walkR_rep 6 (by decide) (by decide) ho (d6_other ho (by decide)) (k*a+1+j)
        (List.replicate (b-k-1) hw ++ (List.replicate (k+1) hm
          ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))))
        [hz]]
  -- 段 9：写拷贝 `ho`，右移一格
  rw [TM.run_add (m := 1)]
  rw [run_one]
  rw [step_right 6 4 hz ho (by decide) (by decide) d6_hz
        (List.replicate (k*a+1+j) ho ++ (List.replicate (b-k-1) hw
          ++ (List.replicate (k+1) hm
            ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))))
        []]
  -- 段 10：左移一格踩上最后一格拷贝
  rw [TM.run_add (m := 1)]
  rw [run_one]
  rw [cfH_blank_tail]
  rw [step_left 4 4 hz hz (by decide) (by decide) (d4_other hz (by decide)) ho
        (List.replicate (k*a+1+j) ho ++ (List.replicate (b-k-1) hw
          ++ (List.replicate (k+1) hm
            ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L)))))))) []]
  -- 段 11：状态 4 左行穿到尾，撞 `hs` 转 5
  rw [show (List.replicate (k*a+1+j) ho ++ (List.replicate (b-k-1) hw
          ++ (List.replicate (k+1) hm
            ++ (hx :: (List.replicate (a-1-j-1) hw ++ (hy :: (List.replicate j hy ++ (hs :: L))))))))
        = inTail a b k j ++ (hs :: L) from by
        simp only [inTail, List.append_assoc, List.cons_append, List.replicate_succ]]
  rw [walkL_all 4 5 (by decide) (by decide) ho (inTail a b k j) hs L [hz]
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact d4_other ho (by decide)
          rcases List.mem_append.mp hg with h | h
          · rw [List.eq_of_mem_replicate h]; exact d4_other ho (by decide)
          rcases List.mem_append.mp h with h | h
          · rw [List.eq_of_mem_replicate h]; exact d4_other hw (by decide)
          rcases List.mem_append.mp h with h | h
          · rw [List.eq_of_mem_replicate h]; exact d4_other hm (by decide)
          rcases List.mem_cons.mp h with rfl | h
          · exact d4_other hx (by decide)
          rcases List.mem_append.mp h with h | h
          · rw [List.eq_of_mem_replicate h]; exact d4_other hw (by decide)
          rw [List.eq_of_mem_replicate h]; exact d4_other hy (by decide))
        (d4_hs)]
  -- 收尾形状
  simp only [inTail, hj0, hk1, List.length_replicate, List.reverse_append, rev_rep,
    List.reverse_cons, List.reverse_singleton, List.append_assoc, List.cons_append,
    rep_cons_eq, List.append_nil, List.nil_append]

/-! ## 8. 内层链、归零相、一整轮 -/

/-- 内层链步数：从 `0` 到 `j`。 -/
def innerChain (a b k : ℕ) : ℕ → ℕ
  | 0 => 0
  | (j+1) => innerChain a b k j + innerSteps a b k j

theorem inner_aux (a b k : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    ∀ (j : ℕ), j ≤ a - 1 → mulU.run (innerChain a b k j) (E a b k 0 L) = E a b k j L
  | 0, _ => by simp [TM.run]
  | (j+1), hj => by
    have hj2 : j + 2 ≤ a := by omega
    rw [innerChain, TM.run_add]
    rw [inner_aux a b k L ha hbk j (by omega)]
    rw [inner_step a b k j L hj2 hbk]

/-- 整轮开头的左行尾巴（`preTail`）：`ho^{ka} ++ hw^{b-k-1} ++ hm^{k+1} ++ hx ++ hw^{a-1}`。 -/
def preTail (a b k : ℕ) : List ΓH :=
  List.replicate (k*a) ho
    ++ (List.replicate (b-k-1) hw
        ++ (List.replicate (k+1) hm ++ (hx :: List.replicate (a-1) hw)))

/-- 一轮之「走回模板」段的步数。 -/
def preSteps (a b k : ℕ) : ℕ :=
  1 + (((b-k-1) + ((k*a) + 1)) + (1 + ((preTail a b k).length + 2)))

/-- `S a b k → E a b k 0`：消耗一格计数器 + 写一个拷贝 + 走回 `hs`。 -/
theorem pre_walk (a b k : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    mulU.run (preSteps a b k) (S a b k L) = E a b k 0 L := by
  have hb1 : 1 ≤ b - k := by omega
  simp only [S, E, preSteps, preTail, Nat.sub_zero, Nat.add_zero]
  rw [rep_succ₀ hb1 hw, List.cons_append]
  -- (1) 状态 2：消耗一格计数器
  rw [TM.run_add (m := 1)]
  rw [run_one]
  rw [step_right 2 3 hw hm (by decide) (by decide) d2_hw
        (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))
        (List.replicate (b-k-1) hw ++ (List.replicate (k*a) ho ++ [hz]))]
  -- (2) 状态 3：右行过剩余计数器与拷贝
  rw [TM.run_add (m := b-k-1)]
  rw [walkR_rep 3 (by decide) (by decide) hw d3_hw (b-k-1)
        (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))
        (List.replicate (k*a) ho ++ [hz])]
  rw [TM.run_add (m := k*a)]
  rw [walkR_rep 3 (by decide) (by decide) ho d3_ho (k*a)
        (List.replicate (b-k-1) hw
          ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))))
        [hz]]
  -- 写第一个拷贝
  rw [run_one]
  rw [step_right 3 4 hz ho (by decide) (by decide) d3_hz
        (List.replicate (k*a) ho ++ (List.replicate (b-k-1) hw
          ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))))
        []]
  -- (3) 左移一格，再左行穿到尾
  rw [TM.run_add (m := 1)]
  rw [run_one]
  rw [cfH_blank_tail]
  rw [step_left 4 4 hz hz (by decide) (by decide) (d4_other hz (by decide)) ho
        (List.replicate (k*a) ho ++ (List.replicate (b-k-1) hw
          ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))))) []]
  rw [show (List.replicate (k*a) ho ++ (List.replicate (b-k-1) hw
          ++ (hm :: (List.replicate k hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L)))))))
        = preTail a b k ++ (hs :: L) from by
        simp only [preTail, List.append_assoc, List.cons_append, List.replicate_succ]]
  rw [walkL_all 4 5 (by decide) (by decide) ho (preTail a b k) hs L [hz]
        (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact d4_other ho (by decide)
          rcases List.mem_append.mp hg with h | h
          · rw [List.eq_of_mem_replicate h]; exact d4_other ho (by decide)
          rcases List.mem_append.mp h with h | h
          · rw [List.eq_of_mem_replicate h]; exact d4_other hw (by decide)
          rcases List.mem_append.mp h with h | h
          · rw [List.eq_of_mem_replicate h]; exact d4_other hm (by decide)
          rcases List.mem_cons.mp h with rfl | h
          · exact d4_other hx (by decide)
          rw [List.eq_of_mem_replicate h]; exact d4_other hw (by decide))
        (d4_hs)]
  -- 收尾形状
  simp only [preTail, List.length_replicate, List.reverse_append, rev_rep, List.reverse_cons,
    List.reverse_singleton, List.append_assoc, List.cons_append, rep_cons_eq, List.append_nil,
    List.nil_append, List.replicate_zero]

/-- 归零相步数：`E (a-1) → S (k+1)`（三段：5→7、7→8、8→2）。 -/
def resetSteps (a k : ℕ) : ℕ :=
  (1 + ((a-1) + 1)) + (((a-2) + 2) + (1 + ((a-1) + (1 + ((k+1) + 1)))))

theorem reset_step (a b k : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    mulU.run (resetSteps a k) (E a b k (a-1) L) = S a b (k+1) L := by
  have ha1 : a - 1 - (a-1) = 0 := by omega
  have hka : k*a + 1 + (a-1) = (k+1)*a := by rw [Nat.succ_mul]; omega
  have hb1 : a*(k+1) = (k+1)*a := Nat.mul_comm _ _
  simp only [E, resetSteps, S, ha1, Nat.zero_add, List.replicate_zero, List.nil_append,
    hka, Nat.sub_zero, Nat.add_zero]
  -- 段 1：5 过 `hy^{a-1}`，撞 `hx` 转 7
  rw [TM.run_add (m := 1)]
  rw [run_one]
  rw [step_right 5 5 hs hs (by decide) (by decide) d5_hs L
        (List.replicate (a-1) hy
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
                ++ (List.replicate ((k+1)*a) ho ++ [hz])))))]
  rw [TM.run_add (m := a-1)]
  rw [walkR_rep 5 (by decide) (by decide) hy d5_hy (a-1) (hs :: L)
        (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
              ++ (List.replicate ((k+1)*a) ho ++ [hz]))))]
  rw [run_one]
  rw [step_right 5 7 hx hx (by decide) (by decide) d5_hx
        (List.replicate (a-1) hy ++ (hs :: L))
        (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
          ++ (List.replicate ((k+1)*a) ho ++ [hz])))]
  -- 段 2：状态 7 左行 `hy → hw`，撞 `hs` 转 8
  rw [TM.run_add (m := (a-2) + 2)]
  rw [show (a-2) + 2 = (List.replicate (a-2) hy).length + 2 from by simp]
  rw [walkL_all 7 8 (by decide) (by decide) hy (List.replicate (a-2) hy) hs L
        (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
              ++ (List.replicate ((k+1)*a) ho ++ [hz]))))
        (by
          intro g hg
          rw [List.eq_of_mem_replicate hg]; exact d7_hy)
        (d7_hs)]
  -- 段 3：状态 8 归零、过 `hx`、过 `hm`
  rw [TM.run_add (m := 1)]
  rw [run_one]
  rw [step_right 8 8 hs hs (by decide) (by decide) d8_hs L
        (List.replicate (a-1) hy
          ++ (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
                ++ (List.replicate ((k+1)*a) ho ++ [hz])))))]
  rw [TM.run_add (m := a-1)]
  rw [walkR_rep 8 (by decide) (by decide) hy d8_hy (a-1) (hs :: L)
        (hx :: (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
              ++ (List.replicate ((k+1)*a) ho ++ [hz]))))]
  rw [TM.run_add (m := 1)]
  rw [run_one]
  rw [step_right 8 8 hx hx (by decide) (by decide) d8_hx
        (List.replicate (a-1) hw ++ (hs :: L))
        (List.replicate (k+1) hm ++ (List.replicate (b-k-1) hw
          ++ (List.replicate ((k+1)*a) ho ++ [hz])))]
  rw [TM.run_add (m := k+1)]
  rw [walkR_rep 8 (by decide) (by decide) hm d8_hm (k+1)
        (hx :: (List.replicate (a-1) hw ++ (hs :: L)))
        (List.replicate (b-k-1) hw ++ (List.replicate ((k+1)*a) ho ++ [hz]))]
  rw [run_one]
  rcases Nat.eq_zero_or_pos (b-k-1) with hbk0 | hbk0
  · rw [hbk0, List.replicate_zero, List.nil_append]
    rw [step_stay 8 2 ho ho (by decide) (by decide) d8_ho
          (List.replicate (k+1) hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))
          (List.replicate ((k+1)*a) ho ++ [hz])]
  · rw [show b - (k+1) = b - k - 1 from by omega]
    rw [rep_succ₀ hbk0 hw]
    rw [step_stay 8 2 hw hw (by decide) (by decide) d8_hw
          (List.replicate (k+1) hm ++ (hx :: (List.replicate (a-1) hw ++ (hs :: L))))
          (hw :: (List.replicate (b-k-1-1) hw ++ (List.replicate ((k+1)*a) ho ++ [hz])))]
    rw [cons_app]


/-! ## 9. 一圈 = pre + 内层链 + 归零（`S k → S (k+1)`） -/

/-- 一整轮步数。 -/
def roundSteps (a b k : ℕ) : ℕ := preSteps a b k + (innerChain a b k (a-1) + resetSteps a k)

theorem round_step (a b k : ℕ) (L : List ΓH) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    mulU.run (roundSteps a b k) (S a b k L) = S a b (k+1) L := by
  rw [roundSteps, TM.run_add, pre_walk a b k L ha hbk, TM.run_add,
    inner_aux a b k L ha hbk (a-1) (by omega), reset_step a b k L ha hbk]

/-- 多轮链步数。 -/
def loopChain (a b k : ℕ) : ℕ → ℕ
  | 0 => 0
  | (j+1) => loopChain a b k j + roundSteps a b (k+j)

theorem loop_aux (a b k : ℕ) (L : List ΓH) (ha : 1 ≤ a) :
    ∀ (j : ℕ), k + j ≤ b → mulU.run (loopChain a b k j) (S a b k L) = S a b (k+j) L
  | 0, _ => by simp [TM.run]
  | (j+1), hj => by
    have hbk : k + j + 1 ≤ b := by omega
    rw [loopChain, TM.run_add, loop_aux a b k L ha j (by omega), round_step a b (k+j) L ha hbk]
    rw [show k + (j+1) = k + j + 1 from by omega]

/-! ## 10. 小实例 `decide` 自检（实例层跑机器，不走定理） -/

-- 起始相：`hw hx hw hz` → `S 1 1 0`
example : mulU.run (1 + 2) (cfH 0 [] (List.replicate 1 hw ++ (hx :: (List.replicate 1 hw ++ [hz]))))
    = S 1 1 0 [] := phase0 1 1 [] (by decide)

-- 一轮：`S 1 1 0` → `S 1 1 1`（a=1,b=1）
example : mulU.run (roundSteps 1 1 0) (S 1 1 0 []) = S 1 1 1 [] := round_step 1 1 0 [] (by decide) (by decide)

-- 两轮：`S 1 2 0` → `S 1 2 2`（a=1,b=2）
example : mulU.run (loopChain 1 2 0 2) (S 1 2 0 []) = S 1 2 2 [] := loop_aux 1 2 0 [] (by decide) 2 (by decide)

-- 一轮 a=2,b=3：机器实跑（`decide`）应回到状态 2 且计数器只消耗一格
example : (mulU.run (roundSteps 2 3 0) (S 2 3 0 [])).state = 2 := by
  rw [round_step 2 3 0 [] (by decide) (by decide)]; decide

end MulU
end PvsNP
