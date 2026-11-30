import PvsNP.UniversalStep6Stay
import PvsNP.UniversalStep6RightWire
import PvsNP.UniversalStep6LeftWire
import PvsNP.RunSafe

/-!
# L144 · `step6` 的两件横向活：沿途不停机（`hnh`）+ 总步数账（`K6`）

**纯搬运 + 算术**，不碰任何待证段、不加新数学。

本文件交付两件东西：

* **§1–§2 `hnh`（沿途不停机）**：`step6_no_halt` —— 按 `step6` 的分支枚举
  （`dir = stay / right / left`）把三支各自的「本支沿途不停机」捏成**一条**，
  供总装时一次性派发。三支的具体义务在 §2 用真实机器写成 `Prop`。
* **§3 总步数账 `K6steps`**：三支的**步数**（`stay : 7w+5`、`right/left : 2|bs|+m+7`）
  汇总成一个函数，并给出真界 `≤ 14d+11`（`m ≤ 12w+4`）；同时**证否**「步数也压到
  `11d+25`」——那 `11d+25` 是**状态**账 `K6b`（修正 `+2` 后）的界，**不是步数**。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivStep6Budget

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivStep6
open PvsNP.UnivAnchorWire
open PvsNP.UnivStep6Stay
open PvsNP.UnivStep6RightWire
open PvsNP.UnivStep6LeftWire

/-! ## §1 分支枚举 + 统一派发器 -/

/-- `step6` 走的三个方向。 -/
inductive Step6Dir where
  | stay
  | right
  | left
  deriving DecidableEq, Repr

/-- 派发器：给定 `dir`，选出对应那支的「沿途不停机」命题。 -/
def step6NoHalt (dir : Step6Dir) (Pstay Pright Pleft : Prop) : Prop :=
  match dir with
  | .stay => Pstay
  | .right => Pright
  | .left => Pleft

/-- **★ `step6_no_halt`**：三支各自的「本支沿途不停机」⇒ 按 `dir` 派发成**一条**。
总装时改 `dir` 一个参数即可（三支的 `Prop` 用 §2 的真实形状填）。 -/
theorem step6_no_halt (dir : Step6Dir) (Pstay Pright Pleft : Prop)
    (hstay : Pstay) (hright : Pright) (hleft : Pleft) :
    step6NoHalt dir Pstay Pright Pleft := by
  cases dir with
  | stay  => exact hstay
  | right => exact hright
  | left  => exact hleft

/-! ## §2 三支的真实义务（`Prop` 定义，形状抄自各支 `_run` 的入口/步数）

⚠️ 这三条是**义务**（还没人证）——见 `NOTES_L144_HNH.md` §2：每支的真正缺口是
**各段自己的计数不停机引理**（移位 / 重编码 / 回锚 / 引擎相）。本文件只把它们写成
可被总装直接喂的形状，**不假装证了**。 -/

/-- **stay 支义务**：`ea6 U w` 从 `⟨inl c₀.state, c₀.left, c₀.head, c₀.right⟩` 出发，
`7w+3+2` 步**全程不停**（末步才落 `inr 1` 接受态）。 -/
def StayNoHalt {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ)
    (c₀ : Cfg (DSt k) Sym6) : Prop :=
  ∀ j, j < 7 * w + 3 + 2 →
    ¬ (ea6 U w).halted
      ((ea6 U w).run j ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩)

/-- **右支义务**：`rw6 w` 跑 `(2|bs|+4)+1+m+1+1` 步全程不停。 -/
def RightNoHalt (w m : ℕ) (b : Sym6) (bs rest p0 : List Sym6) : Prop :=
  ∀ j, j < (2 * bs.length + 4) + 1 + m + 1 + 1 →
    ¬ (rw6 w).halted
      ((rw6 w).run j
        ⟨Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)),
          bs ++ (mkA :: rest), b, mkB :: p0⟩)

/-- **左支义务**：`lw6 w` 跑 `(2|bs|+4)+1+m+1+1` 步全程不停。 -/
def LeftNoHalt (w m : ℕ) (b : Sym6) (bs rest p0 : List Sym6) : Prop :=
  ∀ j, j < (2 * bs.length + 4) + 1 + m + 1 + 1 →
    ¬ (lw6 w).halted
      ((lw6 w).run j
        ⟨Sum.inl (Sum.inl (⟨0, by omega⟩ : Fin 10)),
          mkA :: p0, b, bs ++ (mkB :: rest)⟩)

/-- **★ 真实形状版 `step6_no_halt`**：三支义务（§2）⇒ 按 `dir` 派发。
这就是总装可**一次性**调用的那条。 -/
theorem step6_no_halt_concrete (dir : Step6Dir) {k : ℕ} (U : TM (Fin k) (Fin 3))
    (w m : ℕ) (c₀ : Cfg (DSt k) Sym6)
    (b : Sym6) (bs rest p0 : List Sym6)
    (hstay : StayNoHalt U w c₀) (hright : RightNoHalt w m b bs rest p0)
    (hleft : LeftNoHalt w m b bs rest p0) :
    step6NoHalt dir (StayNoHalt U w c₀) (RightNoHalt w m b bs rest p0)
      (LeftNoHalt w m b bs rest p0) :=
  step6_no_halt dir _ _ _ hstay hright hleft

/-! ## §3 总步数账 `K6steps`

三支的**步数**（抄自 `stayBranch_steps` / `rw6_steps` / `lw6_steps`）：

* stay  `7w+3+2 = 7w+5`；
* right `(2|bs|+4)+1+m+1+1 = 2|bs|+m+7`；
* left  同 right（`2|bs|+m+7`）。

注意：这些是 **time**（跑多少步），不是 `K6b` 的 **state**（占多少状态）。两者不可混。 -/

/-- 总步数函数（`L = |bs|`）：stay `7w+5`；right/left `2L+m+7`。 -/
def K6steps (dir : Step6Dir) (w L m : ℕ) : ℕ :=
  match dir with
  | .stay => 7 * w + 5
  | .right => 2 * L + m + 7
  | .left => 2 * L + m + 7

/-- 与各支 `_steps` 恒等（stay：`7w+5 = 7w+3+2`）。 -/
theorem K6steps_stay_eq (w L m : ℕ) : K6steps .stay w L m = 7 * w + 3 + 2 := by
  show 7 * w + 5 = 7 * w + 3 + 2
  omega

/-- 与 `rw6_steps` 恒等：`2L+m+7 = (2L+4)+1+m+1+1`。 -/
theorem K6steps_right_eq (w L m : ℕ) :
    K6steps .right w L m = (2 * L + 4) + 1 + m + 1 + 1 := by
  show 2 * L + m + 7 = (2 * L + 4) + 1 + m + 1 + 1
  omega

/-- 与 `lw6_steps` 恒等。 -/
theorem K6steps_left_eq (w L m : ℕ) :
    K6steps .left w L m = (2 * L + 4) + 1 + m + 1 + 1 := by
  show 2 * L + m + 7 = (2 * L + 4) + 1 + m + 1 + 1
  omega

/-- stay 支：`w ≤ d ⇒ 7w+5 ≤ 7d+5`。 -/
theorem K6steps_stay_le (w L m d : ℕ) (hw : w ≤ d) :
    K6steps .stay w L m ≤ 7 * d + 5 := by
  show 7 * w + 5 ≤ 7 * d + 5
  omega

/-- 右支：`L ≤ d ⇒ 2L+m+7 ≤ 2d+m+7`。 -/
theorem K6steps_right_le (w L m d : ℕ) (hL : L ≤ d) :
    K6steps .right w L m ≤ 2 * d + m + 7 := by
  show 2 * L + m + 7 ≤ 2 * d + m + 7
  omega

/-- 左支：同右支。 -/
theorem K6steps_left_le (w L m d : ℕ) (hL : L ≤ d) :
    K6steps .left w L m ≤ 2 * d + m + 7 := by
  show 2 * L + m + 7 ≤ 2 * d + m + 7
  omega

/-- **★ 总步数真界**：`w ≤ d`、`|bs| = L ≤ d`、重编码 `m ≤ 12w+4`（`symRecode_run` 的真实步数）
⇒ **任一支** `K6steps ≤ 14d + 11`。（stay 只需 `w ≤ d`；right/left 用上 `m` 的界。） -/
theorem K6steps_le (dir : Step6Dir) (w L m d : ℕ)
    (hw : w ≤ d) (hL : L ≤ d) (hm : m ≤ 12 * w + 4) :
    K6steps dir w L m ≤ 14 * d + 11 := by
  cases dir with
  | stay  => show 7 * w + 5 ≤ 14 * d + 11; omega
  | right => show 2 * L + m + 7 ≤ 14 * d + 11; omega
  | left  => show 2 * L + m + 7 ≤ 14 * d + 11; omega

/-- 反过来：右/左支要压到 `11d+25`，**必须** `m ≤ 9d+13`（步数意义上）。 -/
theorem K6steps_right_le_11d (w L m d : ℕ) (hL : L ≤ d) (hm : m ≤ 9 * d + 13) :
    K6steps .right w L m ≤ 11 * d + 25 := by
  show 2 * L + m + 7 ≤ 11 * d + 25
  omega

/-- **★ 关键否定**：按真实重编码步数 `m = 12w+4`（`w = L = d`），**步数**永远**达不到**
`11d+25`（`d ≥ 5` 时 `14d+11 > 11d+25`，差 `3d-14`）。⇒ `11d+25` 是**状态**账，不是步数账。 -/
theorem K6steps_not_11d (d : ℕ) (hd : 5 ≤ d) :
    ¬ (K6steps .right d d (12 * d + 4) ≤ 11 * d + 25) := by
  show ¬ (2 * d + (12 * d + 4) + 7 ≤ 11 * d + 25)
  omega

/-! ## §4 与 `K6b`（**状态**账）的对照：修正后的 `K6b + 2 ≤ 11d + 25`

`K6b`（L68）给移位段只留了 `8` 个状态，而移位段实际占 `Fin 10`（`K6b_shift10`，L135 机检）
⇒ 修正账 `K6b - 8 + 10 = K6b + 2`。这才是 `11d+25` 的来源——与上面的**步数** `K6steps`
是两个量，别混。 -/

/-- **状态账修正**：`K6b + 2 ≤ 11d + 25`（`k, w ≤ d`），即 `K6b_shift10` 的 `+2` 版本。 -/
theorem K6b_corrected_le (k w d : ℕ) (hk : k ≤ d) (hw : w ≤ d) :
    K6b k w d + 2 ≤ 11 * d + 25 := by
  have h := K6b_shift10 k w d hk hw
  unfold K6b at h ⊢
  omega

end UnivStep6Budget
end PvsNP

#print axioms PvsNP.UnivStep6Budget.step6_no_halt
#print axioms PvsNP.UnivStep6Budget.step6_no_halt_concrete
#print axioms PvsNP.UnivStep6Budget.K6steps_le
#print axioms PvsNP.UnivStep6Budget.K6steps_not_11d
#print axioms PvsNP.UnivStep6Budget.K6b_corrected_le
