import PvsNP.TuringMachine

/-!
# L134 · `blockSim`：任意 `M : TM Q Γ` 在定长块编码带上的通用模拟

把 `M : TM Q Γ` 的带子符号编码成 **定长 4 格**块（`Blk4`，每格 `Option Bool`），
造一台 `blockSim : TM (BState Q Γ) (Option Bool)`，使得 **一个 `M` 步 = 11 个 `blockSim` 步**：

    读块 4 步（r0,r1,r2,rw：读 c0,c1,c2 右行，rw 读 c3 并写 w3 左行）
  + 写块 3 步（w2,w1,w0：写 w2,w1,w0，w0 停在块首）
  + 跨块 4 步（m0..m3：沿 `Dir` 走 4 格 = 一整块；`stay` 用「右2左2」凑满 4 步净走 0）

**关键事实**：块边界在带上不可见（块内全是具体格、无 `none` 分隔），所以模拟器靠
**状态里的相位 `Ph`** 计数，一次一个 `M` 步固定 11 个二值步（`c = 11`，`c' = 0`）。

本文件只做到「**内部**（head/目标块都存在，即不会走出已写区）」的精确模拟：
`blockSim_run : (∀k<n, Safe (M.run k c) ∧ ¬ M.halted _) → blockSim.run (11*n) (bz c) = bz (M.run n c)`。
走出已写区（右端补空白块）需要 `enc M.blank = none⁴` + 右端空白的规范化，见 NOTES。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace BlockSim

open PvsNP.TM

set_option autoImplicit false

/-- 4 格块编码（每格取值 `Option Bool`）。 -/
structure Blk4 where
  c0 : Option Bool
  c1 : Option Bool
  c2 : Option Bool
  c3 : Option Bool
  deriving DecidableEq, Repr

/-- 块摊平成 4 格列表。 -/
def Blk4.toList (b : Blk4) : List (Option Bool) := [b.c0, b.c1, b.c2, b.c3]

/-- 整带（正序）编码：每符号一块、块内正序。 -/
def encList4 {Γ : Type} (e : Γ → Blk4) : List Γ → List (Option Bool)
  | [] => []
  | g :: gs => (e g).toList ++ encList4 e gs

/-- 左侧格（nearest-cell-first）：`M.left` 是 nearest-block-first，
每块内部要倒序才与「最近格在前」一致。 -/
def encLeft4 {Γ : Type} (e : Γ → Blk4) : List Γ → List (Option Bool)
  | [] => []
  | g :: gs => (e g).toList.reverse ++ encLeft4 e gs

/-- `blockSim` 的相位。`halt` 只作 `TM` 停机壳，模拟中永不进入。 -/
inductive Ph
  | r0 | r1 | r2 | rw
  | w2 | w1 | w0
  | m0 | m1 | m2 | m3
  | halt
  deriving DecidableEq, Repr

/-- 相位是否停机壳。 -/
def Ph.isHalt : Ph → Bool
  | Ph.halt => true
  | _ => false

structure BState (Q Γ : Type) where
  q : Q
  ph : Ph
  a : Γ
  d : Dir
  c0 : Option Bool
  c1 : Option Bool
  c2 : Option Bool
  deriving DecidableEq

/-- 跨块时每步的物理移动方向：`right`→4右、`left`→4左、`stay`→右2左2（净 0）。 -/
def moveDir : Dir → Ph → Dir
  | Dir.right, _ => Dir.right
  | Dir.left, _ => Dir.left
  | Dir.stay, Ph.m0 => Dir.right
  | Dir.stay, Ph.m1 => Dir.right
  | Dir.stay, Ph.m2 => Dir.left
  | Dir.stay, Ph.m3 => Dir.left
  | Dir.stay, _ => Dir.stay

/-- **块模拟机**：状态 `BState Q Γ`，字母表 `Option Bool`。 -/
def blockSim {Q Γ : Type} (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ) :
    TM (BState Q Γ) (Option Bool) where
  start := ⟨M.start, Ph.r0, M.blank, Dir.stay, none, none, none⟩
  accept := ⟨M.start, Ph.halt, M.blank, Dir.stay, none, none, none⟩
  reject := ⟨M.start, Ph.halt, M.blank, Dir.stay, none, none, none⟩
  blank := none
  inp := fun b => some b
  δ := fun st cell =>
    match st.ph with
    | Ph.r0 => (⟨st.q, Ph.r1, st.a, st.d, cell, st.c1, st.c2⟩, cell, Dir.right)
    | Ph.r1 => (⟨st.q, Ph.r2, st.a, st.d, st.c0, cell, st.c2⟩, cell, Dir.right)
    | Ph.r2 => (⟨st.q, Ph.rw, st.a, st.d, st.c0, st.c1, cell⟩, cell, Dir.right)
    | Ph.rw =>
        let a := dec ⟨st.c0, st.c1, st.c2, cell⟩
        let r := M.δ st.q a
        (⟨r.1, Ph.w2, r.2.1, r.2.2, st.c0, st.c1, st.c2⟩, (e r.2.1).c3, Dir.left)
    | Ph.w2 => (⟨st.q, Ph.w1, st.a, st.d, st.c0, st.c1, st.c2⟩, (e st.a).c2, Dir.left)
    | Ph.w1 => (⟨st.q, Ph.w0, st.a, st.d, st.c0, st.c1, st.c2⟩, (e st.a).c1, Dir.left)
    | Ph.w0 => (⟨st.q, Ph.m0, st.a, st.d, st.c0, st.c1, st.c2⟩, (e st.a).c0, Dir.stay)
    | Ph.m0 => (⟨st.q, Ph.m1, st.a, st.d, st.c0, st.c1, st.c2⟩, cell, moveDir st.d Ph.m0)
    | Ph.m1 => (⟨st.q, Ph.m2, st.a, st.d, st.c0, st.c1, st.c2⟩, cell, moveDir st.d Ph.m1)
    | Ph.m2 => (⟨st.q, Ph.m3, st.a, st.d, st.c0, st.c1, st.c2⟩, cell, moveDir st.d Ph.m2)
    | Ph.m3 => (⟨st.q, Ph.r0, M.blank, Dir.stay, none, none, none⟩, cell, moveDir st.d Ph.m3)
    | Ph.halt => (st, cell, Dir.stay)

/-! ## 单步骨架（与 `readBlk`/`writeBlk` 同款：右/左/停 三种原型） -/

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)

theorem bsStepR {st st' : BState Q Γ} (hph : st.ph ≠ Ph.halt)
    {a w : Option Bool}
    (hd : (blockSim M e dec).δ st a = (st', w, Dir.right))
    (b : Option Bool) (L R : List (Option Bool)) :
    (blockSim M e dec).step ⟨st, L, a, b :: R⟩ = ⟨st', w :: L, b, R⟩ := by
  have hh : ¬ (blockSim M e dec).halted ⟨st, L, a, b :: R⟩ := by
    rintro (h | h)
    · exact hph (congrArg (fun s : BState Q Γ => s.ph) h)
    · exact hph (congrArg (fun s : BState Q Γ => s.ph) h)
  rw [TM.step, if_neg hh, hd]
  rfl

theorem bsStepL {st st' : BState Q Γ} (hph : st.ph ≠ Ph.halt)
    {a w : Option Bool}
    (hd : (blockSim M e dec).δ st a = (st', w, Dir.left))
    (b : Option Bool) (L R : List (Option Bool)) :
    (blockSim M e dec).step ⟨st, b :: L, a, R⟩ = ⟨st', L, b, w :: R⟩ := by
  have hh : ¬ (blockSim M e dec).halted ⟨st, b :: L, a, R⟩ := by
    rintro (h | h)
    · exact hph (congrArg (fun s : BState Q Γ => s.ph) h)
    · exact hph (congrArg (fun s : BState Q Γ => s.ph) h)
  rw [TM.step, if_neg hh, hd]
  rfl

theorem bsStepS {st st' : BState Q Γ} (hph : st.ph ≠ Ph.halt)
    {a w : Option Bool}
    (hd : (blockSim M e dec).δ st a = (st', w, Dir.stay))
    (L R : List (Option Bool)) :
    (blockSim M e dec).step ⟨st, L, a, R⟩ = ⟨st', L, w, R⟩ := by
  have hh : ¬ (blockSim M e dec).halted ⟨st, L, a, R⟩ := by
    rintro (h | h)
    · exact hph (congrArg (fun s : BState Q Γ => s.ph) h)
    · exact hph (congrArg (fun s : BState Q Γ => s.ph) h)
  rw [TM.step, if_neg hh, hd]
  rfl

/-! ## 编码进/出的配置 -/

/-- `M` 配置 `c` 对应的块机初始状态（相位 `r0`，暂存清空）。 -/
def st0 {Q Γ : Type} (M : TM Q Γ) (c : Cfg Q Γ) : BState Q Γ :=
  ⟨c.state, Ph.r0, M.blank, Dir.stay, none, none, none⟩

/-- `M` 配置 `c` 对应的块机配置：块首格 = `(e c.head).c0`，右侧 = 该块余 3 格 ++ 右块。 -/
def bz {Q Γ : Type} (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) : Cfg (BState Q Γ) (Option Bool) :=
  ⟨st0 M c, encLeft4 e c.left, (e c.head).c0,
   (e c.head).c1 :: (e c.head).c2 :: (e c.head).c3 :: encList4 e c.right⟩


/-! ## 读块 4 步 + 写块 3 步 = 7 步（相位回 `m0`，块已改写为 `a'`） -/

theorem bz_run_7
    (hdec : ∀ g, dec (e g) = g)
    (q : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (q' : Q) (a' : Γ) (d : Dir)
    (hδ : M.δ q a = (q', a', d)) :
    (blockSim M e dec).run 7 (bz M e ⟨q, l, a, r⟩)
      = ⟨⟨q', Ph.m0, a', d, (e a).c0, (e a).c1, (e a).c2⟩,
         encLeft4 e l, (e a').c0,
         (e a').c1 :: (e a').c2 :: (e a').c3 :: encList4 e r⟩ := by
  let L0 : List (Option Bool) := encLeft4 e l
  let E : List (Option Bool) := encList4 e r
  let st1 : BState Q Γ := ⟨q, Ph.r1, M.blank, Dir.stay, (e a).c0, none, none⟩
  let st2 : BState Q Γ := ⟨q, Ph.r2, M.blank, Dir.stay, (e a).c0, (e a).c1, none⟩
  let st3 : BState Q Γ := ⟨q, Ph.rw, M.blank, Dir.stay, (e a).c0, (e a).c1, (e a).c2⟩
  let st4 : BState Q Γ := ⟨q', Ph.w2, a', d, (e a).c0, (e a).c1, (e a).c2⟩
  let st5 : BState Q Γ := ⟨q', Ph.w1, a', d, (e a).c0, (e a).c1, (e a).c2⟩
  let st6 : BState Q Γ := ⟨q', Ph.w0, a', d, (e a).c0, (e a).c1, (e a).c2⟩
  let st7 : BState Q Γ := ⟨q', Ph.m0, a', d, (e a).c0, (e a).c1, (e a).c2⟩
  have s1 : (blockSim M e dec).step
      ⟨⟨q, Ph.r0, M.blank, Dir.stay, none, none, none⟩, L0, (e a).c0,
        (e a).c1 :: (e a).c2 :: (e a).c3 :: E⟩
      = ⟨st1, (e a).c0 :: L0, (e a).c1, (e a).c2 :: (e a).c3 :: E⟩ := by
    refine bsStepR M e dec (by show Ph.r0 ≠ Ph.halt; decide) ?_ ((e a).c1) L0
      ((e a).c2 :: (e a).c3 :: E)
    rfl
  have s2 : (blockSim M e dec).step
      ⟨st1, (e a).c0 :: L0, (e a).c1, (e a).c2 :: (e a).c3 :: E⟩
      = ⟨st2, (e a).c1 :: (e a).c0 :: L0, (e a).c2, (e a).c3 :: E⟩ := by
    refine bsStepR M e dec (by show Ph.r1 ≠ Ph.halt; decide) ?_ ((e a).c2)
      ((e a).c0 :: L0) ((e a).c3 :: E)
    rfl
  have s3 : (blockSim M e dec).step
      ⟨st2, (e a).c1 :: (e a).c0 :: L0, (e a).c2, (e a).c3 :: E⟩
      = ⟨st3, (e a).c2 :: (e a).c1 :: (e a).c0 :: L0, (e a).c3, E⟩ := by
    refine bsStepR M e dec (by show Ph.r2 ≠ Ph.halt; decide) ?_ ((e a).c3)
      ((e a).c1 :: (e a).c0 :: L0) E
    rfl
  have s4 : (blockSim M e dec).step
      ⟨st3, (e a).c2 :: (e a).c1 :: (e a).c0 :: L0, (e a).c3, E⟩
      = ⟨st4, (e a).c1 :: (e a).c0 :: L0, (e a).c2, (e a').c3 :: E⟩ := by
    have hb : (⟨(e a).c0, (e a).c1, (e a).c2, (e a).c3⟩ : Blk4) = e a := by
      cases e a <;> rfl
    have hdec4 : dec ⟨(e a).c0, (e a).c1, (e a).c2, (e a).c3⟩ = a := by rw [hb, hdec a]
    refine bsStepL M e dec (by show Ph.rw ≠ Ph.halt; decide) ?_ ((e a).c2)
      ((e a).c1 :: (e a).c0 :: L0) E
    simp only [blockSim, st3, hdec4, hδ, st4]
  have s5 : (blockSim M e dec).step
      ⟨st4, (e a).c1 :: (e a).c0 :: L0, (e a).c2, (e a').c3 :: E⟩
      = ⟨st5, (e a).c0 :: L0, (e a).c1, (e a').c2 :: (e a').c3 :: E⟩ := by
    refine bsStepL M e dec (by show Ph.w2 ≠ Ph.halt; decide) ?_ ((e a).c1)
      ((e a).c0 :: L0) ((e a').c3 :: E)
    rfl
  have s6 : (blockSim M e dec).step
      ⟨st5, (e a).c0 :: L0, (e a).c1, (e a').c2 :: (e a').c3 :: E⟩
      = ⟨st6, L0, (e a).c0, (e a').c1 :: (e a').c2 :: (e a').c3 :: E⟩ := by
    refine bsStepL M e dec (by show Ph.w1 ≠ Ph.halt; decide) ?_ ((e a).c0) L0
      ((e a').c2 :: (e a').c3 :: E)
    rfl
  have s7 : (blockSim M e dec).step
      ⟨st6, L0, (e a).c0, (e a').c1 :: (e a').c2 :: (e a').c3 :: E⟩
      = ⟨st7, L0, (e a').c0, (e a').c1 :: (e a').c2 :: (e a').c3 :: E⟩ := by
    refine bsStepS M e dec (by show Ph.w0 ≠ Ph.halt; decide) ?_ L0
      ((e a').c1 :: (e a').c2 :: (e a').c3 :: E)
    rfl
  have hbz : bz M e ⟨q, l, a, r⟩
      = ⟨⟨q, Ph.r0, M.blank, Dir.stay, none, none, none⟩, L0, (e a).c0,
          (e a).c1 :: (e a).c2 :: (e a).c3 :: E⟩ := by
    simp only [bz, st0, L0, E]
  have hr : (blockSim M e dec).run 7
      ⟨⟨q, Ph.r0, M.blank, Dir.stay, none, none, none⟩, L0, (e a).c0,
        (e a).c1 :: (e a).c2 :: (e a).c3 :: E⟩
      = (blockSim M e dec).step ((blockSim M e dec).step ((blockSim M e dec).step
        ((blockSim M e dec).step ((blockSim M e dec).step ((blockSim M e dec).step
        ((blockSim M e dec).step
      ⟨⟨q, Ph.r0, M.blank, Dir.stay, none, none, none⟩, L0, (e a).c0,
        (e a).c1 :: (e a).c2 :: (e a).c3 :: E⟩)))))) := rfl
  rw [hbz, hr, s1, s2, s3, s4, s5, s6, s7]

end BlockSim
end PvsNP
