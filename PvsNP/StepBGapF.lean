import PvsNP.StepBFree

/-!
# T3 · 缺件 F 的验伪：`bridge3` 出口右文**不是**阶段 9 的入口（缺的是整个目标格）

`NOTES_T3_link_plan.md` §6 把「缺件 F」记成「写状态的第二种 `copyRun`」。这一块的规矩是
**先怀疑缺口是不是假的**，所以本文件不造机，只把「接不上」这句话变成定理。

两端（都是 `#eval` 真跑核对过的形状，见 `scratch/probe_gapF.lean`）：

* `bridge3`（`GapBridge3.bridge3_run_safe`）出口右文 = `b3Right`：
  `w^.. ++ A ++ z :: o^(k₁+1) ++ z :: o^(k₂+1) ++ z :: o^(k₃+1) ++ z :: R`
  （**表残余**：源段原样留着，中间是 `z`，段与段之间没有 `s`）；
* 阶段 9（`StepMove.moveRight`，即 `tail3_run` 的入口）要的右文 = `StepB.tail9`：
  `w^npad ++ o^(u+1) ++ z :: w^pad2 ++ s :: encU kk ++ R'`
  （**格区入口**：本格填充 + 终止符 `z` + 目标格 `w^pad2 s` + 新状态源段 `encU kk`）。

三条结论：

* **`b3Right_ne_tail9`**：`A = []`（本仓库装配实际用的那支，见 `Link7.link_run`）时，
  **没有任何** `npad, u, pad2, kk, R'` 能让两者相等 ⇒ 缺口 (a)（「其实能接」）被否证；
* **`b3RightNoZ_ne_tail9`**：就算把多出来的那个 `z` 删掉，仍然**不可能**相等
  ⇒ 缺口 (b)（「差一个标记 / 一格，便宜小机就能补」）也被否证——差的不是一格，
  是整个目标格 `w^pad2 s`（外加其后的 `encU kk` 源格）；
* 所以缺口 F 属 **(c) 类**：要么造格（TM 不能插入，且表残余必须保留），要么新写一台
  「按 `bridge3` 布局、往左侧 `s` 分隔槽里写 `x`+`w` 填充」的写状态机（估价 200–260 行）。

判据：零 sorry、零新 axiom（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace StepB

open PvsNP Lookup

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-! ## 1. 形状解包器：数一串同符号前缀 -/

/-- `takeRun a l = (l 开头连续 `a` 的个数, 剩下的)`。纯结构递归，用来逐段解包形状。 -/
def takeRun (a : ΓL) : List ΓL → ℕ × List ΓL
  | [] => (0, [])
  | c :: l => if c = a then ((takeRun a l).1 + 1, (takeRun a l).2) else (0, c :: l)

theorem takeRun_cons_ne (a c : ΓL) (l : List ΓL) (h : c ≠ a) :
    takeRun a (c :: l) = (0, c :: l) := by
  simp [takeRun, h]

theorem takeRun_cons_eq (a : ΓL) (l : List ΓL) :
    takeRun a (a :: l) = ((takeRun a l).1 + 1, (takeRun a l).2) := by
  simp [takeRun]

/-- 开头就不是 `a`：一个都不吃。 -/
theorem takeRun_of_head_ne (a : ΓL) (l : List ΓL) (h : l.head? ≠ some a) :
    takeRun a l = (0, l) := by
  cases l with
  | nil => rfl
  | cons c r =>
    have hc : c ≠ a := fun hca => h (by simp [hca])
    exact takeRun_cons_ne a c r hc

/-- `a^n ++ Y`（`Y` 开头不是 `a`）会被吃成 `(n, Y)`。 -/
theorem takeRun_rep_prefix (a : ΓL) (n : ℕ) (Y : List ΓL) (hY : Y.head? ≠ some a) :
    takeRun a (List.replicate n a ++ Y) = (n, Y) := by
  induction n with
  | zero => simpa using takeRun_of_head_ne a Y hY
  | succ n ih =>
    have h : List.replicate (n + 1) a ++ Y = a :: (List.replicate n a ++ Y) := by
      rw [List.replicate_succ, List.cons_append]
    rw [h, takeRun_cons_eq, ih]

/-! ## 2. 两端的逐字形状 -/

/-- `bridge3_run_safe` 出口右文（逐字抄，`P₁ = P`、`k₁ k₂ k₃`、表前缀 `A`、尾部 `R`）。 -/
def b3Right (P k1 k2 k3 : ℕ) (A R : List ΓL) : List ΓL :=
  List.replicate (P - (k1 + 1) - 1 - (k2 + 1) - 1 - (k3 + 1) - 1) w ++
    (A ++ z :: (List.replicate (k1 + 1) o ++ z :: List.replicate (k2 + 1) o)) ++
      z :: (List.replicate (k3 + 1) o ++ z :: R)

/-- `b3Right` 在 `A = []` 时的样子（把那个 `[] ++` 收掉）。 -/
def b3Rest (k1 k2 k3 : ℕ) (R : List ΓL) : List ΓL :=
  z :: (List.replicate (k1 + 1) o ++ z :: List.replicate (k2 + 1) o) ++
    z :: (List.replicate (k3 + 1) o ++ z :: R)

/-- 「把多出来的那个 `z` 删掉」之后的假想形状（**不是**任何机器的出口，只用于否证 (b)）。 -/
def b3RightNoZ (P k1 k2 k3 : ℕ) (R : List ΓL) : List ΓL :=
  List.replicate (P - (k1 + 1) - 1 - (k2 + 1) - 1 - (k3 + 1) - 1) w ++
    List.replicate (k1 + 1) o ++ z ::
      (List.replicate (k2 + 1) o ++ z :: (List.replicate (k3 + 1) o ++ z :: R))

/-- `tail9` 除掉 `w^npad` 前缀之后的形状（= 阶段 9 入口的「非 `w` 部分」）。 -/
def tail9Rest (_npad u pad2 kk : ℕ) (R' : List ΓL) : List ΓL :=
  List.replicate (u + 1) o ++ z :: (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R'))

theorem b3Right_nil_eq (P k1 k2 k3 : ℕ) (R : List ΓL) :
    b3Right P k1 k2 k3 [] R =
      List.replicate (P - (k1 + 1) - 1 - (k2 + 1) - 1 - (k3 + 1) - 1) w ++
        b3Rest k1 k2 k3 R := by
  simp [b3Right, b3Rest, List.append_assoc]

theorem tail9_eq (npad u pad2 kk : ℕ) (R' : List ΓL) :
    tail9 npad u pad2 kk R' = List.replicate npad w ++ tail9Rest npad u pad2 kk R' := by
  simp [tail9, tail9Rest]

/-- `tail3_run` 的入口右文就是 `tail9`（所以下面的否证直接封死 `bridge3 ▸ tail3` 这条串法）。 -/
theorem tail3_entry_right (npad u pad2 kk : ℕ) (R : List ΓL) :
    (List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
      (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))) = tail9 npad u pad2 kk R := rfl

/-! ## 3. 否证 (a)：`A = []` 时，出口右文不可能是阶段 9 的入口 -/

/-- **`b3Right_ne_tail9`**：`bridge3` 出口右文（`A = []`）与阶段 9 入口右文**永不相等**
（对 `npad, u, pad2, kk, R'` 全称量化）。

证据链（`takeRun` 逐段解包）：剥掉 `w` 前缀后，`bridge3` 那边第一个符号是 `z`（表残余的段间 `z`），
`tail9` 那边第一个符号是 `o`（`o^(u+1)`，`u+1 ≥ 1`）。 -/
theorem b3Right_ne_tail9 (P k1 k2 k3 : ℕ) (R R' : List ΓL) (npad u pad2 kk : ℕ) :
    b3Right P k1 k2 k3 [] R ≠ tail9 npad u pad2 kk R' := by
  intro h
  rw [b3Right_nil_eq, tail9_eq] at h
  have hY : (b3Rest k1 k2 k3 R).head? ≠ some w := by
    simp [b3Rest, show z ≠ w from by decide]
  have hZ : (tail9Rest npad u pad2 kk R').head? ≠ some w := by
    simp [tail9Rest, List.replicate_succ, List.cons_append, show o ≠ w from by decide]
  -- 剥 `w` 前缀
  have h1 := congrArg (takeRun w) h
  rw [takeRun_rep_prefix w _ _ hY] at h1
  rw [takeRun_rep_prefix w _ _ hZ] at h1
  have hYZ : b3Rest k1 k2 k3 R = tail9Rest npad u pad2 kk R' := congrArg Prod.snd h1
  -- 剥 `o` 前缀：左边 0 个（开头是 `z`），右边 `u+1` 个
  have hYo : (b3Rest k1 k2 k3 R).head? ≠ some o := by
    simp [b3Rest, show z ≠ o from by decide]
  have hz : (z :: (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R'))).head? ≠ some o := by
    simp [show z ≠ o from by decide]
  have h2 := congrArg (takeRun o) hYZ
  simp only [tail9Rest] at h2
  rw [takeRun_of_head_ne o _ hYo] at h2
  rw [takeRun_rep_prefix o (u + 1) _ hz] at h2
  have h3 : (0 : ℕ) = u + 1 := congrArg Prod.fst h2
  omega

/-! ## 4. 否证 (b)：删掉那个 `z` 也不行（缺的是目标格，不是一格） -/

/-- `o` 吃不动 `w^n ++ s :: Y`（开头既不是 `o`）：一个 `o` 都不吃。 -/
theorem takeRun_o_rep_w_s (n : ℕ) (Y : List ΓL) :
    takeRun o (List.replicate n w ++ s :: Y) = (0, List.replicate n w ++ s :: Y) := by
  cases n with
  | zero => exact takeRun_of_head_ne o (s :: Y) (by simp [show s ≠ o from by decide])
  | succ n => exact takeRun_cons_ne o w _ (by decide)

/-- **`b3RightNoZ_ne_tail9`**：删掉那个 `z` 之后**仍不可能**等于阶段 9 入口。

证据链：剥 `w`、剥 `o` 都还能对上，但剥完 `o` 之后再比：左边是 `o^(k₂+1) ++ …`（`o` 一串），
右边是 `w^pad2 ++ s :: …`（一个 `o` 都没有）⇒ 左边 `o` 个数 `k₂+1 ≥ 1`、右边 `0`，矛盾。

**这就是缺件 F 属 (c) 类的定量理由**：`tail9` 里 `o^(u+1) z` 之后必须紧跟目标格 `w^pad2 s`，
而 `bridge3` 的表残余那一位永远是下一段的 `o`——不是少一格标记，是整个 `w^pad2 s`（以及其后
`encU kk` 源格）在带上根本不存在。 -/
theorem b3RightNoZ_ne_tail9 (P k1 k2 k3 : ℕ) (R R' : List ΓL) (npad u pad2 kk : ℕ) :
    b3RightNoZ P k1 k2 k3 R ≠ tail9 npad u pad2 kk R' := by
  intro h
  simp only [b3RightNoZ, tail9_eq] at h
  rw [List.append_assoc] at h
  -- 剥 `w`
  have hA : (List.replicate (k1 + 1) o ++ z ::
      (List.replicate (k2 + 1) o ++ z ::
        (List.replicate (k3 + 1) o ++ z :: R))).head? ≠ some w := by
    simp [List.replicate_succ, List.cons_append, show o ≠ w from by decide]
  have hB : (tail9Rest npad u pad2 kk R').head? ≠ some w := by
    simp [tail9Rest, List.replicate_succ, List.cons_append, show o ≠ w from by decide]
  have h1 := congrArg (takeRun w) h
  rw [takeRun_rep_prefix w _ _ hA] at h1
  rw [takeRun_rep_prefix w _ _ hB] at h1
  have hAB : List.replicate (k1 + 1) o ++ z ::
      (List.replicate (k2 + 1) o ++ z ::
        (List.replicate (k3 + 1) o ++ z :: R)) = tail9Rest npad u pad2 kk R' := by
    simpa using congrArg Prod.snd h1
  -- 剥 `o`
  have hz1 : (z :: (List.replicate (k2 + 1) o ++ z ::
      (List.replicate (k3 + 1) o ++ z :: R))).head? ≠ some o := by
    simp [show z ≠ o from by decide]
  have hz2 : (z :: (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R'))).head? ≠ some o := by
    simp [show z ≠ o from by decide]
  have h2 := congrArg (takeRun o) hAB
  simp only [tail9Rest] at h2
  rw [takeRun_rep_prefix o (k1 + 1) _ hz1] at h2
  rw [takeRun_rep_prefix o (u + 1) _ hz2] at h2
  -- 把 `z` 之后的部分取出来
  have hzTail : z :: (List.replicate (k2 + 1) o ++ z ::
      (List.replicate (k3 + 1) o ++ z :: R))
      = z :: (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R')) := by
    simpa using congrArg Prod.snd h2
  have h3 : List.replicate (k2 + 1) o ++ z :: (List.replicate (k3 + 1) o ++ z :: R)
      = List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R') :=
    (List.cons.injEq _ _ _ _).mp hzTail |>.2
  -- 左边 `o` 数 = k₂+1 ≥ 1，右边 `o` 数 = 0
  have h4 := congrArg (takeRun o) h3
  have hz3 : (z :: (List.replicate (k3 + 1) o ++ z :: R)).head? ≠ some o := by
    simp [show z ≠ o from by decide]
  rw [takeRun_rep_prefix o (k2 + 1) _ hz3] at h4
  rw [takeRun_o_rep_w_s pad2 (Lookup.encU kk ++ R')] at h4
  have h5 : (k2 + 1 : ℕ) = 0 := congrArg Prod.fst h4
  omega

/-! ## 5. 真跑核对：`b3Right` 就是 `bridge3` 的实际出口右文 -/

open PvsNP.GapBridge3

/-- `bridge3` 真跑的步数（`bridge3_run_safe` 的步数表达式，P=7、k₁=k₂=k₃=0、A=[]）。 -/
def b3probeSteps : ℕ :=
  tSeg 7 0 [] + 1 + tMark1 7 0 [] + 1 +
    tSeg (7 - (0 + 1) - 1) 0 ([] ++ z :: List.replicate (0 + 1) o) + 1 +
    tMark2 7 0 0 [] + 1 +
    tSeg (7 - (0 + 1) - 1 - (0 + 1) - 1) 0
      ([] ++ z :: (List.replicate (0 + 1) o ++ z :: List.replicate (0 + 1) o))

/-- `bridge3` 真跑的入口（`bridge3_run_safe` 的入口逐字，P=7、k 全 0、A=[]、L=[]、R=[]）。 -/
def b3probeIn : Cfg ((((Fin 10 ⊕ ℕ) ⊕ Fin 10) ⊕ ℕ) ⊕ Fin 10) ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 10)))), [], x,
    List.replicate 7 w ++ [] ++ t ::
      (List.replicate (0 + 1) o ++ z ::
        (List.replicate (0 + 1) o ++ z ::
          (List.replicate (0 + 1) o ++ z :: [])))⟩

/-- `bridge3` 真跑的出口。 -/
def b3probeOut : Cfg ((((Fin 10 ⊕ ℕ) ⊕ Fin 10) ⊕ ℕ) ⊕ Fin 10) ΓL :=
  bridge3.run b3probeSteps b3probeIn

/-- **真跑**：P=7、k 全 0 时，`bridge3` 的出口右文逐格等于 `b3Right 7 0 0 0 [] []`
（`#eval` 打印为 `wzozozoz`，见 `scratch/probe_gapF.lean`）。 -/
example : b3probeOut.right = b3Right 7 0 0 0 [] [] := by decide

/-- 出口状态是 `8`（`bridge3_run_safe` 的接受态）。 -/
example : b3probeOut.state = Sum.inr (8 : Fin 10) := by decide

/-- 对得上形状：这个真实右文不是阶段 9 的入口（`decide` 逐格核，具体实例）。 -/
example : b3probeOut.right ≠ tail9 1 0 3 0 [] := by decide

/-- 具体实例（各种参数）都不是 `tail9`：`decide` 真跑。 -/
example : b3Right 7 0 0 0 [] [] ≠ tail9 0 0 0 0 [] := by decide
example : b3Right 8 0 0 0 [o] [] ≠ tail9 1 1 3 0 [] := by decide
example : b3Right 10 1 0 2 [] [o] ≠ tail9 3 1 4 1 [] := by decide
example : b3RightNoZ 7 0 0 0 [] ≠ tail9 0 0 0 0 [] := by decide
example : b3RightNoZ 7 0 0 0 [] ≠ tail9 1 0 0 0 [] := by decide
example : b3RightNoZ 9 1 2 0 [z] ≠ tail9 2 0 5 1 [w] := by decide

/-! ### 口径（别哄）

`b3Right_ne_tail9` 只对 **`A = []`** 作了全参数全称量化（也就是 `Link7.link_run` 实际用的那支）。
`A ≠ []` 的情形本文件只给了上面几条 `decide` 实例（`A = [o]` 等），理由同 §3：剥掉 `w` 前缀后，
`bridge3` 那边的第一个非 `w` 符号要么是 `z`（`A = []`），要么是 `A` 的开头——而 `A` 是表内容（`OZW`/`NoZ`），
`o` 串之后必是 `w` 或 `z`，永远排不出 `tail9` 要的「`o^(u+1) z` 紧跟 `w^pad2 s`」。
这条推理**没有形式化**（`A` 的分解要 `NoZ` 归纳），所以不要把上面的定理当成 `A` 任意的结论。 -/

end StepB
end PvsNP

#print axioms PvsNP.StepB.b3Right_ne_tail9
#print axioms PvsNP.StepB.b3RightNoZ_ne_tail9
