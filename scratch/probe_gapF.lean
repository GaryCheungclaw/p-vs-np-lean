import PvsNP.StepBFree

/-!
探针：缺件 F 的验伪。
1. `bridge3` 真跑，把出口**右文**打印出来（与 `bridge3_run` 的结论逐字比对）；
2. 用 `takeRun` 逐段解包，证明它**不可能**是阶段 9 入口（`tail9`）的形状；
3. 把「多出来的那个 `z`」也去掉，再比一次 —— 仍不可能（缺的是整个目标格）。
-/

namespace ProbeF

set_option maxRecDepth 100000

open PvsNP Lookup PvsNP.GapBridge3 PvsNP.StepB

def gs (c : ΓL) : String := ["z", "o", "s", "x", "w", "y", "t"].getD c.val "?"

partial def rleGo : List ΓL → List (ΓL × Nat) → List (ΓL × Nat)
  | [], acc => acc.reverse
  | c :: r, [] => rleGo r [(c, 1)]
  | c :: r, (d, n) :: acc =>
    if c = d then rleGo r ((d, n + 1) :: acc) else rleGo r ((c, 1) :: (d, n) :: acc)

def rle (l : List ΓL) : String :=
  String.join ((rleGo l []).map fun p => gs p.1 ++ (if p.2 == 1 then "" else toString p.2))

def showTape (l : List ΓL) (h : ΓL) (r : List ΓL) : String :=
  rle l ++ " ⟨" ++ gs h ++ "⟩ " ++ rle r

/-- 数一串同符号前缀：`takeRun a l = (a 的个数, 剩下的)`。 -/
def takeRun (a : ΓL) : List ΓL → ℕ × List ΓL
  | [] => (0, [])
  | c :: l => if c = a then ((takeRun a l).1 + 1, (takeRun a l).2) else (0, c :: l)

theorem takeRun_nil (a : ΓL) : takeRun a [] = (0, []) := rfl

theorem takeRun_cons_ne (a c : ΓL) (l : List ΓL) (h : c ≠ a) :
    takeRun a (c :: l) = (0, c :: l) := by
  simp [takeRun, h]

theorem takeRun_cons_eq (a : ΓL) (l : List ΓL) :
    takeRun a (a :: l) = ((takeRun a l).1 + 1, (takeRun a l).2) := by
  simp [takeRun]

theorem takeRun_of_head_ne (a : ΓL) (l : List ΓL) (h : l.head? ≠ some a) :
    takeRun a l = (0, l) := by
  cases l with
  | nil => rfl
  | cons c r =>
    have hc : c ≠ a := by
      intro hca
      exact h (by simp [hca])
    exact takeRun_cons_ne a c r hc

theorem takeRun_rep_prefix (a : ΓL) (n : ℕ) (Y : List ΓL) (hY : Y.head? ≠ some a) :
    takeRun a (List.replicate n a ++ Y) = (n, Y) := by
  induction n with
  | zero => simpa using takeRun_of_head_ne a Y hY
  | succ n ih =>
    have h : List.replicate (n + 1) a ++ Y = a :: (List.replicate n a ++ Y) := by
      rw [List.replicate_succ, List.cons_append]
    rw [h, takeRun_cons_eq, ih]

/-! ## 1. `bridge3` 出口右文（逐字抄 `bridge3_run_safe`） -/

/-- `bridge3_run_safe` 出口右文，逐字。 -/
def b3Right (P k1 k2 k3 : ℕ) (A R : List ΓL) : List ΓL :=
  List.replicate (P - (k1 + 1) - 1 - (k2 + 1) - 1 - (k3 + 1) - 1) w ++
    (A ++ z :: (List.replicate (k1 + 1) o ++ z :: List.replicate (k2 + 1) o)) ++
      z :: (List.replicate (k3 + 1) o ++ z :: R)

/-- `bridge3` 真跑（P=7、k₁=k₂=k₃=0、A=[]、L=[]、R=[]）。 -/
def b3steps : ℕ :=
  tSeg 7 0 [] + 1 + tMark1 7 0 [] + 1 +
    tSeg (7 - (0 + 1) - 1) 0 ([] ++ z :: List.replicate (0 + 1) o) + 1 +
    tMark2 7 0 0 [] + 1 +
    tSeg (7 - (0 + 1) - 1 - (0 + 1) - 1) 0
      ([] ++ z :: (List.replicate (0 + 1) o ++ z :: List.replicate (0 + 1) o))

def b3in : Cfg ((((Fin 10 ⊕ ℕ) ⊕ Fin 10) ⊕ ℕ) ⊕ Fin 10) ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 10)))), [], x,
    List.replicate 7 w ++ [] ++ t ::
      (List.replicate (0 + 1) o ++ z ::
        (List.replicate (0 + 1) o ++ z ::
          (List.replicate (0 + 1) o ++ z :: [])))⟩

def b3out : Cfg ((((Fin 10 ⊕ ℕ) ⊕ Fin 10) ⊕ ℕ) ⊕ Fin 10) ΓL := bridge3.run b3steps b3in

#eval "=== bridge3 出口（P=7, k 全 0, A=[]） ==="
#eval rle b3out.right
#eval "=== 出口右文 == b3Right 7 0 0 0 [] [] ？ ==="
#eval b3out.right == b3Right 7 0 0 0 [] []

/-- 真跑对得上 `b3Right` 的定义（`decide` 逐格核）。 -/
example : b3out.right = b3Right 7 0 0 0 [] [] := by decide

/-! ## 2. 阶段 9 入口的形状（`tail9`，来自 `tail3_run`） -/

#eval "=== tail9 形状示例（npad=1,u=0,pad2=3,kk=0,R=[]） ==="
#eval rle (tail9 1 0 3 0 [])

#eval "=== bridge3 出口右文能不能是 tail9？逐段解包 ==="
#eval "先剥 w: "
#eval (takeRun w b3out.right).1
#eval "剩下的（应是 tail9 里的 o^(u+1) ++ z :: …，即以 o 开头或直接 z）: "
#eval rle (takeRun w b3out.right).2
#eval "再剥 o: "
#eval (takeRun o (takeRun w b3out.right).2).1
#eval "剩下的: "
#eval rle (takeRun o (takeRun w b3out.right).2).2
#eval "=== 而 tail9 剥 w 剥 o 之后应剩 `z :: w^pad2 ++ s :: …`: ==="
#eval rle (takeRun o (takeRun w (tail9 1 0 3 0 [])).2).2

/-! ## 3. 顺手：左分支（`dir = 0`）的实测 —— `moveLeft` 出口右文**不是** `copyRun` 的入口 -/

#eval "=== moveLeft 真跑（npad=2,u=1,pre=[],R=[]） ==="
#eval showTape (StepMove.moveLeft.run (1 + 2 + 3)
    ⟨(0 : Fin 4), List.replicate (1 + 1) o ++ (List.replicate 2 w ++ z :: []), x, []⟩).left
  (StepMove.moveLeft.run (1 + 2 + 3)
    ⟨(0 : Fin 4), List.replicate (1 + 1) o ++ (List.replicate 2 w ++ z :: []), x, []⟩).head
  (StepMove.moveLeft.run (1 + 2 + 3)
    ⟨(0 : Fin 4), List.replicate (1 + 1) o ++ (List.replicate 2 w ++ z :: []), x, []⟩).right

/-- `copyRun` 入口右文的首段：`w^pad ++ s :: …`（即「填充之后紧跟哨兵 `s`」）。 -/
def isCopyRunEntry : List ΓL → Bool
  | [] => false
  | c :: t => if c = s then true else if c = w then isCopyRunEntry t else false

#eval "=== moveLeft 出口右文能当 copyRun 入口吗（要 `w^pad s …`）？ ==="
#eval isCopyRunEntry (StepMove.moveLeft.run (1 + 2 + 3)
    ⟨(0 : Fin 4), List.replicate (1 + 1) o ++ (List.replicate 2 w ++ z :: []), x, []⟩).right
#eval "（右文是 wwooz：`w` 之后是 `o` 不是 `s` ⇒ false）"

-- 对照：`moveRight` 的出口右文就是调用方给的 `R`（本格被搬到左边去了）。
#eval "=== moveRight 真跑（npad=2,u=1,R=[w,s,o,z]） ==="
#eval showTape (StepMove.moveRight.run (2 + 1 + 3)
    ⟨(0 : Fin 4), [], x, List.replicate 2 w ++ List.replicate (1 + 1) o ++ z :: [w, s, o, z]⟩).left
  (StepMove.moveRight.run (2 + 1 + 3)
    ⟨(0 : Fin 4), [], x, List.replicate 2 w ++ List.replicate (1 + 1) o ++ z :: [w, s, o, z]⟩).head
  (StepMove.moveRight.run (2 + 1 + 3)
    ⟨(0 : Fin 4), [], x, List.replicate 2 w ++ List.replicate (1 + 1) o ++ z :: [w, s, o, z]⟩).right

end ProbeF
