import PvsNP.StepB

/-! 探针：阶段 9▸10▸11 的左文是否真的「任意」（也就是 `slotOut` 形到底要不要）。
`#eval` 真跑，不是读代码推。 -/

namespace Probe2

open PvsNP Lookup

/-- 字母表字符。 -/
def gs (c : ΓL) : String := ["z", "o", "s", "x", "w", "y", "t"].getD c.val "?"

/-- 游程压缩：`o^3 z` 打印成 `o3z`。 -/
partial def rleGo : List ΓL → List (ΓL × Nat) → List (ΓL × Nat)
  | [], acc => acc.reverse
  | c :: r, [] => rleGo r [(c, 1)]
  | c :: r, (d, n) :: acc =>
    if c = d then rleGo r ((d, n + 1) :: acc) else rleGo r ((c, 1) :: (d, n) :: acc)

def rle (l : List ΓL) : String :=
  String.join ((rleGo l []).map fun p => gs p.1 ++ (if p.2 == 1 then "" else toString p.2))

def showTape (l : List ΓL) (h : ΓL) (r : List ΓL) : String :=
  rle l ++ " ⟨" ++ gs h ++ "⟩ " ++ rle r

/-- 阶段 9▸10▸11（不含前段 7/8）：`moveRight ▸ copyRun ▸ backToSep`。 -/
def tailM : TM ((Fin 4 ⊕ Fin 10) ⊕ Fin 3) ΓL :=
  (StepMove.moveRight.seq StepWrite.copyRun).seq StepBack.backToSep

/-- 携带左文＝`bridge3` 出口那种 `s` 分隔三摞（`k` 全取小值）。 -/
def b3triple : List ΓL :=
  [s, o, o, s, o, o, o, s, o]     -- s o2 s o3 s o1  （近端→远，逐字：s,(o^(k3+1)=o2),s,(o^(k2+1)=o3),s,(o^(k1+1)=o1),L=[])

/-- 携带左文＝另一条随手写的「不像 slotOut」的串。 -/
def junkL : List ΓL := [o, o, s, w, x, s]

/-- 步数按 StepB 的写法（`npad=2,u=1,pad2=3,kk=1`）。 -/
def steps : ℕ := (2 + 1 + 3) + 1 + Carry.csteps 1 3 + 1 + (1 + 3)

def runTail (L0 : List ΓL) : Cfg ((Fin 4 ⊕ Fin 10) ⊕ Fin 3) ΓL :=
  tailM.run steps
    ⟨Sum.inl (Sum.inl (0 : Fin 4)), L0, x,
      List.replicate 2 w ++ List.replicate (1 + 1) o ++ z ::
        (List.replicate 3 w ++ s :: (Lookup.encU 1 ++ []))⟩

/-- 公式：`⟨1, s :: w^(pad2-kk-1) ++ x :: o^(kk+1) ++ ((w^npad ++ o^(u+1)).reverse ++ z :: L0), o, o^kk z :: R⟩`。 -/
def expect (L0 : List ΓL) : List ΓL :=
  s :: (List.replicate (3 - (1 + 1)) w ++
    (x :: (List.replicate (1 + 1) o ++
      ((List.replicate 2 w ++ List.replicate (1 + 1) o).reverse ++ z :: L0))))

#eval "=== tailM, 左文 = bridge3 三摞 ==="
#eval showTape (runTail b3triple).left (runTail b3triple).head (runTail b3triple).right
#eval "=== 公式预测（同一左文） ==="
#eval showTape (expect b3triple) o (List.replicate 1 o ++ z :: [])
#eval "=== 两者相等？ ==="
#eval (runTail b3triple).left == expect b3triple && (runTail b3triple).right == (List.replicate 1 o ++ z :: [])
#eval "=== 状态 ==="
#eval (runTail b3triple).state == Sum.inr (1 : Fin 3)

#eval "=== tailM, 左文 = junk ==="
#eval showTape (runTail junkL).left (runTail junkL).head (runTail junkL).right
#eval (runTail junkL).left == expect junkL && (runTail junkL).right == (List.replicate 1 o ++ z :: [])

/-! ### 反向对照：真的 `slotOut` 三摞喂进去，出口长什么样 -/

def slotL : List ΓL :=
  Carry.slotOut 0 3 (Carry.slotOut 0 3 (Carry.slotOut 0 3 []))

#eval "=== tailM, 左文 = slotOut 三摞 ==="
#eval showTape (runTail slotL).left (runTail slotL).head (runTail slotL).right
#eval (runTail slotL).left == expect slotL

#print axioms PvsNP.StepB.stepB_run

end Probe2
