import PvsNP.T9Loop2

/-! 探针：`seekSlot`（轮间回游标）的形状与步数。 -/

namespace PvsNP
namespace T9B2

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false

/-- 轮间游标：0/1/2 三个左走相（先后撞第 3/2/1 个 `s`），
撞 `s` 时相位 +1 并左走；第 1 个 `s` 上右走一步接受。走的过程把 `x` 收成 `z`。 -/
def seekSlot : TM (Fin 5) ΓL where
  start := 0
  accept := 3
  reject := 4
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 5) then
      (if g = s then ((1 : Fin 5), s, Dir.left)
       else if g = x then ((0 : Fin 5), z, Dir.left)
       else ((0 : Fin 5), g, Dir.left))
    else if q = (1 : Fin 5) then
      (if g = s then ((2 : Fin 5), s, Dir.left)
       else if g = x then ((1 : Fin 5), z, Dir.left)
       else ((1 : Fin 5), g, Dir.left))
    else if q = (2 : Fin 5) then
      (if g = s then ((3 : Fin 5), s, Dir.right)
       else if g = x then ((2 : Fin 5), z, Dir.left)
       else ((2 : Fin 5), g, Dir.left))
    else (q, g, Dir.stay)

theorem seekSlot_accept : seekSlot.accept = (3 : Fin 5) := rfl
theorem seekSlot_reject : seekSlot.reject = (4 : Fin 5) := rfl

/-- 刷新机出口的入口形状（`mirrorWrite` 的 `slotOut` 那一段原样抄来）。 -/
def skIn (W m m' : ℕ) (L R : List ΓL) : Cfg (Fin 5) ΓL :=
  ⟨(0 : Fin 5),
    List.replicate (m' + 1) o ++ s :: (List.replicate (W - (m' + 2)) w
      ++ x :: (List.replicate (m' + 1) o
        ++ (s :: (List.replicate (W - (m + 2)) w
          ++ z :: (List.replicate (m + 1) o ++ s :: L))))),
    z, R⟩

def skSteps (W m' : ℕ) : ℕ := m' + 2 * W + 5

#eval (let c := seekSlot.run (skSteps 6 3) (skIn 6 1 3 [] [])
  (c.left, c.head, c.right, repr c.state))
#eval ("steps", skSteps 6 3)
#eval (let c := seekSlot.run 18 (skIn 6 1 3 [] [])
  (c.left, c.head, c.right, repr c.state))
#eval (let c := seekSlot.run 19 (skIn 6 1 3 [] [])
  (c.left, c.head, c.right, repr c.state))

end T9B2
end PvsNP
#eval (repr (3 : Fin 5))
#eval (repr (4 : Fin 5))
#eval (let c := seekSlot.run 19 (skIn 6 1 3 [] []); (c.state.val, c.head == o, c.left))
#eval (let c := seekSlot.run 20 (skIn 6 1 3 [] []); (c.state.val, c.head == o, c.left))
