import PvsNP.EnumLoop

/-! 探针：`loopTM` 真跑。两台玩具内层机（永远接受 / 永远拒绝），验证：
* 内层机一拒绝 → 本机再走一步就接受（`inr 4`），带子原样（计数器那几格 = 候选）；
* 内层机全接受 → 计数器走满 `2^m` 个候选后溢出（`inr 2`）；
* 步数与 `loop_none` 的上界对得上（m=2、内层 1 步：真跑 25 步，上界 41）。 -/

set_option maxRecDepth 100000

namespace ProbeEnum

open PvsNP PvsNP.EnumLoop PvsNP.Count

/-- 永远接受（1 步：状态 0 → 接受 1）。 -/
def Bacc : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun _ g => (1, g, Dir.stay)

/-- 永远拒绝（1 步：状态 0 → 拒绝 2）。 -/
def Brej : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun _ g => (2, g, Dir.stay)

def sc : Option Bool → String
  | none => "_"
  | some false => "0"
  | some true => "1"

def tapes (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) : String :=
  String.join (l.map sc) ++ " ⟨" ++ sc a ++ "⟩ " ++ String.join (r.map sc)

def st (q : Fin 3 ⊕ Fin 6) : String :=
  match q with
  | Sum.inl v => s!"L{v.val}"
  | Sum.inr v => s!"C{v.val}"

def showC (c : Cfg (Fin 3 ⊕ Fin 6) (Option Bool)) : String :=
  s!"{st c.state} | {tapes c.left c.head c.right}"

-- ① 永远拒绝的内层机、m=2：第 0 个候选就拒绝 → 2 步进本机接受态，计数器那几格是候选 00
#eval showC ((loopTM Brej).run 2 (homeAt (Sum.inl Brej.start) [false, false]))

-- ② 永远拒绝的内层机、m=0：2 步进接受态
#eval showC ((loopTM Brej).run 2 (homeAt (Sum.inl Brej.start) []))

-- ③ 永远接受的内层机、m=1：10 步走完 2 个候选后落拒绝态（第 9 步还在「到家前的空白」上）
#eval showC ((loopTM Bacc).run 9 (homeAt (Sum.inl Bacc.start) [false]))
#eval showC ((loopTM Bacc).run 10 (homeAt (Sum.inl Bacc.start) [false]))

-- ④ 永远接受的内层机、m=2：25 步落拒绝态（24 步前仍不停机，状态 C1）
#eval showC ((loopTM Bacc).run 24 (homeAt (Sum.inl Bacc.start) [false, false]))
#eval showC ((loopTM Bacc).run 25 (homeAt (Sum.inl Bacc.start) [false, false]))

-- ⑤ 编译期核对：终点状态与形状
example : ((loopTM Brej).run 2 (homeAt (Sum.inl Brej.start) [false, false])).state
    = (Sum.inr 4 : Fin 3 ⊕ Fin 6) := rfl
example : ((loopTM Bacc).run 10 (homeAt (Sum.inl Bacc.start) [false])).state
    = (Sum.inr 2 : Fin 3 ⊕ Fin 6) := rfl
example : ((loopTM Bacc).run 25 (homeAt (Sum.inl Bacc.start) [false, false])).state
    = (Sum.inr 2 : Fin 3 ⊕ Fin 6) := rfl
example : ((loopTM Bacc).run 24 (homeAt (Sum.inl Bacc.start) [false, false])).state
    = (Sum.inr 1 : Fin 3 ⊕ Fin 6) := rfl
example : ((loopTM Bacc).run 25 (homeAt (Sum.inl Bacc.start) [false, false])).left
    = ([some false, some false, none] : List (Option Bool)) := rfl

end ProbeEnum
