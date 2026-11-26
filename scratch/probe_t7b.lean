import PvsNP.EnumLoop

set_option maxRecDepth 100000

namespace ProbeT7b

open PvsNP PvsNP.EnumLoop PvsNP.Count

/-- 内层机（`m=2`）：只拒绝候选 `10`（`[true,false]`），其余接受；带子逐字回原位。 -/
def Bmix : TM (Fin 6) (Option Bool) where
  start := 0
  accept := 2
  reject := 3
  blank := none
  inp := some
  δ := fun q g =>
    match q with
    | 0 => (match g with
            | some true => (1, some true, Dir.right)
            | _ => (2, g, Dir.stay))
    | 1 => (match g with
            | some true => (4, some true, Dir.left)
            | some false => (5, some false, Dir.left)
            | none => (2, none, Dir.stay))
    | 4 => (2, g, Dir.stay)
    | 5 => (3, g, Dir.stay)
    | 2 => (2, g, Dir.stay)
    | _ => (3, g, Dir.stay)

/-- 永远接受（1 步）。 -/
def Bacc : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun _ g => (1, g, Dir.stay)

/-- `Bmix` 满足接口束（`m = 2`、每候选 ≤ 3 步）——假设束不是空的。 -/
theorem bmix_innerOK : InnerOK Bmix 2 3 where
  blank := rfl
  ne := by decide
  start_acc := by decide
  start_rej := by decide
  clean := by
    intro bs hlen
    rcases bs with _ | ⟨b, rest⟩
    · simp at hlen
    rcases rest with _ | ⟨c, rest⟩
    · simp at hlen
    rcases rest with _ | ⟨d, rest⟩
    · rcases b <;> rcases c <;>
        first
          | exact ⟨1, by decide, Or.inl (by decide), by decide⟩
          | exact ⟨3, by decide, Or.inl (by decide), by decide⟩
          | exact ⟨3, by decide, Or.inr (by decide), by decide⟩
    · simp at hlen

def sc : Option Bool → String
  | none => "_"
  | some false => "0"
  | some true => "1"

def show1 (c : Cfg (Fin 6 ⊕ Fin 6) (Option Bool)) : String :=
  let s := match c.state with
    | Sum.inl a => "B" ++ toString a.val
    | Sum.inr a => "C" ++ toString a.val
  s ++ " | " ++ String.join (c.left.map sc) ++ " ⟨" ++ sc c.head ++ "⟩ "
    ++ String.join (c.right.map sc)

def c0mix : Cfg (Fin 6 ⊕ Fin 6) (Option Bool) :=
  homeAt (Sum.inl Bmix.start) (List.replicate 2 false)

-- 判定定理的实测：第 10 步接受（停在候选 `10`，k=1），第 9 步还没接受
#eval show1 ((loopTM Bmix).run 9 c0mix)
#eval show1 ((loopTM Bmix).run 10 c0mix)
#eval ((loopTM Bmix).run 10 c0mix == homeAt (Sum.inr 4) [true, false])
-- 被拒的那个候选确实是 `[true,false]`（t=3），且 k = b2n = 1
#eval (Bmix.run 3 (homeAt Bmix.start [true, false]) == homeAt Bmix.reject [true, false])
#eval b2n [true, false]
-- 全接受的内层机（m=2）：走满 4 个候选后溢出拒绝（25 步）
def c0acc : Cfg (Fin 3 ⊕ Fin 6) (Option Bool) :=
  homeAt (Sum.inl Bacc.start) (List.replicate 2 false)
#eval ((loopTM Bacc).run 25 c0acc).state == (Sum.inr 2 : Fin 3 ⊕ Fin 6)
-- `loop_none_poly` 的数字：m=2、b=1、C=2、D=1 ⇒ 上界 2^2 * (2*2) = 16 ≥ 25？不 —— 换 C=7,D=1
#eval (2 ^ 2 * (7 * 2 ^ 1))
-- m=2 时 b+2m+7 = 1+4+7 = 12 ≤ 7*2 = 14 ✓
#eval (1 + 2 * 2 + 7)

/-! ## 编码/解码 -/
#eval decInput (encInput 2 [true, false, true] [false, true])
#eval (encInput 2 [true, false, true] [false, true]).length
#eval encInput 0 [] []
#eval decInput [true, true, false, false, true]

end ProbeT7b
