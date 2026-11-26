import PvsNP.EnumLoopBlanks

/-! 探针：`EnumLoopBlanks` 的主定理用**真 `Bpar`**（`EnumInner` 那台 Fin 7 验证器）真跑。
`tail = 1`。每组给 m=1 / m=2（另加 m=0 走 `loop_nonePT_zero` 那一支）。 -/

set_option maxRecDepth 100000

namespace ProbeEnumBlanks

open PvsNP PvsNP.EnumLoop PvsNP.Count

def sc' : Option Bool → String
  | none => "_"
  | some false => "0"
  | some true => "1"

def tapes (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) : String :=
  String.join (l.map sc') ++ " ⟨" ++ sc' a ++ "⟩ " ++ String.join (r.map sc')

def st (q : Fin 7 ⊕ Fin 6) : String :=
  match q with
  | Sum.inl v => s!"B{v.val}"
  | Sum.inr v => s!"C{v.val}"

def showC (c : Cfg (Fin 7 ⊕ Fin 6) (Option Bool)) : String :=
  s!"{st c.state} | {tapes c.left c.head c.right}"

-- ① 一轮自增（`loop_roundPT`）：m=1，候选 0 → 1，4 步，尾随空白一格不少
#eval showC ((loopTM Bpar).run 4 (homeBlanks (Sum.inr 1) [false] 1))

-- ② 一轮自增：m=2，候选 00 → 01，4 步
#eval showC ((loopTM Bpar).run 4 (homeBlanks (Sum.inr 1) [false, false] 1))

-- ③ 整机（`loop_accepts_of_Bpar_reject` / 影子 `loop_some_reject_acceptsPT`）：m=1
--    候选 0：Bpar 4 步接受 → 交接 → 自增 4 → 候选 1：Bpar 4 步拒绝 → 交接 = 14 步接受
#eval showC ((loopTM Bpar).run 9 (homeBlanks (Sum.inl Bpar.start) [false] 1))
#eval showC ((loopTM Bpar).run 13 (homeBlanks (Sum.inl Bpar.start) [false] 1))
#eval showC ((loopTM Bpar).run 14 (homeBlanks (Sum.inl Bpar.start) [false] 1))

-- ④ 整机：m=2，候选 00 接受（6+1+4=11 步到 01 起点）→ 01 拒绝（奇偶为奇）
#eval showC ((loopTM Bpar).run 11 (homeBlanks (Sum.inl Bpar.start) [false, false] 1))
#eval showC ((loopTM Bpar).run 17 (homeBlanks (Sum.inl Bpar.start) [false, false] 1))
#eval showC ((loopTM Bpar).run 18 (homeBlanks (Sum.inl Bpar.start) [false, false] 1))

-- ⑤ `loop_nonePT_zero`：m=0，唯一候选（空串）被接受 → 溢出 → 4 步拒绝
#eval showC ((loopTM Bpar).run 4 (homeBlanks (Sum.inl Bpar.start) ([] : List Bool) 1))

-- ⑥ 编译期核对（rfl 级）
example : ((loopTM Bpar).run 4 (homeBlanks (Sum.inr 1) [false] 1)).state
    = (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) := rfl
example : ((loopTM Bpar).run 14 (homeBlanks (Sum.inl Bpar.start) [false] 1)).state
    = (Sum.inr 4 : Fin 7 ⊕ Fin 6) := rfl
example : ((loopTM Bpar).run 18 (homeBlanks (Sum.inl Bpar.start) [false, false] 1)).state
    = (Sum.inr 4 : Fin 7 ⊕ Fin 6) := rfl
example : ((loopTM Bpar).run 4 (homeBlanks (Sum.inl Bpar.start) ([] : List Bool) 1)).state
    = (Sum.inr 2 : Fin 7 ⊕ Fin 6) := rfl

end ProbeEnumBlanks
