import PvsNP.EnumInner

/-!
# 第 3 件补充探针：`CleanHaltsPT` 的「一格尾随空白」在 loop 里怎么传下去

要看死的事实：`Bpar` 停机在 `homeBlanks q bs 1`，喂进 `loopTM` 后**一轮结束回不到**
`homeAt (inl B.start) bs'`，而是 `homeBlanks (inl B.start) bs' 1` —— 这就是 §7 说的
「套不进 `loop_decides`」的实测面。
-/

namespace PvsNP
namespace EnumLoop

def showL (c : Cfg (Fin 7 ⊕ Fin 6) (Option Bool)) : String :=
  let sc : Option Bool → String := fun o => match o with | none => "_" | some true => "1" | some false => "0"
  let st := match c.state with | Sum.inl q => s!"L{repr q}" | Sum.inr q => s!"R{q}"
  s!"{st} | {String.join (c.left.map sc)} ⟨{String.join ((c.head :: c.right).map sc)}⟩"

-- 起点：loop 的家形状（`m = 2` 全 0）
def c0 : Cfg (Fin 7 ⊕ Fin 6) (Option Bool) := homeAt (Sum.inl Bpar.start) [false, false]

-- 6 步 = 内层机停在 accept（`homeBlanks · 1`）；7 步 = 交接进计数器；11 步 = 一轮结束
#eval showL ((loopTM Bpar).run 6 c0)
#eval showL ((loopTM Bpar).run 7 c0)
#eval showL ((loopTM Bpar).run 10 c0)
#eval showL ((loopTM Bpar).run 11 c0)

-- 一轮结束的终点：逐字等于 `homeAt` 吗？
#eval ((loopTM Bpar).run 11 c0 == homeAt (Sum.inl Bpar.start) [true, false])
-- 等于「在家伙 + 一格尾随空白」吗？
#eval ((loopTM Bpar).run 11 c0 == homeBlanks (Sum.inl Bpar.start) [true, false] 1)

-- 对照：内层机停机那一步也不是 `homeAt`
#eval ((loopTM Bpar).run 6 c0 == homeAt (Sum.inl Bpar.accept) [false, false])
#eval ((loopTM Bpar).run 6 c0 == homeBlanks (Sum.inl Bpar.accept) [false, false] 1)

end EnumLoop
end PvsNP
