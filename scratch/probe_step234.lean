import PvsNP.StepSlotWrite
import PvsNP.StepCfgW2
open PvsNP Lookup Lookup.CfgCodec

namespace Scratch

def ch : ΓL → Char
  | 0 => 'z' | 1 => 'o' | 2 => 'S' | 3 => 'X' | 4 => 'W' | 5 => 'Y' | _ => 'T'

def str (l : List ΓL) : String := String.ofList (l.map ch)

def showCfg {Q : Type} (c : Cfg Q ΓL) : String :=
  (str c.left.reverse) ++ " ⟨" ++ String.ofList [ch c.head] ++ "⟩ " ++ str c.right

end Scratch

open Scratch

/-! ## 第 3 步：`slotWrite` 真跑

模型：`W` 宽的值格，旧值 `v`（`v+2 ≤ W`），新值 `k`（`k+3 ≤ W`）。
入口左文 `o^(v+1) z`（`z` 是上一格的终止符），头在 `x`，右边 `w^(W-(v+2)) s encU k`。 -/

-- (a) `stepA` 用得上的极限情形 `v + 2 = W`（W=5、v=1、k=1）：65 步
#eval (PvsNP.StepB.slotWrite_steps 5 1 1)
#eval showCfg (PvsNP.StepB.slotWrite.run 65
  ⟨Sum.inl (0 : Fin 5), [o, o, z], x, [w, w, s, o, o, z]⟩)

-- (b) **一般化情形** `v + 2 < W`（W=6、v=1、k=0：旧格留着 3 个 `w` 填充）—— `stepA` 做不到
#eval (PvsNP.StepB.slotWrite_steps 6 1 0)
#eval showCfg (PvsNP.StepB.slotWrite.run (PvsNP.StepB.slotWrite_steps 6 1 0)
  ⟨Sum.inl (0 : Fin 5), [o, o, z], x, [w, w, w, s, o, z]⟩)

-- (c) 一般化 + 大新值（W=6、v=0、k=2：旧格 1 个 `o`，新格 3 个 `o`）
#eval (PvsNP.StepB.slotWrite_steps 6 0 2)
#eval showCfg (PvsNP.StepB.slotWrite.run (PvsNP.StepB.slotWrite_steps 6 0 2)
  ⟨Sum.inl (0 : Fin 5), [o, z], x, [w, w, w, w, s, o, o, o, z]⟩)

-- (d) 左文非空（`L = [o,o,o]` 之外还有东西）：确认 `L` 原样不动
#eval showCfg (PvsNP.StepB.slotWrite.run (PvsNP.StepB.slotWrite_steps 5 1 1)
  ⟨Sum.inl (0 : Fin 5), [o, o, z, w, w, s, o], x, [w, w, s, o, o, z]⟩)

/-! ## 第 4 步：`zMark` 真跑（`encHeadW W k → encCellW W k`） -/

#eval showCfg (PvsNP.StepB.zMark.run 1 ⟨(0 : Fin 3), [o, o], x, [w, w]⟩)
#eval showCfg (PvsNP.StepB.zMark.run 1 ⟨(0 : Fin 3), [o, o], x, []⟩)

-- 形状对账：`zMark` 之后整带 = `encCellW W k`（右侧补 `R`）
#eval ((PvsNP.StepB.zMark.run 1 ⟨(0 : Fin 3), [o, o], x, [w, w]⟩).left.reverse ++
  (PvsNP.StepB.zMark.run 1 ⟨(0 : Fin 3), [o, o], x, [w, w]⟩).head ::
  (PvsNP.StepB.zMark.run 1 ⟨(0 : Fin 3), [o, o], x, [w, w]⟩).right)
    == encCellW 5 1

/-! ## 第 2 步：编解码真跑（含镜像格丢弃） -/

#eval str (PvsNP.StepB.encCfgW₂ 5 1 2 [(0, false), (3, true)])
#eval (PvsNP.StepB.decCfgW₂ 5 2 (PvsNP.StepB.encCfgW₂ 5 1 2 [(0, false), (3, true)]))
#eval (PvsNP.StepB.decCfgW₂ 5 2 (PvsNP.StepB.encCfgW₂ 5 1 2 [(0, false), (3, true)] ++ [o, o, z]))
#eval (PvsNP.StepB.encCfgW₂ 6 2 0 [(1, false), (4, true)]).length

-- 入口格局整带：`s` 属于左文（编码里没有它）
#eval showCfg (PvsNP.StepB.cfgW₂In 5 1 2 [(0, false), (3, true)] [] [])

/-! ## 组装前的接线核对（第 7 步要用的口径） -/

-- `slotWrite` 出口头在源段终止符 `z` 上，不在新格的 `x` 上
#eval (PvsNP.StepB.slotWrite.run 65
  ⟨Sum.inl (0 : Fin 5), [o, o, z], x, [w, w, s, o, o, z]⟩).head == z
-- 新格是 `encHeadW W k`（`x` 在第 `k+2` 个位置），之后一格正常格是 `encCellW W k`
#eval str (encHeadW 5 1)
#eval str (encCellW 5 1)
