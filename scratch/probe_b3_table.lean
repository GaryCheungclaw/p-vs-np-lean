import PvsNP.EnumTable

/-! 探针 T7 第三批 · 第 2 件：字段布局对齐真跑。 -/

set_option maxRecDepth 100000

namespace ProbeB3Table

open PvsNP PvsNP.EnumLoop PvsNP.Count PvsNP.Lookup

/-- 具体的一台 `SpaceDecider`：`k = 3`、`m = 2`（`0` 空白 / `1` 记号），δ 全停。 -/
def Sd : SpaceDecider where
  k := 3
  m := 2
  M := TM.ofData (0, 1, 2, 0, fun b => if b then 1 else 0, fun _ _ => (0, 0, Dir.stay))
  d := 0

/-- 位串打印（`1` / `0`）。 -/
def bs (l : List Bool) : String :=
  String.join (l.map (fun b => if b then "1" else "0"))

def tab : List Bool := Tape.dropHead Sd [] 0 (codeBits Sd [] 0)

-- ① 整段 `codeBits`、A 段（headPrefix）、表段
#eval bs (codeBits Sd [] 0)
#eval (Tape.headPrefix Sd [] 0).length
#eval bs tab
#eval bs (tabBits Sd)
#eval (tab == tabBits Sd)

-- ② 表段长度账：Σentries + 3·(k·m)
#eval (tabBits Sd).length
#eval ((tableFlat Sd).sum + 3 * (Sd.k * Sd.m))
#eval (tableFlat Sd)
#eval (tableList Sd)

-- ③ 对齐一：拆成四段（候选 y = [true,false]，长度 2）
#eval bs (encInput 2 tab [true, false])
#eval bs (List.replicate 2 true ++ [false] ++ tabBits Sd ++ [true, false])
#eval (encInput 2 tab [true, false] == List.replicate 2 true ++ [false] ++ tabBits Sd ++ [true, false])

-- ④ 对齐二 / 三：解码原样还原；表段读回真表
#eval (decInput (encInput 2 tab [true, false]) == some (2, tabBits Sd, [true, false]))
#eval (Tape.readTable Sd.k Sd.m tab == some (tableList Sd))

-- ⑤ 对齐四 / 五：长度账、候选段就是最后 m 位
#eval (encInput 2 tab [true, false]).length
#eval (2 + 1 + ((tableFlat Sd).sum + 3 * (Sd.k * Sd.m)) + 2)
#eval bs ((encInput 2 tab [true, false]).drop ((encInput 2 tab [true, false]).length - 2))

-- ⑥ 符号层：`CodeBits.unary n` 搬到 ΓL = `o^n z`，而 `encU n` = `o^(n+1) z`（差一个 o）
def gs (l : List ΓL) : String :=
  String.join (l.map (fun g => if g = o then "o" else if g = z then "z" else "?"))

#eval gs ((CodeBits.unary 1).map toΓL)
#eval gs (encU 1)
#eval ((CodeBits.unary 1).map toΓL == encU 1)
#eval gs ((CodeBits.unary 3).map toΓL)
#eval gs (encU 2)

end ProbeB3Table
