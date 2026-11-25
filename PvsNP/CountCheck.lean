import PvsNP.CountBits

/-!
# T5 语义验算（不是新证明，是防止定理陈述写歪）

每条都是 `decide` 直接算出来的，跑的是 `countTM` 本体，不是推理。
-/

set_option maxRecDepth 200000
namespace PvsNP
namespace Count

open PvsNP Count


-- 一轮：最低位 0 → 写 1（4 步）
example : countTM.run 4 (st1 (pack [false])) = st1 (pack [true]) := by decide
-- 一轮：true 后紧跟 0 → 6 步
example : countTM.run 6 (st1 (pack [true, false])) = st1 (pack [false, true]) := by decide
-- 一轮：两个 1 再 0 → 8 步
example : countTM.run 8 (st1 (pack [true, true, false])) = st1 (pack [false, false, true]) := by decide
-- 溢出：3 位全 1 → 4 步（m+1）
example : countTM.run 4 (st1 (pack [true, true, true])) = ⟨4, List.replicate 3 (some false) ++ [none], none, []⟩ := by decide

-- m=3 全流程：0→1→2→3→4→5→6→7→溢出
example :
    countTM.run (4 + 6 + 4 + 8 + 4 + 6 + 4 + 4)
      (st1 (pack (List.replicate 3 false))) = ⟨4, List.replicate 3 (some false) ++ [none], none, []⟩ := by decide

end Count
end PvsNP
