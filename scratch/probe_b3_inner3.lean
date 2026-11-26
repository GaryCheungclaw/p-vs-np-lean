import PvsNP.EnumInner

/-!
# 第 3 件：笔记里那两条 `#eval` 的复核探针

`NOTES_T7_b3.md` 的两行表格值是照这台机子实测填的，本文件就是它们的出处
（防「笔记写了 `true`、其实没人跑过」）。
-/

open PvsNP PvsNP.EnumLoop PvsNP.Count

-- 1) `Bpar` 停机在「在家伙 + 一格尾随空白」，不是 `homeAt`
#eval (Bpar.run 8 (homeAt Bpar.start [true, false, true]) ==
        homeBlanks Bpar.accept [true, false, true] 1)
-- 奇偶落哪一支：`[1,0,1]` 偶数个 1 → accept(5)；`[1,0,0]` 一个 1 → reject(6)
#eval (Bpar.run 8 (homeAt Bpar.start [true, false, true])).state
#eval (Bpar.run 8 (homeAt Bpar.start [true, false, false])).state

-- 2) `loopTM B1`（m=3）第 20 步的终点就是 `homeAt (inr 4) (incN 1 000)`
#eval ((loopTM B1).run 20 (homeAt (Sum.inl B1.start) (List.replicate 3 false))).head
#eval ((loopTM B1).run 20 (homeAt (Sum.inl B1.start) (List.replicate 3 false))).right
#eval (incN 1 (List.replicate 3 false))
#eval (incN 5 (List.replicate 3 false))
#eval ((loopTM B1).run 20 (homeAt (Sum.inl B1.start) (List.replicate 3 false)) ==
        homeAt (Sum.inr 4) [true, false, false])
