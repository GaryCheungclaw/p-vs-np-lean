import PvsNP.StepMove

/-!
# T3 阶段 4 第一块：把头格擦成空白（`eraseCell`，机器 + 语义验算）

`phaseWrite` 第一步是把当前头格的一元段抹掉，格子变成「一整格填充 `w`」：

```
o^(v+1) x w^(W-(v+2))   -->   w^(v+1) x w^(W-(v+2))
```

长度不变，所以后面的格子一个都不用挪。

`eraseCell` 用 5 个状态（`Fin 5`）：

* `0` 起点（脚下必须是 `x`）：`x` 写回，左移，进 `1`
* `1` 抹：`o` → 改写成 `w`，左移；撞到上一格的终止符 `z` 写回 `z`，右移，进 `2`
* `2` 回来：`w` → 右移（走过刚抹出来的一串）；`x` → 停下，进 `3`
* `3` 接受；`4` 拒绝

🔴 **踩过的坑**：一开始写成 `Fin 4`、`reject := 2`，而「回来」那一段也用状态 `2`。
于是 `TM.halted` 在状态 `2` 成立，机器一到那儿就再也不动了 —— 判断「机器在不在跑」
只看状态是否等于 `accept` / `reject`。**设计状态表时，工作状态绝不能和 accept/reject 撞号。**

本文件目前只有**机器 + 具体带子上的 `decide` 验算**；`run` 引理（`2v+5` 步、
左边堆 `w^(v+1) ++ z :: L`）还没证完，草稿在 `/tmp/StepErase_wip2.lean`，
卡在「`replicate (v+1) w` 要先 `List.replicate_succ` 折成 `w :: …` 才能喂给
`er_step_z`」这类列表整形上，不是数学问题。

判据：零报错、零 sorry。
-/

namespace PvsNP
namespace StepErase

open PvsNP Lookup Lookup.CfgCodec

/-- 把当前头格擦成空白。 -/
def eraseCell : TM (Fin 5) ΓL where
  start := 0
  accept := 3
  reject := 4
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = x then (1, x, Dir.left) else (4, g, Dir.stay))
    else if q = 1 then
      (if g = o then (1, w, Dir.left)
       else if g = z then (2, z, Dir.right) else (4, g, Dir.stay))
    else if q = 2 then
      (if g = w then (2, g, Dir.right)
       else if g = x then (3, x, Dir.stay) else (4, g, Dir.stay))
    else (q, g, Dir.stay)

/-! ## 语义验算（内核 `decide`，不是推理） -/

/-- 三个 `o` 的一元段：`o o o z | x | w w` → `w w w z | x | w w`。 -/
example : eraseCell.run 11 ⟨0, [o, o, o, z], x, [w, w]⟩
    = ⟨3, [w, w, w, z], x, [w, w]⟩ := by decide

/-- 一个 `o`：`o z | x` → `w z | x`。 -/
example : eraseCell.run 7 ⟨0, [o, z], x, []⟩
    = ⟨3, [w, z], x, []⟩ := by decide

end StepErase
end PvsNP
