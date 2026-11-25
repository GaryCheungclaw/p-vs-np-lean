import PvsNP.StepMove

/-!
# 语义验算：`moveRight` / `moveLeft` 在具体带子上真跑一遍

不是推理，是 `decide`（内核直接算）。三个例子覆盖：

1. 右移：`W=4`，头格 `v=0`（填充 `w w`），下一格 `v'=1`（一元段 `o o`，后跟一个 `w` 填充）
2. 同一台再往左挪回来（旧标记位置留下一个 `z`，这是对的）
3. 左移：一元段四个 `o` 的格子

判据：零报错、零 sorry。
-/

namespace PvsNP
namespace StepMove

open PvsNP Lookup Lookup.CfgCodec

/-- 右移一格：`x` 从 `ww oo z` 的上一格跳到下一格的 `z` 上。 -/
example : moveRight.run 6 ⟨0, [], x, [w, w, o, o, z, w]⟩
    = ⟨2, [o, o, w, w, z], x, [w]⟩ := by decide

/-- 再往左挪回来。 -/
example : moveLeft.run 6 ⟨0, [o, o, w, w, z], x, [w]⟩
    = ⟨2, [], x, [w, w, o, o, z, w]⟩ := by decide

/-- 左移：一元段四个 `o`。 -/
example : moveLeft.run 6 ⟨0, [o, o, o, o, z], x, []⟩
    = ⟨2, [], x, [o, o, o, o, z]⟩ := by decide

end StepMove
end PvsNP
