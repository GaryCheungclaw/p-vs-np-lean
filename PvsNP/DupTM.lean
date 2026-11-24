import PvsNP.LenPrinter

/-!
# 一元加倍机（brick 2）：`1^a` → `2a` 个 `1`

方案一要把 `|x|^d` 个 `true` 写进查询缓冲。`d` 次「按当前长度再来一遍」就需要
**在不带计数器的情况下把一个一元块的规模翻倍**。

巧处：不需要计数器。先在一元块末尾加分隔符 `#`，然后反复「把最左边一个未标记的
`1` 标成 `X`，跑到 `#` 后面再写一个 `1`」，直到左边只剩 `#` 为止。
这样 `1^a` 变成 `X^a # 1^a`，总数 `a + a = 2a`。

字母表 `Γ₄`：`0` 空白、`1` 记号、`2` 标记 `X`、`3` 分隔符 `#`。

状态：`0` 加分隔符、`1` 找未标记、`2` 跑到尾、`3` 跑回左端、`4` 接受、`5` 拒绝。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 四符号字母表：`0` 空白、`1` 记号、`2` 己标记、`3` 分隔符。 -/
abbrev Γ₄ : Type := Fin 4

/-- `Γ₄` 的常用符号。 -/
def b0 : Γ₄ := ⟨0, by decide⟩
def b1 : Γ₄ := ⟨1, by decide⟩
def bX : Γ₄ := ⟨2, by decide⟩
def bH : Γ₄ := ⟨3, by decide⟩

/-- 一元加倍机。 -/
def dupTM : TM (Fin 6) Γ₄ where
  start := 0
  accept := 4
  reject := 5
  blank := 0
  inp := fun b => if b then b1 else bX
  δ := fun q g =>
    if q.val = 0 then
      -- 初始：跑到右端空白，写 `#`，回左端
      if g = 0 then (⟨3, by decide⟩, bH, Dir.left) else (⟨0, by decide⟩, g, Dir.right)
    else if q.val = 1 then
      -- 找最左未标记
      if g = b1 then (⟨2, by decide⟩, bX, Dir.right)
      else if g = bH then (⟨4, by decide⟩, g, Dir.stay)
      else (⟨1, by decide⟩, g, Dir.right)
    else if q.val = 2 then
      -- 跑到右端空白写一个 `1`
      if g = 0 then (⟨3, by decide⟩, b1, Dir.left) else (⟨2, by decide⟩, g, Dir.right)
    else if q.val = 3 then
      -- 跑回左端（走到空白）
      if g = 0 then (⟨1, by decide⟩, g, Dir.right) else (⟨3, by decide⟩, g, Dir.left)
    else (q, g, Dir.stay)

end PvsNP
