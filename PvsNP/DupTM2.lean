import PvsNP.LenPrinter

/-!
# 一元加倍机（brick 2）：`1^a` → `2a`

方案一要把 `|x|^d` 个 `true` 写进查询缓冲。`d` 次「按当前长度再来一遍」就需要
**在不带计数器的情况下把一个一元块翻倍**。

巧处：不用计数器，用**标记**。在原块末尾写分隔符 `#`，然后反复：

1. 从右往左找到最右一个还没标记的 `1`（走的时候 `X` 和 `#` 都跨过去）
2. 把它标成 `X`
3. 跑到最右端，写一个**拷贝** `C`
4. 回到步骤 1

全部标记完就走到左端空白处接受。此时带上是 `X^a # C^a`，个数 `a + a = 2a`。
循环**不是数出来的**，是「找不到 `1` 了就撞到左端空白」撞出来的。

字母表 `Γ₅`：`0` 空白、`1` 记号、`2` 标记 `X`、`3` 分隔符 `#`、`4` 拷贝 `C`。
状态：`0` 加分隔符、`1` 跑到右端、`2` 标记、`3` 从右往左找、`4` 接受、`5` 拒绝、`6` 左退一格。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 五符号字母表。 -/
abbrev Γ₅ : Type := Fin 5

def c0 : Γ₅ := ⟨0, by decide⟩
def c1 : Γ₅ := ⟨1, by decide⟩
def cX : Γ₅ := ⟨2, by decide⟩
def cH : Γ₅ := ⟨3, by decide⟩
def cC : Γ₅ := ⟨4, by decide⟩

/-- 一元加倍机。 -/
def dupTM2 : TM (Fin 7) Γ₅ where
  start := 0
  accept := 4
  reject := 5
  blank := 0
  inp := fun b => if b then c1 else cX
  δ := fun q g =>
    if q.val = 0 then
      -- 找右端空白，写 `#`，右移停在新的空白上，转「先左退一格」
      if g = 0 then (⟨6, by decide⟩, cH, Dir.right) else (⟨0, by decide⟩, g, Dir.right)
    else if q.val = 1 then
      -- 跑到右端空白，写一个拷贝 `C`，右移停在新的空白上，转「先左退一格」
      if g = 0 then (⟨6, by decide⟩, cC, Dir.right) else (⟨1, by decide⟩, g, Dir.right)
    else if q.val = 2 then
      -- 标记：`1` → `X`，右移进「跑到右端」
      (⟨1, by decide⟩, cX, Dir.right)
    else if q.val = 3 then
      -- 往左找：遇到 `1` 就转标记；遇到空白说明全标完了，接受；其余继续左移
      if g = c1 then (⟨2, by decide⟩, g, Dir.stay)
      else if g = 0 then (⟨4, by decide⟩, g, Dir.stay)
      else (⟨3, by decide⟩, g, Dir.left)
    else if q.val = 6 then
      -- 左退一格，交回「往左找」
      (⟨3, by decide⟩, g, Dir.left)
    else (q, g, Dir.stay)

end PvsNP
