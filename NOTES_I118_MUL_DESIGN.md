# I118 · mulTM 设计（未交付前的蓝图）

带子布局：`[a 段: 1|mk] # [b 段: 1|bar] [输出: yy^k] 空白`

符号：0=one 1=hash 2=blank 3=mk 4=yy 5=bar。状态 `Fin 11`：

| q | 作用 | 规则要点 |
|---|---|---|
| 0 | 入口右行到 `#` 再回左 | one/mk→right；hash→(1,hash,left) |
| 1 | 行到最右未消费的 1 并吃掉 | hash→left；mk→left；one→(2,mk,stay)；blank→(7,blank,stay) |
| 2 | 回 `#` 右侧进 b 段 | mk→right；hash→(3,hash,right) |
| 3 | 点掉 b 段最左未点格 | bar→right；one→(4,bar,stay)；yy/blank→(5,g,stay) |
| 4 | 右行到输出尾写一格 yy | one/bar/yy→right；blank→(6,yy,stay) |
| 5 | 左行回 `#` 并复原 bar→1 | bar→(5,one,left)；yy/one→left；hash→(1,hash,left) |
| 6 | 弹回 `#`（保持 bar） | yy/bar/one→left；hash→(3,hash,right) |
| 7 | 收尾：a 段清成空白 | mk/one→(7,blank,left)；blank→(8,blank,right) |
| 8 | 收尾：b 段清空、yy→1 | one/mk/hash/bar→(8,blank,right)；yy→(8,one,right)；blank→(9,blank,stay) |
| 9 | 接受 | 停 |
| 10 | 拒绝（不用） | 停 |

轮次格局 `T i k := ⟨1, 1^(a-i-1), one, mk^i ++ hash :: (1^b ++ yy^k)⟩`（读头在下一个未消费的 1 上）。

一轮 = 标记(1) + q2 回到 b 段首(i+2) + b 次弹跳 + 复原回 `#`（q5）+ q1 左行过 mk^(i+1) 落到下一个 1。
弹跳 j（第 j+1 次，j=0..b-1，b 段为 bar^j 1^(b-j)，输出 yy^(k+j)）：
q3 越过 j 个 bar 再点掉 1（j+1）；q4 右行 (b-j-1)+(k+j) 再写 yy（+1）；q6 左行 (k+j+1)+b 回 `#`（+1 转 q3）。
⇒ 每次约 `2j+2k+2b+3`，一轮合计约 `2i + 3b² + 2bk + 3b + 6`。

入口（a≥1）：q0 右行 a-1 步到 `#`，转 (1,hash,left)，再左行 a-1 步到第一个 1 ⇒ `2a-1` 步到 `T 0 0`。
收尾：q1 见 blank ⇒ q7 左清 a 段 ⇒ q8 右扫（b 段→空白，yy→1）⇒ 接受；净内容 `空白^a 空白 空白^b 1^(ab) 空白` = `outBlock (a*b)`。

总步数：`a` 轮累计 ≈ `a²b²` 量级 ⇒ 界 `≤ 64·(a+1)·(b+1)·(ab+1)²`（二次于输出长度 ab，不是线性于 a+b）。
空间：带长 `a+b+ab+1` = `O(a*b)`（a,b ≥ 1）。

## 卡点（为什么本轮没交）
- 需要 3 层嵌套归纳（轮 i → 弹跳 j → 单步走带）＋ 8 条走带引理；每条都要和 `replicate` 的语法形状对齐，
  前两台（add/le）已证明这类对齐是本任务的主要工作量（le 一台就迭代 ~15 轮编译）。
- 本条单带机的诚实下界观察：每次往输出尾写一格都要横穿当前输出（Θ(ab) 格），
  所以这台机器的时间是 Θ((ab)²) 量级；卡面若要求对 `a+b` 二次，这一设计达不到（见交接卡第 5 条要求如实写）。
