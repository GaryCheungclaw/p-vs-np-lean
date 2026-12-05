# CARD A53c — 修 `ReadsWithinTheorem`（现在仓库里有 5 个 error，不是 1 个）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
可写文件：**只有 `PvsNP/ReadsWithinTheorem.lean`**（已在仓库里、untracked，14090 字节）

## 现状（上一个子线死前留的话）
- 文件是从 `quarantine/broken_20261203_2350/` 拷回来的，拷回来后它发现「**5 errors（4 blocks）**」，正要开始改就被网关重启掐死了。
- 已知其中一类：某个 `decide` 合成失败（原卡的说法），但**实际不止一处**，别只盯那一处。

## 要做
1. 先拿到准确错误清单：
   `lake env lean PvsNP/ReadsWithinTheorem.lean > /tmp/rw.log 2>&1; grep -n "error:" /tmp/rw.log`
   **按行号逐条列出来**（错误行 + 一句话原因），别急着改。
2. 逐个修，顺序从**最独立**的先用常规三种修法：
   - ① 换 `native_decide`（纯可计算命题）
   - ② 把大 `decide` 拆成逐条 `decide` 再拼 `⟨…⟩`
   - ③ 局部 `set_option maxRecDepth 100000 in` / 提高 `maxHeartbeats`
3. **四条关键陈述一个字不许改**（已被论文引用）：
   `offW 11 1023 = 11`（`counter_value`）、`widthMax 10 = 10`、`threshold_tight`、`ten_ne_eleven`。
4. 修不动的部分：**注释掉那条定理**并在文件里写明「未完成 + 缺什么」，`零 sorry`。
5. 验证（照这个口径，别用管道后的 EXIT）：
   - `grep -c "error:" /tmp/rw.log` == **0**
   - `lake build PvsNP.ReadsWithinTheorem > /tmp/rw2.log 2>&1; echo EXIT=$?`；`grep -c "error:" /tmp/rw2.log` == 0
   - `grep -c "sorryAx" /tmp/rw2.log` == **0**

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 不改任何其它文件；`git add` 只加 `PvsNP/ReadsWithinTheorem.lean`
- ❌ 不许 `lake env lean x.lean | head` 后报 EXIT=0
- 零 sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
- commit message：`A53c 修 ReadsWithinTheorem: N处error全清(逐条列修法) 或诚实注释M条; 反例11!=10保住; error:0 无sorryAx`

## 报告（≤10 行）
错误清单（几处、各一行原因）｜每处用了哪种修法｜哪几条只能注释掉（写明缺什么）｜四条关键陈述动了没（必须没动）｜`error:` 计数｜`sorryAx` 计数｜commit｜行数
