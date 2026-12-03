# CARD A53 — 修 `ReadsWithinTheorem` 的那一处 `decide`（A45 时代的第二块补丁）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
可写文件：**只有 `PvsNP/ReadsWithinTheorem.lean`**（现在不在仓库里，在 `quarantine/broken_20261203_2350/`）

## 背景（硬事实）
- L15ak（commit `d884508`）的 `ReadsWithinTheorem.lean` **编不过**，在 `2f39fbb` 被移出仓库。
- 失败点一处：**某个 `decide` 合成失败**（`decide` 不能在这种规模/这种定义上关掉目标）。
- 内容价值很高，别丢：它证明了 `ReadsWithin`（读偏移 ≤ 10）**不是定理**——反例 `offW 11 1023 = 11 > 10`，且 `w ≤ 10` 时全穷举成立、`w = 10` 恰好取到 10（紧）。这条反例已经被 P6 写进论文 §7.1，**所以这个文件必须救回来**，否则论文引的机器证据没有对应代码。

## 要做
1. `cp quarantine/broken_20261203_2350/ReadsWithinTheorem.lean PvsNP/ReadsWithinTheorem.lean`（**只 cp，不动原件**）。
2. 先跑一次拿到**准确的出错位置**：
   `lake env lean PvsNP/ReadsWithinTheorem.lean > /tmp/rw.log 2>&1; echo EXIT=$?; grep -n "error:" /tmp/rw.log`
3. 只修那一处 `decide`。常规三种修法，按顺序试：
   - ① 换 `native_decide`（若原目标是纯可计算命题，且你确认库里别处也这么用）；
   - ② 拆成小步：把 `decide` 的合取/大枚举拆成逐条 `decide` 再 `⟨…⟩` 拼起来；
   - ③ 给这条 `decide` 加 `set_option maxRecDepth 100000 in` / 提高 `maxHeartbeats`（只在本条定理前局部开）。
4. **不许降级结论**：`offW 11 1023 = 11`、`widthMax 10 = 10`、`threshold_tight`、`ten_ne_eleven` 这几条陈述一个字不许改。真修不动就注释掉那一条并在报告里写清。
5. 验证（**必须按这个口径，别用管道后的 EXIT**）：
   - `grep -c "error:" /tmp/rw.log` == **0**
   - `lake build PvsNP.ReadsWithinTheorem > /tmp/rw2.log 2>&1; echo EXIT=$?` 且 `grep -c "error:" /tmp/rw2.log` == 0
   - 公理表里没有任何一条带 `sorryAx`

## 硬规矩
- ❌ 不许 `lake env lean x.lean | head` 之后报 EXIT=0（上一张卡就栽在这，`pipestatus` 在 zsh 里取不到、`head` 还会截掉 error）
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只 `git add PvsNP/ReadsWithinTheorem.lean`，严禁 `git add -A`
- 零 sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
- 编译过立刻 commit，message：`A53 修 ReadsWithinTheorem 的 decide: <修法>; 反例 11!=10 保住; error: 0; 零sorry零axiom lake build EXIT=0`

## 报告（≤10 行）
出错的确切位置与目标形状｜用了哪种修法（①/②/③ 或组合）｜四条关键陈述有没有被改动（必须「一个字没动」）｜`grep -c "error:"`（必须 0）｜公理表有无 `sorryAx`｜`lake build` EXIT｜commit｜行数
