# CARD L15af — 5 位机器的任意带长整圈保持

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/BandW5.lean`（唯一可写文件）

## 背景
- L15w（`PvsNP/BandAnyWidth.lean`，commit `341f0c2`）：`11 ≤ w → BandOK (sW w)` 且任意 `k` 圈闭合——但那是 **4 位块**那条线
- L15ab（`PvsNP/CapstoneW5.lean`，commit `2a2a0b3`）：5 位块收口到 `k ≤ 30`，机器是复用的 `realTM18b` + `startKw w k`

**缺的**：5 位块那条线上，带长的前提（`BandOK`）还没人写明并验证。这张卡把它补上。

## 要做
1. `bandOK_w5`：5 位块配置（`startKw 5 k` 所在的那条带）满足 `BandOK`，带长给出具体数
2. `band_ok_all_widths_w5`：对 5 位块那条线，任意带长 `11 ≤ W` 都满足 `BandOK`（承接 L15w 的结论，写清在哪一层复用）
3. `lap_any_width_w5`：`11 ≤ W → 5 位块跑一圈后状态 127、块 `some 1``
4. `lap_chain_any_width_w5`：`11 ≤ W → k 圈后状态 127、块 `some k``（`k ≤ 30`）
5. `#eval` 实测：带长 `18 / 20 / 40` 各跑一圈，打印 `(W, 状态, 块)`，全 `true`；并证一个具体不等（如 `18 ≠ 20`）
6. 若 5 位线复用不了 4 位线的 `sW`（配置结构不同），**必须写清差在哪**，并给出 5 位线自己的构造函数

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/BandW5.lean`；不改 `BandAnyWidth.lean` / `CapstoneW5.lean` / `BandPrecondition.lean`
- 不要 `ls` 仓库；只读卡片 + 上述三个文件的定理签名
- 只 `git add PvsNP/BandW5.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.BandW5`
- 零 sorry / admit / 新 axiom
- 编译过立刻 commit，message：`L15af 5位块任意带长: BandOK+整圈+k圈+实测3带长; 数字18≠20; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..5 各成了没有｜5 位线能不能复用 4 位线的 sW｜带长具体数｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
