# CARD L15v — 把块宽绕回接到整机上（任意 w）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/BlockWrapMachine.lean`（唯一可写文件）

## 背景
L15s（`PvsNP/BlockWrap.lean`，commit `32bea3f`）已证**纯算术**版：`wrap_at_cap` / `wrap_after_cap` / `wrap_periodic` / `not_saturating`。但 P1 指出缺口 ③「整机任意 `w` 未接」——也就是说：真机 `realTM24` 跑第 `2^w` 圈时，读数真的是 `wrap w`，这条链没接上。

## 要做
1. `readout_eq_wrap`：把真机一圈结束后的块读数写成 `wrap w k`（可以用已有 `SavitchCapstone` 的块结论 + `BlockWrap.wrap_succ` 递推，**不许重证 34 步细节**，直接引用）
2. `machine_at_cap`：`0 < w → 跑完第 2^w 圈后读数 = 0`（引用 1 + `wrap_at_cap`）
3. `machine_after_cap`：`0 < w → 跑完第 2^w + j 圈后读数 = j % 2^w`
4. `machine_not_saturating`：`0 < w`，第 `2^w − 1` 圈读数满值，第 `2^w` 圈读数 0（真机层面复述 `not_saturating`）
5. `#eval` 实测：`w=4` 时第 15／16／17 圈真实块读数（应 15／0／1），并与 `wrap 4 k` 逐项对照打印 `true`

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/BlockWrapMachine.lean`；不改 `BlockWrap.lean`、不改 `SavitchCapstone`
- 只 `git add PvsNP/BlockWrapMachine.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.BlockWrapMachine`
- 零 sorry / admit / 新 axiom
- 若真机侧引不出（缺某条块读数定理），**必须报出缺的具体定理名**，不许糊过去
- 编译过立刻 commit，message：`L15v 绕回接整机: 任意w第2^w圈读0+第2^w+j读j+不饱和; 数字15≠16; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..5 各成了没有｜缺哪条定理（若有）｜实测三圈读数（带 ≠）｜commit｜行数｜EXIT｜公理表
