# NOTES_T3_leftmirror — 左分支（`dir = 0`）镜像导航/搬运机 `slotSep`

日期：2026-11-26 晚 · 工作副本 `/tmp/pvnp_m_a`（分支 `mirror_261126`，起点 `4d5d49b`）
文件：`PvsNP/BranchMirror.lean`（360 行）· 探针 `scratch/probe_mirror.lean`（真跑 `#eval`）

---

## 0. 一句话

`dir = 0` 那支的镜像骨架 `dirStepL`（`StepNavDir`，第 6 步）**出口喂不进 `copyRun`**：
空白段与源段之间少一个 `s`。本块补的 `slotSep` 就干这一件事——右扫空白段、把最后一个 `w`
改写成 `s`、走回游标——出口逐字是 `copyRun` 的入口。**没有**退回镜像 `copyRun`（设计 §5
原估价 100–140 行那条路走通了，只是多一台 70 行的小机）。

## 1. 缝在哪（机器级，不是推）

```
dirStepL 出口（`dirStepL_run` 逐字）：
  ⟨inr(inr 1), s :: L0, x,  w^(v+1) ++ w^npad ++ o^(u+1) ++ z :: R⟩
copyRun 入口（`Carry.copyRun_slot` 逐字）：
  ⟨0,        L,      x,  w^pad ++ s :: encU k ++ R'⟩
```

`dir = 1` 时那个 `s` 是**下一格自己的分隔符**（`moveRight` 出口右文
`w^npad o^(u+1) z :: w^pad2 s :: encU kk :: R` 里现成的，`tail9`）；`dir = 0` 时那一格在右边，
拿不到 ⇒ 必须造。`StepNavDir` 的模块注释写「出口正是 `copyRun` 要的入口形状」——**这句是错的**
（少了 `s`），本块用 `#eval` 钉死了：把 `dirStepL` 出口直接喂 `copyRun`，40 步后状态 `1`、
右文空（它把源段当空格吃掉、跑到带尾找 `s`），永不接受；补上 `slotSep` 之后同一条带子 200 步内
真跑到接受态 `8` 并输出 `slotOut` 形（`#eval`：`ozsooxsoo ⟨z⟩ oozwso`，状态 8）。

## 2. 机器 `slotSep`（`Fin 8`，5 态）

`0` 右扫（`x`/`w` 都往右）；`2` 在最后一个 `w` 上写 `s`、左移；`1` 左扫回 `x`；`3` 接受；`4` 拒绝。
δ 只用一个**非空白**判据（`g ∉ {w, x}`）决定「空白段到头了」。

**为什么是 `Fin 8` 而不是 `Fin 5`**（两个坑都栽过）：
1. `Fin 4` 把字面量 `4` 回绕成 `0` ⇒ `start` 与 `reject` 撞在一起，机器一步不动（`#eval` 才发现）；
2. `Fin 5` 的类型是 `Fin (4+1)`，后面记步数时 `rw [show 4 = 3+1]` 会连**类型里那个 `4`**一起
   抽象掉，报 `motive is not type correct`。`Fin 8`（类型里只有 `7`）两个都躲开。

## 3. 定理清单（全部 `[propext, Quot.sound]`）

| 定理 | 内容 |
|---|---|
| `ss_step_x` / `ss_step_w` / `ss_step_g` / `ss_step2_w` / `ss_step1_w` / `ss_step1_x` | 六条单步（`s` 只在 `2` 态写出） |
| `rep_cons` | `w^n ++ w :: X = w :: (w^n ++ X)`（全 `w` 才能这么搬家） |
| `ss_scan` | 右扫：`|A|+1` 步，`A`（全 `w`）与原头符号全进左文、头压非空白 `g` |
| `ss_scan_state` | 右扫全程状态恒 `0`（含扫完停在 `g` 上那一刻） |
| `ss_back` | 左扫：`m+2` 步回 `x` 并接受 |
| `ss_back_state` | 左扫全程状态恒 `1` |
| `ss_ne` | 工作态 `{0,1,2}` 既 `≠ 3` 也 `≠ 4`（**两条一起**） |
| **`slotSep_run`** | `run (2n+3) ⟨0,L,x, w^n ++ g::R⟩ = ⟨3, L, x, w^(n-1) ++ s :: g::R⟩`（`n≥1, g∉{w,x}`） |
| **`slotSep_run_state`** | `i < 2n+3` ⇒ 状态 `≠ 3 ∧ ≠ 4`（`seq_round` 要的两半） |
| **`slotSep_on_dirStepL`** | 把 `dirStepL` 的出口参数代进去：`n = (v+1)+npad`、源段 `encU u` ⇒ 落点逐字 = `copyRun` 入口（`pad = v+npad`, `k = u`） |

步数账：`slotSepsteps n = 2n+3`（`n = v+1+npad` ⇒ `2v+2npad+5`）。

## 4. 出口形状（逐字，别写「类似右边」）

```
输入： L                                   ⟨x⟩  w^n ++ g :: R            n ≥ 1, g ∉ {w, x}
输出： L                                   ⟨x⟩  w^(n-1) ++ s :: g :: R   状态 3
```

接到 `dir = 0` 分支上（`slotSep_on_dirStepL`）：

```
输入： s :: L0                            ⟨x⟩  w^(v+1+npad) ++ o^(u+1) ++ z :: R
输出： s :: L0                            ⟨x⟩  w^(v+npad) ++ s :: o^(u+1) ++ z :: R   状态 3
```

**左文 `s :: L0` 一个符号都不动**，头仍压在游标 `x` 上，`s` 落在空白段最后一格 —— 右边
`w^(v+npad) ++ s :: encU u ++ R` 就是 `copyRun` 的 `(w^pad ++ s :: encU k ++ R')`，`pad = v+npad`。

## 5. 没做的（老实说）

* **`dirStepL ▸ slotSep ▸ copyRun ▸ backToSep` 的整条 `tail3L` 组合没写**：`seq_round` 要
  `dirStepL` 的前缀安全，而仓库里**没有** `dirStepL_run_state`（`StepNavDir` 只证了
  `dirStepL_run`，它的 `.2` 半句没抽出来）。补它约 35 行，再接 3 台 `seq` 约 35 行 —— 留给
  第 7 步装配（那个人一定也要 `dirStepL_run_state`，这里先记一笔）。
* `slotSep` 的 `2` 态有「非 `w` 就原样写回」的兜底分支，但契约上只在 `w` 上进入（`ss_step2_w`）；
  兜底分支没有对应的定理（也不该有消费者走进去）。
* 设计 §5 的「左分支 100–140 行」：本块 360 行（含注释与 10 条引理），**超**。超的原因是
  「安全半句两半 + 步数账 + 两段扫的状态不变式」本身就要这么多，不是断言错。
