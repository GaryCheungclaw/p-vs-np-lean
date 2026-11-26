# T3 · 缺件 B 交付：表区布局适配器（`markGap` / `unmarkGap`）+ dir 接线（`hitDir`）

> 结论：**缺件 B（缝里造 `s` 的镜像适配器）做成了**，而且「缝 → `fillGap`/`carry3`」的接线
> 是逐字对上的（`fillFromGap_run` / `carry3_from_marks`）。**缺件 A 接进了 step1 的命中出口**
> （`hitDir`：命中 → 方向在状态里，带步数与全程不停机）。
> **B3 只做到「入口形状吻合」**：三缝连锁的导航机（`prevGap`）没做，而且 `step1` 交付的那张表
> 是「段与段紧贴、没有缝」的布局，跟带缝表（`Lookup5.tabGap`）不是同一张 —— 见 §5。

---

## 1. 文件

| 文件 | 行数 | 内容 |
|---|---|---|
| `PvsNP/GapAdapt.lean` | 350 | `markGap` / `unmarkGap` / 往返 / `fillFromGap_run` / `carry3_from_marks` |
| `PvsNP/Step1Dir.lean` | 361 | `dirPipe`（`skipF 1 ▸ readDir`）/ `step1Lt_hit_safe` / `hitDir` |
| `PvsNP.lean` | +2 行 import | 两个新模块都进了全量构建 |

零 `sorry` / `admit` / 新 `axiom` / `native_decide`。

---

## 2. B1：缝 `w^(ν+1)` → `x w^(ν-1) s`（就地改写，不搬格子）

**为什么这样设计**：`copyRun`（=`fillGap`=`carry3` 的单抄）入口要 `x | w^pad | s | 源段`，
真表只有 `w^G` 缝。因为 `x + w^pad + s` 正好 `pad+2` 格 = 缝宽 `G`，所以**取 `pad = G-2`，
把缝里首尾两格就地改写成 `x` 和 `s`** 即可，长度不变、不用移位。

### `markGap : TM (Fin 6)`

入口（`ν ≥ 1`、`c ≠ w`，读头在缝第一格）：

```
⟨0, L, w, o^(? )⟩  — 逐字：⟨0, L, w, List.replicate ν w ++ c :: R⟩
```

出口：`⟨4, L, x, List.replicate (ν-1) w ++ s :: c :: R⟩`，步数 **`2ν+3`**。

定理：`markGap_run (ν : ℕ) (hν : 1 ≤ ν) (L) (c) (R) (hc : c ≠ w)`。
状态机：`0` 缝首写 `x` 右行 → `1` 右行走 `w` →（撞到段首非 `w`）退一格到缝尾 `2` 写 `s` 左行 →
`3` 左行走 `w` 见 `x` 接受（`4`）/ 其它拒绝（`5`）。

### `unmarkGap : TM (Fin 5)`（逆机）

入口：`⟨0, L, x, List.replicate (ν-1) w ++ s :: c :: R⟩`
出口：`⟨3, L, w, List.replicate ν w ++ c :: R⟩`，步数 **`2ν+1`**。
（`x` 先写 `y` 当临时记号，回程见 `y` 再写回 `w`。）

### 往返

```
mark_unmark (ν) (hν : 1 ≤ ν) (L) (c) (R) (hc : c ≠ w) :
  ∃ cf : Cfg (Fin 6) ΓL,
    markGap.run (2ν+3) ⟨0, L, w, w^ν ++ c :: R⟩ = cf
    ∧ unmarkGap.run (2ν+1) ⟨0, cf.left, cf.head, cf.right⟩ = ⟨3, L, w, w^ν ++ c :: R⟩
```

即「摆过去再摆回来」带子逐字回到 `L | w^(ν+1) | c…`，读头也回缝第一格（只差状态号，
所以中间要一次「换状态重插」——`TM.run` 在停机态是不动点，不能直接续跑）。

### 接到下游（缺件 B 的落点）

* **`fillFromGap_run`**：`markGap` 的出口带子就是 `GapFill.fillGap`（`copyRun`）的入口，
  于是「缝 + 源段 `encU k`」→「缝里右贴 `s` 出现一份 `o^(k+1)`」：
  ```
  fillFromGap_run (ν k) (hν : 1 ≤ ν) (hk : k+2 ≤ ν-1) (L R) :
    GapFill.fillGap.run ((k+1)*(2*(ν-1)+8) + ((ν-1) + 2*k + 8))
      ⟨0, (markGap.run (2ν+3) ⟨0,L,w,w^ν ++ o :: (o^k ++ z :: R)⟩).left,
          ….head, ….right⟩
    = ⟨8, o^(k+1) ++ (s :: (w^(ν-1-(k+1)) ++ (x :: (o^(k+1) ++ L)))), z, R⟩
  ```
  （这一步 `s` 在 `copy` 右边、`x` 在中间，方向是 `copyRun` 自己的约定；缺件 B 要的
  「查询抄进缝」就是这个。）
* **`carry3_from_marks`**：`Carry.carry3In` 的入口形状 = 三个 `markGap` 出口首尾相接
  （`x w^pad s 段`×3，`pad = ν-1`）；`carry3_run` 的 `run` + 全程不停机直接套上。

---

## 3. B2：命中 → 方向在状态里（`Step1Dir.lean`）

### `dirPipe = skipF 1 ▸ readDir`

`step1Lt_run_hit` 停在 `q'` 段第一个 `o`；`skipF 1` 正好跳过 `q'` 段落在 `g'` 段第一个 `o`
（`readDir` 的入口），`readDir` 再跨过 `g'` 读 `dir`。

入口（`dir = 0`，即 `o z` 段）：

```
⟨Sum.inl (st 1 0), L, o, o^kq z :: o :: (o^vg z :: o :: z :: R)⟩
```
出口（拒绝态 = 向左）：`⟨Sum.inr (Sum.inr 4), o :: (z :: (o^(vg+1) ++ (z :: (o^(kq+1) ++ L)))), z, R⟩`，
步数 **`(kq+2) + 1 + ((vg+2)+1+2)`**。

`dir = 1`（`o o z`）→ 接受态（向右），步数 **`(kq+2) + 1 + ((vg+2)+1+3)`**。
另有 `dirPipe_nohalt_left/right`（全程不停机）。

### `step1Lt_hit_safe`（**原来缺的那条 side condition**）

`BranchLoop` 的 `bl_*` 只给了 miss 路径的安全；命中路径要自己拼：

```
step1Lt_hit_safe (γ g1) (L Rest) (i) (hi : i < costHit γ g1) :
  (step1Lt.run i (hitIn γ g1 L Rest)).state ≠ step1Lt.accept
  ∧ … ≠ step1Lt.reject
```
拼法：`i ≤ tcmp γ` 用 `bl_run_inl` + `cmpU_safe_eq`；`i = tcmp γ + 1` 用
`bl_run_ok_from'`（一步交接，状态 `Sum.inr (Sum.inl hitFin.start)`）；其余用 `bl_run_ok` +
`hitFin_safe`。步数分解：`costHit γ g1 = tcmp γ + 1 + shit g1`（`rfl`）。

### `hitDir = step1Lt ▸ dirPipe`（总机）

* `hitDir_run_left`：入口
  `⟨Sum.inl step1Lt.start, L, o, o^γ z :: o :: (o^γ z :: (o^(g1+1) z :: (o :: o^kq z :: (o :: o^vg z :: (o :: z :: R2))))))⟩`
  → 出口 `⟨Sum.inr (Sum.inr (Sum.inr 4)), …, z, R2⟩`（**命中 + 向左**），
  步数 **`costHit γ g1 + 1 + ((kq+2)+1+((vg+2)+1+2))`**。
* `hitDir_run_right`：同入口但 `dir` 是 `o o z` → 接受态（**向右**），步数 `… + 3`。
* `hitDir_nohalt_left`：前 `costHit γ g1 + 1 + …` 步内不进接受/拒绝。

---

## 4. `#print axioms`（原样）

```
'PvsNP.GapAdapt.markGap_run' depends on axioms: [propext, Quot.sound]
'PvsNP.GapAdapt.unmarkGap_run' depends on axioms: [propext, Quot.sound]
'PvsNP.GapAdapt.mark_unmark' depends on axioms: [propext, Quot.sound]
'PvsNP.GapAdapt.fillFromGap_run' depends on axioms: [propext, Quot.sound]
'PvsNP.GapAdapt.carry3_from_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Dir.dirPipe_run_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Dir.dirPipe_run_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Dir.step1Lt_hit_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Dir.hitDir_run_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Dir.hitDir_run_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Dir.hitDir_nohalt_left' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`bash tools/gate.sh` 三项全过：构建 **3273 jobs**（原 3271，+2 模块）、公理审计全清白、
文档核对全过。

---

## 5. 没做成的点（照实写）

1. **三缝连锁的导航机（`prevGap` / `nextGap`）没做**。`markGap` 一次只处理「读头已在缝第一格」的
   一个缝。要把「缝3 → 缝2 → 缝1」串起来（`toSep3`），还需要一台「从 `x` 出发，跨过左边那一段
   到上一个缝的第一格」的机器（约 5 状态、`a + m + 4` 步，我推导完了但没落地）。
   于是 B3 只交付了「入口形状吻合」：`carry3_from_marks`（形状层面）+ `fillFromGap_run`（单缝）。
2. **更关键的布局不匹配**：`step1`（缺件 C）交付的表是 `entP` —— 每项 **4 段紧贴**
   （`q | g | q' | g'`，段与段之间没有缝），而 `markGap`/`carry3` 要的是 **段与段之间有 `w^G` 缝**
   的表（`Lookup5.tabGap` 那种 5 段表）。所以「命中后把 `q'/g'/dir` 抄进格区」在这张表上**没有缝可造**，
   必须先把 `step1` 的表换成带缝的 5 段布局（或给 entP 段间插入缝）。这是**设计层的缺口**，
   不是接线手艺问题；B2 那条（读 `dir`）不受影响，因为它只要求 `dir` 段紧贴着 `g'`。
3. `markGap`/`unmarkGap`/`dirPipe` 的「全程不停机」：`dirPipe` 有（`dirPipe_nohalt_*`），
   `markGap`/`unmarkGap` **没证**（证明要按相位分段追踪状态，约 40 行/台；本轮时间给了 B2）。
   凡是 `seq` 组合 `markGap` 的地方现在都用「带子逐字交接」的写法绕开（`fillFromGap_run`、
   `mark_unmark`），没有丢信息，但如果将来要把它塞进大机器，还需要这两条安全引理。
4. `dir` 的取值约定：本文件只做 `dir ∈ {0,1}`（`o z` = 左、`o o z` = 右），`readDir` 里
   `d ≥ 2` 兜底走「左」。真表要 Three-way（比如 `dir = 2` 表示「不动」）还得扩 `readDirCore`。

## 6. commit

* `911e179` markGap（`2ν+3`）
* `8260cc8` unmarkGap + 往返 `mark_unmark`
* `2331b1c` `dirPipe` + `step1Lt_hit_safe` + `hitDir`
* `674ec98` `GapAdapt` 接 `fillGap`/`carry3` + 进全量构建 + gate + 本笔记
* `810622c` 三处 `decide` 真跑验算（`markGap` 7/9 步、`unmarkGap` 5 步）

## 7. 定点验算（真跑，不套定理）

```lean
example : markGap.run 7 ⟨0, [], w, [w,w,o]⟩   = ⟨4, [], x, [w,s,o]⟩   := by decide  -- ν=2
example : unmarkGap.run 5 ⟨0, [], x, [w,s,o]⟩ = ⟨3, [], w, [w,w,o]⟩   := by decide  -- ν=2
example : markGap.run 9 ⟨0, [], w, [w,w,w,o]⟩ = ⟨4, [], x, [w,w,s,o]⟩ := by decide  -- ν=3
```
