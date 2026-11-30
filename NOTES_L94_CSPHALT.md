# L94 · `hCsp` 与 `hhalt` 两条命名槽已填（`hspace_normE_filled`：只剩 `hPsp`）

**状态**：绿。`lake env lean PvsNP/SliceFamilyCspHalt.lean` → **EXIT=0**
（仅 mathlib 本地改动 warning）。新文件 `PvsNP/SliceFamilyCspHalt.lean`（241 行），
**未改任何已存在 `.lean`**。三条 `#print axioms` 全部 `[propext, Classical.choice, Quot.sound]`
—— 零 sorry / 零 admit / 零假定理。

## 0. 起点（L90）

`SliceFamilyPerQ.hspace_normE`（L90, `EXIT=0`）的 `hspace` 逐 `q` 版只剩三条命名槽：

| 槽 | 内容 | L94 结果 |
|---|---|---|
| `hPsp` | 前端跑完 `frontSteps` 步带子 `≤ |x|^e + e` | ❌ **仍剩（真缺口，不碰）** |
| `hCsp` | 枚举链从交接带跑 `s` 步 `≤ |x|^e + e` | ✅ **已填**（`hCsp_perQ`） |
| `hhalt` | 整链在 `frontSteps + 1 + s` 已停机 | ✅ **已填**（`hhalt_perQ`） |

## 1. `hCsp_perQ` —— 真填了，不需要补 `export` 实例

L59 那条 `chainTM_space_padded_entry`（`SliceFamilyChainSpace`）要的是
「交接带与 `entryTape B l m` 只差远端空白」的 `PaddedTape`。
**这个实例本来就白给**：`ChainFront` 的定义（`EnumChainFull.lean:190`）第二个字段
就是 `∃ L a R, P.run (p x) (P.init x) = ⟨P.accept, L, a, R⟩ ∧ PaddedTape (entryTape B l (mOf x)) ⟨L,a,R⟩`，
而 `PvsNP.SliceFamilyFront.sliceChainFront` 从 `hH`/`hCT` 直接产出 `ChainFront`。
所以没有「`export` 实例证不出来」这回事 —— 直接 `obtain` 出来用。

装配链：

```
hideal  : 理想链 j ≤ s 步 ≤ |x|^normE + normE          -- L90 已证
hPsp    : 前端最后一步带子 ≤ |x|^e + e                  -- 槽（唯一剩余）
hpad    : PaddedTape (entryTape B l m) ⟨L,a,R⟩          -- ChainFront.export
────────────────────────────────────────────────────────
chainTM_space_padded_entry
  ⇒ 链从 ⟨start,L,a,R⟩ 第 j 步 ≤ (|x|^normE + normE) + (L.length+1+R.length)
  ⇒ ≤ (|x|^normE + normE) + (|x|^e + e)                 -- add_le_add_left hBf
  ⇒ ≤ |x|^(normE+e+1) + (normE+e+1)                     -- pow_add_pow_add_le (V2)
```

结论写成 `handoffCfg`（L90 的 `def`）形状，靠 `simp only [handoffCfg, hrunP]` 对齐。

## 2. `hhalt_perQ` —— 一条 `simpa`

`PvsNP.SliceFamilyV2.seq_chain_halted_of_ideal`（V2 §2 的 `hhalt` 桥）：
`ChainFront` + 理想链 `s` 步已停机 ⇒ `P ▸ chainTM` 在 `p x + 1 + s` 已停机。
本文件的 `fullTM` 就是 `frontTM ▸ chainTM`（`abbrev`），`p := frontSteps …`，
接口逐字对上 —— `simpa [fullTM]` 直接过。`hih` 由 L80
`chainTM_ideal_halted_budget_restricted`（吃 `Witness` + `hs`）供给。

## 3. `hspace_normE_filled` —— 只剩 `hPsp`

`hideal`（L90 `chainTM_space_le_normE_restricted`）、`hih`（L80 受限停机）都由
`Witness B b (q.eval |x|)` + 数值 `hb : b + 2m + 7 ≤ C·m^E0` 现证；
`hCsp`/`hhalt` 是 §1/§2；`s := Nq`（= L90/L80 的显式步数预算）。

```
∀ T, ∀ t ≤ T,
  (fullTM B l Hof CT q).run t (init x) |space| ≤ |x|^N + N,
  N := normE (coeffsOf q) (l.flatMap CodeBits.unary) + e + 1
```

**剩余前提一览**：`hH` · `hCT`（机器站，L 系列老接口）· `hblank`/`hne`/`hl` ·
`htab : l.flatMap CodeBits.unary = a :: as` · `Witness` + `hb`（可满足时的语义数据）·
`hm : 1 ≤ q.eval |x|` · `hn : 1 ≤ |x|` · `he : 1 ≤ e` · **`hPsp`（唯一机器语义槽）**。

## 4. ⚠️ 诚实边界 1：指数是 `normE + e + 1`，不是裸 `normE`

L59 的 `padded_entry` 是**加法**：`链(交接带) ≤ 链(理想入口) + 交接带格数`。
L90 的理想链界 `≤ n^normE + normE` 已把 `normE` 这档用完，再叠加 `n^e + e`
必须靠「指数留一档」吸收：`(n^normE+normE) + (n^e+e) ≤ n^(normE+e+1) + (normE+e+1)`
（`dT5, e ≥ 1`，`pow_add_pow_add_le`）。

这**不是**偷换目标：`sliceMachineForAllD` 的 `d` 逐 `q` 自由
（`sliceMachineForAllD_S : .S n = n^(D q) + D q` 对任意 `D` 成立），
取 `D q := normE (coeffsOf q) tab + e + 1` 即逐 `q` 复现同一个 `S`。

**若要严格裸 `normE`**：需把 `SliceFamilyNorm.pow_le_norm_core` 末段重证成
`encLen^dT5 + dT5 + (n^e + e) ≤ n^normE + normE`。core 内部实际达到的指数是
`E0 + (L+1)·dT5 = normE - dT5`（有一档 `dT5` 余量），所以数学上可行，
但那是 `Norm` 那边的新算术，**L94 没做**，不算已填。

## 5. ⚠️ 诚实边界 2：`hPsp` 仍是真缺口

`hPsp`（泛 `q` 前端空间）本文件**没碰**，与 L90 结论一致：
L66 `SliceFamilyPsp.hPsp` 只覆盖 `Hof` 的两系数版，`coeffsOf q` 的任意 Horner 站空间账没有。
这是纯前端段的活（空间 = 带子长 + 常数），与 `normE` 指数无关。
另注：`e` 现在出现在最终指数 `N` 里（`N = normE + e + 1`），
即切片机的 `d` 依赖前端空间指数 `e` —— 形式上合法（`e` 是对全 `q,x` 的常数），
但如果后续要把 `d` 与 `e` 解耦，就得回到 §4 那条「裸 `normE`」的算术上。

## 6. 一句话

**`hCsp` / `hhalt` 两条槽机检填掉了**（`ChainFront.export` 白给 `PaddedTape`，
不需要新实例；停机桥一条 `simpa`）。`hspace` 逐 `q` 版现在只剩 **`hPsp` 一条**，
外加一条**已公开的**指数位移 `normE → normE + e + 1`。
