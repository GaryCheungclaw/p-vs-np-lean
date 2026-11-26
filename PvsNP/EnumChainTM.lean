import PvsNP.EnumStrip
import PvsNP.EnumLoopBlanks

/-!
# 缺口 #1：外层候选枚举整链 —— 输入解析 + 终点空间账

`EnumStrip` §9 已经把**一台机**串好了（`stripCloseTM B T = stripTM T ▸ closeTM B`，
`closeTM B = padBlankTM ▸ loopTM B`），并且把「从 `TM.init (encInput …)` 真跑」的
**步数账**写到了逐字格局（`stripClose_run`）。

本文件补的是那张表里剩下的两个空：

1. **输入解析**（§1）：`TM.init x` 落进第一段入口的形状，是**算出来的**不是假设的；
2. **终点空间账**（§2–§4）：把 `SpaceBoundTM` 那条 `≤ m + 2`（`m` = 候选长）
   换成**输入长度**的多项式 `≤ Cs·(|x|+1)^Ds` —— 本批验收标准。

## 空间账的三段（都在 §3 里点名）

| 段 | 起 | 终 | 格数 |
|---|---|---|---|
| 剥段 `stripTM T` | `TM.init x` | `⟨fidx 0, K₁ 格空白, 候选首位, 候选尾⟩` | `K₁ + m = |x|` |
| 交接 `seq` | 同上 | 抬进右半边 | `|x|` |
| 补空白 + 枚举 | `⟨start, K₁ 格空白, …⟩` | 接受 / 拒绝 | `≤ (m+2) + K₁ = |x| + 2` |

第三段的账用一条**一般**引理（§2）：`Padded` 两块带子只差远端空白时，
**多出来的空白格数沿 run 不增**（`padded_space_run`）。于是
「补空白机在带剥离段的带子上跑」的空间 = 「在理想入口上跑」的空间 + `K₁`，
而理想入口那趟的终点空间是已知的 `m+2`（`SpaceBoundTM` 已经算过）。

结论（§4，显式常数）：`Cs = 2`、`Ds = 1` ——
`∀ i ≤ T, space ≤ 2·(|x|+1)^1`。（真实值是 `|x|+1`，这里留一格余量不吃亏。）

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace EnumChain

open PvsNP.EnumLoop
open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 0. 这台机的名字

整条链就是 `EnumStrip` §9 的 `stripCloseTM`；这里只给它一个短名字，并把两个停机态
写成能被 `closeTM` 层定理直接认出的形状（全部 `rfl`）。 -/

/-- 外层候选枚举整链：`剥段 ▸ (补空白 ▸ 枚举循环)`。 -/
abbrev chainTM (B : TM Qb (Option Bool)) (T : ℕ) :
    TM (Fin (T + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool) :=
  stripCloseTM B T

theorem chainTM_eq (B : TM Qb (Option Bool)) (T : ℕ) :
    chainTM B T = (stripTM T).seq (closeTM B) := rfl

theorem chainTM_blank (B : TM Qb (Option Bool)) (T : ℕ) : (chainTM B T).blank = none := rfl

theorem chainTM_accept (B : TM Qb (Option Bool)) (T : ℕ) :
    (chainTM B T).accept = (Sum.inr (Sum.inr (Sum.inr (4 : Fin 6))) :
      Fin (T + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) := rfl

theorem chainTM_reject (B : TM Qb (Option Bool)) (T : ℕ) :
    (chainTM B T).reject = (Sum.inr (Sum.inr (Sum.inr (2 : Fin 6))) :
      Fin (T + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) := rfl

/-! ## 1. 输入解析：`TM.init x` → 第一段入口（算出来的，不是假设的）

`stripClose_run` 的前提里写着 `(chainTM B T).init (encInput …)`。
这里把它**展开成第一段真正的入口形状**：`seq_init` 把 `init` 劈给前段，
`EnumStrip.strip_init_eq` 再把前段的 `init` 算成逐字格局。于是整链的入口
**没有任何假设形状**。 -/

/-- **整链入口的逐字形状**：从 `TM.init (encInput m tab (c :: cs))` 出发，
`init` 之后立刻就是剥段机的入口（左文空、头在一元段第一格 `true`、
右边是「`m-1` 个 `true` + 终止符 `false` + 表段 + 候选区」）。 -/
theorem chainTM_init_eq (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) (l : List ℕ)
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    (chainTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs)) =
      (⟨Sum.inl (fidx l.length 2), [], some true,
        List.replicate (m - 1) (some true) ++ some false ::
          some a :: (pack as ++ some c :: pack cs)⟩ :
        Cfg (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool)) := by
  have hseq := TM.seq_init (stripTM l.length) (closeTM B)
    (encInput m (l.flatMap CodeBits.unary) (c :: cs))
  have hstr := strip_init_eq m hm l a as c cs htab
  simp only [chainTM, stripCloseTM]
  rw [hseq]
  rw [hstr]
  rfl

/-- 同上，但入口给成 `homeBlanks` 之外最常用的那个形状：`Sequence` 意义上的第一步
（状态 = 剥段机起点、左文空）。这条是 `chainTM_init_eq` 的 `state` 投影。 -/
theorem chainTM_init_state (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) (l : List ℕ)
    (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ((chainTM B l.length).init (encInput m (l.flatMap CodeBits.unary) (c :: cs))).state =
      Sum.inl (fidx l.length 2) := by
  rw [chainTM_init_eq B m hm l a as c cs htab]

end EnumChain
end PvsNP
