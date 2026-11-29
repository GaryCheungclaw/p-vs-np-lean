import PvsNP.CollapseFinal
import PvsNP.HangKRej

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

/-!
# T5 · 自指接线：ask 设备 → `SliceGap` / `VerifierSimulation`

## 0. 对面要什么（`CollapseFinal.VerifierSimulation` 的输入形状，逐字）

`SliceGap j q`（`Collapse.lean:109` 逐字）要一台 `SpaceDecider`：
`∃ s, ∀ x, acceptsInSpace s.M x (|x|^s.d + s.d) = true ↔ x ∈ sliceLang j q`。

`CollapseFinal` 把它降成 **一个束**（`sliceGap_of_simulation` 已证「束 ⇒ 陈述」）：

```
VerifierSimulation j q :=
  k K : ℕ, M : TM (Fin k) (Fin K), hk : 1 ≤ k, hK : 1 ≤ K,
  sp tp : ℕ[X], T : List Bool → ℕ,
  hspace : ∀ x, ∀ i ≤ T x, (M.run i (M.init x)).space ≤ sp.eval |x|      -- 空间界
  hstep  : ∀ x, T x ≤ tp.eval |x|                                        -- 步数界
  hhalt  : ∀ x, M.halted (M.run (T x) (M.init x))                        -- 停机
  hsem   : ∀ x, ((M.run (T x) (M.init x)).state = M.accept) ↔ x ∈ sliceLang j q  -- 语义
```

四条账里，**只有 `hsem` 是数学内容**；`hspace` / `hstep` 是「把三段的账乘起来」
（`AskSpace.askSpace_poly` 已给数值版），`hhalt` 是出口停机（T4 已给）。
下面两条 `example` 让 Lean 机器核对这个形状（它们只是复述定义，不新增内容）。 -/

namespace PvsNP
namespace SelfRef

open TM
open Polynomial
open PvsNP.CollapseFinal
open PvsNP.AskRoundK
open PvsNP.AskRoundKStart
open PvsNP.SeqBranchK
open PvsNP.SeqBranchK.OutWire

section Interface

/-- 机器核对：`SliceGap` 就是「`SpaceDecider` 逐字 + `x.length^d+d` 预算」。 -/
example (j : ℕ) (q : ℕ[X]) :
    (SliceGap j q) ↔
      ∃ s : SpaceDecider,
        ∀ x : List Bool,
          acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q :=
  Iff.rfl

/-- 机器核对：束 ⇒ `SliceGap`（本文件不重证，只引用）。 -/
example {j : ℕ} {q : ℕ[X]} (h : VerifierSimulation j q) : SliceGap j q :=
  sliceGap_of_simulation h

end Interface

/-! ## 1. 我们的设备差在哪（按四条账逐条对）

`AskRoundKStart.askRoundBK_from_init` 给的是**一台整机的有限步闭式**：

`(askRoundBK k M ask S nout v i0).run (t + k + b + 7) (init x)`
`  = ⟨Sum.inr (i, Sum.inr Ctl.pending), (S.run b (c0 … z)).left, v i, …⟩`

对四条账：

* **`hhalt`（停机）** —— ✅ 有了：`HangKRej.askRoundBK_from_init_halts`（结论状态
  `inr (i0, inr pending)` 恰是整机 `accept`，`Or.inl rfl`）；拒绝支同。
* **`hstep`（步数界）** —— ❌ 差：设备给的是**数字** `t + k + b + 7`，但 `t`、`b` 是
  **随 `x` 变的函数**（内层判机跑到 `ask` 的时刻、子机给出答案的时刻）。要 `tp` 就得
  先有「`t ≤ 某多项式`、`b ≤ 某多项式`」——即内层机与子机各自的多项式步数界。
* **`hspace`（空间界）** —— ⚠️ 半个：`AskSpace` 给的是**三段合成**的数值不等式
  （`space_bound` / `askSpace_poly`）与出口格数 `1+|z|`（`askAnswer_space`），
  但「**每个中间步** `i ≤ T x` 都在 `sp.eval n` 内」是逐相位装配，还没写成一件事。
* **`hsem`（语义）** —— ❌ 差（真正的数学内容）：设备的「接受态」是 `inr (i0, inr pending)`，
  即**答案条入口**，判定内容在「哪条 lane（`i0`）+ 写回符号 `v i0`」里，
  而 `hsem` 要「整数状态 = accept ⇔ `x ∈ sliceLang j q`」。这一层要把
  「枚举 `2^{q.eval n}` 个候选 × 每个候选模拟 `enumDecider j` × lane 的含义」接上。
* **`Fin k` / `Fin 3` 形态** —— ⚠️ 机械差：`SpaceDecider` 要 `TM (Fin k) (Fin m)`；
  我们的整机建在 `(Q ⊕ Ctl k Qs) ⊕ (Fin k × (Q ⊕ Ctl k Qs))` / 任意 `Γ` 上。
  `CollapseFinal.exists_fin_form` 只做 `EnumLoop.loopTM` 一种形状的搬运，本机要同样的
  `reindex` + `mapSym`（`exists_fin_form` 里那两步），纯机械。

**结论：不是一条桥，至少三条。** 但其中「`|z|` 界」这条**是免费的**，见 §2。 -/

/-! ## 2. `|z|` 界：设备**单独**给不出，但设备+内层空间账给得出（这就是全部）

`zOf M x t` 按定义就是内层机第 `t` 步格局的**带子内容**（`Cfg.content`），
所以 `|z| = space`（`Cfg.length_content`，一字不改）——**这一步是免费的、无需任何假设**。
「`|z| ≤ n^e + e`」再往上一层就**不是**设备能给的了：它等价于内层机在第 `t` 步的空间界，
那是**内层机（`enumDecider j`）自己的账**，框架里本来就以 `sp`（`hspace`）的形式由调用方提供。

为什么框架可以接受这个「外部约束」：
1. `sp` 是 `VerifierSimulation` 的**字段**（数据），不是被证的东西；
2. 内层空间界是**任何**「枚举 + 模拟」路线都躲不开的一条（`ASK` 一节的
   `n^e + e` 就是它），把它留在调用方 = 不重复证两遍；
3. 我们**能**证的是它到 `|z|` 的那一跳（`zOf_length_le` / `zOf_length_poly`），
   于是「`hspace` ⇒ `|z| ≤ n^e+e`」是一条真定理，缺口没有藏东西。 -/

section ZBound

variable {Q Γ : Type} [DecidableEq Q]

/-- **`z` 就是带子内容**（逐字，`rfl`）：`zOf` 的 `left.reverse ++ head :: right`
就是 `Cfg.content`。 -/
theorem zOf_eq_content (M : TM Q Γ) (x : List Bool) (t : ℕ) :
    zOf M x t = (M.run t (M.init x)).content := rfl

/-- **`|z| = 空间`**：免费（`Cfg.length_content`）。设备单独能给的**全部**就是这条。 -/
theorem zOf_length_eq_space (M : TM Q Γ) (x : List Bool) (t : ℕ) :
    (zOf M x t).length = (M.run t (M.init x)).space :=
  Cfg.length_content _

/-- **`|z|` 界（任意给定格数）**：第 `t` 步空间 ≤ `m` ⇒ `|z| ≤ m`。 -/
theorem zOf_length_le (M : TM Q Γ) (x : List Bool) (t : ℕ) {m : ℕ}
    (h : (M.run t (M.init x)).space ≤ m) : (zOf M x t).length ≤ m := by
  rw [zOf_length_eq_space]; exact h

/-- **`|z|` 界（`n^e + e` 形状）**：这就是 `AskSpace` 里那个 `e` 的来处。 -/
theorem zOf_length_poly (M : TM Q Γ) (e : ℕ) (x : List Bool) (t : ℕ)
    (h : (M.run t (M.init x)).space ≤ x.length ^ e + e) :
    (zOf M x t).length ≤ x.length ^ e + e :=
  zOf_length_le M x t h

/-- 反方向也钉一下：`|z|` 恰好等于 `left.length + 1 + right.length`
（避免有人以为 `zOf` 偷偷裁掉了空白格）。 -/
theorem zOf_length_explicit (M : TM Q Γ) (x : List Bool) (t : ℕ) :
    (zOf M x t).length
      = (M.run t (M.init x)).left.length + 1 + (M.run t (M.init x)).right.length := by
  simp only [zOf_eq_content, Cfg.content, List.length_append, List.length_reverse,
    List.length_cons]
  omega

end ZBound

/-! ## 3. 真桥一：设备出口 = 整机**接受态**（唯一「一条就够」的那条）

`askRoundBK` 的 `accept` 按 `seqBranchK` 的定义就是 `Sum.inr (i0, (ansLane i0).accept)`
`= Sum.inr (i0, Sum.inr Ctl.pending)`——**与 `askRoundBK_from_init` 在 `i = i0` 时的
结论状态逐字相同**。于是「设备出口即接受」不需要任何新内容，只要把两条定义碰一下。
这条一通，`hsem` 的左半边（`state = accept`）就从「跑 100 步之后再判断」变成「到点就是」，
`acceptsInSpace_of_run_accept` 那头接得上。 -/

section AcceptBridge

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (nout : Qs → Option (Fin k))
variable (v : Fin k → Γ) (i0 : Fin k)

/-- **整机接受态的形状**（`rfl`）：`inr (i0, inr pending)`。 -/
theorem askRoundBK_accept :
    (askRoundBK k M ask S nout v i0).accept
      = Sum.inr (i0, Sum.inr (Ctl.pending : Ctl k Qs)) := rfl

/-- **设备出口停机且状态 = 接受态**（`i = i0`）：把 `askRoundBK_from_init`
的结论直接翻译成 `accept`。零新内容。 -/
theorem askRoundBK_from_init_state_accept (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    (b : ℕ)
    (hnone : ∀ j, j < b →
      nout ((S.run j (PvsNP.AskRoundKStart.c0 M S (zOf M x t))).state) = none)
    (hsome : nout ((S.run b (PvsNP.AskRoundKStart.c0 M S (zOf M x t))).state) = some i0) :
    ((askRoundBK k M ask S nout v i0).run (t + k + b + 7)
        ((askRoundBK k M ask S nout v i0).init x)).state
      = (askRoundBK k M ask S nout v i0).accept := by
  rw [AskRoundKStart.askRoundBK_from_init k M ask S nout v i0 hbl x t h hask hacc hrej
    hbuf hlen hhead hnA hnR b i0 hnone hsome, askRoundBK_accept]

/-- **接受 ⇒ `halted`**（设备版）：`acceptsInSpace_of_run_accept` 的两条前提
（`hrun` / `hhalt` / `hacc`）在设备上都是这一条的直接推论。 -/
theorem askRoundBK_from_init_accept_and_halted (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    (b : ℕ)
    (hnone : ∀ j, j < b →
      nout ((S.run j (PvsNP.AskRoundKStart.c0 M S (zOf M x t))).state) = none)
    (hsome : nout ((S.run b (PvsNP.AskRoundKStart.c0 M S (zOf M x t))).state) = some i0) :
    ((askRoundBK k M ask S nout v i0).run (t + k + b + 7)
        ((askRoundBK k M ask S nout v i0).init x)).state
        = (askRoundBK k M ask S nout v i0).accept
      ∧ (askRoundBK k M ask S nout v i0).halted
          ((askRoundBK k M ask S nout v i0).run (t + k + b + 7)
            ((askRoundBK k M ask S nout v i0).init x)) := by
  have hs := askRoundBK_from_init_state_accept k M ask S nout v i0 hbl x t h hask hacc
    hrej hbuf hlen hhead hnA hnR b hnone hsome
  refine ⟨hs, ?_⟩
  show ((askRoundBK k M ask S nout v i0).run (t + k + b + 7)
      ((askRoundBK k M ask S nout v i0).init x)).state = _ ∨ _ = (askRoundBK k M ask S nout v i0).reject
  exact Or.inl hs

end AcceptBridge

/-! ## 4. 剩下的（按优先级，≤3 条）

1. **`hsem`（语义）** —— 无可替代的数学内容：枚举 `2^{q.eval n}` 个候选、每个候选跑
   `enumDecider j`、`nout` 把结果分到 lane、lane `i0` 的含义 = 「是」。
   入口应当是 `EnumLoop` + `routeOut`/`nout` 的语义引理（拒绝支 T4 已给 `nout` 的
   `hnA`/`hnR` 形状），**不是**新加一笔账。
2. **`hstep`（多项式步数）** —— 内层判机的 `t ≤ poly` 与子机的 `b ≤ poly`
   （`t`/`b` 就是设备结论里的两个时刻）。有了这两条，`tp := poly_t + poly_b + 7`
   的加法是 `Polynomial` 的 `add`（`exists_plan_two` 吃得下）。
3. **`hspace`（逐相位空间）** —— 把 `AskSpace` 的三段（判机 `n^d+d`、扫描 `k+2`、
   子机 `(n^e+e)^D+D`）写成「每个 `i ≤ T x` 都 ≤ 合成多项式」；
   `space_bound`/`askSpace_poly` 已给数值部分，缺的是相位带子的单调拼接
   （`asksInSpace` 家族 `AcceptSpace` 里应已有一半）。
4. **（机械）`Fin k`/`Fin 3` 形态** —— 照 `exists_fin_form` 那样 `reindex` + `mapSym`。

因此 `ask_to_sliceGap` **不能**写成一条定理：它等价于直接证 `SliceGap`（即 P ≠ NP 方向
的那一步）。本文件**不**伪造它，只把其中**真**的那两件（`|z|` 界、出口=接受态）钉死。 -/

end SelfRef
end PvsNP

#print axioms PvsNP.SelfRef.zOf_eq_content
#print axioms PvsNP.SelfRef.zOf_length_eq_space
#print axioms PvsNP.SelfRef.zOf_length_poly
#print axioms PvsNP.SelfRef.zOf_length_explicit
#print axioms PvsNP.SelfRef.askRoundBK_accept
#print axioms PvsNP.SelfRef.askRoundBK_from_init_state_accept
#print axioms PvsNP.SelfRef.askRoundBK_from_init_accept_and_halted
#print axioms PvsNP.CollapseFinal.sliceGap_of_simulation
