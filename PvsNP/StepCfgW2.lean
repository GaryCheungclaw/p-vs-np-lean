import PvsNP.StepChain12
import PvsNP.Carry

/-!
# T3 · 缺件 D 装配第二步：带「状态镜像格」的定宽编码（`encCfgW₂` / `decCfgW₂`）

`NOTES_T3_gapD_design.md` §2 选定候选 1：**状态槽钉在配置段第 0 格**，它的值源是紧跟其后的
**状态镜像格**。本文件只做编码层，不动任何既有定理（纯加法）。

## 布局（左→右）

```
L（左文，以地标 s 收尾）  |  状态格 encCellW W q  |  s  |  镜像格 encCellW W m  |  数据格 encCellsW W vs
                             └── 槽位（永远第 0 格）        └── 值源，解码时丢弃
```

和 `CfgCodec.encCfgW` 的关系只有一格之差：**镜像格就是 `vs` 的第 0 格**
（`encCfgW₂_eq`，逐字定义相等）⇒ 旧往返定理原样可推，旧定理一条不用改。

两处和设计文档对齐的细节：

* **前地标 `s` 不进编码**：它属于左文（`cfgW₂In` 的左文 = `s :: L'`），
  所以 `encCfgW₂` 的字符串从状态格首符号开始（`cfgW₂In_band`）；
* **镜像格解码时丢弃**：`decCfgW₂` 返回 `(q, vs)`，镜像是机器中间的「值源」，
  不是配置的一部分（`decCfgW₂_encCfgW₂`）。
  状态格与镜像格之间那个 `s` 正是 `copyRun` 出口留在「新槽格」与「源段」之间的那个
  （`StepBGapD.slotOut_rev`）。

判据：零 sorry、零新 axiom（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace StepB

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepPhase (not_mem_x_append)

set_option autoImplicit false

/-! ## 1. 布局与两个等价写法 -/

/-- 带状态镜像格的定宽配置：状态格 + `s` + 镜像格 + 数据格串。 -/
def encCfgW₂ (W q m : ℕ) (vs : List (ℕ × Bool)) : List ΓL :=
  encCellW W q ++ (s :: (encCellW W m ++ encCellsW W vs))

/-- **镜像格就是 `vs` 的第 0 格**：`encCfgW₂` 与 `encCfgW` 逐字相等。 -/
theorem encCfgW₂_eq (W q m : ℕ) (vs : List (ℕ × Bool)) :
    encCfgW₂ W q m vs = encCfgW W q ((m, false) :: vs) := rfl

/-- 长度：状态格 `W` + 分隔符 1 + 镜像格 `W` + 数据格 `W * |vs|`。 -/
theorem encCfgW₂_length (W q m : ℕ) (vs : List (ℕ × Bool))
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (hvs : ∀ v ∈ vs, v.1 + 2 ≤ W) :
    (encCfgW₂ W q m vs).length = W + 1 + W * (vs.length + 1) := by
  have hmem : ∀ v ∈ (m, false) :: vs, v.1 + 2 ≤ W := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hm
    · exact hvs v hv'
  rw [encCfgW₂_eq, encCfgW_length W q ((m, false) :: vs) hq hmem]
  simp

/-- 状态格与镜像格都没有 `x`（`x` 全带唯一，留给头格）。 -/
theorem not_mem_x_state_mirror (W q m : ℕ) : x ∉ encCellW W q ++ encCellW W m :=
  not_mem_x_append (x_not_mem_encCellW W q) (x_not_mem_encCellW W m)

/-! ## 2. 解码（丢镜像格）与往返 -/

/-- 读定宽配置，丢掉镜像格（燃料 = 数据格数）。 -/
def decCfgW₂ (W n : ℕ) (l : List ΓL) : Option (ℕ × List (ℕ × Bool)) :=
  match decCfgW W (n + 1) l with
  | some (q, _ :: cs) => some (q, cs)
  | _ => none

/-- **往返**：`decCfgW₂` 把 `encCfgW₂` 写出去的东西原样读回来（镜像格丢弃）。 -/
theorem decCfgW₂_encCfgW₂ (W q m : ℕ) (vs : List (ℕ × Bool))
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (hvs : ∀ v ∈ vs, v.1 + 2 ≤ W) :
    decCfgW₂ W vs.length (encCfgW₂ W q m vs) = some (q, vs) := by
  have hmem : ∀ v ∈ (m, false) :: vs, v.1 + 2 ≤ W := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hm
    · exact hvs v hv'
  unfold decCfgW₂
  rw [show vs.length + 1 = ((m, false) :: vs).length from rfl, encCfgW₂_eq,
    decCfgW_encCfgW W q ((m, false) :: vs) hq hmem]

/-- `decCfgW` 的「一步化简」：状态格读完（`decCell` 给出状态与剩余），
跳掉填充之后连上分隔符，剩下的就是读数据格。 -/
theorem decCfgW_step (W n : ℕ) (l : List ΓL) (q : ℕ) (p2 r : List ΓL)
    (hdec : Lookup.CfgCodec.decCell l = some (q, false, p2))
    (hskip : skipW p2 = s :: r) :
    decCfgW W n l
      = (match decCellsAuxW n r with
          | none => none
          | some q1 => some (q, q1.1)) := by
  unfold decCfgW
  rw [hdec]
  dsimp only
  rw [hskip]
  rfl

/-- **后缀无关的往返**：`decCfgW₂` 后面还跟着东西也不影响（数据格读满就停）。
第 7 步整趟装配的带子上，配置段右边永远还有内容，所以这一条是要用的形状。 -/
theorem decCfgW₂_append (W q m : ℕ) (vs : List (ℕ × Bool)) (R : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (hvs : ∀ v ∈ vs, v.1 + 2 ≤ W) :
    decCfgW₂ W vs.length (encCfgW₂ W q m vs ++ R) = some (q, vs) := by
  have hmem : ∀ v ∈ (m, false) :: vs, v.1 + 2 ≤ W := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hm
    · exact hvs v hv'
  have hq2 : Lookup.CfgCodec.decCell (encCfgW W q ((m, false) :: vs) ++ R)
      = some (q, false, List.replicate (W - (q + 2)) w
          ++ (s :: encCellsW W ((m, false) :: vs) ++ R)) := by
    rw [encCfgW, List.append_assoc]
    exact decCellW_encCellW W q hq (s :: encCellsW W ((m, false) :: vs) ++ R)
  have hskip : skipW (List.replicate (W - (q + 2)) w
      ++ (s :: encCellsW W ((m, false) :: vs) ++ R))
      = s :: (encCellsW W ((m, false) :: vs) ++ R) := by
    rw [skipW_replicate]
    simp [skipW, s, w]
  have hcells := decCellsAuxW_encCellsW W ((m, false) :: vs) R hmem
  have hstep := decCfgW_step W ((m, false) :: vs).length
    (encCfgW W q ((m, false) :: vs) ++ R) q
    (List.replicate (W - (q + 2)) w ++ (s :: encCellsW W ((m, false) :: vs) ++ R))
    (encCellsW W ((m, false) :: vs) ++ R) hq2 hskip
  unfold decCfgW₂
  rw [show vs.length + 1 = ((m, false) :: vs).length from rfl, encCfgW₂_eq, hstep, hcells]
/-! ## 3. 前地标 `s` 归左文：入口格局与整带形状 -/

/-- 配置段入口：左文 = `s :: L'`（地标在头上），头压状态格首符号 `o`。
状态空间取 `Fin 4` 只是为了对齐 `StepPhase.readState`（阶段 1 的入口）。 -/
def cfgW₂In (W q m : ℕ) (vs : List (ℕ × Bool)) (L' R : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨0, s :: L', o, (encCfgW₂ W q m vs).tail ++ R⟩

/-- `encCellW` 以 `o` 开头：`o :: tail` 就是它自己。 -/
theorem encCellW_cons_tail (W q : ℕ) (rest : List ΓL) :
    o :: (encCellW W q ++ rest).tail = encCellW W q ++ rest := by
  unfold encCellW
  rw [List.replicate_succ]
  rfl

/-- `encCfgW₂` 也以 `o` 开头：`o :: tail` 就是它自己。 -/
theorem cons_tail_encCfgW₂ (W q m : ℕ) (vs : List (ℕ × Bool)) :
    o :: (encCfgW₂ W q m vs).tail = encCfgW₂ W q m vs :=
  encCellW_cons_tail W q (s :: (encCellW W m ++ encCellsW W vs))

/-- 入口与 `StepPhase.readState_run_cfg` 的入口**逐字一致**（`vs` 换成 `(m, false) :: vs`）：
第 7 步整趟装配的出口只要落成 `cfgW₂In`，下一轮阶段 1 就能原样接。 -/
theorem cfgW₂In_readState (W q m : ℕ) (vs : List (ℕ × Bool)) (L' R : List ΓL) :
    cfgW₂In W q m vs L' R
      = ⟨0, s :: L', o, (encCfgW W q ((m, false) :: vs)).tail ++ R⟩ := rfl

/-- **整带形状**（左→右）：`L'.reverse ++ s :: encCfgW₂ … ++ R`。
前地标只出现在左文里，编码本身不含它。 -/
theorem cfgW₂In_band (W q m : ℕ) (vs : List (ℕ × Bool)) (L' R : List ΓL) :
    (cfgW₂In W q m vs L' R).left.reverse ++ (cfgW₂In W q m vs L' R).head ::
        (cfgW₂In W q m vs L' R).right
      = L'.reverse ++ s :: (encCfgW₂ W q m vs ++ R) := by
  have hhelper : o :: ((encCfgW₂ W q m vs).tail ++ R) = encCfgW₂ W q m vs ++ R := by
    rw [← List.cons_append, cons_tail_encCfgW₂]
  show (s :: L').reverse ++ (o :: ((encCfgW₂ W q m vs).tail ++ R)) = _
  rw [hhelper, List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 4. 具体验算（内核 `decide` 真跑）

`W = 5`、状态 `1`、镜像 `2`、数据格 `(0,·)`（普通）+ `(3,·)`（头）。
带子左→右：`o,o,z,w,w | s | o,o,o,z,w | o,z,w,w,w | o,o,o,o,x`。
（`encCellW 5 3` 的填充为 `W-(3+2) = 0`，所以头格就是 `o,o,o,o,x`。） -/

example : encCfgW₂ 5 1 2 [(0, false), (3, true)]
    = [o, o, z, w, w, s, o, o, o, z, w, o, z, w, w, w, o, o, o, o, x] := by decide

-- 往返（镜像格 `2` 被丢掉，数据格原样回来）
example : decCfgW₂ 5 2 (encCfgW₂ 5 1 2 [(0, false), (3, true)])
    = some (1, [(0, false), (3, true)]) := by decide

-- 后缀不影响（右边还挂着 `o,o,z` 也照样读）
example : decCfgW₂ 5 2 (encCfgW₂ 5 1 2 [(0, false), (3, true)] ++ [o, o, z])
    = some (1, [(0, false), (3, true)]) := by decide

-- 长度：`5 + 1 + 5*(2+1) = 21`
example : (encCfgW₂ 5 1 2 [(0, false), (3, true)]).length = 21 := by decide

example : cfgW₂In 5 1 2 [(0, false), (3, true)] [] []
    = ⟨0, [s], o, [o, z, w, w, s, o, o, o, z, w, o, z, w, w, w, o, o, o, o, x]⟩ := by
  decide

end StepB
end PvsNP

#print axioms PvsNP.StepB.decCfgW₂_encCfgW₂
#print axioms PvsNP.StepB.decCfgW₂_append
#print axioms PvsNP.StepB.encCfgW₂_length
#print axioms PvsNP.StepB.cfgW₂In_readState
#print axioms PvsNP.StepB.cfgW₂In_band
