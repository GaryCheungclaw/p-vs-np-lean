import PvsNP.HeadTM3
import PvsNP.CfgCodec

/-!
# ΓH 版配置编码（纯语法件）

主线机器都在 `ΓH = Fin 10` 上，而 `CfgCodec.lean` 的配置编码全在 `ΓL = Fin 7` 上。
本文件把「一元段 + 格子 + 整配置」的编码搬到 ΓH，并给出与 ΓL 的对齐引理
（`embSH_encU`），供后面 `mapSym` 提升后仍吃 ΓH 编码。

* 符号嵌入 `embSH : ΓL → ΓH`：`z↦hz, o↦ho, s↦hs, x↦hx, w↦2, y↦4, t↦6`（单射）
* 格子 `encCellH v = ho^(v+1) hz`、头格 `encHeadH v = ho^(v+1) hx`
* 解码 `decCellH` 与往返 `decCellH_encCellH` / `decCellH_encHeadH`
* 整配置 `encCfgH = <状态格 encCellH q> hs <格子串>` 与长度闭式

判据：零 sorry、零 admit、无新 axiom。
-/

namespace PvsNP
namespace Lookup
namespace CfgH

open PvsNP.HeadTM3

/-! ## 一、符号嵌入 `ΓL → ΓH` -/

/-- `w ↦ 2`。 -/
abbrev embW : ΓH := 2
/-- `y ↦ 4`。 -/
abbrev embY : ΓH := 4
/-- `t ↦ 6`。 -/
abbrev embT : ΓH := 6

/-- ΓL 的七个符号逐个送进 ΓH（名字都取 ΓH 里的正规记号）。 -/
def embSH : ΓL → ΓH := fun c =>
  if c = z then hz
  else if c = o then ho
  else if c = s then hs
  else if c = x then hx
  else if c = w then embW
  else if c = y then embY
  else embT

@[simp] theorem embSH_z : embSH z = hz := by unfold embSH; simp [z]
@[simp] theorem embSH_o : embSH o = ho := by unfold embSH; simp [z, o]
@[simp] theorem embSH_s : embSH s = hs := by unfold embSH; simp [z, o, s]
@[simp] theorem embSH_x : embSH x = hx := by unfold embSH; simp [z, o, s, x]
@[simp] theorem embSH_w : embSH w = embW := by unfold embSH; simp [z, o, s, x, w]
@[simp] theorem embSH_y : embSH y = embY := by unfold embSH; simp [z, o, s, x, w, y]
@[simp] theorem embSH_t : embSH t = embT := by unfold embSH; simp [z, o, s, x, w, y, t]

/-- **嵌入是单射**（七个名字两两不同）。 -/
theorem embSH_inj : Function.Injective embSH := by decide

/-! ## 二、ΓH 版一元段与格子 -/

/-- 普通格子：`ho^(v+1) hz`。 -/
def encCellH (v : ℕ) : List ΓH := List.replicate (v + 1) ho ++ [hz]

/-- 头所在格子：`ho^(v+1) hx`。 -/
def encHeadH (v : ℕ) : List ΓH := List.replicate (v + 1) ho ++ [hx]

/-- 数一格里的 `ho`（原始计数 = `v+1`）。 -/
def decCellHC : List ΓH → Option (ℕ × Bool × List ΓH)
  | [] => none
  | c :: r =>
    if c = ho then
      match decCellHC r with
      | none => none
      | some p => some (p.1 + 1, p.2.1, p.2.2)
    else if c = hz then some (0, false, r)
    else if c = hx then some (0, true, r)
    else none

/-- 读一格，返回 `(值, 是否带头标, 剩下的)`。 -/
def decCellH (l : List ΓH) : Option (ℕ × Bool × List ΓH) :=
  match decCellHC l with
  | none => none
  | some p => some (p.1 - 1, p.2.1, p.2.2)

theorem encCellH_length (v : ℕ) : (encCellH v).length = v + 2 := by
  simp [encCellH, List.length_append, List.length_replicate]

theorem encHeadH_length (v : ℕ) : (encHeadH v).length = v + 2 := by
  simp [encHeadH, List.length_append, List.length_replicate]

/-! ## 三、往返 -/

theorem decCellHC_encCellH : ∀ (v : ℕ) (r : List ΓH),
    decCellHC (encCellH v ++ r) = some (v + 1, false, r)
  | 0, r => by simp [encCellH, decCellHC, hz, ho]
  | v + 1, r => by
    have h : encCellH (v + 1) ++ r = ho :: (encCellH v ++ r) := by
      simp [encCellH, List.replicate_succ, List.cons_append]
    rw [h]
    simp [decCellHC, ho, decCellHC_encCellH v r]

theorem decCellHC_encHeadH : ∀ (v : ℕ) (r : List ΓH),
    decCellHC (encHeadH v ++ r) = some (v + 1, true, r)
  | 0, r => by simp [encHeadH, decCellHC, hz, ho, hx]
  | v + 1, r => by
    have h : encHeadH (v + 1) ++ r = ho :: (encHeadH v ++ r) := by
      simp [encHeadH, List.replicate_succ, List.cons_append]
    rw [h]
    simp [decCellHC, ho, decCellHC_encHeadH v r]

/-- **普通格往返**。 -/
theorem decCellH_encCellH (v : ℕ) (r : List ΓH) :
    decCellH (encCellH v ++ r) = some (v, false, r) := by
  simp [decCellH, decCellHC_encCellH]

/-- **头格往返**。 -/
theorem decCellH_encHeadH (v : ℕ) (r : List ΓH) :
    decCellH (encHeadH v ++ r) = some (v, true, r) := by
  simp [decCellH, decCellHC_encHeadH]

/-! ## 四、整配置 -/

/-- 写一串格子（`h = true` 的那格用 `hx` 收尾）。 -/
def encCellsH : List (ℕ × Bool) → List ΓH
  | [] => []
  | (v, h) :: t => (if h then encHeadH v else encCellH v) ++ encCellsH t

/-- 整配置：状态格 + 分隔符 `hs` + 格子串。 -/
def encCfgH (q : ℕ) (vs : List (ℕ × Bool)) : List ΓH :=
  encCellH q ++ (hs :: encCellsH vs)

/-- 拆出状态段：`encCfgH` 的头就是 `encCellH q` 的形状。 -/
theorem encCfgH_state (q : ℕ) (vs : List (ℕ × Bool)) :
    encCfgH q vs = encCellH q ++ hs :: encCellsH vs := rfl

/-- 读状态段（用 ΓH 的解码器）。 -/
theorem decCellH_encCfgH (q : ℕ) (vs : List (ℕ × Bool)) :
    decCellH (encCfgH q vs) = some (q, false, hs :: encCellsH vs) := by
  rw [encCfgH_state, decCellH_encCellH]

theorem encCellsH_length : ∀ (vs : List (ℕ × Bool)),
    (encCellsH vs).length = (vs.map (fun p => p.1 + 2)).sum
  | [] => by simp [encCellsH]
  | (v, h) :: t => by
    have ih := encCellsH_length t
    cases h with
    | false => simp [encCellsH, encCellH_length, ih]
    | true => simp [encCellsH, encHeadH_length, ih]

/-- **长度闭式**：`(q+2)` 状态格 + `1` 分隔符 + 各格 `(v+2)`。 -/
theorem encCfgH_length (q : ℕ) (vs : List (ℕ × Bool)) :
    (encCfgH q vs).length = q + 3 + (vs.map (fun p => p.1 + 2)).sum := by
  simp [encCfgH, encCellH_length, encCellsH_length, List.length_cons]
  omega

/-! ## 五、与 ΓL 的对齐 -/

/-- ΓL 的一元段经 `embSH` 提升后就是 ΓH 的普通格。 -/
theorem embSH_encU (n : ℕ) : List.map embSH (encU n) = encCellH n := by
  simp [encU, encCellH, List.map_append, List.map_replicate, List.map_cons]

/-- ΓL 的头格经 `embSH` 提升后就是 ΓH 的头格。 -/
theorem embSH_encHead (v : ℕ) :
    List.map embSH (CfgCodec.encHead v) = encHeadH v := by
  simp [CfgCodec.encHead, encHeadH, List.map_append, List.map_replicate, List.map_cons]

/-- 整串格子也逐点对齐。 -/
theorem embSH_encCells (vs : List (ℕ × Bool)) :
    List.map embSH (CfgCodec.encCells vs) = encCellsH vs := by
  induction vs with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨v, h⟩ := p
    cases h with
    | false => simp [CfgCodec.encCells, encCellsH, ih, CfgCodec.encCell, embSH_encU]
    | true => simp [CfgCodec.encCells, encCellsH, ih, embSH_encHead]

/-- **整配置对齐**。 -/
theorem embSH_encCfg (q : ℕ) (vs : List (ℕ × Bool)) :
    List.map embSH (CfgCodec.encCfg q vs) = encCfgH q vs := by
  simp [CfgCodec.encCfg, encCfgH, embSH_encU, embSH_encCells]

end CfgH
end Lookup
end PvsNP
