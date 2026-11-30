import PvsNP.InterpBTranscribeFin4Final

/-!
# L263 · 单轮六段整串 `land_round_run`（Cfg 级，可直接折叠）

**不改任何已存在 `.lean`。** 承接 L256（`PvsNP/InterpBTranscribeFin4Final.lean`，`ecaf309`）：
L256 交齐了 4 个跨机粘合件，但单轮 6 段整串与折叠归纳未闭合（NOTES §0「未交付」）。

本文件把**单轮 6 段**拼成一整串 **Cfg 等式**（不是 `allCells`），因此可以逐轮折叠：

```
sc₁（回扫 fix + 左扫） → lx(2) + land_step（landStepTM）
 → sc₂（fix + 左扫回位） → go(8) + ins1（ret_run）
```

5 处 `Cfg.castState` 接缝全部显式钉死。出口写成 `seedCfg`（= 下一轮入口的同一形状），
故 `land_round_first` 只是 `B := []` 的实例，折叠归纳可直接 `rw` 衔接。

## 几何（按 L256 NOTES §2 逐格重算，一处勘误见 §4）

入口（Cfg，`left` 是最前格在前的反序）：
`seedCfg mark pad (s :: g :: rest) T B = ⟨⟨fix⟩, T.reverse ++ (regSeq sep (s::g::rest)).reverse ++ [mark] ++ B, pad, []⟩`
出口：`seedCfg mark pad (g :: rest) (T ++ [sep, sep]) (Bstep s B)`。

即一轮消耗符号 `s`，`T` **增两格**（两处 `fix`：轮首 `sc₁` 与段 4 `sc₂` 各写一个 `sep`；
L256 NOTES §2 记的是 `T ++ [sep]`，与实际机器几何差一格 —— 勘误见 §4）。

判据：零 `sorry`/`admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM
open PvsNP.InterpBTranscribeWide

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {Γ : Type} [DecidableEq Γ] {mark pad sep : Γ} {blk : Γ → BlockSim.Blk4}
  {ι : Option Bool → Γ}

/-! ## §0 形状别名（让陈述与证明用同一个词） -/

/-- 一轮里「`g` 之后的尾巴」：`g` 的 regSeq 后三格 ++ 更远未展开区 ++ `T` ++ `sc₁` 写的 `sep`。 -/
def R3f (sep : Γ) (rest T : List Γ) : List Γ :=
  sep :: sep :: sep :: (regSeq sep rest ++ T ++ [sep])

/-- 块 `s` 展成 4 格（tape 正序）。 -/
def blkL (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) (s : Γ) : List Γ :=
  (BlockSim.Blk4.toList (blk s)).map ι

/-- 段 4 的 `pre`：从原头格右侧回扫要跨过的整段。 -/
def preF (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) (sep pad : Γ) (s g : Γ)
    (rest T : List Γ) : List Γ :=
  (g :: R3f sep rest T).reverse ++ [pad, pad, pad] ++ (blkL blk ι s).reverse

/-- 一轮之后的 `B`：新沉积的 `[pad,pad,pad] ++ 块(s) 反序 ++ [mark]` 前插。 -/
def Bstep (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) (mark pad : Γ) (s : Γ)
    (B : List Γ) : List Γ :=
  [pad, pad, pad] ++ (blkL blk ι s).reverse ++ [mark] ++ B

/-- 轮入口的标准形（`land_round_run` 的出口就是它，故可折叠）。 -/
def seedCfg (sep mark pad : Γ) (ws T B : List Γ) : Cfg (ScSt Γ) Γ :=
  ⟨⟨ScPh.fix⟩, T.reverse ++ (regSeq sep ws).reverse ++ [mark] ++ B, pad, []⟩

@[simp] theorem blkL_eq (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) (s : Γ) :
    blkL blk ι s = [ι (blk s).c0, ι (blk s).c1, ι (blk s).c2, ι (blk s).c3] := rfl

@[simp] theorem blkL_reverse (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) (s : Γ) :
    (blkL blk ι s).reverse = [ι (blk s).c3, ι (blk s).c2, ι (blk s).c1, ι (blk s).c0] := rfl

/-- `Cfg.castState` 作用在**字面配置**上时直接换状态（只对字面形开火，不动 `run` 形状的接缝）。 -/
theorem Cfg.castState_mk {Q Q' Γ : Type} (q : Q') (q0 : Q) (l : List Γ) (h : Γ) (r : List Γ) :
    Cfg.castState (⟨q0, l, h, r⟩ : Cfg Q Γ) q = ⟨q, l, h, r⟩ := rfl

/-- `blkL` 全非 `mark`（段 4 的 `hpre` 前提）。 -/
theorem blkL_ne (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) (s : Γ)
    (hbm : ∀ b : Option Bool, ι b ≠ mark) :
    ∀ x ∈ blkL blk ι s, x ≠ mark := by
  intro x hx
  simp only [blkL_eq] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hbm _
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hbm _
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hbm _
  rcases List.mem_singleton.mp hx
  exact hbm _

/-! ## §1 `ret_run` 的 Cfg 版（段 5+6 串接的精确出口形状）

L256 的 `ret_run` 只给 `allCells`，丢了入口配置；折叠需要 Cfg 形状。
这里用同样的三段 `rw`（`go_run8` → `ins1_run`）但目标是 Cfg。 -/

/-- **回位尾段串接（Cfg 版）**：`goTM` 盲走 8 格后 `ins1TM` 把 `▷` 插到该轮符号 `s` 前。
出口 Cfg：状态 `⟨⊥, run⟩`、头在该段之后的空白、左带显式给出。 -/
theorem ret_run_cfg (J : List Γ) (m b1 b2 b3 b4 c1 c2 c3 s : Γ) (rest : List Γ)
    (hs : s ≠ pad) (hrest : ∀ x ∈ rest, x ≠ pad) (hsep : sep ≠ pad) :
    (ins1TM pad).run ((rest ++ [sep]).length + 1 + 1)
        (Cfg.castState
          ((goTM pad).run 8
            ⟨0, J, m, b1 :: b2 :: b3 :: b4 :: c1 :: c2 :: c3 :: s :: (rest ++ [sep])⟩)
          ⟨m, In1Ph.run⟩)
      = ⟨⟨pad, In1Ph.run⟩,
          ([m] ++ (s :: (rest ++ [sep]))).reverse ++
            (c3 :: c2 :: c1 :: b4 :: b3 :: b2 :: b1 :: m :: J), pad, []⟩ := by
  rw [go_run8]
  simp only [Cfg.castState]
  rw [ins1_run (blank := pad) m (c3 :: c2 :: c1 :: b4 :: b3 :: b2 :: b1 :: m :: J) s
        (rest ++ [sep]) hs (append_sep_all_ne (pad := pad) (sep := sep) rest hrest hsep)]

/-! ## §2 单轮六段整串 -/

def roundNest (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) (mark pad sep : Γ) (B : List Γ)
    (s g : Γ) (rest T : List Γ) : Cfg (ScSt Γ) Γ :=
    Cfg.castState
      ((ins1TM pad).run ((R3f sep rest T ++ [sep]).length + 1 + 1)
        (Cfg.castState
          ((goTM pad).run 8
            (Cfg.castState
              ((scTM pad mark sep).run ((preF blk ι sep pad s g rest T).length + 3)
                (Cfg.castState
                  ((landStepTM mark pad blk ι).run
                      (2 + (1 + (4 + 1 + ((R3f sep rest T).length + 1 + 3))))
                    (Cfg.castState
                      ((scTM pad mark sep).run
                        ((T.reverse ++ (regSeq sep (s :: g :: rest)).reverse).length + 3)
                        ⟨⟨ScPh.fix⟩,
                          T.reverse ++ (regSeq sep (s :: g :: rest)).reverse ++ [mark] ++ B,
                          pad, []⟩)
                      ⟨LxPh.sc, lxStart pad⟩))
                  ⟨ScPh.fix⟩))
              (0 : ℕ)))
          ⟨mark, In1Ph.run⟩))
      ⟨ScPh.fix⟩

/-- **单轮（continue 轮，`ws = s :: g :: rest`）**：6 段一整串，出口 = 下一轮入口的 `seedCfg`。
`T` 增两格（`T ++ [sep, sep]`）。 -/
theorem land_round_run (B : List Γ) (s g : Γ) (rest T : List Γ)
    (hws : ∀ x ∈ (s :: g :: rest), x ≠ mark)
    (hsm : sep ≠ mark) (hT : ∀ x ∈ T, x ≠ mark) (hpm : pad ≠ mark)
    (hbm : ∀ b : Option Bool, ι b ≠ mark)
    (hsp : s ≠ pad) (hgp : g ≠ pad) (hsep : sep ≠ pad)
    (hrp : ∀ x ∈ rest, x ≠ pad) (hTp : ∀ x ∈ T, x ≠ pad) :
    roundNest blk ι mark pad sep B s g rest T
    = seedCfg sep mark pad (g :: rest) (T ++ [sep, sep]) (Bstep blk ι mark pad s B) := by
  simp only [roundNest]
  have hgm : g ≠ mark := hws g (by simp)
  have hrm : ∀ x ∈ rest, x ≠ mark := fun x hx => hws x (by simp [hx])
  have hsp' : s ≠ pad := hsp
  -- R3 全非 pad / 非 mark
  have hR3p : ∀ x ∈ R3f sep rest T, x ≠ pad := by
    intro x hx
    simp only [R3f] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hsep
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hsep
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hsep
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases mem_regSeq8 (sep := sep) hx with h | h
        · exact hrp x h
        · subst h; exact hsep
      · exact hTp x hx
    · rcases List.mem_singleton.mp hx
      exact hsep
  have hR3m : ∀ x ∈ R3f sep rest T, x ≠ mark := by
    intro x hx
    simp only [R3f] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hsm
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hsm
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hsm
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases mem_regSeq8 (sep := sep) hx with h | h
        · exact hrm x h
        · subst h; exact hsm
      · exact hT x hx
    · rcases List.mem_singleton.mp hx
      exact hsm
  -- 段 1：回扫
  rw [sc_run_lastmark_cfg (T := T) (B := B) (ws := s :: g :: rest) hws hsm hT]
  simp only [Cfg.castState_mk]
  -- 归一化段 1 出口右带
  rw [show regSeq sep (s :: g :: rest) ++ T ++ [sep]
        = s :: sep :: sep :: sep :: g :: R3f sep rest T from by
      simp [regSeq, R3f, List.append_assoc]]
  -- 段 2+3：lx(2) + land_step（同一台机，`run_add` 合并）
  rw [TM.run_add (M := landStepTM mark pad blk ι) 2 (1 + (4 + 1 + ((R3f sep rest T).length + 1 + 3)))]
  rw [lx_scan_to_chk_gen (es := lxStart pad) B s (sep :: sep :: sep :: (g :: R3f sep rest T))]
  rw [land_step_run (es := lxStart pad) (L := mark :: B) s sep sep sep g (R3f sep rest T)
        hsp hgp hR3p]
  simp only [Cfg.castState_mk]
  -- 段 3 出口 → 段 4 入口（左带归一化到 preF）
  rw [show ([pad, pad, pad] ++ (g :: R3f sep rest T)).reverse ++
            (ι (blk s).c3 :: ι (blk s).c2 :: ι (blk s).c1 :: ι (blk s).c0 :: (mark :: B))
        = preF blk ι sep pad s g rest T ++ (mark :: B) from by
      simp [preF, List.reverse_append, List.reverse_cons, List.append_assoc]]
  -- 段 4：回扫（Cfg 版 sc_run_gen，任意左带 B）
  have hpre : ∀ x ∈ preF blk ι sep pad s g rest T, x ≠ mark := by
    intro x hx
    simp only [preF] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_reverse.mp hx with hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hgm
        · exact hR3m x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hpm
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hpm
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hpm
        exact absurd hx (by simp)
    · rcases List.mem_reverse.mp hx with hx
      exact blkL_ne blk ι s hbm x hx
  rw [sc_run_gen (blank := pad) (mark := mark) (sep := sep)
        (pre := preF blk ι sep pad s g rest T) (B := B) (R := []) hsm hpre]
  simp only [Cfg.castState_mk]
  -- 段 4 出口 → goTM 入口（左带归一化）
  rw [show (preF blk ι sep pad s g rest T).reverse ++ [sep]
        = blkL blk ι s ++ [pad, pad, pad] ++ g :: (R3f sep rest T ++ [sep]) from by
      simp [preF, List.reverse_append, List.reverse_cons, List.append_assoc]]
  -- 段 5+6：go(8) + ins1（ret_run_cfg），入口换成 8 格显式展开
  rw [show (⟨0, B, mark, blkL blk ι s ++ [pad, pad, pad] ++ g :: (R3f sep rest T ++ [sep])⟩
              : Cfg ℕ Γ)
        = ⟨0, B, mark,
            ι (blk s).c0 :: ι (blk s).c1 :: ι (blk s).c2 :: ι (blk s).c3 ::
              pad :: pad :: pad :: g :: (R3f sep rest T ++ [sep])⟩ from by
      simp [List.append_assoc]]
  rw [ret_run_cfg (J := B) (m := mark)
        (b1 := ι (blk s).c0) (b2 := ι (blk s).c1) (b3 := ι (blk s).c2) (b4 := ι (blk s).c3)
        (c1 := pad) (c2 := pad) (c3 := pad) (s := g) (rest := R3f sep rest T)
        hgp hR3p hsep]
  simp only [Cfg.castState_mk]
  -- 收尾：左带归一化到 seedCfg
  simp [seedCfg, Bstep, R3f, regSeq, List.reverse_append, List.reverse_cons, List.append_assoc]

/-- **第 1 轮**（`ds = []`，左侧锚点就是 `m = ▷`，`B = []`）：`land_round_run` 的实例。
入口 = 裸初始带 `[m] ++ regSeq sep (s::g::rest) ++ T` 头在末尾空白。 -/
theorem land_round_first (s g : Γ) (rest T : List Γ)
    (hws : ∀ x ∈ (s :: g :: rest), x ≠ mark)
    (hsm : sep ≠ mark) (hT : ∀ x ∈ T, x ≠ mark) (hpm : pad ≠ mark)
    (hbm : ∀ b : Option Bool, ι b ≠ mark)
    (hsp : s ≠ pad) (hgp : g ≠ pad) (hsep : sep ≠ pad)
    (hrp : ∀ x ∈ rest, x ≠ pad) (hTp : ∀ x ∈ T, x ≠ pad) :
    roundNest blk ι mark pad sep [] s g rest T
      = seedCfg sep mark pad (g :: rest) (T ++ [sep, sep]) (Bstep blk ι mark pad s []) :=
  land_round_run [] s g rest T hws hsm hT hpm hbm hsp hgp hsep hrp hTp

#print axioms PvsNP.InterpBTranscribeFin4.ret_run_cfg
#print axioms PvsNP.InterpBTranscribeFin4.blkL_ne
#print axioms PvsNP.InterpBTranscribeFin4.land_round_run
#print axioms PvsNP.InterpBTranscribeFin4.land_round_first

end InterpBTranscribeFin4
end PvsNP
