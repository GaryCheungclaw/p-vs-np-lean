/-
# L122 · 走 A 路（帧整条是 `f6` 的像）总装：**判词 + 证否 + 正确的目标形**

新文件，不改任何已存在 `.lean`。零 sorry / 零假定理。

## 出口判词（先给）

| 问题 | 答 |
|---|---|
| A 路（字面版：把引擎窗口内的帧安排成 `f6` 的像，直接用 L120 §5 的 `engineFrame_image`）**可行吗**？ | ❌ **不可行**，而且**不是几何问题**：`engineFrame_image` 的输入形是 `cfgSym f6 c`，即**整条带子**都必须是 `f6` 的像；`layIso6` 必含裸锚 `mkA`，而 `f6` 的像**永不含 `mkA`**（`f6_ne_mkA`）。⇒ 该引理在**任何**布局带上都无法实例化（§1，机检）。挪窗口没用：锚不在窗口的问题，是**锚根本不在 `f6` 像里**。 |
| 那把「广义帧」放宽成 L115 的 `EngineFrame`（左右帧全任意）行不行？ | ❌ **`EngineFrame` 是假的**（§2，机检）：引擎末步是「读回写回 + stay」，写的是 `f6 (dec6 g)`，所以块右侧第一格必被改写；`EngineFrame` 却声称右尾 `rest` **原样**（长度差 1）。⇒ 不能拿它当目标去凑，`wAnchor` 那一步是**必需**的，不是可选。 |
| 那正确的目标形是什么？ | §3 给出 `EngineFrameGen`（**左帧任意 `Sym6`、右尾首格 `g` 任意，结论是 `g ↦ f6 (dec6 g)`**），并机检它与已证的 `engineFrame_image` **相容**（在 `g = f6 none` 处精确退化成它）。这是「引擎 + 一步 `wAnchor`」这条路唯一正确的帧目标。 |
| `dir = stay` 分支拼成了吗？ | ❌ **没拼**。卡点不在 `stay`（`stepByEntry_stay_head` 已说 `stay` 时入口块不动），而在**引擎段本身进不了布局带**（§1）+ **末步必吃块右侧那一格**（§2）。 |
-/
import PvsNP.UniversalStep6Final
import PvsNP.UniversalEngineConfined
import PvsNP.UniversalIsolate

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace PvsNP
namespace UnivStep6RouteA

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivStep6
open PvsNP.UnivIsolate
open PvsNP.UnivStep6Final
open PvsNP.UnivEngineConfined

/-! ## §1 A 路不可行：布局**永远不是** `f6` 的像带

`engineFrame_image`（L120 §5）的起点是 `⟨go1 0, L0.map f6, f6 (some true), …map f6⟩`，
摊平后整条带子 = 某个 `Option Bool` 带子的 `f6` 像。`layIso6` 含两个裸 `mkA`，
`mkA = 4 ∉ f6` 的像（`f6` 的像只落在 `emb5 {0,1,2}` 上）。⇒ 实例化不了。 -/

/-- `layIso6` 必含 `mkA`（第二个段的前导锚）。 -/
theorem layIso6_mem_mkA (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    mkA ∈ layIso6 w d e L R := by
  unfold layIso6
  simp

/-- **★ A 路第一刀**：`layIso6` 不等于任何 `f6` 像带子 ⇒ `engineFrame_image` 喂不进去。 -/
theorem layIso6_no_f6_image_tape (w d : ℕ) (e : Ent) (L R : List (Option Bool))
    (t : List (Option Bool)) : layIso6 w d e L R ≠ t.map f6 := by
  intro h
  have hmem : mkA ∈ layIso6 w d e L R := layIso6_mem_mkA w d e L R
  rw [h] at hmem
  exact mkA_not_mem_map_f6 t hmem

/-- 同一判据的「配置形」：不存在 `c` 使 `layIso6` 是 `cfgSym f6 c` 的带子。 -/
theorem layIso6_no_f6_image {k w d : ℕ} (e : Ent) (L R : List (Option Bool)) :
    ¬ ∃ c : Cfg (Fin k) (Option Bool),
      layIso6 w d e L R = PvsNP.UnivFinS4.tapeOf (cfgSym f6 c) := by
  rintro ⟨c, hc⟩
  have hmem : mkA ∈ PvsNP.UnivFinS4.tapeOf (cfgSym f6 c) := by
    rw [← hc]
    exact layIso6_mem_mkA w d e L R
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym] at hmem
  exact mkA_not_mem_map_f6 _ hmem

/-- **A 路的真正死角（结构性，与窗口位置无关）**：任何 `mapTM f6 dec6 M` 的 `run`
在 `f6` 像上跑完**仍是 `f6` 像** ⇒ 它**既不产锚也不吃锚**。
所以「用 `mapTM` 抬升的段机（`copySpan6n` / `deltaEngine6`）焊进含锚布局」这件事，
不是窗口没摆好，而是**基底字母表不相容**（L68 §2 同款）。 -/
theorem image_run_no_mkA {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (n : ℕ)
    (c : Cfg Q (Option Bool)) :
    mkA ∉ PvsNP.UnivFinS4.tapeOf
      ((PvsNP.UnivFinS6.mapTM f6 dec6 M).run n (cfgSym f6 c)) := by
  rw [← PvsNP.UnivFinS6.mapTM_run f6 dec6 M dec6_f6 n c]
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym]
  exact mkA_not_mem_map_f6 _

/-! ## §2 L115 的「广义帧」`EngineFrame` 是**假的**

理由（机检）：把它在 `L = []`、`rest = f6 none :: []` 处与**已证**的 `engineFrame_image`
（`L0 = rest0 = []`）对起来 —— 两个起点是**同一配置**，所以两条结论必须相同；
但两者的**右尾长度差 1**（`EngineFrame` 声称右尾 `rest` 原样不动，而引擎末步把
块右侧第一格吃进「头格」，右尾退化成 `rest.tail`）。长度矛盾。 -/

/-- **★ A 路第二刀：`EngineFrame` 不成立**（所以「引擎 + 不补锚」这条路封死，
`wAnchor` 是必需品）。 -/
theorem engineFrame_l115_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w) :
    ¬ EngineFrame k w U q a d0 := by
  intro hEF
  -- 同一配置：`L = []`，`rest = f6 none :: []`
  have hA := hEF ([] : List Sym6) (f6 none :: ([] : List Sym6))
  have hB := engineFrame_image U q a d0 he he' hq ha
    ([] : List (Option Bool)) ([] : List (Option Bool))
  -- hA 的右尾 = `f6 none :: []`
  have h1 : ((deltaEngine6 U w).run (7 * w + 3)
      ⟨DSt.go1 0, ([] : List Sym6), f6 (some true),
        (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6
          ++ f6 none :: ([] : List Sym6)⟩ : Cfg (DSt k) Sym6).right
      = f6 none :: ([] : List Sym6) := congrArg Cfg.right hA
  -- hB 的右尾 = `[].map f6` = `[]`
  have h2 : ((deltaEngine6 U w).run (7 * w + 3)
      ⟨DSt.go1 0, ([] : List Sym6), f6 (some true),
        (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6
          ++ f6 none :: ([] : List Sym6)⟩ : Cfg (DSt k) Sym6).right
      = [] := by
    have h := congrArg Cfg.right hB
    simpa only [List.map_nil] using h
  rw [h2] at h1
  exact List.cons_ne_nil _ _ h1.symm

/-! ## §3 正确的目标形：`EngineFrameGen`（右尾首格 `g ↦ f6 (dec6 g)`）

引擎末步 `δ (wr q a (3w)) g = (haltAccept, g, stay)` 经 `mapTM f6 dec6` 抬升后写回
`f6 (dec6 g)`：**`g` 是 `f6` 的像时不改**（`dec6_f6`），是裸锚时被抹成 `f6 none`。
左帧整段任意 `Sym6` 都行（引擎全程只右移/回扫在窗口内，左帧一格不碰 —— 这是待证的，
不是本卡的；本卡只固定形状）。这是「引擎 + 一步 `wAnchor`」这条路的唯一正确帧目标。 -/

/-- 引擎落点右侧第一格的要求：`mkA` 和 `f6 none` 不同 ⇒ 裸锚摆在那儿**必被抹**。 -/
theorem mkA_ne_f6none : mkA ≠ (f6 none : Sym6) :=
  fun h => f6_ne_mkA none h.symm

/-- `layIso6` 的第二个入口块（真·目标块）右侧**紧邻就是** `mkA`：
正是引擎末步要写 `f6 none` 的那一格。⇒ 布局必须改成
「块 + `f6 none` + `mkA`」（L101 §2 方案 (b)）或补 `wAnchor`（L115 §7）。 -/
theorem layIso6_second_block_then_mkA (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    ∃ P : List Sym6,
      layIso6 w d e L R
        = P ++ ent6b w e ++ mkA :: (R.map f6 ++ mkB :: (L.map f6 ++ [mkB])) := by
  refine ⟨ent6b w e ++ (List.replicate (d - 5 * w - 1) (f6 none) ++ [mkA]), ?_⟩
  unfold layIso6
  simp only [List.append_assoc, List.singleton_append]
  rfl

/-- **正确的广义帧目标（本卡只固定形状，未证）**：左帧 `L` 任意 `Sym6`、
右尾首格 `g` 任意 `Sym6`；结论是 `g` 被改写成 `f6 (dec6 g)`、其余原样。 -/
def EngineFrameGen (k w : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ) : Prop :=
  ∀ (L : List Sym6) (g : Sym6) (rest : List Sym6),
    (deltaEngine6 U w).run (7 * w + 3)
        ⟨DSt.go1 0, L, f6 (some true),
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ g :: rest⟩
      = ⟨DSt.haltAccept,
          ((bitsList w (entryOf U q a)).map f6).reverse ++ L, f6 (dec6 g), rest⟩

/-- **相容性（机检）**：`EngineFrameGen` 在「`g = f6 none`、左帧是像」处**精确退化**成
已证的 `engineFrame_image` ⇒ 新的目标形与既有机检事实**不冲突**（`EngineFrame` 则冲突，§2）。 -/
theorem engineFrameGen_consistent {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (_he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (_he' : EntFits w (entryOf U q a)) (_hq : (q : ℕ) + 2 < w) (_ha : (a : ℕ) + 2 < w)
    (h : EngineFrameGen k w U q a d0) (L0 rest0 : List (Option Bool)) :
    (deltaEngine6 U w).run (7 * w + 3)
        ⟨DSt.go1 0, L0.map f6, f6 (some true),
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6
            ++ f6 none :: rest0.map f6⟩
      = ⟨DSt.haltAccept, ((bitsList w (entryOf U q a)).reverse ++ L0).map f6,
          f6 none, rest0.map f6⟩ := by
  have h1 := h (L0.map f6) (f6 none) (rest0.map f6)
  rw [h1]
  simp only [dec6_f6, List.map_append, List.map_reverse]

/-! ## §4 `stay` 分支的账

`stay` 分支本身**不缺**（L115 §3：`stepByEntry_stay_head` 说 `newleft = L`、`newright = R`、
`newhead = sym` ⇒ 入口块不动）。缺的是**它前面那一段**（引擎）：
1. 引擎进不了布局带（§1，`mapTM` 抬升的基底字母表不含锚）；
2. 就算进（改成裸 `Sym6` 帧），末步必吃块右侧第一格（§2 + `layIso6_second_block_then_mkA`），
   必须 `wAnchor`（L115 §7，已证一步回锚）或改布局留一格牺牲空白。
⇒ A 路要真正拼成，得按 `EngineFrameGen`（§3）+ 一步 `wAnchor` 走，**不是**按 `engineFrame_image`
或 L115 `EngineFrame` 走。 -/

end UnivStep6RouteA
end PvsNP

#print axioms PvsNP.UnivStep6RouteA.layIso6_no_f6_image_tape
#print axioms PvsNP.UnivStep6RouteA.layIso6_no_f6_image
#print axioms PvsNP.UnivStep6RouteA.image_run_no_mkA
#print axioms PvsNP.UnivStep6RouteA.engineFrame_l115_false
#print axioms PvsNP.UnivStep6RouteA.layIso6_second_block_then_mkA
#print axioms PvsNP.UnivStep6RouteA.engineFrameGen_consistent
