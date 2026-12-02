import PvsNP.TapeL5g

/-!
# L5k · 布局良形判定（`decode` 的值域刻画）

交接卡：`CARD_L5k_良形判定.md`。依赖 `TapeL5g`（`LSym` / `encode` / `decode` /
`decode_encode` / `encode_injective`）。本文件把「一条带子仍是合法布局」写成可判定
谓词 `WF`，并把 `decode` 的成功集刻画为 `encode` 的像：

* `wf_encode`：每个合法配置的编码都良形（含左右带为空的两极端）；
* `wf_decode_decode_encode`：`decode l = some c → l = encode c`（值域就是像）；
* `decode_none_iff`：`decode l = none ↔ ¬ WF l`；
* `wf_iff_exists_encode`：`WF l ↔ ∃ c, l = encode c`（值域刻画的合成形式）；
* `wf_prefix` / `wf_app_nonempty`：布局前后接任何符号都破坏良形（边界唯一）；
* `Decidable (WF l)` 实例 + 两个 `decide` 小测（良形一条 / 畸形一条）。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace LayoutInv

open PvsNP.SimStepExact
open PvsNP.TapeL5g

/- 名字冲突：`PvsNP.encode`（Pigeonhole 的旧配置编码）在 `namespace PvsNP` 里抢名，
这里把 `encode` / `decode` / `parseL` / `parseR` 一律钉到本布局。 -/
local notation "encode" => TapeL5g.encode
local notation "decode" => TapeL5g.decode
local notation "parseL" => TapeL5g.parseL

set_option autoImplicit false

/-! ## 1. 良形谓词

`WF l` 定义成 `decode l` 成功（`isSome`）。`decode` 是结构递归的普通函数，因此
这个谓词可判定；后面 §2 把它的「语义」说清（值域 = `encode` 的像）。 -/

/-- 带子良形：`decode` 成功。这就是「这条带子还能解回某个配置」。 -/
def WF (l : List LSym) : Prop := (decode l).isSome = true

/-- 良形是可判定的（`decode` 是函数，`isSome` 返回 `Bool`）。 -/
instance decidableWF (l : List LSym) : Decidable (WF l) := by
  unfold WF
  infer_instance

theorem wf_iff_isSome (l : List LSym) : WF l ↔ (decode l).isSome = true :=
  Iff.rfl

/-! ## 2. `parseL` / `parseR` 的成功形态（值域刻画的核心）

`parseL` / `parseR` 在成功时，被吃掉的输入必须是「数据段 ++ 固定记号」的精确形状。
这两条 spec 引理是 `wf_decode_decode_encode` 的全部内容。 -/

/-- `parseR` 成功 ⟹ 输入是「右带数据段 ++ `[markS, st]`」的精确形状。 -/
theorem parseR_spec : ∀ (rest : List LSym) (L : List ℕ) (h : ℕ) (acc : List ℕ)
    (c : XCfg),
    parseR L h acc rest = some c →
      c.left = L ∧ c.head = h ∧
        ∃ mid, c.right = acc ++ mid ∧
          rest = mid.map LSym.data ++ [.markS, .st c.st] := by
  intro rest
  induction rest with
  | nil =>
    intro L h acc c hc
    rw [show parseR L h acc ([] : List LSym) = none from rfl] at hc
    simp at hc
  | cons x xs ih =>
    intro L h acc c hc
    cases x with
    | data n =>
      rw [show parseR L h acc (LSym.data n :: xs) = parseR L h (acc ++ [n]) xs
        from rfl] at hc
      obtain ⟨hl, hh, mid, hr, hrest⟩ := ih L h (acc ++ [n]) c hc
      refine ⟨hl, hh, n :: mid, ?_, ?_⟩
      · rw [hr]; simp
      · rw [hrest]; simp
    | markS =>
      cases xs with
      | nil =>
        rw [show parseR L h acc [LSym.markS] = none from rfl] at hc
        simp at hc
      | cons y ys =>
        cases y with
        | st s =>
          cases ys with
          | nil =>
            rw [show parseR L h acc [LSym.markS, LSym.st s] = some ⟨L, h, acc, s⟩
              from rfl] at hc
            cases hc
            exact ⟨rfl, rfl, [], by simp, by simp⟩
          | cons z zs =>
            rw [show parseR L h acc (LSym.markS :: LSym.st s :: z :: zs) = none
              from rfl] at hc
            simp at hc
        | _ => simp [TapeL5g.parseR] at hc
    | _ => simp [TapeL5g.parseR] at hc

/-- `parseL` 成功 ⟹ 左带是「已累积段 ++ 剩下的数据段」，且剩余输入是
`markH · data · markR` 起的精确形状。 -/
theorem parseL_spec : ∀ (rest : List LSym) (acc : List ℕ) (c : XCfg),
    parseL acc rest = some c →
      ∃ mid, c.left = acc ++ mid ∧
        rest = mid.map LSym.data ++
          (.markH :: .data c.head :: .markR ::
            (c.right.map LSym.data ++ [.markS, .st c.st])) := by
  intro rest
  induction rest with
  | nil =>
    intro acc c hc
    rw [show parseL acc ([] : List LSym) = none from rfl] at hc
    simp at hc
  | cons x xs ih =>
    intro acc c hc
    cases x with
    | data n =>
      rw [show parseL acc (LSym.data n :: xs) = parseL (acc ++ [n]) xs from rfl] at hc
      obtain ⟨mid, hleft, hrest⟩ := ih (acc ++ [n]) c hc
      refine ⟨n :: mid, ?_, ?_⟩
      · rw [hleft]; simp
      · rw [hrest]; simp
    | markH =>
      cases xs with
      | nil =>
        rw [show parseL acc [LSym.markH] = none from rfl] at hc
        simp at hc
      | cons y ys =>
        cases y with
        | data h' =>
          cases ys with
          | nil =>
            rw [show parseL acc [LSym.markH, LSym.data h'] = none from rfl] at hc
            simp at hc
          | cons z zs =>
            cases z with
            | markR =>
              rw [show parseL acc (LSym.markH :: LSym.data h' :: LSym.markR :: zs)
                = parseR acc h' [] zs from rfl] at hc
              obtain ⟨hl, hh, mid, hr, hrest⟩ := parseR_spec zs acc h' [] c hc
              refine ⟨[], ?_, ?_⟩
              · rw [hl]; simp
              · rw [hrest, hh, hr]; simp
            | _ => simp [TapeL5g.parseL] at hc
        | _ => simp [TapeL5g.parseL] at hc
    | _ => simp [TapeL5g.parseL] at hc

/-! ## 3. 值域 = 编码的像 -/

/-- `decode` 成功的输入必是某个配置的编码。 -/
theorem decode_eq_some_encode {l : List LSym} {c : XCfg} (h : decode l = some c) :
    l = encode c := by
  cases l with
  | nil =>
    rw [show decode ([] : List LSym) = none from rfl] at h
    simp at h
  | cons x xs =>
    cases x with
    | markL =>
      rw [show decode (LSym.markL :: xs) = parseL [] xs from rfl] at h
      obtain ⟨mid, hleft, hrest⟩ := parseL_spec xs [] c h
      simp only [List.nil_append] at hleft
      rw [hrest, ← hleft, TapeL5g.encode_def]
    | _ => simp [TapeL5g.decode] at h

/-- 卡上点名的主定理：`decode l = some c → l = encode c`。 -/
theorem wf_decode_decode_encode {l : List LSym} {c : XCfg}
    (h : decode l = some c) : l = encode c :=
  decode_eq_some_encode h

/-- 编码总是良形（含左右带为空的两极端：`encode ⟨[],h,[],s⟩` 也良形）。 -/
theorem wf_encode (c : XCfg) : WF (encode c) := by
  unfold WF
  rw [decode_encode]
  rfl

/-- `decode` 失败 ⟺ 不良形。 -/
theorem decode_none_iff (l : List LSym) : decode l = none ↔ ¬ WF l := by
  cases h : decode l with
  | none => simp [WF, h]
  | some c => simp [WF, h]

/-- 良形 ⟺ 恰是某个配置的编码（值域刻画的合成形式）。 -/
theorem wf_iff_exists_encode (l : List LSym) : WF l ↔ ∃ c, l = encode c := by
  constructor
  · intro hwf
    unfold WF at hwf
    cases h : decode l with
    | none =>
      rw [h] at hwf
      simp at hwf
    | some c => exact ⟨c, wf_decode_decode_encode h⟩
  · rintro ⟨c, rfl⟩
    exact wf_encode c

/-- `decode` 成功的输入类和 `WF` 完全一致。 -/
theorem decode_some_iff (l : List LSym) : (∃ c, decode l = some c) ↔ WF l := by
  constructor
  · rintro ⟨c, hc⟩
    unfold WF
    rw [hc]
    rfl
  · intro hwf
    unfold WF at hwf
    cases h : decode l with
    | none =>
      rw [h] at hwf
      simp at hwf
    | some c => exact ⟨c, rfl⟩

/-! ## 4. 边界唯一：前后接符号都破坏良形

良形带子的首符必须是 `markL`、尾符必须是 `st _`；任何「外面粘的东西」都打破它。 -/

/-- 缺 `markL` 开头：直接拒绝。 -/
theorem decode_non_markL (x : LSym) (xs : List LSym) (hx : x ≠ .markL) :
    decode (x :: xs) = none := by
  cases x with
  | markL => exact absurd rfl hx
  | data n => rfl
  | markH => rfl
  | markR => rfl
  | markS => rfl
  | st n => rfl

/-- 前缀粘连：`x :: encode c` 必不可解（`x` 为任何符号，包括 `markL`）。 -/
theorem decode_prefix_encode (x : LSym) (c : XCfg) :
    decode (x :: encode c) = none := by
  obtain ⟨L, h, R, s⟩ := c
  cases x with
  | markL =>
    rw [show encode ⟨L, h, R, s⟩
      = .markL :: (L.map .data ++ (.markH :: .data h :: .markR ::
          (R.map .data ++ [.markS, .st s]))) from rfl]
    rw [show decode (LSym.markL :: LSym.markL ::
        (L.map LSym.data ++ (.markH :: .data h :: .markR ::
          (R.map LSym.data ++ [.markS, .st s]))))
        = parseL [] (LSym.markL :: (L.map LSym.data ++ (.markH :: .data h :: .markR ::
          (R.map LSym.data ++ [.markS, .st s])))) from rfl]
    rw [show parseL [] (LSym.markL :: (L.map LSym.data ++ (.markH :: .data h :: .markR ::
          (R.map LSym.data ++ [.markS, .st s])))) = none from rfl]
  | data n =>
    rw [show decode (LSym.data n :: encode ⟨L, h, R, s⟩) = none from rfl]
  | markH =>
    rw [show decode (LSym.markH :: encode ⟨L, h, R, s⟩) = none from rfl]
  | markR =>
    rw [show decode (LSym.markR :: encode ⟨L, h, R, s⟩) = none from rfl]
  | markS =>
    rw [show decode (LSym.markS :: encode ⟨L, h, R, s⟩) = none from rfl]
  | st n =>
    rw [show decode (LSym.st n :: encode ⟨L, h, R, s⟩) = none from rfl]

/-- 尾段粘连：`parseR` 见到 `[markS, st s] ++ e` 且 `e ≠ []` 时必败。 -/
theorem parseR_append_extra (R0 : List ℕ) (L : List ℕ) (h : ℕ) (acc : List ℕ)
    (s : ℕ) {e : List LSym} (he : e ≠ []) :
    parseR L h acc (R0.map LSym.data ++ ([.markS, .st s] ++ e)) = none := by
  induction R0 generalizing acc with
  | nil =>
    cases e with
    | nil => exact absurd rfl he
    | cons y ys => rfl
  | cons a R0 ih =>
    simp only [List.map_cons]
    change parseR L h (acc ++ [a]) (R0.map LSym.data ++ ([.markS, .st s] ++ e)) = none
    exact ih (acc ++ [a])

/-- 后缀粘连：`encode c ++ e`（`e ≠ []`）必不可解。 -/
theorem decode_encode_append_none (c : XCfg) {e : List LSym} (he : e ≠ []) :
    decode (encode c ++ e) = none := by
  obtain ⟨L, h, R, s⟩ := c
  cases e with
  | nil => exact absurd rfl he
  | cons y ys =>
    rw [TapeL5g.encode_def]
    simp only [List.cons_append, List.append_assoc]
    rw [TapeL5g.decode_cons, TapeL5g.parseL_map_data]
    change parseR L h [] (R.map LSym.data ++ LSym.markS :: LSym.st s :: ([] ++ y :: ys)) = none
    rw [TapeL5g.parseR_map_data]
    rfl

/-- 前后都粘东西也破坏良形（组合版）。 -/
theorem wf_prefix (x : LSym) (c : XCfg) : ¬ WF (x :: encode c) := by
  unfold WF
  rw [decode_prefix_encode]
  simp

/-- 尾部粘任何非空段都破坏良形。 -/
theorem wf_app_nonempty (c : XCfg) {e : List LSym} (he : e ≠ []) :
    ¬ WF (encode c ++ e) := by
  unfold WF
  rw [decode_encode_append_none c he]
  simp

/-! ## 5. `Decidable` 实例下的具体判定小测（不用 `native_decide`） -/

/-- 良形一条：空带配置的编码。 -/
example : WF (encode ⟨[], 0, [], 2⟩) := by decide

/-- 良形一条：两边都有格子的编码。 -/
example : WF (encode ⟨[1, 0], 1, [0], 3⟩) := by decide

/-- 畸形一条：缺状态区尾巴。 -/
example : ¬ WF [.markL, .markH, .data 0, .markR, .markS] := by decide

/-- 畸形一条：缺读头格。 -/
example : ¬ WF [.markL, .markH, .markR, .markS, .st 0] := by decide

/-- 判别实例真能用：良形 / 畸形两边都有 `decide` 通过。 -/
example : WF (encode ⟨[1], 0, [], 2⟩) ∧ ¬ WF [.markL, .st 0] :=
  ⟨by decide, by decide⟩

end LayoutInv
end PvsNP
