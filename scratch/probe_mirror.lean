import PvsNP.BranchMirror

/-! 探针（左分支镜像 `slotSep`）：`#eval` 真跑，验四件事

1. `dirStepL` 出口右文 = `w^(v+1+npad) ++ encU u ++ R` —— **没有 `s`**，
   `Carry.copyRun` 的入口（`x | w^pad | s | 源段`）接不上；
2. `slotSep` 真跑：`w^n ++ g :: R` → `w^(n-1) ++ s :: g :: R`，左文不动、头仍在 `x`；
3. `dirStepL ▸ slotSep` 的落点 = `copyRun` 入口（逐字），再接 `copyRun` 能真跑出 `slotOut`；
4. 跳过 `slotSep` 直接喂 `copyRun`：40 步后仍在状态 0（右扫找 `s`），永不接受。
-/

namespace PvsNP
open Lookup StepB BranchMirror

def symName (c : ΓL) : Char :=
  match (c : ℕ) with
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | _ => 't'

def showsym (c : ΓL) : String := String.ofList [symName c]

def pred : List ΓL → String
  | [] => ""
  | c :: r => showsym c ++ pred r

def showCfg {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  pred c.left.reverse ++ " ⟨" ++ showsym c.head ++ "⟩ " ++ pred c.right ++
    "   ‖ 状态 " ++ toString c.state

/-! ## 1. `dirStepL` 出口（npad=1, u=1, v=1）：`w w w o o z …`，`s` 一个没有 -/

#eval showCfg (dirStepL.run (dirStepLsteps 1 1 1)
  ⟨Sum.inl (0 : Fin 4), List.replicate 2 o ++ (List.replicate 1 w ++ z ::
    (List.replicate 2 o ++ s :: [z, o])), x, [o, o, z, w, s, o]⟩)

/-! ## 2. `slotSep` 真跑（n = 3、n = 1；源段 `o o z`） -/

#eval showCfg (slotSep.run (slotSepsteps 3) ⟨(0 : Fin 8), [o, o, s], x,
  [w, w, w, o, o, z, z, o]⟩)

#eval showCfg (slotSep.run (slotSepsteps 1) ⟨(0 : Fin 8), [o, o, s], x, [w, o, o, z]⟩)

/-! ## 3. `dirStepL ▸ slotSep` → `copyRun` 入口，再喂 `copyRun` 真跑 -/

#eval
  let c := dirStepL.run (dirStepLsteps 1 1 1)
    ⟨Sum.inl (0 : Fin 4), List.replicate 2 o ++ (List.replicate 1 w ++ z ::
      (List.replicate 2 o ++ s :: [z, o])), x, [o, o, z, w, s, o]⟩
  showCfg (slotSep.run (slotSepsteps 3) ⟨(0 : Fin 8), c.left, c.head, c.right⟩)

-- 落点再喂 `copyRun`（pad = v+npad = 2, k = u = 1）：应当真跑出 `slotOut`
#eval
  let c := dirStepL.run (dirStepLsteps 1 1 1)
    ⟨Sum.inl (0 : Fin 4), List.replicate 2 o ++ (List.replicate 1 w ++ z ::
      (List.replicate 2 o ++ s :: [z, o])), x, [o, o, z, w, s, o]⟩
  let c2 := slotSep.run (slotSepsteps 3) ⟨(0 : Fin 8), c.left, c.head, c.right⟩
  showCfg (StepWrite.copyRun.run 200 ⟨(0 : Fin 10), c2.left, c2.head, c2.right⟩)

/-! ## 4. 跳过 `slotSep`：`copyRun` 在 dirStepL 出口上永远停在状态 0 -/

#eval
  let c := dirStepL.run (dirStepLsteps 1 1 1)
    ⟨Sum.inl (0 : Fin 4), List.replicate 2 o ++ (List.replicate 1 w ++ z ::
      (List.replicate 2 o ++ s :: [z, o])), x, [o, o, z, w, s, o]⟩
  ((StepWrite.copyRun.run 40 ⟨(0 : Fin 10), c.left, c.head, c.right⟩).state,
   (StepWrite.copyRun.run 40 ⟨(0 : Fin 10), c.left, c.head, c.right⟩).right)

/-! ## 5. 整条左链 `tail3L` 真跑（`npad=2, u=1, v=1`，`L0=[z,o]`）

步数账：`dirStepL 25 + 1 + slotSep 11 + 1 + copyRun 41 + 1 + backToSep 4 = 84`。 -/

#eval tail3Lsteps 2 1 1

-- 真跑 84 步：应当落在 `tail3LOut`（头在 `o`、状态 `inr 1`）
#eval showCfg (tail3L.run (tail3Lsteps 2 1 1) (tail3LIn 2 1 1 [z, o] []))

-- 少跑一步：还在 `backToSep` 里（状态 `inr (inl 0)`），不是接受态
#eval ((tail3L.run (tail3Lsteps 2 1 1 - 1) (tail3LIn 2 1 1 [z, o] [])).state,
  (tail3L.run (tail3Lsteps 2 1 1) (tail3LIn 2 1 1 [z, o] [])).state)

-- 小参数 `npad=1, u=0, v=1`（`hpad: 0+2 ≤ 1+1`）：`23 + 1 + 9 + 1 + 22 + 1 + 3 = 60`
#eval tail3Lsteps 1 0 1
#eval showCfg (tail3L.run (tail3Lsteps 1 0 1) (tail3LIn 1 0 1 [z, o] []))

end PvsNP
